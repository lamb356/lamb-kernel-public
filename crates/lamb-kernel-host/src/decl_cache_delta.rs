//! Persistent worker pool, fused read+hash+prefix-memcmp, and fail-closed
//! append-only tail validation for `decl_cache`. Zero `unsafe`.

use super::{
    combine_tree_root, hash_tree_leaf, SectionOffsets, TREE_CHUNK_BYTES,
};
use lamb_kernel_core::ir::{
    validate_nat_lit_bytes, BinderInfo, DeclRef, DeclSafety, ExprRef, IndCtorRef, IndTypeRef,
    IrError, IrHeader, IrView, LevelRef, MutDefRef, NameRef, RedHints, HEADER_SIZE, IR_MAGIC,
};
use std::collections::{HashMap, HashSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::Path;
use std::sync::{mpsc, Arc, OnceLock};
use std::thread;
use std::time::Instant;

pub(super) const NUM_SECTIONS: usize = 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ShardStamp {
    #[cfg(unix)]
    val: (u64, u64, u64, i64, i64, i64, i64),
    #[cfg(not(unix))]
    val: (),
}

impl ShardStamp {
    pub(super) fn capture(path: &Path) -> Option<Self> {
        let m = fs::metadata(path).ok()?;
        if !m.is_file() {
            return None;
        }
        #[cfg(unix)]
        {
            Some(Self {
                val: (
                    m.dev(),
                    m.ino(),
                    m.len(),
                    m.mtime(),
                    m.mtime_nsec(),
                    m.ctime(),
                    m.ctime_nsec(),
                ),
            })
        }
        #[cfg(not(unix))]
        {
            None
        }
    }
}

pub(super) fn section_ranges(off: &SectionOffsets) -> [(usize, usize); NUM_SECTIONS] {
    [
        off.strings,
        off.names,
        off.levels,
        off.level_lists,
        off.name_lists,
        off.exprs,
        off.ind_ctors,
        off.ind_types,
        off.mut_defs,
        off.decls,
    ]
}

pub(super) fn section_counts(h: &IrHeader) -> [u32; NUM_SECTIONS] {
    [
        h.n_strings_bytes,
        h.n_names,
        h.n_levels,
        h.n_level_lists,
        h.n_name_lists,
        h.n_exprs,
        h.n_ind_ctors,
        h.n_ind_types,
        h.n_mut_defs,
        h.n_decls,
    ]
}

pub(super) fn split_sections(bin: &[u8], off: &SectionOffsets) -> [Arc<Vec<u8>>; NUM_SECTIONS] {
    let r = section_ranges(off);
    std::array::from_fn(|i| Arc::new(bin[r[i].0..r[i].1].to_vec()))
}

pub(super) struct CmpCtx {
    pub(super) prev: [Arc<Vec<u8>>; NUM_SECTIONS],
    pub(super) prev_len: [usize; NUM_SECTIONS],
    pub(super) cur_off: [(usize, usize); NUM_SECTIONS],
}

#[inline]
fn first_diff_in_slice(a: &[u8], b: &[u8]) -> usize {
    let lim = a.len().min(b.len());
    let mut i = 0usize;
    while i + 64 <= lim {
        if a[i..i + 64] != b[i..i + 64] {
            break;
        }
        i += 64;
    }
    while i + 8 <= lim {
        if a[i..i + 8] != b[i..i + 8] {
            break;
        }
        i += 8;
    }
    while i < lim && a[i] == b[i] {
        i += 1;
    }
    i
}

#[inline]
fn compare_chunk_sections(
    chunk_start: usize,
    chunk_data: &[u8],
    cmp: &CmpCtx,
    first_diff: &mut [usize; NUM_SECTIONS],
) {
    let chunk_end = chunk_start + chunk_data.len();
    for sec in 0..NUM_SECTIONS {
        if first_diff[sec] != usize::MAX {
            continue;
        }
        let (cs, ce) = cmp.cur_off[sec];
        let lim = (ce - cs).min(cmp.prev_len[sec]);
        if lim == 0 {
            continue;
        }
        let cmp_end = cs + lim;
        let lo = chunk_start.max(cs);
        let hi = chunk_end.min(cmp_end);
        if lo >= hi {
            continue;
        }
        let cur_sub = &chunk_data[lo - chunk_start..hi - chunk_start];
        let prev_off = lo - cs;
        let prev_sub = &cmp.prev[sec][prev_off..prev_off + (hi - lo)];
        let d = first_diff_in_slice(cur_sub, prev_sub);
        if d < cur_sub.len() {
            first_diff[sec] = prev_off + d;
        }
    }
}

struct HashJob {
    file: Arc<fs::File>,
    file_len: usize,
    chunk_lo: usize,
    chunk_hi: usize,
    slab: Vec<u8>,
    cmp: Option<Arc<CmpCtx>>,
    reply: mpsc::Sender<Result<WorkerReply, String>>,
}

struct WorkerReply {
    byte_lo: usize,
    byte_hi: usize,
    chunk_lo: usize,
    leaves: Vec<[u8; 32]>,
    slab: Vec<u8>,
    first_diff: [usize; NUM_SECTIONS],
    read_ns: u64,
    hash_ns: u64,
    cmp_ns: u64,
}

#[cfg(unix)]
fn run_chunk_job(
    file: &fs::File,
    file_len: usize,
    chunk_lo: usize,
    chunk_hi: usize,
    mut slab: Vec<u8>,
    cmp: Option<&CmpCtx>,
) -> Result<WorkerReply, String> {
    let byte_lo = chunk_lo * TREE_CHUNK_BYTES;
    let byte_hi = (chunk_hi * TREE_CHUNK_BYTES).min(file_len);
    let span = byte_hi - byte_lo;
    if slab.len() < span {
        slab.try_reserve_exact(span - slab.len())
            .map_err(|e| format!("failed to allocate read slab: {e}"))?;
        slab.resize(span, 0);
    } else if slab.len() > span {
        slab.truncate(span);
    }
    let mut leaves = Vec::with_capacity(chunk_hi - chunk_lo);
    let mut first_diff = [usize::MAX; NUM_SECTIONS];
    let mut read_ns = 0u64;
    let mut hash_ns = 0u64;
    let mut cmp_ns = 0u64;
    for k in chunk_lo..chunk_hi {
        let off = k * TREE_CHUNK_BYTES;
        let rel = off - byte_lo;
        let len = (off + TREE_CHUNK_BYTES).min(file_len) - off;
        let sub = &mut slab[rel..rel + len];
        let tr = Instant::now();
        file.read_exact_at(sub, off as u64)
            .map_err(|e| format!("failed to read file at {off}: {e}"))?;
        read_ns += tr.elapsed().as_nanos() as u64;

        let th = Instant::now();
        leaves.push(hash_tree_leaf(k as u64, sub));
        hash_ns += th.elapsed().as_nanos() as u64;

        if let Some(c) = cmp {
            let tc = Instant::now();
            compare_chunk_sections(off, sub, c, &mut first_diff);
            cmp_ns += tc.elapsed().as_nanos() as u64;
        }
    }
    Ok(WorkerReply {
        byte_lo,
        byte_hi,
        chunk_lo,
        leaves,
        slab,
        first_diff,
        read_ns,
        hash_ns,
        cmp_ns,
    })
}

pub(super) struct SlabSet {
    parts: Vec<(usize, usize, Vec<u8>)>,
    pub(super) file_len: usize,
}

#[allow(dead_code)]
impl SlabSet {
    pub(super) fn single(slab: Vec<u8>) -> Self {
        let len = slab.len();
        Self {
            parts: vec![(0, len, slab)],
            file_len: len,
        }
    }

    pub(super) fn copy_range(&self, start: usize, len: usize, out: &mut Vec<u8>) {
        out.clear();
        if len == 0 {
            return;
        }
        out.reserve(len);
        let end = start + len;
        for &(lo, hi, ref data) in &self.parts {
            if hi <= start {
                continue;
            }
            if lo >= end {
                break;
            }
            let s = start.max(lo);
            let e = end.min(hi);
            out.extend_from_slice(&data[s - lo..e - lo]);
        }
    }

    pub(super) fn to_contiguous(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.file_len);
        for &(_, _, ref data) in &self.parts {
            out.extend_from_slice(data);
        }
        out
    }

    pub(super) fn extract_tails(
        &self,
        cur_off: &SectionOffsets,
        prev_len: &[usize; NUM_SECTIONS],
    ) -> [Vec<u8>; NUM_SECTIONS] {
        let ranges = section_ranges(cur_off);
        std::array::from_fn(|sec| {
            let (cs, ce) = ranges[sec];
            let clen = ce - cs;
            let plen = prev_len[sec];
            let mut tail = Vec::new();
            if clen > plen {
                self.copy_range(cs + plen, clen - plen, &mut tail);
            }
            tail
        })
    }

    pub(super) fn into_slabs(self) -> Vec<Vec<u8>> {
        self.parts.into_iter().map(|(_, _, v)| v).collect()
    }
}

pub(super) struct HashPool {
    senders: Vec<mpsc::Sender<HashJob>>,
    workers: Vec<thread::JoinHandle<()>>,
    idle_slabs: Vec<Vec<u8>>,
}

impl Default for HashPool {
    fn default() -> Self {
        Self {
            senders: Vec::new(),
            workers: Vec::new(),
            idle_slabs: Vec::new(),
        }
    }
}

impl Drop for HashPool {
    fn drop(&mut self) {
        self.senders.clear();
        for w in self.workers.drain(..) {
            let _ = w.join();
        }
    }
}

pub(super) struct FusedReadResult {
    pub(super) tree_sha: [u8; 32],
    pub(super) slabs: SlabSet,
    pub(super) header: Option<(IrHeader, SectionOffsets)>,
    pub(super) common_bytes: Option<[usize; NUM_SECTIONS]>,
    pub(super) read_ns: u64,
    pub(super) hash_ns: u64,
    pub(super) cmp_ns: u64,
}

impl HashPool {
    fn ensure_helpers(&mut self, helpers: usize) {
        while self.senders.len() < helpers {
            let (tx, rx) = mpsc::channel::<HashJob>();
            let res = thread::Builder::new()
                .name("lamb-hash".into())
                .spawn(move || {
                    while let Ok(job) = rx.recv() {
                        #[cfg(unix)]
                        let out = run_chunk_job(
                            &job.file,
                            job.file_len,
                            job.chunk_lo,
                            job.chunk_hi,
                            job.slab,
                            job.cmp.as_deref(),
                        );
                        #[cfg(not(unix))]
                        let out: Result<WorkerReply, String> =
                            Err("unsupported platform".into());
                        let _ = job.reply.send(out);
                    }
                });
            match res {
                Ok(h) => {
                    self.senders.push(tx);
                    self.workers.push(h);
                }
                Err(_) => break,
            }
        }
    }

    pub(super) fn recycle(&mut self, slabs: Vec<Vec<u8>>) {
        if self.idle_slabs.len() < 16 {
            for s in slabs {
                self.idle_slabs.push(s);
            }
        }
    }

    fn take_slab(&mut self) -> Vec<u8> {
        self.idle_slabs.pop().unwrap_or_default()
    }

    #[cfg(unix)]
    pub(super) fn read_hash_and_cmp(
        &mut self,
        path: &str,
        jobs: usize,
        prev_cmp: Option<([Arc<Vec<u8>>; NUM_SECTIONS], [usize; NUM_SECTIONS])>,
    ) -> Result<Option<FusedReadResult>, String> {
        let meta =
            fs::symlink_metadata(path).map_err(|e| format!("failed to stat '{path}': {e}"))?;
        if !meta.is_file() {
            return Err(format!("file is symlink or not regular: '{path}'"));
        }
        let file = fs::File::open(path).map_err(|e| format!("failed to read '{path}': {e}"))?;
        let fmeta = file
            .metadata()
            .map_err(|e| format!("failed to stat '{path}': {e}"))?;
        if !fmeta.is_file() {
            return Err(format!("file is symlink or not regular: '{path}'"));
        }
        let file_len = usize::try_from(fmeta.len()).unwrap_or(0);
        if file_len < HEADER_SIZE {
            return Ok(None);
        }
        let mut hdr_bytes = [0u8; HEADER_SIZE];
        file.read_exact_at(&mut hdr_bytes, 0)
            .map_err(|e| format!("failed to read '{path}': {e}"))?;
        if hdr_bytes[..8] != IR_MAGIC {
            return Ok(None);
        }
        let header = IrView::parse_header(&hdr_bytes).ok().and_then(|h| {
            let total = h.total_bytes().ok()?;
            if total != file_len {
                return None;
            }
            let mut off = HEADER_SIZE;
            let mut take = |count: u32, stride: usize| {
                let start = off;
                off += (count as usize) * stride;
                (start, off)
            };
            let sec = SectionOffsets {
                strings: take(h.n_strings_bytes, 1),
                names: take(h.n_names, 16),
                levels: take(h.n_levels, 12),
                level_lists: take(h.n_level_lists, 4),
                name_lists: take(h.n_name_lists, 4),
                exprs: take(h.n_exprs, 24),
                ind_ctors: take(h.n_ind_ctors, 8),
                ind_types: take(h.n_ind_types, 16),
                mut_defs: take(h.n_mut_defs, 32),
                decls: take(h.n_decls, 32),
            };
            Some((h, sec))
        });

        let cmp_ctx = match (prev_cmp, &header) {
            (Some((prev, prev_len)), Some((_, cur_sec))) => Some(Arc::new(CmpCtx {
                prev,
                prev_len,
                cur_off: section_ranges(cur_sec),
            })),
            _ => None,
        };

        let num_chunks = (file_len + TREE_CHUNK_BYTES - 1) / TREE_CHUNK_BYTES;
        let max_threads = jobs.clamp(1, 8).min(num_chunks);
        let helpers_needed = max_threads.saturating_sub(1);
        if helpers_needed > 0 {
            self.ensure_helpers(helpers_needed);
        }
        let actual_threads = (self.senders.len().min(helpers_needed)) + 1;

        let t_all = Instant::now();
        let mut leaves = vec![[0u8; 32]; num_chunks];
        let mut common_diff = [usize::MAX; NUM_SECTIONS];
        let mut parts = Vec::with_capacity(actual_threads);
        let mut max_read = 0u64;
        let mut max_hash = 0u64;
        let mut max_cmp = 0u64;

        if actual_threads == 1 {
            let slab = self.take_slab();
            let rep = run_chunk_job(
                &file,
                file_len,
                0,
                num_chunks,
                slab,
                cmp_ctx.as_deref(),
            )?;
            leaves = rep.leaves;
            common_diff = rep.first_diff;
            max_read = rep.read_ns;
            max_hash = rep.hash_ns;
            max_cmp = rep.cmp_ns;
            parts.push((rep.byte_lo, rep.byte_hi, rep.slab));
        } else {
            let chunk_per_thread = (num_chunks + actual_threads - 1) / actual_threads;
            let file_arc = Arc::new(file);
            let (rtx, rrx) = mpsc::channel();
            let mut active = 0usize;
            let mut ranges = Vec::with_capacity(actual_threads);
            for t in 0..actual_threads {
                let lo = t * chunk_per_thread;
                let hi = (lo + chunk_per_thread).min(num_chunks);
                if lo < hi {
                    ranges.push((lo, hi));
                }
            }
            let (caller_range, helper_ranges) = ranges.split_last().unwrap();
            for (i, &(lo, hi)) in helper_ranges.iter().enumerate() {
                let slab = self.take_slab();
                let job = HashJob {
                    file: Arc::clone(&file_arc),
                    file_len,
                    chunk_lo: lo,
                    chunk_hi: hi,
                    slab,
                    cmp: cmp_ctx.as_ref().map(Arc::clone),
                    reply: rtx.clone(),
                };
                if self.senders[i].send(job).is_ok() {
                    active += 1;
                }
            }
            drop(rtx);

            let caller_slab = self.take_slab();
            let caller_rep = run_chunk_job(
                &file_arc,
                file_len,
                caller_range.0,
                caller_range.1,
                caller_slab,
                cmp_ctx.as_deref(),
            )?;
            let mut replies = Vec::with_capacity(active + 1);
            replies.push(caller_rep);
            for _ in 0..active {
                let r = rrx
                    .recv()
                    .map_err(|_| "hash worker channel closed".to_string())??;
                replies.push(r);
            }
            for rep in replies {
                let n = rep.leaves.len();
                leaves[rep.chunk_lo..rep.chunk_lo + n].copy_from_slice(&rep.leaves);
                for sec in 0..NUM_SECTIONS {
                    if rep.first_diff[sec] < common_diff[sec] {
                        common_diff[sec] = rep.first_diff[sec];
                    }
                }
                max_read = max_read.max(rep.read_ns);
                max_hash = max_hash.max(rep.hash_ns);
                max_cmp = max_cmp.max(rep.cmp_ns);
                parts.push((rep.byte_lo, rep.byte_hi, rep.slab));
            }
            parts.sort_unstable_by_key(|p| p.0);
        }

        let wall_ns = t_all.elapsed().as_nanos() as u64;
        let tree_sha = combine_tree_root(file_len as u64, &leaves);
        let denom = max_read.saturating_add(max_hash).saturating_add(max_cmp).max(1);
        let r_scaled = (wall_ns as u128 * max_read as u128 / denom as u128) as u64;
        let c_scaled = (wall_ns as u128 * max_cmp as u128 / denom as u128) as u64;
        let h_scaled = wall_ns.saturating_sub(r_scaled).saturating_sub(c_scaled);

        let common_bytes = cmp_ctx.as_ref().map(|c| {
            std::array::from_fn(|sec| {
                let lim = (c.cur_off[sec].1 - c.cur_off[sec].0).min(c.prev_len[sec]);
                common_diff[sec].min(lim)
            })
        });

        Ok(Some(FusedReadResult {
            tree_sha,
            slabs: SlabSet { parts, file_len },
            header,
            common_bytes,
            read_ns: r_scaled,
            hash_ns: h_scaled,
            cmp_ns: c_scaled,
        }))
    }
}

/// Zero-copy overlay combining immutable `prev` section slices with newly appended tail bytes.
pub(super) struct SectionOverlay<'a> {
    pub(super) prev: &'a [Arc<Vec<u8>>; NUM_SECTIONS],
    pub(super) tails: &'a [Vec<u8>; NUM_SECTIONS],
    pub(super) prev_counts: [u32; NUM_SECTIONS],
    pub(super) prev_str_len: usize,
    pub(super) header: IrHeader,
    pub(super) str_bridges: HashMap<(u32, u32), String>,
}

impl<'a> SectionOverlay<'a> {
    pub(super) fn new(
        prev: &'a [Arc<Vec<u8>>; NUM_SECTIONS],
        tails: &'a [Vec<u8>; NUM_SECTIONS],
        prev_header: &IrHeader,
        cur_header: IrHeader,
    ) -> Self {
        Self {
            prev,
            tails,
            prev_counts: section_counts(prev_header),
            prev_str_len: prev[0].len(),
            header: cur_header,
            str_bridges: HashMap::new(),
        }
    }

    #[inline]
    fn raw_str_bytes<'b>(&'b self, off: u32, len: u32) -> Option<std::borrow::Cow<'b, [u8]>> {
        let s = off as usize;
        let e = s.checked_add(len as usize)?;
        if e > self.header.n_strings_bytes as usize {
            return None;
        }
        if e <= self.prev_str_len {
            return Some(std::borrow::Cow::Borrowed(&self.prev[0][s..e]));
        }
        if s >= self.prev_str_len {
            let rs = s - self.prev_str_len;
            let re = e - self.prev_str_len;
            return Some(std::borrow::Cow::Borrowed(&self.tails[0][rs..re]));
        }
        let mut buf = Vec::with_capacity(len as usize);
        buf.extend_from_slice(&self.prev[0][s..]);
        buf.extend_from_slice(&self.tails[0][..e - self.prev_str_len]);
        Some(std::borrow::Cow::Owned(buf))
    }

    #[inline]
    fn str_at(&self, off: u32, len: u32) -> Option<&str> {
        let s = off as usize;
        let e = s.checked_add(len as usize)?;
        if e <= self.prev_str_len {
            return core::str::from_utf8(&self.prev[0][s..e]).ok();
        }
        if s >= self.prev_str_len {
            return core::str::from_utf8(&self.tails[0][s - self.prev_str_len..e - self.prev_str_len]).ok();
        }
        self.str_bridges.get(&(off, len)).map(String::as_str)
    }

    #[inline]
    fn entry_bytes(&self, sec: usize, idx: u32, stride: usize) -> Option<&[u8]> {
        let pc = self.prev_counts[sec];
        if idx < pc {
            let off = (idx as usize) * stride;
            self.prev[sec].get(off..off + stride)
        } else {
            let off = ((idx - pc) as usize) * stride;
            self.tails[sec].get(off..off + stride)
        }
    }

    #[inline]
    fn u32_at(&self, sec: usize, idx: u32) -> Option<u32> {
        let b = self.entry_bytes(sec, idx, 4)?;
        Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    #[inline]
    fn arr2(&self, sec: usize, idx: u32) -> Option<[u32; 2]> {
        let b = self.entry_bytes(sec, idx, 8)?;
        Some([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        ])
    }

    #[inline]
    fn arr3(&self, sec: usize, idx: u32) -> Option<[u32; 3]> {
        let b = self.entry_bytes(sec, idx, 12)?;
        Some([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        ])
    }

    #[inline]
    fn arr4(&self, sec: usize, idx: u32) -> Option<[u32; 4]> {
        let b = self.entry_bytes(sec, idx, 16)?;
        Some([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
        ])
    }

    #[inline]
    fn arr6(&self, sec: usize, idx: u32) -> Option<[u32; 6]> {
        let b = self.entry_bytes(sec, idx, 24)?;
        Some([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
            u32::from_le_bytes([b[20], b[21], b[22], b[23]]),
        ])
    }

    #[inline]
    fn arr8(&self, sec: usize, idx: u32) -> Option<[u32; 8]> {
        let b = self.entry_bytes(sec, idx, 32)?;
        Some([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
            u32::from_le_bytes([b[20], b[21], b[22], b[23]]),
            u32::from_le_bytes([b[24], b[25], b[26], b[27]]),
            u32::from_le_bytes([b[28], b[29], b[30], b[31]]),
        ])
    }

    /// Strict append-only tail validation mirroring `IrView::validate` line-for-line.
    /// Populates `self.str_bridges` for any string crossing the `prev_str_len` boundary,
    /// and returns `tail_lbr` for expressions `prev.n_exprs .. cur.n_exprs`.
    pub(super) fn validate_tail(&mut self, prev_lbr: &[u32]) -> Result<Vec<u32>, IrError> {
        let h = self.header;
        let pc = self.prev_counts;
        let check_nz_name = |v: u32, section: &'static str, idx: u32| -> Result<(), IrError> {
            if v >= h.n_names {
                return Err(IrError::IndexOutOfRange {
                    section,
                    idx,
                    target: "names",
                    value: v,
                    limit: h.n_names,
                });
            }
            if v == 0 {
                return Err(IrError::AnonymousNameForbidden { section, idx });
            }
            Ok(())
        };
        let check_slice = |start: u32,
                           len: u32,
                           limit: u32,
                           section: &'static str,
                           idx: u32,
                           target: &'static str|
         -> Result<(), IrError> {
            match start.checked_add(len) {
                Some(end) if end <= limit => Ok(()),
                _ => Err(IrError::SliceOutOfRange {
                    section,
                    idx,
                    target,
                    start,
                    len,
                    limit,
                }),
            }
        };

        let mut bridges = Vec::<((u32, u32), String)>::new();
        let mut nat_bridges = Vec::<((u32, u32), String)>::new();
        let mut check_utf8 = |off: u32, len: u32, section: &'static str, idx: u32| -> Result<(), IrError> {
            check_slice(off, len, h.n_strings_bytes, section, idx, "strings")?;
            let cow = self.raw_str_bytes(off, len).ok_or(IrError::SizeOverflow)?;
            let s = core::str::from_utf8(&cow).map_err(|_| IrError::InvalidUtf8 { section, idx })?;
            if let std::borrow::Cow::Owned(_) = cow {
                bridges.push(((off, len), s.to_owned()));
            }
            Ok(())
        };

        // 1. names[pc[1]..h.n_names]
        for idx in pc[1]..h.n_names {
            let [tag, a, b, c] = self.arr4(1, idx).ok_or(IrError::SizeOverflow)?;
            if idx == 0 {
                if tag != 0 {
                    return Err(IrError::InvalidAnon { idx: 0 });
                }
                if a != 0 || b != 0 || c != 0 {
                    return Err(IrError::NonZeroPadding { section: "names", idx: 0 });
                }
            } else {
                match tag {
                    0 => return Err(IrError::InvalidAnon { idx }),
                    1 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge { section: "names", idx, child: a });
                        }
                        if c == 0 {
                            return Err(IrError::EmptyNameSegment { idx });
                        }
                        check_utf8(b, c, "names", idx)?;
                    }
                    2 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge { section: "names", idx, child: a });
                        }
                    }
                    _ => return Err(IrError::InvalidTag { section: "names", idx, tag }),
                }
            }
        }

        // 2. levels[pc[2]..h.n_levels]
        for idx in pc[2]..h.n_levels {
            let [tag, a, b] = self.arr3(2, idx).ok_or(IrError::SizeOverflow)?;
            if idx == 0 {
                if tag != 0 {
                    return Err(IrError::InvalidZeroLevel { idx: 0 });
                }
                if a != 0 || b != 0 {
                    return Err(IrError::NonZeroPadding { section: "levels", idx: 0 });
                }
            } else {
                match tag {
                    0 => return Err(IrError::InvalidZeroLevel { idx }),
                    1 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge { section: "levels", idx, child: a });
                        }
                        if b != 0 {
                            return Err(IrError::NonZeroPadding { section: "levels", idx });
                        }
                    }
                    2 | 3 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge { section: "levels", idx, child: a });
                        }
                        if b >= idx {
                            return Err(IrError::NonBackwardEdge { section: "levels", idx, child: b });
                        }
                    }
                    4 => {
                        check_nz_name(a, "levels", idx)?;
                        if b != 0 {
                            return Err(IrError::NonZeroPadding { section: "levels", idx });
                        }
                    }
                    _ => return Err(IrError::InvalidTag { section: "levels", idx, tag }),
                }
            }
        }

        // 3. level_lists[pc[3]..h.n_level_lists]
        for idx in pc[3]..h.n_level_lists {
            let v = self.u32_at(3, idx).ok_or(IrError::SizeOverflow)?;
            if v >= h.n_levels {
                return Err(IrError::IndexOutOfRange {
                    section: "level_lists",
                    idx,
                    target: "levels",
                    value: v,
                    limit: h.n_levels,
                });
            }
        }

        // 4. name_lists[pc[4]..h.n_name_lists]
        for idx in pc[4]..h.n_name_lists {
            let v = self.u32_at(4, idx).ok_or(IrError::SizeOverflow)?;
            check_nz_name(v, "name_lists", idx)?;
        }

        // 5. exprs[pc[5]..h.n_exprs]
        let pe = pc[5];
        let mut tail_lbr = Vec::with_capacity((h.n_exprs - pe) as usize);
        let get_lbr = |e: u32, tl: &[u32]| -> Option<u32> {
            if e < pe {
                prev_lbr.get(e as usize).copied()
            } else {
                tl.get((e - pe) as usize).copied()
            }
        };
        for idx in pe..h.n_exprs {
            let [tag, flags, a, b, c, d] = self.arr6(5, idx).ok_or(IrError::SizeOverflow)?;
            let lbr = match tag {
                0 => {
                    if flags != 0 || b != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a == u32::MAX {
                        return Err(IrError::BvarOverflow { idx });
                    }
                    a + 1
                }
                1 => {
                    if flags != 0 || b != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a >= h.n_levels {
                        return Err(IrError::IndexOutOfRange {
                            section: "exprs",
                            idx,
                            target: "levels",
                            value: a,
                            limit: h.n_levels,
                        });
                    }
                    0
                }
                2 => {
                    if flags != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    check_nz_name(a, "exprs", idx)?;
                    check_slice(b, c, h.n_level_lists, "exprs", idx, "level_lists")?;
                    0
                }
                3 => {
                    if flags != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: a });
                    }
                    if b >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: b });
                    }
                    let la = get_lbr(a, &tail_lbr).ok_or(IrError::SizeOverflow)?;
                    let lb = get_lbr(b, &tail_lbr).ok_or(IrError::SizeOverflow)?;
                    la.max(lb)
                }
                4 | 5 => {
                    if flags > 3 {
                        return Err(IrError::InvalidEnumValue {
                            section: "exprs",
                            idx,
                            field: "binder_info",
                            value: flags,
                        });
                    }
                    if d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a >= h.n_names {
                        return Err(IrError::IndexOutOfRange {
                            section: "exprs",
                            idx,
                            target: "names",
                            value: a,
                            limit: h.n_names,
                        });
                    }
                    if b >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: b });
                    }
                    if c >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: c });
                    }
                    let lb = get_lbr(b, &tail_lbr).ok_or(IrError::SizeOverflow)?;
                    let lc = get_lbr(c, &tail_lbr).ok_or(IrError::SizeOverflow)?;
                    lb.max(lc.saturating_sub(1))
                }
                6 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "exprs",
                            idx,
                            field: "non_dep",
                            value: flags,
                        });
                    }
                    if a >= h.n_names {
                        return Err(IrError::IndexOutOfRange {
                            section: "exprs",
                            idx,
                            target: "names",
                            value: a,
                            limit: h.n_names,
                        });
                    }
                    if b >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: b });
                    }
                    if c >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: c });
                    }
                    if d >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: d });
                    }
                    let lb = get_lbr(b, &tail_lbr).ok_or(IrError::SizeOverflow)?;
                    let lc = get_lbr(c, &tail_lbr).ok_or(IrError::SizeOverflow)?;
                    let ld = get_lbr(d, &tail_lbr).ok_or(IrError::SizeOverflow)?;
                    lb.max(lc).max(ld.saturating_sub(1))
                }
                7 => {
                    if flags != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    check_slice(a, b, h.n_strings_bytes, "exprs", idx, "strings")?;
                    let cow = self.raw_str_bytes(a, b).ok_or(IrError::SizeOverflow)?;
                    validate_nat_lit_bytes(&cow, idx)?;
                    if let std::borrow::Cow::Owned(v) = cow {
                        let s = String::from_utf8(v).map_err(|_| IrError::InvalidNatLit { idx })?;
                        nat_bridges.push(((a, b), s));
                    }
                    0
                }
                8 => {
                    if flags != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    check_utf8(a, b, "exprs", idx)?;
                    0
                }
                9 => {
                    if flags != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    check_nz_name(a, "exprs", idx)?;
                    if c >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: c });
                    }
                    get_lbr(c, &tail_lbr).ok_or(IrError::SizeOverflow)?
                }
                _ => return Err(IrError::InvalidTag { section: "exprs", idx, tag }),
            };
            tail_lbr.push(lbr);
        }

        let check_closed = |e: u32, section: &'static str, idx: u32| -> Result<(), IrError> {
            if e >= h.n_exprs {
                return Err(IrError::IndexOutOfRange {
                    section,
                    idx,
                    target: "exprs",
                    value: e,
                    limit: h.n_exprs,
                });
            }
            let lbr = get_lbr(e, &tail_lbr).ok_or(IrError::SizeOverflow)?;
            if lbr != 0 {
                return Err(IrError::DanglingBvar {
                    section,
                    idx,
                    expr_idx: e,
                    loose_bvar_range: lbr,
                });
            }
            Ok(())
        };

        // 6. ind_ctors[pc[6]..h.n_ind_ctors]
        for idx in pc[6]..h.n_ind_ctors {
            let [cn, ct] = self.arr2(6, idx).ok_or(IrError::SizeOverflow)?;
            check_nz_name(cn, "ind_ctors", idx)?;
            check_closed(ct, "ind_ctors", idx)?;
        }

        // 7. ind_types[pc[7]..h.n_ind_types]
        for idx in pc[7]..h.n_ind_types {
            let [name, ty, cs, cl] = self.arr4(7, idx).ok_or(IrError::SizeOverflow)?;
            check_nz_name(name, "ind_types", idx)?;
            check_closed(ty, "ind_types", idx)?;
            check_slice(cs, cl, h.n_ind_ctors, "ind_types", idx, "ind_ctors")?;
        }

        // 8. mut_defs[pc[8]..h.n_mut_defs]
        for idx in pc[8]..h.n_mut_defs {
            let [name, lps, lpl, ty, val, hk, hh, safety] =
                self.arr8(8, idx).ok_or(IrError::SizeOverflow)?;
            check_nz_name(name, "mut_defs", idx)?;
            check_slice(lps, lpl, h.n_name_lists, "mut_defs", idx, "name_lists")?;
            check_closed(ty, "mut_defs", idx)?;
            check_closed(val, "mut_defs", idx)?;
            if hk > 2 {
                return Err(IrError::InvalidEnumValue {
                    section: "mut_defs",
                    idx,
                    field: "hint_kind",
                    value: hk,
                });
            }
            if hk != 2 && hh != 0 {
                return Err(IrError::NonZeroPadding { section: "mut_defs", idx });
            }
            if safety > 2 {
                return Err(IrError::InvalidEnumValue {
                    section: "mut_defs",
                    idx,
                    field: "safety",
                    value: safety,
                });
            }
        }

        // 9. decls[pc[9]..h.n_decls]
        for idx in pc[9]..h.n_decls {
            let [tag, flags, a, b, c, d, e, f] =
                self.arr8(9, idx).ok_or(IrError::SizeOverflow)?;
            match tag {
                0 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "is_unsafe",
                            value: flags,
                        });
                    }
                    if e != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nz_name(a, "decls", idx)?;
                    check_slice(b, c, h.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed(d, "decls", idx)?;
                }
                1 => {
                    if (flags >> 16) != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    let safety = flags & 0xff;
                    let hk = (flags >> 8) & 0xff;
                    if safety > 2 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "safety",
                            value: safety,
                        });
                    }
                    if hk > 2 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "hint_kind",
                            value: hk,
                        });
                    }
                    if hk != 2 && f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nz_name(a, "decls", idx)?;
                    check_slice(b, c, h.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed(d, "decls", idx)?;
                    check_closed(e, "decls", idx)?;
                }
                2 => {
                    if flags != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nz_name(a, "decls", idx)?;
                    check_slice(b, c, h.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed(d, "decls", idx)?;
                    check_closed(e, "decls", idx)?;
                }
                3 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "is_unsafe",
                            value: flags,
                        });
                    }
                    if f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nz_name(a, "decls", idx)?;
                    check_slice(b, c, h.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed(d, "decls", idx)?;
                    check_closed(e, "decls", idx)?;
                }
                4 => {
                    if flags != 0 || a != 0 || b != 0 || c != 0 || d != 0 || e != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                }
                5 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "is_unsafe",
                            value: flags,
                        });
                    }
                    if f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_slice(a, b, h.n_name_lists, "decls", idx, "name_lists")?;
                    if e == 0 {
                        return Err(IrError::EmptyRangeForbidden { section: "decls", idx });
                    }
                    check_slice(d, e, h.n_ind_types, "decls", idx, "ind_types")?;
                }
                6 => {
                    if flags != 0 || c != 0 || d != 0 || e != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    if b == 0 {
                        return Err(IrError::EmptyRangeForbidden { section: "decls", idx });
                    }
                    check_slice(a, b, h.n_mut_defs, "decls", idx, "mut_defs")?;
                }
                _ => return Err(IrError::InvalidTag { section: "decls", idx, tag }),
            }
        }

        for (k, v) in bridges.into_iter().chain(nat_bridges) {
            self.str_bridges.insert(k, v);
        }
        Ok(tail_lbr)
    }

    #[inline]
    pub(super) fn expr_str_end(&self, idx: u32) -> u32 {
        match self.arr6(5, idx) {
            Some([7 | 8, _, a, b, _, _]) => a.saturating_add(b),
            _ => 0,
        }
    }
}

/// Unified zero-copy reader over either a validated `IrView` or a prefix-validated
/// append-only `SectionOverlay`.
#[allow(dead_code)]
#[derive(Clone, Copy)]
pub(super) enum IrSrc<'a> {
    View(&'a IrView<'a>),
    Overlay(&'a SectionOverlay<'a>),
}

impl<'a> IrSrc<'a> {
    #[inline]
    pub(super) fn n_names(self) -> u32 {
        match self {
            Self::View(v) => v.n_names(),
            Self::Overlay(o) => o.header.n_names,
        }
    }
    #[inline]
    pub(super) fn n_levels(self) -> u32 {
        match self {
            Self::View(v) => v.n_levels(),
            Self::Overlay(o) => o.header.n_levels,
        }
    }
    #[inline]
    pub(super) fn n_exprs(self) -> u32 {
        match self {
            Self::View(v) => v.n_exprs(),
            Self::Overlay(o) => o.header.n_exprs,
        }
    }
    #[inline]
    pub(super) fn n_decls(self) -> u32 {
        match self {
            Self::View(v) => v.n_decls(),
            Self::Overlay(o) => o.header.n_decls,
        }
    }
    #[inline]
    pub(super) fn name(self, idx: u32) -> Option<NameRef<'a>> {
        match self {
            Self::View(v) => v.name(idx),
            Self::Overlay(o) => {
                if idx >= o.header.n_names {
                    return None;
                }
                let [tag, a, b, c] = o.arr4(1, idx)?;
                match tag {
                    0 => Some(NameRef::Anon),
                    1 => Some(NameRef::Str {
                        parent: a,
                        seg: o.str_at(b, c)?,
                    }),
                    2 => Some(NameRef::Num {
                        parent: a,
                        num: ((c as u64) << 32) | (b as u64),
                    }),
                    _ => None,
                }
            }
        }
    }
    #[inline]
    pub(super) fn level(self, idx: u32) -> Option<LevelRef> {
        match self {
            Self::View(v) => v.level(idx),
            Self::Overlay(o) => {
                if idx >= o.header.n_levels {
                    return None;
                }
                let [tag, a, b] = o.arr3(2, idx)?;
                match tag {
                    0 => Some(LevelRef::Zero),
                    1 => Some(LevelRef::Succ(a)),
                    2 => Some(LevelRef::Max(a, b)),
                    3 => Some(LevelRef::IMax(a, b)),
                    4 => Some(LevelRef::Param(a)),
                    _ => None,
                }
            }
        }
    }
    #[inline]
    pub(super) fn level_list_at(self, pos: u32) -> Option<u32> {
        match self {
            Self::View(v) => v.level_list_at(pos),
            Self::Overlay(o) => (pos < o.header.n_level_lists).then(|| o.u32_at(3, pos)).flatten(),
        }
    }
    #[inline]
    pub(super) fn name_list_at(self, pos: u32) -> Option<u32> {
        match self {
            Self::View(v) => v.name_list_at(pos),
            Self::Overlay(o) => (pos < o.header.n_name_lists).then(|| o.u32_at(4, pos)).flatten(),
        }
    }
    #[inline]
    pub(super) fn expr(self, idx: u32) -> Option<ExprRef<'a>> {
        match self {
            Self::View(v) => v.expr(idx),
            Self::Overlay(o) => {
                if idx >= o.header.n_exprs {
                    return None;
                }
                let [tag, flags, a, b, c, d] = o.arr6(5, idx)?;
                match tag {
                    0 => Some(ExprRef::BVar(a)),
                    1 => Some(ExprRef::Sort(a)),
                    2 => Some(ExprRef::Const {
                        name: a,
                        levels_start: b,
                        levels_len: c,
                    }),
                    3 => Some(ExprRef::App {
                        fn_expr: a,
                        arg_expr: b,
                    }),
                    4 => Some(ExprRef::Lam {
                        name: a,
                        bi: BinderInfo::from_u32(flags)?,
                        ty: b,
                        body: c,
                    }),
                    5 => Some(ExprRef::Forall {
                        name: a,
                        bi: BinderInfo::from_u32(flags)?,
                        ty: b,
                        body: c,
                    }),
                    6 => Some(ExprRef::Let {
                        name: a,
                        non_dep: flags != 0,
                        ty: b,
                        val: c,
                        body: d,
                    }),
                    7 => Some(ExprRef::LitNat(o.str_at(a, b)?)),
                    8 => Some(ExprRef::LitStr(o.str_at(a, b)?)),
                    9 => Some(ExprRef::Proj {
                        type_name: a,
                        field_idx: b,
                        struct_expr: c,
                    }),
                    _ => None,
                }
            }
        }
    }
    #[inline]
    pub(super) fn ind_ctor(self, idx: u32) -> Option<IndCtorRef> {
        match self {
            Self::View(v) => v.ind_ctor(idx),
            Self::Overlay(o) => {
                if idx >= o.header.n_ind_ctors {
                    return None;
                }
                let [name, ty] = o.arr2(6, idx)?;
                Some(IndCtorRef { name, ty })
            }
        }
    }
    #[inline]
    pub(super) fn ind_type(self, idx: u32) -> Option<IndTypeRef> {
        match self {
            Self::View(v) => v.ind_type(idx),
            Self::Overlay(o) => {
                if idx >= o.header.n_ind_types {
                    return None;
                }
                let [name, ty, ctor_start, ctor_len] = o.arr4(7, idx)?;
                Some(IndTypeRef {
                    name,
                    ty,
                    ctor_start,
                    ctor_len,
                })
            }
        }
    }
    #[inline]
    pub(super) fn mut_def(self, idx: u32) -> Option<MutDefRef> {
        match self {
            Self::View(v) => v.mut_def(idx),
            Self::Overlay(o) => {
                if idx >= o.header.n_mut_defs {
                    return None;
                }
                let [name, lparams_start, lparams_len, ty, val, hk, hh, sr] = o.arr8(8, idx)?;
                Some(MutDefRef {
                    name,
                    lparams_start,
                    lparams_len,
                    ty,
                    val,
                    hints: RedHints::from_parts(hk, hh)?,
                    safety: DeclSafety::from_u32(sr)?,
                })
            }
        }
    }
    #[inline]
    pub(super) fn decl(self, idx: u32) -> Option<DeclRef> {
        match self {
            Self::View(v) => v.decl(idx),
            Self::Overlay(o) => {
                if idx >= o.header.n_decls {
                    return None;
                }
                let [tag, flags, a, b, c, d, e, f] = o.arr8(9, idx)?;
                match tag {
                    0 => Some(DeclRef::Axiom {
                        name: a,
                        lparams_start: b,
                        lparams_len: c,
                        ty: d,
                        is_unsafe: flags != 0,
                    }),
                    1 => Some(DeclRef::Def {
                        name: a,
                        lparams_start: b,
                        lparams_len: c,
                        ty: d,
                        val: e,
                        hints: RedHints::from_parts((flags >> 8) & 0xff, f)?,
                        safety: DeclSafety::from_u32(flags & 0xff)?,
                    }),
                    2 => Some(DeclRef::Thm {
                        name: a,
                        lparams_start: b,
                        lparams_len: c,
                        ty: d,
                        val: e,
                    }),
                    3 => Some(DeclRef::Opaque {
                        name: a,
                        lparams_start: b,
                        lparams_len: c,
                        ty: d,
                        val: e,
                        is_unsafe: flags != 0,
                    }),
                    4 => Some(DeclRef::Quot),
                    5 => Some(DeclRef::Induct {
                        lparams_start: a,
                        lparams_len: b,
                        num_params: c,
                        ind_type_start: d,
                        ind_type_len: e,
                        is_unsafe: flags != 0,
                    }),
                    6 => Some(DeclRef::MutualDef {
                        mut_def_start: a,
                        mut_def_len: b,
                    }),
                    _ => None,
                }
            }
        }
    }
    pub(super) fn name_matches_path(self, mut idx: u32, path: &[&str]) -> bool {
        let mut i = path.len();
        while i > 0 {
            i -= 1;
            match self.name(idx) {
                Some(NameRef::Str { parent, seg }) if seg == path[i] => idx = parent,
                _ => return false,
            }
        }
        matches!(self.name(idx), Some(NameRef::Anon))
    }
    pub(super) fn format_name(self, mut idx: u32) -> String {
        let mut segs: Vec<String> = Vec::new();
        while idx != 0 {
            match self.name(idx) {
                Some(NameRef::Anon) | None => break,
                Some(NameRef::Str { parent, seg }) => {
                    segs.push(seg.to_owned());
                    idx = parent;
                }
                Some(NameRef::Num { parent, num }) => {
                    segs.push(num.to_string());
                    idx = parent;
                }
            }
        }
        segs.reverse();
        segs.join(".")
    }
    #[inline]
    pub(super) fn root_str(self, mut idx: u32) -> Option<&'a str> {
        let mut last = None;
        while idx != 0 {
            match self.name(idx)? {
                NameRef::Anon => break,
                NameRef::Str { parent, seg } => {
                    last = Some(seg);
                    idx = parent;
                }
                NameRef::Num { parent, .. } => {
                    last = None;
                    idx = parent;
                }
            }
        }
        last
    }
}

pub(super) fn is_prelude_trigger_root(seg: &str) -> bool {
    matches!(
        seg,
        "Nat" | "Bool" | "String" | "propext" | "Classical" | "Quot"
    )
}

pub(super) fn prelude_table_roots() -> &'static HashSet<&'static str> {
    static ROOTS: OnceLock<HashSet<&'static str>> = OnceLock::new();
    ROOTS.get_or_init(|| {
        let mut set = HashSet::new();
        for line in include_str!("../../../lean/LambKernel/Kernel/Prelude.table").lines() {
            if let Some(rest) = line.strip_prefix("n 0 s") {
                set.insert(rest);
            }
        }
        set
    })
}

pub(super) fn view_has_prelude_root(view: &IrView<'_>) -> bool {
    (1..view.n_names()).any(|i| {
        matches!(
            view.name(i),
            Some(NameRef::Str { parent: 0, seg }) if is_prelude_trigger_root(seg)
        )
    })
}

/// Fail-closed check: returns `true` if the appended tail might affect
/// `valid_prelude` (triggering a full `valid_prelude` verification).
pub(super) fn tail_might_touch_prelude(
    src: IrSrc<'_>,
    prev_n_names: u32,
    prev_n_decls: u32,
    prev_has_trigger: bool,
) -> (bool, bool) {
    let new_has_trigger = prev_has_trigger;
    if !prev_has_trigger {
        for i in prev_n_names..src.n_names() {
            if matches!(src.name(i), Some(NameRef::Str { parent: 0, seg }) if is_prelude_trigger_root(seg))
            {
                return (true, true);
            }
        }
    }
    if !new_has_trigger {
        return (false, false);
    }
    let roots = prelude_table_roots();
    let check_name = |nm: u32| -> bool {
        src.root_str(nm).is_some_and(|r| roots.contains(r))
    };
    for i in prev_n_decls..src.n_decls() {
        let hit = match src.decl(i) {
            Some(
                DeclRef::Axiom { name, .. }
                | DeclRef::Def { name, .. }
                | DeclRef::Thm { name, .. }
                | DeclRef::Opaque { name, .. },
            ) => check_name(name),
            Some(DeclRef::Quot) => true,
            Some(DeclRef::Induct {
                ind_type_start,
                ind_type_len,
                ..
            }) => (ind_type_start..ind_type_start + ind_type_len).any(|t| {
                src.ind_type(t).is_some_and(|it| {
                    check_name(it.name)
                        || (it.ctor_start..it.ctor_start + it.ctor_len).any(|c| {
                            src.ind_ctor(c).is_some_and(|ic| check_name(ic.name))
                        })
                })
            }),
            Some(DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            }) => (mut_def_start..mut_def_start + mut_def_len)
                .any(|m| src.mut_def(m).is_some_and(|md| check_name(md.name))),
            None => true,
        };
        if hit {
            return (true, new_has_trigger);
        }
    }
    (false, new_has_trigger)
}

pub(super) fn extract_expr_lbr(view: &IrView<'_>) -> Vec<u32> {
    let n = view.n_exprs() as usize;
    let mut lbr = vec![0u32; n];
    for i in 0..n {
        lbr[i] = match view.expr(i as u32).unwrap() {
            ExprRef::BVar(a) => a + 1,
            ExprRef::Sort(_) | ExprRef::Const { .. } | ExprRef::LitNat(_) | ExprRef::LitStr(_) => 0,
            ExprRef::App { fn_expr, arg_expr } => {
                lbr[fn_expr as usize].max(lbr[arg_expr as usize])
            }
            ExprRef::Lam { ty, body, .. } | ExprRef::Forall { ty, body, .. } => {
                lbr[ty as usize].max(lbr[body as usize].saturating_sub(1))
            }
            ExprRef::Let { ty, val, body, .. } => lbr[ty as usize]
                .max(lbr[val as usize])
                .max(lbr[body as usize].saturating_sub(1)),
            ExprRef::Proj { struct_expr, .. } => lbr[struct_expr as usize],
        };
    }
    lbr
}
