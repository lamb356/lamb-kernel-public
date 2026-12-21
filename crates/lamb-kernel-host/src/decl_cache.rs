//! Fail-closed, declaration-level content-addressed Merkle cache with a
//! content-addressed module manifest fast-path and exact byte-prefix delta reuse.
//!
//! Integrity model (zero stat-only shortcuts, zero `unsafe`):
//! - Every lookup reads ALL bytes of the target `.lkir` file and computes a
//!   deterministic 256-bit SHA-256 Merkle tree digest (`tree_sha256`, 256 KiB
//!   chunks, independent of `--jobs`) plus binds `exe_sha` (SHA-256 of the
//!   running kernel binary), `compat` policy (`v1` | `lean4`), `rule_flags`,
//!   `arena_words_budget`, and `memo_pow2`.
//! - Module manifest fast-path (`m/XX/<key>.bin`): O(1) full-file hit when all
//!   file bytes, binary bytes, and policy fields match verbatim. Carries its
//!   own `entry_sha256[32]` trailer verified on every lookup. Only `accepted`
//!   modules are cached.
//! - Declaration Merkle cache (`s/X.bin`, 16 shards): each declaration is keyed
//!   by `lamb_decl_merkle_v2` SHA-256 over `exe_sha`, policy fields, canonical
//!   structural encoding, and sorted unique dependency Merkle hashes. Every
//!   record carries full `merkle[32]`, `self_hash[32]`, `exe_sha[32]`, policy
//!   fields, and a trailing `entry_sha256[32]` verified on every read.
//! - On a partial hit, only the dirty declarations and their backward
//!   dependency cone are packed into a minimal `.lkir` slice (clean `Thm` and
//!   safe `Opaque` dependencies are downgraded to type-only `Axiom`s) and
//!   checked via `lamb-kernel-fast` (with scalar fallback). Any slice failure
//!   fails closed to a full module check.

use crate::{
    args::{Args, Format, HashMode},
    jobs,
    prelude::valid_prelude,
    report::format_ir_name,
};
use lamb_kernel_core::{
    ir::{
        sha256_hex, BufWriter, DeclRef, DeclSafety, ExprRef, IrHeader, IrView, LevelRef, NameRef,
        HEADER_SIZE, IR_MAGIC, IR_VERSION,
    },
    CheckOutcome, ErrorKind, MAX_MEMO_POW2,
};
use ring::digest::{self, Context, SHA256};
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

#[path = "decl_cache_delta.rs"]
mod delta;
use delta::{
    extract_expr_lbr, section_counts, section_ranges, split_sections, tail_might_touch_prelude,
    view_has_prelude_root, HashPool, IrSrc, SectionOverlay, ShardStamp, NUM_SECTIONS,
};

const RECORD_MAGIC: &[u8; 4] = b"LDCR";
const MANIFEST_MAGIC: &[u8; 4] = b"LMNM";
const SCHEMA_TAG: &[u8] = b"lamb_decl_merkle_v2\0";
const MANIFEST_VER: u32 = 2;
const NUM_SHARDS: usize = 16;
const MAX_RECORD_LEN: usize = 4096;
const MAX_MANIFEST_LEN: usize = 4 * 1024 * 1024;
const TREE_CHUNK_BYTES: usize = 256 * 1024;
const PAR_HASH_THRESHOLD: usize = 512 * 1024;

#[derive(Default)]
struct U32Hasher(u64);

impl Hasher for U32Hasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self.0.wrapping_mul(0x100000001b3) ^ u64::from(b);
        }
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = u64::from(i).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
}

type U32Map<V> = HashMap<u32, V, BuildHasherDefault<U32Hasher>>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclCachePhases {
    pub exe_sha_ns: u64,
    pub file_read_ns: u64,
    pub file_sha_ns: u64,
    pub prefix_cmp_ns: u64,
    pub manifest_ns: u64,
    pub validate_ns: u64,
    pub prelude_ns: u64,
    pub name_hash_ns: u64,
    pub level_hash_ns: u64,
    pub decl_hash_ns: u64,
    pub bucket_read_ns: u64,
    pub axioms_ns: u64,
    pub slice_build_ns: u64,
    pub slice_validate_ns: u64,
    pub slice_check_ns: u64,
    pub bucket_write_ns: u64,
}

impl DeclCachePhases {
    pub fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "exe_sha_ns": self.exe_sha_ns,
            "file_read_ns": self.file_read_ns,
            "file_sha_ns": self.file_sha_ns,
            "prefix_cmp_ns": self.prefix_cmp_ns,
            "manifest_ns": self.manifest_ns,
            "validate_ns": self.validate_ns,
            "prelude_ns": self.prelude_ns,
            "name_hash_ns": self.name_hash_ns,
            "level_hash_ns": self.level_hash_ns,
            "decl_hash_ns": self.decl_hash_ns,
            "bucket_read_ns": self.bucket_read_ns,
            "axioms_ns": self.axioms_ns,
            "slice_build_ns": self.slice_build_ns,
            "slice_validate_ns": self.slice_validate_ns,
            "slice_check_ns": self.slice_check_ns,
            "bucket_write_ns": self.bucket_write_ns,
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclCacheStats {
    pub total_decls: usize,
    pub hits: usize,
    pub misses: usize,
    pub rechecked_decls: usize,
    pub cone_decls: usize,
    pub slice_decls_checked: usize,
    pub manifest_hit: bool,
    pub delta_reused_decls: usize,
    pub full_fallback: bool,
    pub tree_sha256: Option<String>,
    pub hash_mode: Option<&'static str>,
    pub phases: DeclCachePhases,
}

pub struct PrehashData {
    pub tree_sha: [u8; 32],
    pub lin_sha: Option<[u8; 32]>,
    pub bin: Vec<u8>,
    pub read_ns: u64,
    pub hash_ns: u64,
}

#[derive(Clone, Debug)]
struct DeclRecord {
    merkle: [u8; 32],
    self_hash: [u8; 32],
    exe_sha: [u8; 32],
    compat_lean4: bool,
    rule_flags: u32,
    budget: u32,
    memo_pow2: u32,
    dep_count: u32,
    accepted: bool,
    has_sorry_ax: bool,
}

impl DeclRecord {
    fn encode_into(&self, out: &mut Vec<u8>) {
        let mut payload = [0u8; 116];
        payload[0..32].copy_from_slice(&self.merkle);
        payload[32..64].copy_from_slice(&self.self_hash);
        payload[64..96].copy_from_slice(&self.exe_sha);
        payload[96] = u8::from(self.compat_lean4);
        payload[97] = u8::from(self.accepted);
        payload[98] = u8::from(self.has_sorry_ax);
        payload[99] = 0;
        payload[100..104].copy_from_slice(&self.rule_flags.to_le_bytes());
        payload[104..108].copy_from_slice(&self.budget.to_le_bytes());
        payload[108..112].copy_from_slice(&self.memo_pow2.to_le_bytes());
        payload[112..116].copy_from_slice(&self.dep_count.to_le_bytes());
        let sum = sha256_bytes(&payload);
        out.extend_from_slice(RECORD_MAGIC);
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&payload);
        out.extend_from_slice(&sum);
    }

    fn decode(payload: &[u8], trailer: &[u8]) -> Option<Self> {
        if payload.len() != 116 || trailer.len() != 32 {
            return None;
        }
        if sha256_bytes(payload) != trailer {
            return None;
        }
        let merkle: [u8; 32] = payload[0..32].try_into().ok()?;
        let self_hash: [u8; 32] = payload[32..64].try_into().ok()?;
        let exe_sha: [u8; 32] = payload[64..96].try_into().ok()?;
        let compat_lean4 = match payload[96] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let accepted = match payload[97] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let has_sorry_ax = match payload[98] {
            0 => false,
            1 => true,
            _ => return None,
        };
        if payload[99] != 0 {
            return None;
        }
        let rule_flags = u32::from_le_bytes(payload[100..104].try_into().ok()?);
        let budget = u32::from_le_bytes(payload[104..108].try_into().ok()?);
        let memo_pow2 = u32::from_le_bytes(payload[108..112].try_into().ok()?);
        let dep_count = u32::from_le_bytes(payload[112..116].try_into().ok()?);
        Some(Self {
            merkle,
            self_hash,
            exe_sha,
            compat_lean4,
            rule_flags,
            budget,
            memo_pow2,
            dep_count,
            accepted,
            has_sorry_ax,
        })
    }
}

#[derive(Clone, Debug)]
struct ManifestRecord {
    tree_sha: [u8; 32],
    ir_sha: [u8; 32],
    exe_sha: [u8; 32],
    compat_lean4: bool,
    accepted: bool,
    has_sorry_ax: bool,
    has_ir_sha: bool,
    rule_flags: u32,
    budget: u32,
    memo_pow2: u32,
    total_decls: u32,
    arena_words_peak: u32,
    used_axioms_count: u32,
    axioms: Vec<String>,
}

impl ManifestRecord {
    fn encode(&self) -> Vec<u8> {
        let mut payload = Vec::with_capacity(132 + self.axioms.len() * 16);
        payload.extend_from_slice(&MANIFEST_VER.to_le_bytes());
        payload.extend_from_slice(&self.tree_sha);
        payload.extend_from_slice(&self.ir_sha);
        payload.extend_from_slice(&self.exe_sha);
        payload.push(u8::from(self.compat_lean4));
        payload.push(u8::from(self.accepted));
        payload.push(u8::from(self.has_sorry_ax));
        payload.push(u8::from(self.has_ir_sha));
        payload.extend_from_slice(&self.rule_flags.to_le_bytes());
        payload.extend_from_slice(&self.budget.to_le_bytes());
        payload.extend_from_slice(&self.memo_pow2.to_le_bytes());
        payload.extend_from_slice(&self.total_decls.to_le_bytes());
        payload.extend_from_slice(&self.arena_words_peak.to_le_bytes());
        payload.extend_from_slice(&self.used_axioms_count.to_le_bytes());
        payload.extend_from_slice(&(self.axioms.len() as u32).to_le_bytes());
        for ax in &self.axioms {
            payload.extend_from_slice(&(ax.len() as u32).to_le_bytes());
            payload.extend_from_slice(ax.as_bytes());
        }
        let sum = sha256_bytes(&payload);
        let mut out = Vec::with_capacity(8 + payload.len() + 32);
        out.extend_from_slice(MANIFEST_MAGIC);
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&payload);
        out.extend_from_slice(&sum);
        out
    }

    fn decode(raw: &[u8]) -> Option<Self> {
        if raw.len() < 8 + 132 + 32 || &raw[0..4] != MANIFEST_MAGIC {
            return None;
        }
        let len = u32::from_le_bytes(raw[4..8].try_into().ok()?) as usize;
        if len < 132 || len > MAX_MANIFEST_LEN {
            return None;
        }
        let payload_end = 8usize.checked_add(len)?;
        let total_end = payload_end.checked_add(32)?;
        if total_end != raw.len() {
            return None;
        }
        let payload = &raw[8..payload_end];
        let trailer = &raw[payload_end..total_end];
        if sha256_bytes(payload) != trailer {
            return None;
        }
        let ver = u32::from_le_bytes(payload[0..4].try_into().ok()?);
        if ver != MANIFEST_VER {
            return None;
        }
        let tree_sha: [u8; 32] = payload[4..36].try_into().ok()?;
        let ir_sha: [u8; 32] = payload[36..68].try_into().ok()?;
        let exe_sha: [u8; 32] = payload[68..100].try_into().ok()?;
        let compat_lean4 = match payload[100] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let accepted = match payload[101] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let has_sorry_ax = match payload[102] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let has_ir_sha = match payload[103] {
            0 => false,
            1 => true,
            _ => return None,
        };
        let rule_flags = u32::from_le_bytes(payload[104..108].try_into().ok()?);
        let budget = u32::from_le_bytes(payload[108..112].try_into().ok()?);
        let memo_pow2 = u32::from_le_bytes(payload[112..116].try_into().ok()?);
        let total_decls = u32::from_le_bytes(payload[116..120].try_into().ok()?);
        let arena_words_peak = u32::from_le_bytes(payload[120..124].try_into().ok()?);
        let used_axioms_count = u32::from_le_bytes(payload[124..128].try_into().ok()?);
        let axioms_len = u32::from_le_bytes(payload[128..132].try_into().ok()?) as usize;
        let mut off = 132usize;
        let mut axioms = Vec::with_capacity(axioms_len.min(4096));
        for _ in 0..axioms_len {
            let l_end = off.checked_add(4)?;
            if l_end > payload.len() {
                return None;
            }
            let slen = u32::from_le_bytes(payload[off..l_end].try_into().ok()?) as usize;
            let s_end = l_end.checked_add(slen)?;
            if s_end > payload.len() {
                return None;
            }
            let s = std::str::from_utf8(&payload[l_end..s_end]).ok()?;
            axioms.push(s.to_owned());
            off = s_end;
        }
        if off != payload.len() {
            return None;
        }
        Some(Self {
            tree_sha,
            ir_sha,
            exe_sha,
            compat_lean4,
            accepted,
            has_sorry_ax,
            has_ir_sha,
            rule_flags,
            budget,
            memo_pow2,
            total_decls,
            arena_words_peak,
            used_axioms_count,
            axioms,
        })
    }

    fn matches(
        &self,
        tree_sha: &[u8; 32],
        exe_sha: &[u8; 32],
        compat_lean4: bool,
        budget: u32,
        memo_pow2: u32,
        need_ir_sha: bool,
    ) -> bool {
        self.accepted
            && (!need_ir_sha || self.has_ir_sha)
            && self.tree_sha == *tree_sha
            && self.exe_sha == *exe_sha
            && self.compat_lean4 == compat_lean4
            && self.rule_flags == 0
            && self.budget == budget
            && self.memo_pow2 == memo_pow2
    }
}

#[inline]
fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let d = digest::digest(&SHA256, data);
    d.as_ref().try_into().expect("SHA-256 is 32 bytes")
}

#[inline]
fn hex32(bytes: &[u8; 32]) -> String {
    String::from_utf8(sha256_hex(bytes).to_vec()).unwrap()
}

fn manifest_key(
    tree_sha: &[u8; 32],
    exe_sha: &[u8; 32],
    compat_lean4: bool,
    budget: u32,
    memo_pow2: u32,
) -> [u8; 32] {
    let mut ctx = Context::new(&SHA256);
    ctx.update(b"lamb_manifest_key_v1\0");
    ctx.update(tree_sha);
    ctx.update(exe_sha);
    ctx.update(&[u8::from(compat_lean4)]);
    ctx.update(&0u32.to_le_bytes()); // rule_flags
    ctx.update(&budget.to_le_bytes());
    ctx.update(&memo_pow2.to_le_bytes());
    ctx.finish().as_ref().try_into().unwrap()
}

/// Deterministic, thread-count-independent 256-bit SHA-256 Merkle tree hash
/// over every single byte of `data`. For small files (`<= 512 KiB`), also
/// returns the linear `ir_sha256` computed in the same single pass.
pub fn compute_tree_sha_bytes(data: &[u8], jobs: usize) -> ([u8; 32], Option<[u8; 32]>) {
    if data.len() <= PAR_HASH_THRESHOLD {
        let lin = sha256_bytes(data);
        let mut ctx = Context::new(&SHA256);
        ctx.update(b"LAMB_TREE_V1_SMALL\0");
        ctx.update(&(data.len() as u64).to_le_bytes());
        ctx.update(&lin);
        let root: [u8; 32] = ctx.finish().as_ref().try_into().unwrap();
        return (root, Some(lin));
    }
    let num_chunks = (data.len() + TREE_CHUNK_BYTES - 1) / TREE_CHUNK_BYTES;
    let threads = jobs.clamp(1, 8).min(num_chunks);
    let mut leaves = vec![[0u8; 32]; num_chunks];
    if threads == 1 {
        for (k, chunk) in data.chunks(TREE_CHUNK_BYTES).enumerate() {
            leaves[k] = hash_tree_leaf(k as u64, chunk);
        }
    } else {
        let chunk_per_thread = (num_chunks + threads - 1) / threads;
        let leaf_chunks: Vec<&mut [[u8; 32]]> = leaves.chunks_mut(chunk_per_thread).collect();
        thread::scope(|s| {
            let mut handles = Vec::with_capacity(leaf_chunks.len());
            for (t, out_slice) in leaf_chunks.into_iter().enumerate() {
                let base_k = t * chunk_per_thread;
                handles.push(s.spawn(move || {
                    for (local_i, slot) in out_slice.iter_mut().enumerate() {
                        let k = base_k + local_i;
                        let start = k * TREE_CHUNK_BYTES;
                        let end = (start + TREE_CHUNK_BYTES).min(data.len());
                        *slot = hash_tree_leaf(k as u64, &data[start..end]);
                    }
                }));
            }
            for h in handles {
                h.join().unwrap();
            }
        });
    }
    (combine_tree_root(data.len() as u64, &leaves), None)
}

#[inline]
fn hash_tree_leaf(idx: u64, chunk: &[u8]) -> [u8; 32] {
    let mut ctx = Context::new(&SHA256);
    ctx.update(b"LAMB_TREE_L1\0");
    ctx.update(&idx.to_le_bytes());
    ctx.update(&(chunk.len() as u32).to_le_bytes());
    ctx.update(chunk);
    ctx.finish().as_ref().try_into().unwrap()
}

#[inline]
fn combine_tree_root(file_len: u64, leaves: &[[u8; 32]]) -> [u8; 32] {
    let mut ctx = Context::new(&SHA256);
    ctx.update(b"LAMB_TREE_R1\0");
    ctx.update(&file_len.to_le_bytes());
    ctx.update(&(leaves.len() as u32).to_le_bytes());
    for l in leaves {
        ctx.update(l);
    }
    ctx.finish().as_ref().try_into().unwrap()
}

/// Single-pass read + deterministic `tree_sha256` (up to `threads <= 8`)
/// straight into `reuse_buf` (or a new `Vec<u8>`) so manifest misses NEVER read
/// the file twice and resident `serve` avoids page faults across edits.
#[cfg(unix)]
fn read_and_tree_hash_into(
    path: &str,
    jobs: usize,
    reuse_buf: Option<Vec<u8>>,
) -> Result<Option<PrehashData>, String> {
    let t_open = Instant::now();
    let meta = fs::symlink_metadata(path).map_err(|e| format!("failed to stat '{path}': {e}"))?;
    if !meta.is_file() {
        return Err(format!("file is symlink or not regular: '{path}'"));
    }
    let file = fs::File::open(path).map_err(|e| format!("failed to read '{path}': {e}"))?;
    let fmeta = file.metadata().map_err(|e| format!("failed to stat '{path}': {e}"))?;
    if !fmeta.is_file() {
        return Err(format!("file is symlink or not regular: '{path}'"));
    }
    let file_len = usize::try_from(fmeta.len()).unwrap_or(0);
    if file_len < HEADER_SIZE {
        return Ok(None);
    }
    let mut magic = [0u8; 8];
    file.read_exact_at(&mut magic, 0)
        .map_err(|e| format!("failed to read '{path}': {e}"))?;
    if magic != IR_MAGIC {
        return Ok(None);
    }
    if file_len <= PAR_HASH_THRESHOLD {
        let mut raw = reuse_buf.unwrap_or_default();
        raw.clear();
        raw.try_reserve_exact(file_len)
            .map_err(|e| format!("failed to allocate buffer for '{path}': {e}"))?;
        let mut f2 = file;
        f2.read_to_end(&mut raw)
            .map_err(|e| format!("failed to read '{path}': {e}"))?;
        let read_ns = t_open.elapsed().as_nanos() as u64;
        let t_h = Instant::now();
        let (tree_sha, lin_sha) = compute_tree_sha_bytes(&raw, 1);
        let hash_ns = t_h.elapsed().as_nanos() as u64;
        return Ok(Some(PrehashData {
            tree_sha,
            lin_sha,
            bin: raw,
            read_ns,
            hash_ns,
        }));
    }
    let t_all = Instant::now();
    let mut raw = reuse_buf.unwrap_or_default();
    if raw.len() < file_len {
        raw.try_reserve_exact(file_len - raw.len())
            .map_err(|e| format!("failed to allocate buffer for '{path}': {e}"))?;
        raw.resize(file_len, 0);
    } else if raw.len() > file_len {
        // Avoid zero-filling already-faulted pages that `read_exact_at` immediately overwrites.
        raw.truncate(file_len);
    }
    let num_chunks = (file_len + TREE_CHUNK_BYTES - 1) / TREE_CHUNK_BYTES;
    let threads = jobs.clamp(1, 8).min(num_chunks);
    let mut leaves = vec![[0u8; 32]; num_chunks];
    let chunk_per_thread = (num_chunks + threads - 1) / threads;
    let bytes_per_thread = chunk_per_thread * TREE_CHUNK_BYTES;
    let mut read_ns_sum = 0u64;
    let mut hash_ns_sum = 0u64;
    if threads == 1 {
        for (k, (slot, sub)) in leaves
            .iter_mut()
            .zip(raw.chunks_mut(TREE_CHUNK_BYTES))
            .enumerate()
        {
            let off = (k * TREE_CHUNK_BYTES) as u64;
            let tr = Instant::now();
            file.read_exact_at(sub, off)
                .map_err(|e| format!("failed to read '{path}': {e}"))?;
            read_ns_sum += tr.elapsed().as_nanos() as u64;
            let th = Instant::now();
            *slot = hash_tree_leaf(k as u64, sub);
            hash_ns_sum += th.elapsed().as_nanos() as u64;
        }
        let tree_sha = combine_tree_root(file_len as u64, &leaves);
        return Ok(Some(PrehashData {
            tree_sha,
            lin_sha: None,
            bin: raw,
            read_ns: read_ns_sum,
            hash_ns: hash_ns_sum,
        }));
    }
    let leaf_chunks: Vec<&mut [[u8; 32]]> = leaves.chunks_mut(chunk_per_thread).collect();
    let byte_chunks: Vec<&mut [u8]> = raw.chunks_mut(bytes_per_thread).collect();
    let fref = &file;
    let errs: Vec<Result<(u64, u64), String>> = thread::scope(|s| {
        let handles: Vec<_> = leaf_chunks
            .into_iter()
            .zip(byte_chunks)
            .enumerate()
            .map(|(t, (out_slice, dst_slice))| {
                let base_k = t * chunk_per_thread;
                s.spawn(move || -> Result<(u64, u64), String> {
                    let mut r_ns = 0u64;
                    let mut h_ns = 0u64;
                    for (local_i, (slot, sub)) in out_slice
                        .iter_mut()
                        .zip(dst_slice.chunks_mut(TREE_CHUNK_BYTES))
                        .enumerate()
                    {
                        let k = base_k + local_i;
                        let off = (k * TREE_CHUNK_BYTES) as u64;
                        let tr = Instant::now();
                        fref.read_exact_at(sub, off)
                            .map_err(|e| format!("failed to read '{path}': {e}"))?;
                        r_ns += tr.elapsed().as_nanos() as u64;
                        let th = Instant::now();
                        *slot = hash_tree_leaf(k as u64, sub);
                        h_ns += th.elapsed().as_nanos() as u64;
                    }
                    Ok((r_ns, h_ns))
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for e in errs {
        let (r, h) = e?;
        read_ns_sum = read_ns_sum.max(r);
        hash_ns_sum = hash_ns_sum.max(h);
    }
    let wall_ns = t_all.elapsed().as_nanos() as u64;
    let tree_sha = combine_tree_root(file_len as u64, &leaves);
    let denom = read_ns_sum.saturating_add(hash_ns_sum).max(1);
    let r_scaled = (wall_ns as u128 * read_ns_sum as u128 / denom as u128) as u64;
    let h_scaled = wall_ns.saturating_sub(r_scaled);
    Ok(Some(PrehashData {
        tree_sha,
        lin_sha: None,
        bin: raw,
        read_ns: r_scaled,
        hash_ns: h_scaled,
    }))
}

#[derive(Clone, Copy, Default)]
struct DeclRefBounds {
    max_str_end: u32,
    max_name: u32,      // inclusive
    max_level: u32,     // inclusive
    max_ll_end: u32,    // exclusive
    max_nl_end: u32,    // exclusive
    max_expr: u32,      // inclusive (u32::MAX if no expr touched)
    max_ic_end: u32,    // exclusive
    max_it_end: u32,    // exclusive
    max_md_end: u32,    // exclusive
    has_expr: bool,
}

impl DeclRefBounds {
    #[inline]
    fn track_name(&mut self, nm: u32) {
        if nm > self.max_name {
            self.max_name = nm;
        }
    }
    #[inline]
    fn track_level(&mut self, lv: u32) {
        if lv > self.max_level {
            self.max_level = lv;
        }
    }
    #[inline]
    fn track_ll(&mut self, end: u32) {
        if end > self.max_ll_end {
            self.max_ll_end = end;
        }
    }
    #[inline]
    fn track_nl(&mut self, end: u32) {
        if end > self.max_nl_end {
            self.max_nl_end = end;
        }
    }
    #[inline]
    fn track_expr(&mut self, e: u32) {
        if !self.has_expr || e > self.max_expr {
            self.max_expr = e;
            self.has_expr = true;
        }
    }
    #[inline]
    fn track_str_end(&mut self, end: u32) {
        if end > self.max_str_end {
            self.max_str_end = end;
        }
    }
    #[inline]
    fn fits(&self, cp: &CommonPrefixes) -> bool {
        self.max_str_end <= cp.strings
            && self.max_name < cp.safe_names
            && self.max_level < cp.safe_levels
            && self.max_ll_end <= cp.level_lists
            && self.max_nl_end <= cp.name_lists
            && (!self.has_expr || self.max_expr < cp.exprs)
            && self.max_ic_end <= cp.ind_ctors
            && self.max_it_end <= cp.ind_types
            && self.max_md_end <= cp.mut_defs
    }
}

struct SectionOffsets {
    strings: (usize, usize),
    names: (usize, usize),
    levels: (usize, usize),
    level_lists: (usize, usize),
    name_lists: (usize, usize),
    exprs: (usize, usize),
    ind_ctors: (usize, usize),
    ind_types: (usize, usize),
    mut_defs: (usize, usize),
    decls: (usize, usize),
}

impl SectionOffsets {
    fn from_bin(bin: &[u8]) -> Option<Self> {
        let h = IrView::parse_header(bin).ok()?;
        let total = h.total_bytes().ok()?;
        if total != bin.len() {
            return None;
        }
        let mut off = HEADER_SIZE;
        let mut take = |count: u32, stride: usize| -> (usize, usize) {
            let start = off;
            let len = (count as usize) * stride;
            off += len;
            (start, off)
        };
        let strings = take(h.n_strings_bytes, 1);
        let names = take(h.n_names, 16);
        let levels = take(h.n_levels, 12);
        let level_lists = take(h.n_level_lists, 4);
        let name_lists = take(h.n_name_lists, 4);
        let exprs = take(h.n_exprs, 24);
        let ind_ctors = take(h.n_ind_ctors, 8);
        let ind_types = take(h.n_ind_types, 16);
        let mut_defs = take(h.n_mut_defs, 32);
        let decls = take(h.n_decls, 32);
        Some(Self {
            strings,
            names,
            levels,
            level_lists,
            name_lists,
            exprs,
            ind_ctors,
            ind_types,
            mut_defs,
            decls,
        })
    }
}

#[inline]
fn common_prefix_len(a: &[u8], b: &[u8]) -> usize {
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

struct CommonPrefixes {
    strings: u32,
    safe_names: u32,
    safe_levels: u32,
    level_lists: u32,
    name_lists: u32,
    exprs: u32,
    ind_ctors: u32,
    ind_types: u32,
    mut_defs: u32,
    decls: u32,
}

fn section_offsets_from_header(h: &IrHeader) -> SectionOffsets {
    let mut off = HEADER_SIZE;
    let mut take = |count: u32, stride: usize| -> (usize, usize) {
        let start = off;
        let len = (count as usize) * stride;
        off += len;
        (start, off)
    };
    let strings = take(h.n_strings_bytes, 1);
    let names = take(h.n_names, 16);
    let levels = take(h.n_levels, 12);
    let level_lists = take(h.n_level_lists, 4);
    let name_lists = take(h.n_name_lists, 4);
    let exprs = take(h.n_exprs, 24);
    let ind_ctors = take(h.n_ind_ctors, 8);
    let ind_types = take(h.n_ind_types, 16);
    let mut_defs = take(h.n_mut_defs, 32);
    let decls = take(h.n_decls, 32);
    SectionOffsets {
        strings,
        names,
        levels,
        level_lists,
        name_lists,
        exprs,
        ind_ctors,
        ind_types,
        mut_defs,
        decls,
    }
}

impl CommonPrefixes {
    fn compute_sections(
        prev_sections: &[Arc<Vec<u8>>; NUM_SECTIONS],
        cur_bin: &[u8],
        cur_off: &SectionOffsets,
    ) -> Self {
        let cr = section_ranges(cur_off);
        let strings = common_prefix_len(&prev_sections[0], &cur_bin[cr[0].0..cr[0].1]) as u32;
        let names_raw = (common_prefix_len(&prev_sections[1], &cur_bin[cr[1].0..cr[1].1]) / 16) as u32;
        let levels_raw = (common_prefix_len(&prev_sections[2], &cur_bin[cr[2].0..cr[2].1]) / 12) as u32;
        let level_lists = (common_prefix_len(&prev_sections[3], &cur_bin[cr[3].0..cr[3].1]) / 4) as u32;
        let name_lists = (common_prefix_len(&prev_sections[4], &cur_bin[cr[4].0..cr[4].1]) / 4) as u32;
        let exprs = (common_prefix_len(&prev_sections[5], &cur_bin[cr[5].0..cr[5].1]) / 24) as u32;
        let ind_ctors = (common_prefix_len(&prev_sections[6], &cur_bin[cr[6].0..cr[6].1]) / 8) as u32;
        let ind_types = (common_prefix_len(&prev_sections[7], &cur_bin[cr[7].0..cr[7].1]) / 16) as u32;
        let mut_defs = (common_prefix_len(&prev_sections[8], &cur_bin[cr[8].0..cr[8].1]) / 32) as u32;
        let decls = (common_prefix_len(&prev_sections[9], &cur_bin[cr[9].0..cr[9].1]) / 32) as u32;

        let mut safe_names = 0u32;
        let nb = &cur_bin[cr[1].0..cr[1].1];
        while safe_names < names_raw {
            let base = (safe_names as usize) * 16;
            let tag = u32::from_le_bytes(nb[base..base + 4].try_into().unwrap());
            if tag == 1 {
                let soff = u32::from_le_bytes(nb[base + 8..base + 12].try_into().unwrap());
                let slen = u32::from_le_bytes(nb[base + 12..base + 16].try_into().unwrap());
                if soff.checked_add(slen).is_none_or(|end| end > strings) {
                    break;
                }
            }
            safe_names += 1;
        }
        let mut safe_levels = 0u32;
        let lb = &cur_bin[cr[2].0..cr[2].1];
        while safe_levels < levels_raw {
            let base = (safe_levels as usize) * 12;
            let tag = u32::from_le_bytes(lb[base..base + 4].try_into().unwrap());
            if tag == 4 {
                let nm = u32::from_le_bytes(lb[base + 4..base + 8].try_into().unwrap());
                if nm >= safe_names {
                    break;
                }
            }
            safe_levels += 1;
        }
        Self {
            strings,
            safe_names,
            safe_levels,
            level_lists,
            name_lists,
            exprs,
            ind_ctors,
            ind_types,
            mut_defs,
            decls,
        }
    }

    #[allow(dead_code)]
    fn compute(prev_bin: &[u8], prev_off: &SectionOffsets, cur_bin: &[u8], cur_off: &SectionOffsets) -> Self {
        fn sl(b: &[u8], r: (usize, usize)) -> &[u8] {
            &b[r.0..r.1]
        }
        let strings = common_prefix_len(sl(prev_bin, prev_off.strings), sl(cur_bin, cur_off.strings)) as u32;
        let names_raw = (common_prefix_len(sl(prev_bin, prev_off.names), sl(cur_bin, cur_off.names)) / 16) as u32;
        let levels_raw = (common_prefix_len(sl(prev_bin, prev_off.levels), sl(cur_bin, cur_off.levels)) / 12) as u32;
        let level_lists = (common_prefix_len(sl(prev_bin, prev_off.level_lists), sl(cur_bin, cur_off.level_lists)) / 4) as u32;
        let name_lists = (common_prefix_len(sl(prev_bin, prev_off.name_lists), sl(cur_bin, cur_off.name_lists)) / 4) as u32;
        let exprs = (common_prefix_len(sl(prev_bin, prev_off.exprs), sl(cur_bin, cur_off.exprs)) / 24) as u32;
        let ind_ctors = (common_prefix_len(sl(prev_bin, prev_off.ind_ctors), sl(cur_bin, cur_off.ind_ctors)) / 8) as u32;
        let ind_types = (common_prefix_len(sl(prev_bin, prev_off.ind_types), sl(cur_bin, cur_off.ind_types)) / 16) as u32;
        let mut_defs = (common_prefix_len(sl(prev_bin, prev_off.mut_defs), sl(cur_bin, cur_off.mut_defs)) / 32) as u32;
        let decls = (common_prefix_len(sl(prev_bin, prev_off.decls), sl(cur_bin, cur_off.decls)) / 32) as u32;

        // Bound safe_names to the prefix whose Str names only reference bytes < strings.
        let mut safe_names = 0u32;
        let nb = sl(cur_bin, cur_off.names);
        while safe_names < names_raw {
            let base = (safe_names as usize) * 16;
            let tag = u32::from_le_bytes(nb[base..base + 4].try_into().unwrap());
            if tag == 1 {
                let soff = u32::from_le_bytes(nb[base + 8..base + 12].try_into().unwrap());
                let slen = u32::from_le_bytes(nb[base + 12..base + 16].try_into().unwrap());
                if soff.checked_add(slen).is_none_or(|end| end > strings) {
                    break;
                }
            }
            safe_names += 1;
        }
        // Bound safe_levels to the prefix whose Param levels only reference names < safe_names.
        let mut safe_levels = 0u32;
        let lb = sl(cur_bin, cur_off.levels);
        while safe_levels < levels_raw {
            let base = (safe_levels as usize) * 12;
            let tag = u32::from_le_bytes(lb[base..base + 4].try_into().unwrap());
            if tag == 4 {
                let nm = u32::from_le_bytes(lb[base + 4..base + 8].try_into().unwrap());
                if nm >= safe_names {
                    break;
                }
            }
            safe_levels += 1;
        }
        Self {
            strings,
            safe_names,
            safe_levels,
            level_lists,
            name_lists,
            exprs,
            ind_ctors,
            ind_types,
            mut_defs,
            decls,
        }
    }
}

struct PrevModuleState {
    exe_sha: [u8; 32],
    compat_lean4: bool,
    budget: u32,
    memo_pow2: u32,
    header: IrHeader,
    sections: [Arc<Vec<u8>>; NUM_SECTIONS],
    expr_lbr: Vec<u32>,
    has_prelude_root: bool,
    off: SectionOffsets,
    name_hashes: Vec<[u8; 32]>,
    level_hashes: Vec<[u8; 32]>,
    self_hashes: Vec<[u8; 32]>,
    merkle: Vec<[u8; 32]>,
    deps: Vec<Vec<usize>>,
    raw_deps: Vec<Vec<u32>>,
    lit_flags: Vec<u8>,
    bounds: Vec<DeclRefBounds>,
    owner_by_hash: HashMap<[u8; 32], usize>,
    nat_owner: Option<usize>,
    str_owners: Vec<usize>,
    eq_owner: Option<usize>,
    quot_owner: Option<usize>,
    bool_owner: Option<usize>,
    axioms: BTreeSet<String>,
    axioms_vec: Vec<String>,
    axiom_count: u32,
    any_sorry: bool,
}

impl PrevModuleState {
    fn section_lens(&self) -> [usize; NUM_SECTIONS] {
        std::array::from_fn(|i| self.sections[i].len())
    }
}

enum SeenTable {
    Dense { slots: Vec<(u32, u32)>, gen: u32 },
    Sparse(SeenExprMap),
}

impl SeenTable {
    fn dense(n_exprs: usize) -> Self {
        Self::Dense {
            slots: vec![(0u32, 0u32); n_exprs],
            gen: 1,
        }
    }
    fn sparse(cap: usize) -> Self {
        Self::Sparse(SeenExprMap::new(cap))
    }
    #[inline]
    fn reset(&mut self) {
        match self {
            Self::Dense { slots, gen } => {
                *gen = gen.wrapping_add(1);
                if *gen == 0 {
                    slots.fill((0, 0));
                    *gen = 1;
                }
            }
            Self::Sparse(m) => m.reset(),
        }
    }
    #[inline]
    fn get(&self, key: u32) -> Option<u32> {
        match self {
            Self::Dense { slots, gen } => {
                let s = slots[key as usize];
                (s.0 == *gen).then_some(s.1)
            }
            Self::Sparse(m) => m.get(key),
        }
    }
    #[inline]
    fn insert(&mut self, key: u32, val: u32) {
        match self {
            Self::Dense { slots, gen } => slots[key as usize] = (*gen, val),
            Self::Sparse(m) => m.insert(key, val),
        }
    }
}

/// Tiny L1-resident open-addressed generation-tagged map replacing a 3.46 MB/thread `expr_seen`.
struct SeenExprMap {
    keys: Vec<u32>,
    vals: Vec<u32>,
    gens: Vec<u32>,
    gen: u32,
    count: usize,
    mask: usize,
}

impl SeenExprMap {
    fn new(cap_pow2: usize) -> Self {
        let cap = cap_pow2.next_power_of_two().max(1024);
        Self {
            keys: vec![0; cap],
            vals: vec![0; cap],
            gens: vec![0; cap],
            gen: 1,
            count: 0,
            mask: cap - 1,
        }
    }

    #[inline]
    fn reset(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.gens.fill(0);
            self.gen = 1;
        }
        self.count = 0;
    }

    #[inline]
    fn get(&self, key: u32) -> Option<u32> {
        let mut idx = (key.wrapping_mul(0x9e37_79b1) as usize) & self.mask;
        loop {
            if self.gens[idx] != self.gen {
                return None;
            }
            if self.keys[idx] == key {
                return Some(self.vals[idx]);
            }
            idx = (idx + 1) & self.mask;
        }
    }

    #[inline]
    fn insert(&mut self, key: u32, val: u32) {
        if (self.count + 1) * 4 >= (self.mask + 1) * 3 {
            self.grow();
        }
        let mut idx = (key.wrapping_mul(0x9e37_79b1) as usize) & self.mask;
        loop {
            if self.gens[idx] != self.gen {
                self.gens[idx] = self.gen;
                self.keys[idx] = key;
                self.vals[idx] = val;
                self.count += 1;
                return;
            }
            if self.keys[idx] == key {
                self.vals[idx] = val;
                return;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = (self.mask + 1) * 2;
        let old_keys = std::mem::replace(&mut self.keys, vec![0; new_cap]);
        let old_vals = std::mem::replace(&mut self.vals, vec![0; new_cap]);
        let old_gens = std::mem::replace(&mut self.gens, vec![0; new_cap]);
        let cur_gen = self.gen;
        self.mask = new_cap - 1;
        self.gen = 1;
        self.count = 0;
        for i in 0..old_keys.len() {
            if old_gens[i] == cur_gen {
                self.insert(old_keys[i], old_vals[i]);
            }
        }
    }
}

pub struct DeclCacheStore {
    dir: PathBuf,
    exe_sha: [u8; 32],
    open_exe_sha_ns: u64,
    seq: AtomicU64,
    keep_prev: bool,
    prev: Option<PrevModuleState>,
    scratch_bin: Vec<u8>,
    hash_pool: HashPool,
    shard_cache: [Option<(Option<ShardStamp>, HashMap<[u8; 32], DeclRecord>)>; NUM_SHARDS],
}

impl DeclCacheStore {
    pub fn open(dir: &str) -> Result<Self, String> {
        let path = PathBuf::from(dir);
        fs::create_dir_all(path.join("s"))
            .map_err(|e| format!("failed to create --decl-cache-dir '{dir}': {e}"))?;
        fs::create_dir_all(path.join("m"))
            .map_err(|e| format!("failed to create --decl-cache-dir manifest dir '{dir}': {e}"))?;
        let t0 = Instant::now();
        let exe = std::env::current_exe()
            .map_err(|e| format!("failed to locate kernel binary for decl cache key: {e}"))?;
        let exe_bytes = fs::read(&exe)
            .map_err(|e| format!("failed to read kernel binary '{}': {e}", exe.display()))?;
        let exe_sha = sha256_bytes(&exe_bytes);
        let open_exe_sha_ns = t0.elapsed().as_nanos() as u64;
        Ok(Self {
            dir: path,
            exe_sha,
            open_exe_sha_ns,
            seq: AtomicU64::new(0),
            keep_prev: false,
            prev: None,
            scratch_bin: Vec::new(),
            hash_pool: HashPool::default(),
            shard_cache: std::array::from_fn(|_| None),
        })
    }

    pub fn enable_resident_delta(&mut self) {
        self.keep_prev = true;
    }

    #[cfg(test)]
    pub(crate) fn open_with_exe_sha(dir: &str, exe_sha: [u8; 32]) -> Result<Self, String> {
        let path = PathBuf::from(dir);
        fs::create_dir_all(path.join("s"))
            .map_err(|e| format!("failed to create --decl-cache-dir '{dir}': {e}"))?;
        fs::create_dir_all(path.join("m"))
            .map_err(|e| format!("failed to create --decl-cache-dir manifest dir '{dir}': {e}"))?;
        Ok(Self {
            dir: path,
            exe_sha,
            open_exe_sha_ns: 0,
            seq: AtomicU64::new(0),
            keep_prev: false,
            prev: None,
            scratch_bin: Vec::new(),
            hash_pool: HashPool::default(),
            shard_cache: std::array::from_fn(|_| None),
        })
    }

    pub fn open_exe_sha_ns(&self) -> u64 {
        self.open_exe_sha_ns
    }

    /// Public helper allowing CLI to overlap `exe_sha` with single-pass parallel
    /// file read + deterministic `tree_sha256` (zero double-read on miss).
    pub fn prehash_file(
        path: &str,
        format: Format,
        jobs: usize,
    ) -> Result<Option<PrehashData>, String> {
        #[cfg(unix)]
        {
            if matches!(format, Format::Json) {
                return Ok(None);
            }
            return read_and_tree_hash_into(path, jobs, None);
        }
        #[cfg(not(unix))]
        {
            let _ = (path, format, jobs);
            Ok(None)
        }
    }

    fn shard_path(&self, shard: usize) -> PathBuf {
        self.dir.join("s").join(format!("{shard:x}.bin"))
    }

    fn manifest_path(&self, key: &[u8; 32]) -> PathBuf {
        self.dir
            .join("m")
            .join(format!("{:02x}", key[0]))
            .join(format!("{}.bin", hex32(key)))
    }

    fn load_manifest(
        &self,
        tree_sha: &[u8; 32],
        args: &Args<'_>,
    ) -> Option<ManifestRecord> {
        let key = manifest_key(
            tree_sha,
            &self.exe_sha,
            args.compat.is_lean4(),
            args.budget,
            args.config.memo_pow2,
        );
        let raw = fs::read(self.manifest_path(&key)).ok()?;
        let rec = ManifestRecord::decode(&raw)?;
        let need_ir_sha = !args.no_hash && args.hash_mode == HashMode::Linear;
        rec.matches(
            tree_sha,
            &self.exe_sha,
            args.compat.is_lean4(),
            args.budget,
            args.config.memo_pow2,
            need_ir_sha,
        )
        .then_some(rec)
    }

    fn store_manifest(&self, rec: &ManifestRecord) -> Result<(), String> {
        let key = manifest_key(
            &rec.tree_sha,
            &self.exe_sha,
            rec.compat_lean4,
            rec.budget,
            rec.memo_pow2,
        );
        let dst = self.manifest_path(&key);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create manifest dir '{}': {e}", parent.display()))?;
        }
        let seq = self.seq.fetch_add(1, Ordering::Relaxed);
        let tmp = dst.with_file_name(format!(".m.tmp.{}.{}", std::process::id(), seq));
        let blob = rec.encode();
        fs::write(&tmp, &blob)
            .map_err(|e| format!("failed to write manifest '{}': {e}", tmp.display()))?;
        fs::rename(&tmp, &dst).map_err(|e| {
            let _ = fs::remove_file(&tmp);
            format!("failed to commit manifest '{}': {e}", dst.display())
        })
    }

    fn load_shard(&self, shard: usize) -> HashMap<[u8; 32], DeclRecord> {
        let mut map = HashMap::new();
        let Ok(raw) = fs::read(self.shard_path(shard)) else {
            return map;
        };
        let mut off = 0usize;
        while off + 8 <= raw.len() {
            if &raw[off..off + 4] != RECORD_MAGIC {
                break;
            }
            let len = u32::from_le_bytes(raw[off + 4..off + 8].try_into().unwrap()) as usize;
            if len > MAX_RECORD_LEN {
                break;
            }
            let Some(payload_end) = off.checked_add(8).and_then(|x| x.checked_add(len)) else {
                break;
            };
            let Some(rec_end) = payload_end.checked_add(32) else {
                break;
            };
            if rec_end > raw.len() {
                break;
            }
            if let Some(rec) = DeclRecord::decode(&raw[off + 8..payload_end], &raw[payload_end..rec_end]) {
                map.insert(rec.merkle, rec);
            }
            off = rec_end;
        }
        map
    }

    fn load_shard_cached(&mut self, shard: usize) -> &HashMap<[u8; 32], DeclRecord> {
        let path = self.shard_path(shard);
        let stamp = ShardStamp::capture(&path);
        let hit = self.shard_cache[shard]
            .as_ref()
            .is_some_and(|(s, _)| *s == stamp);
        if !hit {
            let map = if stamp.is_some() {
                self.load_shard(shard)
            } else {
                HashMap::new()
            };
            self.shard_cache[shard] = Some((stamp, map));
        }
        &self.shard_cache[shard].as_ref().unwrap().1
    }

    fn store_records(&mut self, updates: Vec<DeclRecord>) -> Result<(), String> {
        if updates.is_empty() {
            return Ok(());
        }
        let mut by_shard: [Vec<DeclRecord>; NUM_SHARDS] = std::array::from_fn(|_| Vec::new());
        for rec in updates {
            by_shard[(rec.merkle[0] as usize) & (NUM_SHARDS - 1)].push(rec);
        }
        for (shard, new_recs) in by_shard.into_iter().enumerate() {
            if new_recs.is_empty() {
                continue;
            }
            let mut map = self.load_shard_cached(shard).clone();
            for r in new_recs {
                map.insert(r.merkle, r);
            }
            let mut blob = Vec::with_capacity(map.len() * 156);
            let mut keys: Vec<[u8; 32]> = map.keys().copied().collect();
            keys.sort_unstable();
            for k in keys {
                map[&k].encode_into(&mut blob);
            }
            let seq = self.seq.fetch_add(1, Ordering::Relaxed);
            let tmp = self
                .dir
                .join("s")
                .join(format!(".{shard:x}.tmp.{}.{}", std::process::id(), seq));
            let dst = self.shard_path(shard);
            fs::write(&tmp, &blob)
                .map_err(|e| format!("failed to write decl cache shard '{}': {e}", tmp.display()))?;
            fs::rename(&tmp, &dst).map_err(|e| {
                let _ = fs::remove_file(&tmp);
                format!("failed to commit decl cache shard '{}': {e}", dst.display())
            })?;
            let stamp = ShardStamp::capture(&dst);
            self.shard_cache[shard] = Some((stamp, map));
        }
        Ok(())
    }

    fn manifest_outcome(rec: &ManifestRecord, args: &Args<'_>) -> CheckOutcome {
        CheckOutcome {
            accepted: true,
            arena_words_budget: args.budget,
            arena_words_peak: rec.arena_words_peak,
            decls_checked: rec.total_decls,
            exprs_visited: 0,
            error_kind: None,
            ir_error: None,
            first_error_decl_idx: None,
            first_error_name_idx: None,
            has_sorry_ax: rec.has_sorry_ax,
            memo_pow2: args.config.memo_pow2,
            memo_hits: 0,
            memo_misses: 0,
            memo_evictions: 0,
            whnf_hits: 0,
            whnf_misses: 0,
            whnf_evictions: 0,
            infer_hits: 0,
            infer_misses: 0,
            infer_evictions: 0,
            used_axioms_count: rec.used_axioms_count,
        }
    }

    /// Check an on-disk file via the manifest fast-path (no full `bin` alloc or
    /// `IrView::validate` on exact full-file hit) and, on miss, byte-prefix
    /// delta hashing + minimal slice verification.
    pub fn check_file(
        &mut self,
        path: &str,
        format: Format,
        args: &Args<'_>,
        worker: &mut jobs::Worker,
    ) -> Result<(CheckOutcome, Vec<String>, Option<String>, Option<String>, DeclCacheStats), String>
    {
        self.check_file_with_prehash(path, format, args, worker, None)
    }

    pub fn check_file_with_prehash(
        &mut self,
        path: &str,
        format: Format,
        args: &Args<'_>,
        worker: &mut jobs::Worker,
        prehashed: Option<PrehashData>,
    ) -> Result<(CheckOutcome, Vec<String>, Option<String>, Option<String>, DeclCacheStats), String>
    {
        let mut phases = DeclCachePhases::default();
        // Preserve admission check for invalid memo_pow2 before manifest shortcut.
        if args.config.memo_pow2 > MAX_MEMO_POW2 {
            return Ok((
                CheckOutcome::error(
                    ErrorKind::InvalidMemoPow2,
                    None,
                    args.budget,
                    0,
                    args.config.memo_pow2,
                ),
                Vec::new(),
                None,
                None,
                DeclCacheStats {
                    full_fallback: true,
                    phases,
                    ..DeclCacheStats::default()
                },
            ));
        }

        let want_lin = !args.no_hash && args.hash_mode == HashMode::Linear;
        let report_mode = if want_lin { "linear" } else { "tree" };

        if let Some(pd) = prehashed {
            phases.file_read_ns = pd.read_ns;
            phases.file_sha_ns = pd.hash_ns;
            let tm = Instant::now();
            if let Some(mrec) = self.load_manifest(&pd.tree_sha, args) {
                phases.manifest_ns = tm.elapsed().as_nanos() as u64;
                let sha_out = if args.no_hash || args.hash_mode == HashMode::Tree {
                    None
                } else if want_lin {
                    Some(hex32(&pd.lin_sha.unwrap_or(mrec.ir_sha)))
                } else {
                    pd.lin_sha
                        .or_else(|| mrec.has_ir_sha.then_some(mrec.ir_sha))
                        .map(|s| hex32(&s))
                };
                if self.keep_prev {
                    self.scratch_bin = pd.bin;
                }
                let oc = Self::manifest_outcome(&mrec, args);
                let total = mrec.total_decls as usize;
                return Ok((
                    oc,
                    mrec.axioms,
                    sha_out,
                    None,
                    DeclCacheStats {
                        total_decls: total,
                        hits: total,
                        misses: 0,
                        rechecked_decls: 0,
                        cone_decls: 0,
                        slice_decls_checked: 0,
                        manifest_hit: true,
                        delta_reused_decls: 0,
                        full_fallback: false,
                        tree_sha256: Some(hex32(&pd.tree_sha)),
                        hash_mode: Some(report_mode),
                        phases,
                    },
                ));
            }
            phases.manifest_ns = tm.elapsed().as_nanos() as u64;
            return self.check_bin_with_tree(pd.bin, pd.tree_sha, pd.lin_sha, args, worker, phases);
        }

        // Single-pass persistent-pool parallel read (up to 8T) + deterministic `tree_sha256`
        // + fused section-wise `memcmp` against immutable `prev` sections (zero OS thread spawns,
        // zero second 10.96 MB scan, zero `bin` memcpy on append-only delta hit!).
        #[cfg(unix)]
        if !matches!(format, Format::Json)
            && args.emit_cert.is_none()
            && args.emit_cert_v2.is_none()
            && args.emit_cert_v3.is_none()
        {
            let prev_cmp = if self.keep_prev {
                self.prev.as_ref().and_then(|p| {
                    (p.exe_sha == self.exe_sha
                        && p.compat_lean4 == args.compat.is_lean4()
                        && p.budget == args.budget
                        && p.memo_pow2 == args.config.memo_pow2)
                        .then(|| {
                            let arcs = std::array::from_fn(|i| Arc::clone(&p.sections[i]));
                            let lens = p.section_lens();
                            (arcs, lens)
                        })
                })
            } else {
                None
            };
            let fmeta_len = fs::symlink_metadata(path)
                .ok()
                .filter(|m| m.is_file())
                .map(|m| usize::try_from(m.len()).unwrap_or(0));
            if fmeta_len.is_some_and(|l| l > PAR_HASH_THRESHOLD) {
                if let Some(fr) = self.hash_pool.read_hash_and_cmp(path, args.jobs, prev_cmp)? {
                    phases.file_read_ns = fr.read_ns;
                    phases.file_sha_ns = fr.hash_ns;
                    phases.prefix_cmp_ns = fr.cmp_ns;
                    let tm = Instant::now();
                    if let Some(mrec) = self.load_manifest(&fr.tree_sha, args) {
                        phases.manifest_ns = tm.elapsed().as_nanos() as u64;
                        self.hash_pool.recycle(fr.slabs.into_slabs());
                        let sha_out = if args.no_hash || args.hash_mode == HashMode::Tree {
                            None
                        } else if want_lin {
                            Some(hex32(&mrec.ir_sha))
                        } else {
                            mrec.has_ir_sha.then_some(mrec.ir_sha).map(|s| hex32(&s))
                        };
                        let oc = Self::manifest_outcome(&mrec, args);
                        let total = mrec.total_decls as usize;
                        return Ok((
                            oc,
                            mrec.axioms,
                            sha_out,
                            None,
                            DeclCacheStats {
                                total_decls: total,
                                hits: total,
                                misses: 0,
                                rechecked_decls: 0,
                                cone_decls: 0,
                                slice_decls_checked: 0,
                                manifest_hit: true,
                                delta_reused_decls: 0,
                                full_fallback: false,
                                tree_sha256: Some(hex32(&fr.tree_sha)),
                                hash_mode: Some(report_mode),
                                phases,
                            },
                        ));
                    }
                    phases.manifest_ns = tm.elapsed().as_nanos() as u64;

                    // Fast path: if fused 8T memcmp proved EVERY byte of EVERY section in `prev`
                    // matches verbatim and all sections only grew (append-only), validate ONLY
                    // the appended tail without assembling `bin` or scanning 432K exprs!
                    if !want_lin {
                        if let (Some(ref cb), Some((cur_hdr, cur_off))) =
                            (&fr.common_bytes, &fr.header)
                        {
                            let append_only = self.prev.as_ref().is_some_and(|p| {
                                let pl = p.section_lens();
                                let cr = section_ranges(cur_off);
                                (0..NUM_SECTIONS).all(|s| cb[s] == pl[s] && cr[s].1 - cr[s].0 >= pl[s])
                            });
                            if append_only {
                                if let Some(res) = self.try_append_only_check(
                                    &fr.slabs,
                                    fr.tree_sha,
                                    *cur_hdr,
                                    cur_off,
                                    args,
                                    worker,
                                    &mut phases,
                                )? {
                                    self.hash_pool.recycle(fr.slabs.into_slabs());
                                    return Ok(res);
                                }
                            }
                        }
                    }

                    let bin = fr.slabs.to_contiguous();
                    self.hash_pool.recycle(fr.slabs.into_slabs());
                    return self.check_bin_with_tree(bin, fr.tree_sha, None, args, worker, phases);
                }
            } else {
                let reuse = self
                    .keep_prev
                    .then(|| std::mem::take(&mut self.scratch_bin))
                    .filter(|b| !b.is_empty());
                if let Some(pd) = read_and_tree_hash_into(path, args.jobs, reuse)? {
                    phases.file_read_ns = pd.read_ns;
                    phases.file_sha_ns = pd.hash_ns;
                    let tm = Instant::now();
                    if let Some(mrec) = self.load_manifest(&pd.tree_sha, args) {
                        phases.manifest_ns = tm.elapsed().as_nanos() as u64;
                        let sha_out = if args.no_hash || args.hash_mode == HashMode::Tree {
                            None
                        } else if want_lin {
                            Some(hex32(&pd.lin_sha.unwrap_or(mrec.ir_sha)))
                        } else {
                            pd.lin_sha
                                .or_else(|| mrec.has_ir_sha.then_some(mrec.ir_sha))
                                .map(|s| hex32(&s))
                        };
                        if self.keep_prev {
                            self.scratch_bin = pd.bin;
                        }
                        let oc = Self::manifest_outcome(&mrec, args);
                        let total = mrec.total_decls as usize;
                        return Ok((
                            oc,
                            mrec.axioms,
                            sha_out,
                            None,
                            DeclCacheStats {
                                total_decls: total,
                                hits: total,
                                misses: 0,
                                rechecked_decls: 0,
                                cone_decls: 0,
                                slice_decls_checked: 0,
                                manifest_hit: true,
                                delta_reused_decls: 0,
                                full_fallback: false,
                                tree_sha256: Some(hex32(&pd.tree_sha)),
                                hash_mode: Some(report_mode),
                                phases,
                            },
                        ));
                    }
                    phases.manifest_ns = tm.elapsed().as_nanos() as u64;
                    return self.check_bin_with_tree(pd.bin, pd.tree_sha, pd.lin_sha, args, worker, phases);
                }
            }
        }

        let tr = Instant::now();
        let bin = jobs::read(path, format)?;
        phases.file_read_ns = tr.elapsed().as_nanos() as u64;
        self.check_bin_with_hashes(bin, args, worker, phases)
    }

    fn check_bin_with_tree(
        &mut self,
        bin: Vec<u8>,
        tree_sha: [u8; 32],
        lin_sha: Option<[u8; 32]>,
        args: &Args<'_>,
        worker: &mut jobs::Worker,
        mut phases: DeclCachePhases,
    ) -> Result<(CheckOutcome, Vec<String>, Option<String>, Option<String>, DeclCacheStats), String>
    {
        // Default `decl_cache` / `serve` path uses deterministic parallel `tree_sha256`
        // (no 26 ms sequential linear SHA-256 unless `--hash linear` is explicitly requested).
        let want_lin = !args.no_hash && args.hash_mode == HashMode::Linear;
        let report_mode = if want_lin { "linear" } else { "tree" };
        let (ir_sha_opt, oc, axioms, first_err, mut stats) = if let Some(s) = lin_sha {
            let tv = Instant::now();
            let view = jobs::validate(&bin)?;
            phases.validate_ns = tv.elapsed().as_nanos() as u64;
            let (oc, axioms, stats) =
                self.check_inner(&view, Some(&bin), Some((tree_sha, Some(s))), args, worker, phases)?;
            let first_err = oc
                .first_error_name_idx
                .filter(|&n| n != 0)
                .map(|n| format_ir_name(&view, n));
            (Some(s), oc, axioms, first_err, stats)
        } else if !want_lin {
            let tv = Instant::now();
            let view = jobs::validate(&bin)?;
            phases.validate_ns = tv.elapsed().as_nanos() as u64;
            let (oc, axioms, stats) =
                self.check_inner(&view, Some(&bin), Some((tree_sha, None)), args, worker, phases)?;
            let first_err = oc
                .first_error_name_idx
                .filter(|&n| n != 0)
                .map(|n| format_ir_name(&view, n));
            (None, oc, axioms, first_err, stats)
        } else {
            let tv = Instant::now();
            let view = jobs::validate(&bin)?;
            phases.validate_ns = tv.elapsed().as_nanos() as u64;
            let bin_ref = &bin;
            if args.jobs > 1 && bin.len() > PAR_HASH_THRESHOLD {
                let (lin_opt, res) = thread::scope(|s| {
                    let h = s.spawn(move || {
                        let ts = Instant::now();
                        let d = sha256_bytes(bin_ref);
                        (d, ts.elapsed().as_nanos() as u64)
                    });
                    let r = self.check_inner(&view, Some(bin_ref), None, args, worker, phases);
                    let (d, ns) = h.join().unwrap();
                    ((d, ns), r)
                });
                let (lin, lin_ns) = lin_opt;
                let (oc, axioms, mut stats) = res?;
                stats.phases.file_sha_ns += lin_ns;
                if oc.accepted {
                    let tw = Instant::now();
                    let mrec = ManifestRecord {
                        tree_sha,
                        ir_sha: lin,
                        exe_sha: self.exe_sha,
                        compat_lean4: args.compat.is_lean4(),
                        accepted: true,
                        has_sorry_ax: oc.has_sorry_ax,
                        has_ir_sha: true,
                        rule_flags: 0,
                        budget: args.budget,
                        memo_pow2: args.config.memo_pow2,
                        total_decls: view.n_decls(),
                        arena_words_peak: oc.arena_words_peak,
                        used_axioms_count: oc.used_axioms_count,
                        axioms: axioms.clone(),
                    };
                    self.store_manifest(&mrec)?;
                    stats.phases.bucket_write_ns += tw.elapsed().as_nanos() as u64;
                }
                let first_err = oc
                    .first_error_name_idx
                    .filter(|&n| n != 0)
                    .map(|n| format_ir_name(&view, n));
                (Some(lin), oc, axioms, first_err, stats)
            } else {
                let ts = Instant::now();
                let lin = sha256_bytes(bin_ref);
                phases.file_sha_ns += ts.elapsed().as_nanos() as u64;
                let (oc, axioms, stats) = self.check_inner(
                    &view,
                    Some(bin_ref),
                    Some((tree_sha, Some(lin))),
                    args,
                    worker,
                    phases,
                )?;
                let first_err = oc
                    .first_error_name_idx
                    .filter(|&n| n != 0)
                    .map(|n| format_ir_name(&view, n));
                (Some(lin), oc, axioms, first_err, stats)
            }
        };
        if self.keep_prev {
            if oc.accepted {
                if let (Some(ref mut p), Some(co)) = (&mut self.prev, SectionOffsets::from_bin(&bin))
                {
                    p.sections = split_sections(&bin, &co);
                    p.off = co;
                }
            }
            self.scratch_bin = bin;
        }
        let sha_out = if args.no_hash || args.hash_mode == HashMode::Tree {
            None
        } else {
            ir_sha_opt.as_ref().map(hex32)
        };
        stats.tree_sha256 = Some(hex32(&tree_sha));
        stats.hash_mode = Some(report_mode);
        Ok((oc, axioms, sha_out, first_err, stats))
    }

    fn check_bin_with_hashes(
        &mut self,
        bin: Vec<u8>,
        args: &Args<'_>,
        worker: &mut jobs::Worker,
        mut phases: DeclCachePhases,
    ) -> Result<(CheckOutcome, Vec<String>, Option<String>, Option<String>, DeclCacheStats), String>
    {
        let ts = Instant::now();
        let (t, lin_opt) = compute_tree_sha_bytes(&bin, args.jobs);
        phases.file_sha_ns += ts.elapsed().as_nanos() as u64;
        let want_lin = !args.no_hash && args.hash_mode == HashMode::Linear;
        let report_mode = if want_lin { "linear" } else { "tree" };
        let tm = Instant::now();
        if let Some(mrec) = self.load_manifest(&t, args) {
            phases.manifest_ns += tm.elapsed().as_nanos() as u64;
            let sha_out = if args.no_hash || args.hash_mode == HashMode::Tree {
                None
            } else if want_lin {
                Some(hex32(&lin_opt.unwrap_or(mrec.ir_sha)))
            } else {
                lin_opt
                    .or_else(|| mrec.has_ir_sha.then_some(mrec.ir_sha))
                    .map(|s| hex32(&s))
            };
            let oc = Self::manifest_outcome(&mrec, args);
            let total = mrec.total_decls as usize;
            return Ok((
                oc,
                mrec.axioms,
                sha_out,
                None,
                DeclCacheStats {
                    total_decls: total,
                    hits: total,
                    misses: 0,
                    rechecked_decls: 0,
                    cone_decls: 0,
                    slice_decls_checked: 0,
                    manifest_hit: true,
                    delta_reused_decls: 0,
                    full_fallback: false,
                    tree_sha256: Some(hex32(&t)),
                    hash_mode: Some(report_mode),
                    phases,
                },
            ));
        }
        phases.manifest_ns += tm.elapsed().as_nanos() as u64;
        self.check_bin_with_tree(bin, t, lin_opt, args, worker, phases)
    }

    /// Check an already-validated `IrView` (used by unit tests and `batch`).
    pub fn check(
        &self,
        view: &IrView<'_>,
        args: &Args<'_>,
        worker: &mut jobs::Worker,
    ) -> Result<(CheckOutcome, Vec<String>, DeclCacheStats), String> {
        let mut store = DeclCacheStore {
            dir: self.dir.clone(),
            exe_sha: self.exe_sha,
            open_exe_sha_ns: self.open_exe_sha_ns,
            seq: AtomicU64::new(self.seq.fetch_add(1, Ordering::Relaxed)),
            keep_prev: false,
            prev: None,
            scratch_bin: Vec::new(),
            hash_pool: HashPool::default(),
            shard_cache: std::array::from_fn(|_| None),
        };
        let (oc, ax, st) = store.check_inner(view, None, None, args, worker, DeclCachePhases::default())?;
        Ok((oc, ax, st))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_append_only_check(
        &mut self,
        slabs: &delta::SlabSet,
        tree_sha: [u8; 32],
        cur_hdr: IrHeader,
        cur_off: &SectionOffsets,
        args: &Args<'_>,
        worker: &mut jobs::Worker,
        phases: &mut DeclCachePhases,
    ) -> Result<
        Option<(
            CheckOutcome,
            Vec<String>,
            Option<String>,
            Option<String>,
            DeclCacheStats,
        )>,
        String,
    > {
        if cur_hdr.n_exprs > args.budget {
            return Ok(None);
        }
        let prev_ref = self.prev.as_ref().unwrap();
        let prev_hdr = prev_ref.header;
        let prev_counts = section_counts(&prev_hdr);
        let prev_lens = prev_ref.section_lens();
        let tails = slabs.extract_tails(cur_off, &prev_lens);
        let prev_sections = std::array::from_fn(|i| Arc::clone(&prev_ref.sections[i]));

        // 1. Validate ONLY the newly appended tail bytes of all 10 tables.
        let tv = Instant::now();
        let mut overlay = SectionOverlay::new(&prev_sections, &tails, &prev_hdr, cur_hdr);
        let Ok(tail_lbr) = overlay.validate_tail(&prev_ref.expr_lbr) else {
            phases.validate_ns += tv.elapsed().as_nanos() as u64;
            return Ok(None); // Fail closed to full `jobs::validate(&bin)`!
        };
        phases.validate_ns += tv.elapsed().as_nanos() as u64;

        let src = IrSrc::Overlay(&overlay);

        // 2. Fail closed to full `valid_prelude` if tail introduces a prelude root or binds
        //    any symbol under any root appearing in `Prelude.table`.
        let tp = Instant::now();
        let (touches_prelude, new_has_prelude_root) =
            tail_might_touch_prelude(src, prev_hdr.n_names, prev_hdr.n_decls, prev_ref.has_prelude_root);
        phases.prelude_ns += tp.elapsed().as_nanos() as u64;
        if touches_prelude {
            return Ok(None);
        }

        let n_prev_decls = prev_hdr.n_decls as usize;
        let n_cur_decls = cur_hdr.n_decls as usize;
        let n_prev_names = prev_hdr.n_names as usize;
        let n_prev_levels = prev_hdr.n_levels as usize;

        // 3. Extend name & level hashes for the tail only (zero copy of unchanged hashes!).
        let tn = Instant::now();
        let mut new_name_hashes = Vec::with_capacity((cur_hdr.n_names - prev_hdr.n_names) as usize);
        let mut hbuf = Vec::with_capacity(256);
        for i in prev_hdr.n_names..cur_hdr.n_names {
            hbuf.clear();
            match src.name(i).unwrap() {
                NameRef::Anon => hbuf.push(0u8),
                NameRef::Str { parent, seg } => {
                    let ph = if (parent as usize) < n_prev_names {
                        &prev_ref.name_hashes[parent as usize]
                    } else {
                        &new_name_hashes[(parent as usize) - n_prev_names]
                    };
                    hbuf.push(1u8);
                    hbuf.extend_from_slice(ph);
                    hbuf.extend_from_slice(&(seg.len() as u32).to_le_bytes());
                    hbuf.extend_from_slice(seg.as_bytes());
                }
                NameRef::Num { parent, num } => {
                    let ph = if (parent as usize) < n_prev_names {
                        &prev_ref.name_hashes[parent as usize]
                    } else {
                        &new_name_hashes[(parent as usize) - n_prev_names]
                    };
                    hbuf.push(2u8);
                    hbuf.extend_from_slice(ph);
                    hbuf.extend_from_slice(&num.to_le_bytes());
                }
            }
            new_name_hashes.push(sha256_bytes(&hbuf));
        }
        phases.name_hash_ns = tn.elapsed().as_nanos() as u64;

        let name_hash_at = |nm: u32| -> [u8; 32] {
            let idx = nm as usize;
            if idx < n_prev_names {
                prev_ref.name_hashes[idx]
            } else {
                new_name_hashes[idx - n_prev_names]
            }
        };

        let tl = Instant::now();
        let mut new_level_hashes =
            Vec::with_capacity((cur_hdr.n_levels - prev_hdr.n_levels) as usize);
        let level_hash_at = |lv: u32, tail: &[[u8; 32]]| -> [u8; 32] {
            let idx = lv as usize;
            if idx < n_prev_levels {
                prev_ref.level_hashes[idx]
            } else {
                tail[idx - n_prev_levels]
            }
        };
        for i in prev_hdr.n_levels..cur_hdr.n_levels {
            hbuf.clear();
            match src.level(i).unwrap() {
                LevelRef::Zero => hbuf.push(0),
                LevelRef::Succ(a) => {
                    let ha = level_hash_at(a, &new_level_hashes);
                    hbuf.push(1);
                    hbuf.extend_from_slice(&ha);
                }
                LevelRef::Max(a, b) => {
                    let ha = level_hash_at(a, &new_level_hashes);
                    let hb = level_hash_at(b, &new_level_hashes);
                    hbuf.push(2);
                    hbuf.extend_from_slice(&ha);
                    hbuf.extend_from_slice(&hb);
                }
                LevelRef::IMax(a, b) => {
                    let ha = level_hash_at(a, &new_level_hashes);
                    let hb = level_hash_at(b, &new_level_hashes);
                    hbuf.push(3);
                    hbuf.extend_from_slice(&ha);
                    hbuf.extend_from_slice(&hb);
                }
                LevelRef::Param(nm) => {
                    hbuf.push(4);
                    hbuf.extend_from_slice(&name_hash_at(nm));
                }
            }
            new_level_hashes.push(sha256_bytes(&hbuf));
        }
        phases.level_hash_ns = tl.elapsed().as_nanos() as u64;

        // 4. Hash ONLY appended tail decls (`prev.n_decls..cur.n_decls`).
        let td = Instant::now();
        let compat_lean4 = args.compat.is_lean4();
        let budget = args.budget;
        let memo_pow2 = args.config.memo_pow2;
        let exe_sha = self.exe_sha;
        let n_tail_decls = n_cur_decls - n_prev_decls;
        let mut tail_self_hashes = Vec::with_capacity(n_tail_decls);
        let mut tail_merkle = Vec::with_capacity(n_tail_decls);
        let mut tail_deps = Vec::with_capacity(n_tail_decls);
        let mut tail_raw_deps = Vec::with_capacity(n_tail_decls);
        let mut tail_lit_flags = Vec::with_capacity(n_tail_decls);
        let mut tail_bounds = Vec::with_capacity(n_tail_decls);
        let mut added_owners: Vec<([u8; 32], usize)> = Vec::new();
        let mut temp_owners: HashMap<[u8; 32], usize> = HashMap::new();
        let mut nat_owner = prev_ref.nat_owner;
        let mut str_owners_extra: Vec<usize> = Vec::new();
        let mut eq_owner = prev_ref.eq_owner;
        let mut quot_owner = prev_ref.quot_owner;
        let mut bool_owner = prev_ref.bool_owner;

        let mut seen = SeenTable::sparse(4096);
        let mut estack = Vec::with_capacity(128);
        let mut dbuf = Vec::with_capacity(16_384);
        let mut has_dup = false;

        let lookup_owner = |h: &[u8; 32], temp: &HashMap<[u8; 32], usize>| -> Option<usize> {
            temp.get(h).or_else(|| prev_ref.owner_by_hash.get(h)).copied()
        };

        for local in 0..n_tail_decls {
            let i = n_prev_decls + local;
            let (sh, raw_deps_i, lit_flags_i, b) = hash_one_decl_src(
                src,
                Some(&overlay),
                &name_hash_at,
                &|lv| level_hash_at(lv, &new_level_hashes),
                &exe_sha,
                compat_lean4,
                budget,
                memo_pow2,
                i as u32,
                &mut seen,
                &mut estack,
                &mut dbuf,
            );
            let mut dep_set = BTreeSet::new();
            for &nm in &raw_deps_i {
                if let Some(owner) = lookup_owner(&name_hash_at(nm), &temp_owners) {
                    if owner < i {
                        dep_set.insert(owner);
                    }
                }
            }
            if lit_flags_i & 1 != 0 {
                if let Some(o) = nat_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 2 != 0 {
                for &o in prev_ref.str_owners.iter().chain(&str_owners_extra) {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 4 != 0 {
                if let Some(o) = eq_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 8 != 0 {
                if let Some(o) = quot_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 16 != 0 {
                if let Some(o) = bool_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            let dep_vec: Vec<usize> = dep_set.into_iter().collect();
            let mut dep_hashes: Vec<[u8; 32]> = dep_vec
                .iter()
                .map(|&j| {
                    if j < n_prev_decls {
                        prev_ref.merkle[j]
                    } else {
                        tail_merkle[j - n_prev_decls]
                    }
                })
                .collect();
            dep_hashes.sort_unstable();
            let mut ctx = Context::new(&SHA256);
            ctx.update(b"MK");
            ctx.update(&sh);
            ctx.update(&(dep_hashes.len() as u32).to_le_bytes());
            for dh in &dep_hashes {
                ctx.update(dh);
            }
            let mk: [u8; 32] = ctx.finish().as_ref().try_into().unwrap();
            tail_self_hashes.push(sh);
            tail_merkle.push(mk);
            tail_deps.push(dep_vec);
            tail_raw_deps.push(raw_deps_i);
            tail_lit_flags.push(lit_flags_i);
            tail_bounds.push(b);

            let mut reg_nm = |nm: u32| {
                let nh = name_hash_at(nm);
                if lookup_owner(&nh, &temp_owners).is_some() {
                    has_dup = true;
                } else {
                    temp_owners.insert(nh, i);
                    added_owners.push((nh, i));
                }
                if src.name_matches_path(nm, &["Nat"]) {
                    nat_owner = Some(i);
                } else if src.name_matches_path(nm, &["String"])
                    || src.name_matches_path(nm, &["String", "ofList"])
                    || src.name_matches_path(nm, &["String", "mk"])
                    || src.name_matches_path(nm, &["Char", "ofNat"])
                {
                    str_owners_extra.push(i);
                } else if src.name_matches_path(nm, &["Eq"]) {
                    eq_owner = Some(i);
                } else if src.name_matches_path(nm, &["Bool"]) {
                    bool_owner = Some(i);
                }
            };
            match src.decl(i as u32).unwrap() {
                DeclRef::Axiom { name, .. }
                | DeclRef::Def { name, .. }
                | DeclRef::Thm { name, .. }
                | DeclRef::Opaque { name, .. } => reg_nm(name),
                DeclRef::Quot => {
                    quot_owner = Some(i);
                    for path in [&["Quot"][..], &["Quot", "mk"], &["Quot", "lift"], &["Quot", "ind"]]
                    {
                        let mut cur = name_hash_at(0);
                        let mut buf = Vec::with_capacity(64);
                        for seg in path {
                            buf.clear();
                            buf.push(1u8);
                            buf.extend_from_slice(&cur);
                            buf.extend_from_slice(&(seg.len() as u32).to_le_bytes());
                            buf.extend_from_slice(seg.as_bytes());
                            cur = sha256_bytes(&buf);
                        }
                        if lookup_owner(&cur, &temp_owners).is_some() {
                            has_dup = true;
                        } else {
                            temp_owners.insert(cur, i);
                            added_owners.push((cur, i));
                        }
                    }
                }
                DeclRef::Induct {
                    ind_type_start,
                    ind_type_len,
                    ..
                } => {
                    let mut buf = Vec::with_capacity(64);
                    let mut rec_hashes = Vec::with_capacity(ind_type_len as usize);
                    for t in 0..ind_type_len {
                        let it = src.ind_type(ind_type_start + t).unwrap();
                        reg_nm(it.name);
                        for c in 0..it.ctor_len {
                            let ctor = src.ind_ctor(it.ctor_start + c).unwrap();
                            reg_nm(ctor.name);
                        }
                        buf.clear();
                        buf.push(1u8);
                        buf.extend_from_slice(&name_hash_at(it.name));
                        buf.extend_from_slice(&3u32.to_le_bytes());
                        buf.extend_from_slice(b"rec");
                        rec_hashes.push(sha256_bytes(&buf));
                    }
                    drop(reg_nm);
                    for rec_h in rec_hashes {
                        if lookup_owner(&rec_h, &temp_owners).is_none() {
                            temp_owners.insert(rec_h, i);
                            added_owners.push((rec_h, i));
                        }
                    }
                }
                DeclRef::MutualDef {
                    mut_def_start,
                    mut_def_len,
                } => {
                    for m in 0..mut_def_len {
                        let md = src.mut_def(mut_def_start + m).unwrap();
                        reg_nm(md.name);
                    }
                }
            }
            if has_dup {
                phases.decl_hash_ns = td.elapsed().as_nanos() as u64;
                return Ok(None); // Fail closed to full validate + full check!
            }
        }
        phases.decl_hash_ns = td.elapsed().as_nanos() as u64;

        // 5. Incremental axioms scan (ONLY new tail decls!).
        let ta = Instant::now();
        let mut new_axioms: Vec<String> = Vec::new();
        let mut new_axiom_count = prev_ref.axiom_count;
        let mut new_any_sorry = prev_ref.any_sorry;
        for i in n_prev_decls..n_cur_decls {
            if let Some(DeclRef::Axiom { name, .. }) = src.decl(i as u32) {
                new_axiom_count = new_axiom_count.saturating_add(1);
                if src.name_matches_path(name, &["sorryAx"]) {
                    new_any_sorry = true;
                }
                if name != 0 {
                    new_axioms.push(src.format_name(name));
                }
            }
        }
        let all_axioms = if new_axioms.is_empty() {
            prev_ref.axioms_vec.clone()
        } else {
            let mut s = prev_ref.axioms.clone();
            for a in &new_axioms {
                s.insert(a.clone());
            }
            s.into_iter().collect()
        };
        phases.axioms_ns = ta.elapsed().as_nanos() as u64;

        // 6. Check in-memory stamp-verified shard cache (zero disk re-reads on warm cache!).
        let tr = Instant::now();
        // Refresh only shards touched by this module (stamp stat is ~2-3 us per shard).
        let mut needed_shards = [false; NUM_SHARDS];
        for h in prev_ref.merkle.iter().chain(&tail_merkle) {
            needed_shards[(h[0] as usize) & (NUM_SHARDS - 1)] = true;
        }
        for sh in 0..NUM_SHARDS {
            if needed_shards[sh] {
                let _ = self.load_shard_cached(sh);
            }
        }
        let prev_ref = self.prev.as_ref().unwrap();
        let mut is_hit = vec![false; n_cur_decls];
        let mut hit_count = 0usize;
        let mut dirty = Vec::new();
        let check_rec = |m: [u8; 32], sh: [u8; 32], dep_len: usize| -> bool {
            let shard = (m[0] as usize) & (NUM_SHARDS - 1);
            self.shard_cache[shard]
                .as_ref()
                .and_then(|(_, map)| map.get(&m))
                .is_some_and(|rec| {
                    rec.merkle == m
                        && rec.self_hash == sh
                        && rec.exe_sha == exe_sha
                        && rec.compat_lean4 == compat_lean4
                        && rec.rule_flags == 0
                        && rec.budget == budget
                        && rec.memo_pow2 == memo_pow2
                        && rec.dep_count == dep_len as u32
                        && rec.accepted
                })
        };
        for i in 0..n_prev_decls {
            if check_rec(prev_ref.merkle[i], prev_ref.self_hashes[i], prev_ref.deps[i].len()) {
                is_hit[i] = true;
                hit_count += 1;
            } else {
                dirty.push(i);
            }
        }
        for local in 0..n_tail_decls {
            let i = n_prev_decls + local;
            if check_rec(tail_merkle[local], tail_self_hashes[local], tail_deps[local].len()) {
                is_hit[i] = true;
                hit_count += 1;
            } else {
                dirty.push(i);
            }
        }
        phases.bucket_read_ns = tr.elapsed().as_nanos() as u64;

        if hit_count == 0 && !dirty.is_empty() {
            return Ok(None); // Let full path handle 0-hit module cleanly.
        }

        let mut cone_decls = 0usize;
        let mut slice_decls_checked = 0usize;
        let mut peak = cur_hdr.n_exprs;
        let mut slice_oc_opt = None;

        if !dirty.is_empty() {
            let mut in_cone = vec![false; n_cur_decls];
            let mut stack = dirty.clone();
            while let Some(d) = stack.pop() {
                if in_cone[d] {
                    continue;
                }
                in_cone[d] = true;
                let dep_slice = if d < n_prev_decls {
                    prev_ref.deps[d].as_slice()
                } else {
                    tail_deps[d - n_prev_decls].as_slice()
                };
                for &dep in dep_slice {
                    if !in_cone[dep] {
                        stack.push(dep);
                    }
                }
            }
            cone_decls = in_cone.iter().filter(|&&x| x).count();

            let ts = Instant::now();
            let slice_bytes = build_minimal_slice_src(src, &in_cone, &is_hit, cone_decls);
            phases.slice_build_ns = ts.elapsed().as_nanos() as u64;
            let tv = Instant::now();
            let slice_view = jobs::validate(&slice_bytes)?;
            phases.slice_validate_ns = tv.elapsed().as_nanos() as u64;
            let tc = Instant::now();
            let slice_oc = worker.check(&slice_view, args);
            phases.slice_check_ns = tc.elapsed().as_nanos() as u64;
            if !slice_oc.accepted {
                return Ok(None); // Fail closed to full `jobs::validate` + full check!
            }
            slice_decls_checked = slice_oc.decls_checked as usize;
            peak = slice_oc.arena_words_peak.max(cur_hdr.n_exprs);
            slice_oc_opt = Some(slice_oc);
        }

        // 7. Persist dirty records + manifest atomically (and update in-memory shard cache).
        let tw = Instant::now();
        if !dirty.is_empty() {
            let updates: Vec<DeclRecord> = dirty
                .iter()
                .map(|&i| {
                    let (mk, sh, dlen) = if i < n_prev_decls {
                        (prev_ref.merkle[i], prev_ref.self_hashes[i], prev_ref.deps[i].len())
                    } else {
                        let l = i - n_prev_decls;
                        (tail_merkle[l], tail_self_hashes[l], tail_deps[l].len())
                    };
                    DeclRecord {
                        merkle: mk,
                        self_hash: sh,
                        exe_sha,
                        compat_lean4,
                        rule_flags: 0,
                        budget,
                        memo_pow2,
                        dep_count: dlen as u32,
                        accepted: true,
                        has_sorry_ax: decl_is_sorry_axiom_src(src, i as u32),
                    }
                })
                .collect();
            self.store_records(updates)?;
        }
        let mrec = ManifestRecord {
            tree_sha,
            ir_sha: [0u8; 32],
            exe_sha,
            compat_lean4,
            accepted: true,
            has_sorry_ax: new_any_sorry,
            has_ir_sha: false,
            rule_flags: 0,
            budget,
            memo_pow2,
            total_decls: cur_hdr.n_decls,
            arena_words_peak: peak,
            used_axioms_count: new_axiom_count,
            axioms: all_axioms.clone(),
        };
        self.store_manifest(&mrec)?;
        phases.bucket_write_ns = tw.elapsed().as_nanos() as u64;

        // 8. Commit delta onto `self.prev` in place (O(delta) bytes, ZERO 10.96 MB copy!).
        drop(overlay);
        drop(prev_sections);
        if let Some(ref mut p) = self.prev {
            for sec in 0..NUM_SECTIONS {
                if !tails[sec].is_empty() {
                    Arc::make_mut(&mut p.sections[sec]).extend_from_slice(&tails[sec]);
                }
            }
            p.header = cur_hdr;
            p.off = section_offsets_from_header(&cur_hdr);
            p.expr_lbr.extend_from_slice(&tail_lbr);
            p.has_prelude_root = new_has_prelude_root;
            p.name_hashes.extend(new_name_hashes);
            p.level_hashes.extend(new_level_hashes);
            p.self_hashes.extend(tail_self_hashes);
            p.merkle.extend(tail_merkle);
            p.deps.extend(tail_deps);
            p.raw_deps.extend(tail_raw_deps);
            p.lit_flags.extend(tail_lit_flags);
            p.bounds.extend(tail_bounds);
            for (k, v) in added_owners {
                p.owner_by_hash.insert(k, v);
            }
            p.nat_owner = nat_owner;
            p.str_owners.extend(str_owners_extra);
            p.eq_owner = eq_owner;
            p.quot_owner = quot_owner;
            p.bool_owner = bool_owner;
            for a in new_axioms {
                p.axioms.insert(a);
            }
            p.axioms_vec = all_axioms.clone();
            p.axiom_count = new_axiom_count;
            p.any_sorry = new_any_sorry;
            let _ = prev_counts;
        }

        let oc = if let Some(s) = slice_oc_opt {
            CheckOutcome {
                accepted: true,
                arena_words_budget: budget,
                arena_words_peak: peak,
                decls_checked: cur_hdr.n_decls,
                exprs_visited: s.exprs_visited,
                error_kind: None,
                ir_error: None,
                first_error_decl_idx: None,
                first_error_name_idx: None,
                has_sorry_ax: new_any_sorry,
                memo_pow2,
                memo_hits: s.memo_hits,
                memo_misses: s.memo_misses,
                memo_evictions: s.memo_evictions,
                whnf_hits: s.whnf_hits,
                whnf_misses: s.whnf_misses,
                whnf_evictions: s.whnf_evictions,
                infer_hits: s.infer_hits,
                infer_misses: s.infer_misses,
                infer_evictions: s.infer_evictions,
                used_axioms_count: new_axiom_count,
            }
        } else {
            CheckOutcome {
                accepted: true,
                arena_words_budget: budget,
                arena_words_peak: peak,
                decls_checked: cur_hdr.n_decls,
                exprs_visited: 0,
                error_kind: None,
                ir_error: None,
                first_error_decl_idx: None,
                first_error_name_idx: None,
                has_sorry_ax: new_any_sorry,
                memo_pow2,
                memo_hits: 0,
                memo_misses: 0,
                memo_evictions: 0,
                whnf_hits: 0,
                whnf_misses: 0,
                whnf_evictions: 0,
                infer_hits: 0,
                infer_misses: 0,
                infer_evictions: 0,
                used_axioms_count: new_axiom_count,
            }
        };

        Ok(Some((
            oc,
            all_axioms,
            None,
            None,
            DeclCacheStats {
                total_decls: n_cur_decls,
                hits: hit_count,
                misses: dirty.len(),
                rechecked_decls: dirty.len(),
                cone_decls,
                slice_decls_checked,
                manifest_hit: false,
                delta_reused_decls: n_prev_decls,
                full_fallback: false,
                tree_sha256: Some(hex32(&tree_sha)),
                hash_mode: Some("tree"),
                phases: phases.clone(),
            },
        )))
    }

    fn check_inner(
        &mut self,
        view: &IrView<'_>,
        raw_bin: Option<&[u8]>,
        hashes: Option<([u8; 32], Option<[u8; 32]>)>,
        args: &Args<'_>,
        worker: &mut jobs::Worker,
        mut phases: DeclCachePhases,
    ) -> Result<(CheckOutcome, Vec<String>, DeclCacheStats), String> {
        let n_decls = view.n_decls() as usize;
        // Preserve exact admission checks before touching cache!
        if args.config.memo_pow2 > MAX_MEMO_POW2 {
            return Ok((
                CheckOutcome::error(
                    ErrorKind::InvalidMemoPow2,
                    None,
                    args.budget,
                    0,
                    args.config.memo_pow2,
                ),
                Vec::new(),
                DeclCacheStats {
                    total_decls: n_decls,
                    full_fallback: true,
                    phases,
                    ..DeclCacheStats::default()
                },
            ));
        }
        if view.n_exprs() > args.budget {
            return Ok((
                CheckOutcome::error(
                    ErrorKind::ArenaOom,
                    None,
                    args.budget,
                    0,
                    args.config.memo_pow2,
                ),
                Vec::new(),
                DeclCacheStats {
                    total_decls: n_decls,
                    full_fallback: true,
                    phases,
                    ..DeclCacheStats::default()
                },
            ));
        }
        let tp = Instant::now();
        let prelude_ok = valid_prelude(view);
        phases.prelude_ns = tp.elapsed().as_nanos() as u64;
        if !prelude_ok {
            return Ok((
                CheckOutcome::error(
                    ErrorKind::InvalidInduct,
                    None,
                    args.budget,
                    view.n_exprs(),
                    args.config.memo_pow2,
                ),
                Vec::new(),
                DeclCacheStats {
                    total_decls: n_decls,
                    full_fallback: true,
                    phases,
                    ..DeclCacheStats::default()
                },
            ));
        }

        // Prepare optional byte-prefix delta reuse against previous resident module.
        let t_cmp = Instant::now();
        let cur_off = raw_bin.and_then(SectionOffsets::from_bin);
        let prev_match = match (&self.prev, raw_bin, &cur_off) {
            (Some(p), Some(cb), Some(co))
                if p.exe_sha == self.exe_sha
                    && p.compat_lean4 == args.compat.is_lean4()
                    && p.budget == args.budget
                    && p.memo_pow2 == args.config.memo_pow2 =>
            {
                Some((p, CommonPrefixes::compute_sections(&p.sections, cb, co)))
            }
            _ => None,
        };
        phases.prefix_cmp_ns += t_cmp.elapsed().as_nanos() as u64;

        let t0 = Instant::now();
        let name_hashes = match &prev_match {
            Some((p, cp)) => compute_name_hashes_delta(view, &p.name_hashes, cp.safe_names as usize),
            None => compute_name_hashes(view),
        };
        phases.name_hash_ns = t0.elapsed().as_nanos() as u64;

        let t0 = Instant::now();
        let level_hashes = match &prev_match {
            Some((p, cp)) => compute_level_hashes_delta(
                view,
                &name_hashes,
                &p.level_hashes,
                cp.safe_levels as usize,
            ),
            None => compute_level_hashes(view, &name_hashes),
        };
        phases.level_hash_ns = t0.elapsed().as_nanos() as u64;

        let t0 = Instant::now();
        let (plan, delta_reused) = compute_decl_hashes(
            view,
            raw_bin,
            cur_off.as_ref(),
            &name_hashes,
            &level_hashes,
            &self.exe_sha,
            args,
            prev_match.as_ref().map(|(p, cp)| (*p, cp)),
        );
        phases.decl_hash_ns = t0.elapsed().as_nanos() as u64;

        if plan.has_duplicate_decl {
            let t0 = Instant::now();
            let oc = worker.check(view, args);
            phases.slice_check_ns = t0.elapsed().as_nanos() as u64;
            let axioms = format_axioms(view, &worker.ids, oc.used_axioms_count);
            return Ok((
                oc,
                axioms,
                DeclCacheStats {
                    total_decls: n_decls,
                    hits: 0,
                    misses: n_decls,
                    rechecked_decls: n_decls,
                    cone_decls: n_decls,
                    slice_decls_checked: oc.decls_checked as usize,
                    manifest_hit: false,
                    delta_reused_decls: delta_reused,
                    full_fallback: true,
                    tree_sha256: None,
                    hash_mode: None,
                    phases,
                },
            ));
        }

        // Load only the shards (0..16) referenced by decl Merkle keys (stamp-verified cache!).
        let t0 = Instant::now();
        let mut needed_shards = [false; NUM_SHARDS];
        for h in &plan.merkle {
            needed_shards[(h[0] as usize) & (NUM_SHARDS - 1)] = true;
        }
        let shard_list: Vec<usize> = (0..NUM_SHARDS).filter(|&s| needed_shards[s]).collect();
        for &sh in &shard_list {
            let _ = self.load_shard_cached(sh);
        }
        phases.bucket_read_ns = t0.elapsed().as_nanos() as u64;

        let mut is_hit = vec![false; n_decls];
        let mut hit_count = 0usize;
        let mut dirty = Vec::new();
        for i in 0..n_decls {
            let m = plan.merkle[i];
            let shard = (m[0] as usize) & (NUM_SHARDS - 1);
            let valid = self.shard_cache[shard]
                .as_ref()
                .and_then(|(_, map)| map.get(&m))
                .is_some_and(|rec| {
                    rec.merkle == m
                        && rec.self_hash == plan.self_hash[i]
                        && rec.exe_sha == self.exe_sha
                        && rec.compat_lean4 == args.compat.is_lean4()
                        && rec.rule_flags == 0
                        && rec.budget == args.budget
                        && rec.memo_pow2 == args.config.memo_pow2
                        && rec.dep_count == plan.deps[i].len() as u32
                        && rec.accepted
                });
            if valid {
                is_hit[i] = true;
                hit_count += 1;
            } else {
                dirty.push(i);
            }
        }

        let ta = Instant::now();
        let (all_axioms, all_axiom_count, any_sorry) = collect_module_axioms(view);
        phases.axioms_ns = ta.elapsed().as_nanos() as u64;

        let exe_sha = self.exe_sha;
        let keep_prev = self.keep_prev;
        let save_prev = |slot: &mut Option<PrevModuleState>,
                         plan: DeclPlan,
                         name_hashes: Vec<[u8; 32]>,
                         level_hashes: Vec<[u8; 32]>,
                         all_axioms_v: &[String],
                         all_axiom_count_v: u32,
                         any_sorry_v: bool| {
            if keep_prev {
                if let (Some(cb), Some(co)) = (raw_bin, cur_off) {
                    let sections = split_sections(cb, &co);
                    let expr_lbr = extract_expr_lbr(view);
                    let has_prelude_root = view_has_prelude_root(view);
                    let axioms_set: BTreeSet<String> = all_axioms_v.iter().cloned().collect();
                    *slot = Some(PrevModuleState {
                        exe_sha,
                        compat_lean4: args.compat.is_lean4(),
                        budget: args.budget,
                        memo_pow2: args.config.memo_pow2,
                        header: *view.header(),
                        sections,
                        expr_lbr,
                        has_prelude_root,
                        off: co,
                        name_hashes,
                        level_hashes,
                        self_hashes: plan.self_hash,
                        merkle: plan.merkle,
                        deps: plan.deps,
                        raw_deps: plan.raw_deps,
                        lit_flags: plan.lit_flags,
                        bounds: plan.bounds,
                        owner_by_hash: plan.owner_by_hash,
                        nat_owner: plan.nat_owner,
                        str_owners: plan.str_owners,
                        eq_owner: plan.eq_owner,
                        quot_owner: plan.quot_owner,
                        bool_owner: plan.bool_owner,
                        axioms: axioms_set,
                        axioms_vec: all_axioms_v.to_vec(),
                        axiom_count: all_axiom_count_v,
                        any_sorry: any_sorry_v,
                    });
                }
            }
        };

        if dirty.is_empty() {
            if let Some((tree_sha, ir_sha_opt)) = hashes {
                let tw = Instant::now();
                let mrec = ManifestRecord {
                    tree_sha,
                    ir_sha: ir_sha_opt.unwrap_or([0u8; 32]),
                    exe_sha: self.exe_sha,
                    compat_lean4: args.compat.is_lean4(),
                    accepted: true,
                    has_sorry_ax: any_sorry,
                    has_ir_sha: ir_sha_opt.is_some(),
                    rule_flags: 0,
                    budget: args.budget,
                    memo_pow2: args.config.memo_pow2,
                    total_decls: view.n_decls(),
                    arena_words_peak: view.n_exprs(),
                    used_axioms_count: all_axiom_count,
                    axioms: all_axioms.clone(),
                };
                self.store_manifest(&mrec)?;
                phases.bucket_write_ns += tw.elapsed().as_nanos() as u64;
            }
            let oc = CheckOutcome {
                accepted: true,
                arena_words_budget: args.budget,
                arena_words_peak: view.n_exprs(),
                decls_checked: view.n_decls(),
                exprs_visited: 0,
                error_kind: None,
                ir_error: None,
                first_error_decl_idx: None,
                first_error_name_idx: None,
                has_sorry_ax: any_sorry,
                memo_pow2: args.config.memo_pow2,
                memo_hits: 0,
                memo_misses: 0,
                memo_evictions: 0,
                whnf_hits: 0,
                whnf_misses: 0,
                whnf_evictions: 0,
                infer_hits: 0,
                infer_misses: 0,
                infer_evictions: 0,
                used_axioms_count: all_axiom_count,
            };
            save_prev(
                &mut self.prev,
                plan,
                name_hashes,
                level_hashes,
                &all_axioms,
                all_axiom_count,
                any_sorry,
            );
            return Ok((
                oc,
                all_axioms,
                DeclCacheStats {
                    total_decls: n_decls,
                    hits: hit_count,
                    misses: 0,
                    rechecked_decls: 0,
                    cone_decls: 0,
                    slice_decls_checked: 0,
                    manifest_hit: false,
                    delta_reused_decls: delta_reused,
                    full_fallback: false,
                    tree_sha256: None,
                    hash_mode: None,
                    phases,
                },
            ));
        }

        if hit_count == 0 {
            let t0 = Instant::now();
            let oc = worker.check(view, args);
            phases.slice_check_ns = t0.elapsed().as_nanos() as u64;
            let axioms = format_axioms(view, &worker.ids, oc.used_axioms_count);
            if oc.accepted {
                let t0 = Instant::now();
                let updates: Vec<DeclRecord> = (0..n_decls)
                    .map(|i| DeclRecord {
                        merkle: plan.merkle[i],
                        self_hash: plan.self_hash[i],
                        exe_sha: self.exe_sha,
                        compat_lean4: args.compat.is_lean4(),
                        rule_flags: 0,
                        budget: args.budget,
                        memo_pow2: args.config.memo_pow2,
                        dep_count: plan.deps[i].len() as u32,
                        accepted: true,
                        has_sorry_ax: decl_is_sorry_axiom(view, i as u32),
                    })
                    .collect();
                self.store_records(updates)?;
                if let Some((tree_sha, ir_sha_opt)) = hashes {
                    let mrec = ManifestRecord {
                        tree_sha,
                        ir_sha: ir_sha_opt.unwrap_or([0u8; 32]),
                        exe_sha: self.exe_sha,
                        compat_lean4: args.compat.is_lean4(),
                        accepted: true,
                        has_sorry_ax: oc.has_sorry_ax,
                        has_ir_sha: ir_sha_opt.is_some(),
                        rule_flags: 0,
                        budget: args.budget,
                        memo_pow2: args.config.memo_pow2,
                        total_decls: view.n_decls(),
                        arena_words_peak: oc.arena_words_peak,
                        used_axioms_count: oc.used_axioms_count,
                        axioms: axioms.clone(),
                    };
                    self.store_manifest(&mrec)?;
                }
                phases.bucket_write_ns = t0.elapsed().as_nanos() as u64;
                save_prev(
                    &mut self.prev,
                    plan,
                    name_hashes,
                    level_hashes,
                    &all_axioms,
                    all_axiom_count,
                    any_sorry,
                );
            }
            return Ok((
                oc,
                axioms,
                DeclCacheStats {
                    total_decls: n_decls,
                    hits: 0,
                    misses: n_decls,
                    rechecked_decls: n_decls,
                    cone_decls: n_decls,
                    slice_decls_checked: oc.decls_checked as usize,
                    manifest_hit: false,
                    delta_reused_decls: delta_reused,
                    full_fallback: false,
                    tree_sha256: None,
                    hash_mode: None,
                    phases,
                },
            ));
        }

        // Build transitive backward dependency cone for `dirty`.
        let mut in_cone = vec![false; n_decls];
        let mut stack = dirty.clone();
        while let Some(d) = stack.pop() {
            if in_cone[d] {
                continue;
            }
            in_cone[d] = true;
            for &dep in &plan.deps[d] {
                if !in_cone[dep] {
                    stack.push(dep);
                }
            }
        }
        let cone_decls = in_cone.iter().filter(|&&x| x).count();

        let t0 = Instant::now();
        let slice_bytes = build_minimal_slice(view, &in_cone, &is_hit, cone_decls);
        phases.slice_build_ns = t0.elapsed().as_nanos() as u64;
        let t0 = Instant::now();
        let slice_view = jobs::validate(&slice_bytes)?;
        phases.slice_validate_ns = t0.elapsed().as_nanos() as u64;
        let t0 = Instant::now();
        let slice_oc = worker.check(&slice_view, args);
        phases.slice_check_ns = t0.elapsed().as_nanos() as u64;

        if !slice_oc.accepted {
            let t0 = Instant::now();
            let full_oc = worker.check(view, args);
            phases.slice_check_ns += t0.elapsed().as_nanos() as u64;
            let axioms = format_axioms(view, &worker.ids, full_oc.used_axioms_count);
            return Ok((
                full_oc,
                axioms,
                DeclCacheStats {
                    total_decls: n_decls,
                    hits: hit_count,
                    misses: dirty.len(),
                    rechecked_decls: n_decls,
                    cone_decls,
                    slice_decls_checked: full_oc.decls_checked as usize,
                    manifest_hit: false,
                    delta_reused_decls: delta_reused,
                    full_fallback: true,
                    tree_sha256: None,
                    hash_mode: None,
                    phases,
                },
            ));
        }

        let t0 = Instant::now();
        let updates: Vec<DeclRecord> = dirty
            .iter()
            .map(|&i| DeclRecord {
                merkle: plan.merkle[i],
                self_hash: plan.self_hash[i],
                exe_sha: self.exe_sha,
                compat_lean4: args.compat.is_lean4(),
                rule_flags: 0,
                budget: args.budget,
                memo_pow2: args.config.memo_pow2,
                dep_count: plan.deps[i].len() as u32,
                accepted: true,
                has_sorry_ax: decl_is_sorry_axiom(view, i as u32),
            })
            .collect();
        self.store_records(updates)?;
        let peak = slice_oc.arena_words_peak.max(view.n_exprs());
        if let Some((tree_sha, ir_sha_opt)) = hashes {
            let mrec = ManifestRecord {
                tree_sha,
                ir_sha: ir_sha_opt.unwrap_or([0u8; 32]),
                exe_sha: self.exe_sha,
                compat_lean4: args.compat.is_lean4(),
                accepted: true,
                has_sorry_ax: any_sorry,
                has_ir_sha: ir_sha_opt.is_some(),
                rule_flags: 0,
                budget: args.budget,
                memo_pow2: args.config.memo_pow2,
                total_decls: view.n_decls(),
                arena_words_peak: peak,
                used_axioms_count: all_axiom_count,
                axioms: all_axioms.clone(),
            };
            self.store_manifest(&mrec)?;
        }
        phases.bucket_write_ns = t0.elapsed().as_nanos() as u64;

        let oc = CheckOutcome {
            accepted: true,
            arena_words_budget: args.budget,
            arena_words_peak: peak,
            decls_checked: view.n_decls(),
            exprs_visited: slice_oc.exprs_visited,
            error_kind: None,
            ir_error: None,
            first_error_decl_idx: None,
            first_error_name_idx: None,
            has_sorry_ax: any_sorry,
            memo_pow2: args.config.memo_pow2,
            memo_hits: slice_oc.memo_hits,
            memo_misses: slice_oc.memo_misses,
            memo_evictions: slice_oc.memo_evictions,
            whnf_hits: slice_oc.whnf_hits,
            whnf_misses: slice_oc.whnf_misses,
            whnf_evictions: slice_oc.whnf_evictions,
            infer_hits: slice_oc.infer_hits,
            infer_misses: slice_oc.infer_misses,
            infer_evictions: slice_oc.infer_evictions,
            used_axioms_count: all_axiom_count,
        };
        save_prev(
            &mut self.prev,
            plan,
            name_hashes,
            level_hashes,
            &all_axioms,
            all_axiom_count,
            any_sorry,
        );
        Ok((
            oc,
            all_axioms,
            DeclCacheStats {
                total_decls: n_decls,
                hits: hit_count,
                misses: dirty.len(),
                rechecked_decls: dirty.len(),
                cone_decls,
                slice_decls_checked: slice_oc.decls_checked as usize,
                manifest_hit: false,
                delta_reused_decls: delta_reused,
                full_fallback: false,
                tree_sha256: None,
                hash_mode: None,
                phases,
            },
        ))
    }
}

fn format_axioms(view: &IrView<'_>, ids: &[u32], count: u32) -> Vec<String> {
    let set: BTreeSet<String> = ids
        .iter()
        .take(count as usize)
        .filter(|&&n| n != 0)
        .map(|&n| format_ir_name(view, n))
        .collect();
    set.into_iter().collect()
}

fn decl_is_sorry_axiom(view: &IrView<'_>, idx: u32) -> bool {
    matches!(view.decl(idx), Some(DeclRef::Axiom { name, .. }) if view.name_matches_path(name, &["sorryAx"]))
}

fn collect_module_axioms(view: &IrView<'_>) -> (Vec<String>, u32, bool) {
    let mut set = BTreeSet::new();
    let mut count = 0u32;
    let mut any_sorry = false;
    for i in 0..view.n_decls() {
        if let Some(DeclRef::Axiom { name, .. }) = view.decl(i) {
            count = count.saturating_add(1);
            if view.name_matches_path(name, &["sorryAx"]) {
                any_sorry = true;
            }
            if name != 0 {
                set.insert(format_ir_name(view, name));
            }
        }
    }
    (set.into_iter().collect(), count, any_sorry)
}

fn compute_name_hashes(view: &IrView<'_>) -> Vec<[u8; 32]> {
    let n = view.n_names() as usize;
    let mut out = vec![[0u8; 32]; n];
    let mut buf = Vec::with_capacity(256);
    for i in 0..n {
        buf.clear();
        match view.name(i as u32).unwrap() {
            NameRef::Anon => buf.push(0u8),
            NameRef::Str { parent, seg } => {
                buf.push(1u8);
                buf.extend_from_slice(&out[parent as usize]);
                buf.extend_from_slice(&(seg.len() as u32).to_le_bytes());
                buf.extend_from_slice(seg.as_bytes());
            }
            NameRef::Num { parent, num } => {
                buf.push(2u8);
                buf.extend_from_slice(&out[parent as usize]);
                buf.extend_from_slice(&num.to_le_bytes());
            }
        }
        out[i] = sha256_bytes(&buf);
    }
    out
}

fn compute_name_hashes_delta(
    view: &IrView<'_>,
    prev: &[[u8; 32]],
    safe_prefix: usize,
) -> Vec<[u8; 32]> {
    let n = view.n_names() as usize;
    let reuse = safe_prefix.min(n).min(prev.len());
    let mut out = vec![[0u8; 32]; n];
    out[..reuse].copy_from_slice(&prev[..reuse]);
    let mut buf = Vec::with_capacity(256);
    for i in reuse..n {
        buf.clear();
        match view.name(i as u32).unwrap() {
            NameRef::Anon => buf.push(0u8),
            NameRef::Str { parent, seg } => {
                buf.push(1u8);
                buf.extend_from_slice(&out[parent as usize]);
                buf.extend_from_slice(&(seg.len() as u32).to_le_bytes());
                buf.extend_from_slice(seg.as_bytes());
            }
            NameRef::Num { parent, num } => {
                buf.push(2u8);
                buf.extend_from_slice(&out[parent as usize]);
                buf.extend_from_slice(&num.to_le_bytes());
            }
        }
        out[i] = sha256_bytes(&buf);
    }
    out
}

fn compute_level_hashes(view: &IrView<'_>, name_hashes: &[[u8; 32]]) -> Vec<[u8; 32]> {
    compute_level_hashes_delta(view, name_hashes, &[], 0)
}

fn compute_level_hashes_delta(
    view: &IrView<'_>,
    name_hashes: &[[u8; 32]],
    prev: &[[u8; 32]],
    safe_prefix: usize,
) -> Vec<[u8; 32]> {
    let n = view.n_levels() as usize;
    let reuse = safe_prefix.min(n).min(prev.len());
    let mut out = vec![[0u8; 32]; n];
    out[..reuse].copy_from_slice(&prev[..reuse]);
    let mut buf = Vec::with_capacity(72);
    for i in reuse..n {
        buf.clear();
        match view.level(i as u32).unwrap() {
            LevelRef::Zero => buf.push(0),
            LevelRef::Succ(a) => {
                buf.push(1);
                buf.extend_from_slice(&out[a as usize]);
            }
            LevelRef::Max(a, b) => {
                buf.push(2);
                buf.extend_from_slice(&out[a as usize]);
                buf.extend_from_slice(&out[b as usize]);
            }
            LevelRef::IMax(a, b) => {
                buf.push(3);
                buf.extend_from_slice(&out[a as usize]);
                buf.extend_from_slice(&out[b as usize]);
            }
            LevelRef::Param(nm) => {
                buf.push(4);
                buf.extend_from_slice(&name_hashes[nm as usize]);
            }
        }
        out[i] = sha256_bytes(&buf);
    }
    out
}

struct DeclPlan {
    self_hash: Vec<[u8; 32]>,
    merkle: Vec<[u8; 32]>,
    deps: Vec<Vec<usize>>,
    raw_deps: Vec<Vec<u32>>,
    lit_flags: Vec<u8>,
    bounds: Vec<DeclRefBounds>,
    owner_by_hash: HashMap<[u8; 32], usize>,
    nat_owner: Option<usize>,
    str_owners: Vec<usize>,
    eq_owner: Option<usize>,
    quot_owner: Option<usize>,
    bool_owner: Option<usize>,
    has_duplicate_decl: bool,
}

#[allow(clippy::too_many_arguments)]
fn hash_expr_dag(
    buf: &mut Vec<u8>,
    ctx: &mut Context,
    view: &IrView<'_>,
    exprs_bytes: Option<&[u8]>,
    name_hashes: &[[u8; 32]],
    level_hashes: &[[u8; 32]],
    seen: &mut SeenTable,
    next_expr_id: &mut u32,
    estack: &mut Vec<(u32, bool)>,
    raw_deps: &mut Vec<u32>,
    lit_flags: &mut u8,
    bounds: &mut DeclRefBounds,
    root: u32,
) {
    estack.clear();
    estack.push((root, false));
    while let Some((idx, expanded)) = estack.pop() {
        if let Some(id) = seen.get(idx) {
            if !expanded {
                buf.push(0xFE);
                buf.extend_from_slice(&id.to_le_bytes());
            }
            continue;
        }
        if !expanded {
            bounds.track_expr(idx);
            estack.push((idx, true));
            match view.expr(idx).unwrap() {
                ExprRef::BVar(_)
                | ExprRef::Sort(_)
                | ExprRef::Const { .. }
                | ExprRef::LitNat(_)
                | ExprRef::LitStr(_) => {}
                ExprRef::App { fn_expr, arg_expr } => {
                    estack.push((arg_expr, false));
                    estack.push((fn_expr, false));
                }
                ExprRef::Lam { ty, body, .. } | ExprRef::Forall { ty, body, .. } => {
                    estack.push((body, false));
                    estack.push((ty, false));
                }
                ExprRef::Let { ty, val, body, .. } => {
                    estack.push((body, false));
                    estack.push((val, false));
                    estack.push((ty, false));
                }
                ExprRef::Proj { struct_expr, .. } => {
                    estack.push((struct_expr, false));
                }
            }
        } else {
            let id = *next_expr_id;
            *next_expr_id += 1;
            seen.insert(idx, id);
            match view.expr(idx).unwrap() {
                ExprRef::BVar(b) => {
                    buf.push(0);
                    buf.extend_from_slice(&b.to_le_bytes());
                }
                ExprRef::Sort(l) => {
                    bounds.track_level(l);
                    buf.push(1);
                    buf.extend_from_slice(&level_hashes[l as usize]);
                }
                ExprRef::Const {
                    name,
                    levels_start,
                    levels_len,
                } => {
                    bounds.track_name(name);
                    bounds.track_ll(levels_start + levels_len);
                    raw_deps.push(name);
                    buf.push(2);
                    buf.extend_from_slice(&name_hashes[name as usize]);
                    buf.extend_from_slice(&levels_len.to_le_bytes());
                    for l in view.level_list_iter(levels_start, levels_len) {
                        bounds.track_level(l);
                        buf.extend_from_slice(&level_hashes[l as usize]);
                    }
                }
                ExprRef::App { .. } => buf.push(3),
                ExprRef::Lam { bi, name, .. } => {
                    bounds.track_name(name);
                    buf.extend_from_slice(&[4, bi as u8]);
                }
                ExprRef::Forall { bi, name, .. } => {
                    bounds.track_name(name);
                    buf.extend_from_slice(&[5, bi as u8]);
                }
                ExprRef::Let { non_dep, name, .. } => {
                    bounds.track_name(name);
                    buf.extend_from_slice(&[6, u8::from(non_dep)]);
                }
                ExprRef::Proj {
                    type_name,
                    field_idx,
                    ..
                } => {
                    bounds.track_name(type_name);
                    raw_deps.push(type_name);
                    buf.push(7);
                    buf.extend_from_slice(&name_hashes[type_name as usize]);
                    buf.extend_from_slice(&field_idx.to_le_bytes());
                }
                ExprRef::LitNat(s) => {
                    *lit_flags |= 1;
                    buf.push(8);
                    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
                    buf.extend_from_slice(s.as_bytes());
                    if let Some(eb) = exprs_bytes {
                        let base = (idx as usize) * 24;
                        let off = u32::from_le_bytes(eb[base + 8..base + 12].try_into().unwrap());
                        let len = u32::from_le_bytes(eb[base + 12..base + 16].try_into().unwrap());
                        bounds.track_str_end(off.saturating_add(len));
                    } else {
                        bounds.track_str_end(u32::MAX);
                    }
                }
                ExprRef::LitStr(s) => {
                    *lit_flags |= 2;
                    buf.push(9);
                    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
                    buf.extend_from_slice(s.as_bytes());
                    if let Some(eb) = exprs_bytes {
                        let base = (idx as usize) * 24;
                        let off = u32::from_le_bytes(eb[base + 8..base + 12].try_into().unwrap());
                        let len = u32::from_le_bytes(eb[base + 12..base + 16].try_into().unwrap());
                        bounds.track_str_end(off.saturating_add(len));
                    } else {
                        bounds.track_str_end(u32::MAX);
                    }
                }
            }
            if buf.len() >= 16_384 {
                ctx.update(buf);
                buf.clear();
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn hash_one_decl(
    view: &IrView<'_>,
    exprs_bytes: Option<&[u8]>,
    name_hashes: &[[u8; 32]],
    level_hashes: &[[u8; 32]],
    exe_sha: &[u8; 32],
    compat_lean4: bool,
    budget: u32,
    memo_pow2: u32,
    idx: u32,
    seen: &mut SeenTable,
    estack: &mut Vec<(u32, bool)>,
    buf: &mut Vec<u8>,
) -> ([u8; 32], Vec<u32>, u8, DeclRefBounds) {
    let mut ctx = Context::new(&SHA256);
    seen.reset();
    buf.clear();
    buf.extend_from_slice(SCHEMA_TAG);
    buf.extend_from_slice(exe_sha);
    buf.push(u8::from(compat_lean4));
    buf.extend_from_slice(&0u32.to_le_bytes()); // rule flags
    buf.extend_from_slice(&budget.to_le_bytes());
    buf.extend_from_slice(&memo_pow2.to_le_bytes());
    let mut raw_deps = Vec::new();
    let mut lit_flags = 0u8;
    let mut next_expr_id = 0u32;
    let mut bounds = DeclRefBounds::default();

    let push_lps = |buf: &mut Vec<u8>, bounds: &mut DeclRefBounds, start: u32, len: u32| {
        bounds.track_nl(start + len);
        buf.extend_from_slice(&len.to_le_bytes());
        for lp in view.name_list_iter(start, len) {
            bounds.track_name(lp);
            buf.extend_from_slice(&name_hashes[lp as usize]);
        }
    };

    match view.decl(idx).unwrap() {
        DeclRef::Axiom {
            is_unsafe,
            name,
            lparams_start,
            lparams_len,
            ty,
        } => {
            bounds.track_name(name);
            buf.extend_from_slice(&[10, u8::from(is_unsafe)]);
            buf.extend_from_slice(&name_hashes[name as usize]);
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            if view.name_matches_path(name, &["Quot", "sound"]) {
                lit_flags |= 8;
            }
            hash_expr_dag(
                buf,
                &mut ctx,
                view,
                exprs_bytes,
                name_hashes,
                level_hashes,
                seen,
                &mut next_expr_id,
                estack,
                &mut raw_deps,
                &mut lit_flags,
                &mut bounds,
                ty,
            );
        }
        DeclRef::Def {
            safety,
            hints,
            name,
            lparams_start,
            lparams_len,
            ty,
            val,
        } => {
            bounds.track_name(name);
            let (hk, hh) = (hints.kind_u32(), hints.height_u32());
            buf.extend_from_slice(&[11, safety as u8]);
            buf.extend_from_slice(&hk.to_le_bytes());
            buf.extend_from_slice(&hh.to_le_bytes());
            buf.extend_from_slice(&name_hashes[name as usize]);
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            if view.name_matches_path(name, &["Nat", "beq"])
                || view.name_matches_path(name, &["Nat", "ble"])
            {
                lit_flags |= 16;
            }
            for e in [ty, val] {
                hash_expr_dag(
                    buf,
                    &mut ctx,
                    view,
                    exprs_bytes,
                    name_hashes,
                    level_hashes,
                    seen,
                    &mut next_expr_id,
                    estack,
                    &mut raw_deps,
                    &mut lit_flags,
                    &mut bounds,
                    e,
                );
            }
        }
        DeclRef::Thm {
            name,
            lparams_start,
            lparams_len,
            ty,
            val,
        } => {
            bounds.track_name(name);
            buf.push(12);
            buf.extend_from_slice(&name_hashes[name as usize]);
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            for e in [ty, val] {
                hash_expr_dag(
                    buf,
                    &mut ctx,
                    view,
                    exprs_bytes,
                    name_hashes,
                    level_hashes,
                    seen,
                    &mut next_expr_id,
                    estack,
                    &mut raw_deps,
                    &mut lit_flags,
                    &mut bounds,
                    e,
                );
            }
        }
        DeclRef::Opaque {
            is_unsafe,
            name,
            lparams_start,
            lparams_len,
            ty,
            val,
        } => {
            bounds.track_name(name);
            buf.extend_from_slice(&[13, u8::from(is_unsafe)]);
            buf.extend_from_slice(&name_hashes[name as usize]);
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            for e in [ty, val] {
                hash_expr_dag(
                    buf,
                    &mut ctx,
                    view,
                    exprs_bytes,
                    name_hashes,
                    level_hashes,
                    seen,
                    &mut next_expr_id,
                    estack,
                    &mut raw_deps,
                    &mut lit_flags,
                    &mut bounds,
                    e,
                );
            }
        }
        DeclRef::Quot => {
            buf.push(14);
            lit_flags |= 4;
        }
        DeclRef::Induct {
            is_unsafe,
            lparams_start,
            lparams_len,
            num_params,
            ind_type_start,
            ind_type_len,
        } => {
            bounds.max_it_end = bounds.max_it_end.max(ind_type_start + ind_type_len);
            buf.extend_from_slice(&[15, u8::from(is_unsafe)]);
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            buf.extend_from_slice(&num_params.to_le_bytes());
            buf.extend_from_slice(&ind_type_len.to_le_bytes());
            for t in 0..ind_type_len {
                let it = view.ind_type(ind_type_start + t).unwrap();
                bounds.track_name(it.name);
                bounds.max_ic_end = bounds.max_ic_end.max(it.ctor_start + it.ctor_len);
                buf.extend_from_slice(&name_hashes[it.name as usize]);
                hash_expr_dag(
                    buf,
                    &mut ctx,
                    view,
                    exprs_bytes,
                    name_hashes,
                    level_hashes,
                    seen,
                    &mut next_expr_id,
                    estack,
                    &mut raw_deps,
                    &mut lit_flags,
                    &mut bounds,
                    it.ty,
                );
                buf.extend_from_slice(&it.ctor_len.to_le_bytes());
                for c in 0..it.ctor_len {
                    let ctor = view.ind_ctor(it.ctor_start + c).unwrap();
                    bounds.track_name(ctor.name);
                    buf.extend_from_slice(&name_hashes[ctor.name as usize]);
                    hash_expr_dag(
                        buf,
                        &mut ctx,
                        view,
                        exprs_bytes,
                        name_hashes,
                        level_hashes,
                        seen,
                        &mut next_expr_id,
                        estack,
                        &mut raw_deps,
                        &mut lit_flags,
                        &mut bounds,
                        ctor.ty,
                    );
                }
            }
        }
        DeclRef::MutualDef {
            mut_def_start,
            mut_def_len,
        } => {
            bounds.max_md_end = bounds.max_md_end.max(mut_def_start + mut_def_len);
            buf.push(16);
            buf.extend_from_slice(&mut_def_len.to_le_bytes());
            for m in 0..mut_def_len {
                let md = view.mut_def(mut_def_start + m).unwrap();
                bounds.track_name(md.name);
                let (hk, hh) = (md.hints.kind_u32(), md.hints.height_u32());
                buf.push(md.safety as u8);
                buf.extend_from_slice(&hk.to_le_bytes());
                buf.extend_from_slice(&hh.to_le_bytes());
                buf.extend_from_slice(&name_hashes[md.name as usize]);
                push_lps(buf, &mut bounds, md.lparams_start, md.lparams_len);
                for e in [md.ty, md.val] {
                    hash_expr_dag(
                        buf,
                        &mut ctx,
                        view,
                        exprs_bytes,
                        name_hashes,
                        level_hashes,
                        seen,
                        &mut next_expr_id,
                        estack,
                        &mut raw_deps,
                        &mut lit_flags,
                        &mut bounds,
                        e,
                    );
                }
            }
        }
    }
    if !buf.is_empty() {
        ctx.update(buf);
    }
    let self_hash: [u8; 32] = ctx.finish().as_ref().try_into().unwrap();
    (self_hash, raw_deps, lit_flags, bounds)
}

#[allow(clippy::too_many_arguments)]
fn compute_decl_hashes(
    view: &IrView<'_>,
    raw_bin: Option<&[u8]>,
    cur_off: Option<&SectionOffsets>,
    name_hashes: &[[u8; 32]],
    level_hashes: &[[u8; 32]],
    exe_sha: &[u8; 32],
    args: &Args<'_>,
    delta: Option<(&PrevModuleState, &CommonPrefixes)>,
) -> (DeclPlan, usize) {
    let n_decls = view.n_decls() as usize;
    let n_exprs = view.n_exprs() as usize;
    let compat_lean4 = args.compat.is_lean4();
    let budget = args.budget;
    let memo_pow2 = args.config.memo_pow2;
    let exprs_bytes = match (raw_bin, cur_off) {
        (Some(b), Some(o)) => Some(&b[o.exprs.0..o.exprs.1]),
        _ => None,
    };

    let mut per_decl: Vec<Option<([u8; 32], Vec<u32>, u8, DeclRefBounds)>> =
        (0..n_decls).map(|_| None).collect();
    let mut is_delta_reused = vec![false; n_decls];
    let mut delta_reused = 0usize;
    let mut first_todo = n_decls;
    let mut todo = Vec::new();
    if let Some((prev, cp)) = delta {
        let strings_unchanged = cp.strings as usize == prev.off.strings.1 - prev.off.strings.0;
        let max_d = (cp.decls as usize).min(n_decls).min(prev.bounds.len());
        for i in 0..max_d {
            let b = prev.bounds[i];
            let str_ok = strings_unchanged || b.max_str_end <= cp.strings;
            let mut b_chk = b;
            if str_ok && b.max_str_end == u32::MAX {
                b_chk.max_str_end = 0;
            }
            if str_ok && b_chk.fits(cp) {
                is_delta_reused[i] = true;
                delta_reused += 1;
            } else {
                if first_todo == n_decls {
                    first_todo = i;
                }
                todo.push(i);
            }
        }
        if first_todo == n_decls && max_d < n_decls {
            first_todo = max_d;
        }
        for i in max_d..n_decls {
            todo.push(i);
        }
    } else {
        first_todo = 0;
        todo.extend(0..n_decls);
    }

    let threads = if todo.len() >= 64 && args.jobs > 1 {
        args.jobs.min(4)
    } else {
        1
    };

    if threads == 1 {
        let mut seen = if todo.len() >= 64 {
            SeenTable::dense(n_exprs)
        } else {
            SeenTable::sparse(4096)
        };
        let mut estack = Vec::with_capacity(128);
        let mut buf = Vec::with_capacity(16_384);
        for i in todo {
            per_decl[i] = Some(hash_one_decl(
                view,
                exprs_bytes,
                name_hashes,
                level_hashes,
                exe_sha,
                compat_lean4,
                budget,
                memo_pow2,
                i as u32,
                &mut seen,
                &mut estack,
                &mut buf,
            ));
        }
    } else {
        let chunk = (todo.len() + threads - 1) / threads;
        let parts: Vec<Vec<(usize, ([u8; 32], Vec<u32>, u8, DeclRefBounds))>> = thread::scope(|s| {
            let handles: Vec<_> = todo
                .chunks(chunk)
                .map(|slice| {
                    s.spawn(move || {
                        let mut seen = SeenTable::dense(n_exprs);
                        let mut estack = Vec::with_capacity(128);
                        let mut buf = Vec::with_capacity(16_384);
                        let mut out = Vec::with_capacity(slice.len());
                        for &i in slice {
                            out.push((
                                i,
                                hash_one_decl(
                                    view,
                                    exprs_bytes,
                                    name_hashes,
                                    level_hashes,
                                    exe_sha,
                                    compat_lean4,
                                    budget,
                                    memo_pow2,
                                    i as u32,
                                    &mut seen,
                                    &mut estack,
                                    &mut buf,
                                ),
                            ));
                        }
                        out
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for part in parts {
            for (i, v) in part {
                per_decl[i] = Some(v);
            }
        }
    }

    let mut nat_owner = None;
    let mut str_owners = Vec::new();
    let mut eq_owner = None;
    let mut quot_owner = None;
    let mut bool_owner = None;
    let mut owner_by_hash: HashMap<[u8; 32], usize> = HashMap::with_capacity(n_decls * 2);
    let mut has_duplicate_decl = false;

    let mut self_hash = Vec::with_capacity(n_decls);
    let mut merkle = Vec::with_capacity(n_decls);
    let mut deps = Vec::with_capacity(n_decls);
    let mut raw_deps_out = Vec::with_capacity(n_decls);
    let mut lit_flags_out = Vec::with_capacity(n_decls);
    let mut bounds_out = Vec::with_capacity(n_decls);

    let register = |nm: u32,
                        decl_idx: usize,
                        owner_by_hash: &mut HashMap<[u8; 32], usize>,
                        dup: &mut bool,
                        nat_owner: &mut Option<usize>,
                        str_owners: &mut Vec<usize>,
                        eq_owner: &mut Option<usize>,
                        bool_owner: &mut Option<usize>| {
        if owner_by_hash.insert(name_hashes[nm as usize], decl_idx).is_some() {
            *dup = true;
        }
        if view.name_matches_path(nm, &["Nat"]) {
            *nat_owner = Some(decl_idx);
        } else if view.name_matches_path(nm, &["String"])
            || view.name_matches_path(nm, &["String", "ofList"])
            || view.name_matches_path(nm, &["String", "mk"])
            || view.name_matches_path(nm, &["Char", "ofNat"])
        {
            str_owners.push(decl_idx);
        } else if view.name_matches_path(nm, &["Eq"]) {
            *eq_owner = Some(decl_idx);
        } else if view.name_matches_path(nm, &["Bool"]) {
            *bool_owner = Some(decl_idx);
        }
    };

    for (i, item) in per_decl.into_iter().enumerate() {
        let can_reuse_merkle = delta.is_some() && is_delta_reused[i] && i < first_todo;
        let (sh, raw_deps_i, lit_flags_i, b, dep_vec, mk) = if can_reuse_merkle {
            let (prev, _) = delta.unwrap();
            (
                prev.self_hashes[i],
                prev.raw_deps[i].clone(),
                prev.lit_flags[i],
                prev.bounds[i],
                prev.deps[i].clone(),
                prev.merkle[i],
            )
        } else {
            let (sh, raw_deps_i, lit_flags_i, b) = if is_delta_reused[i] {
                let (prev, _) = delta.unwrap();
                (
                    prev.self_hashes[i],
                    prev.raw_deps[i].clone(),
                    prev.lit_flags[i],
                    prev.bounds[i],
                )
            } else {
                item.unwrap()
            };
            let mut dep_set = BTreeSet::new();
            for &nm in &raw_deps_i {
                if let Some(&owner) = owner_by_hash.get(&name_hashes[nm as usize]) {
                    if owner < i {
                        dep_set.insert(owner);
                    }
                }
            }
            if lit_flags_i & 1 != 0 {
                if let Some(o) = nat_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 2 != 0 {
                for &o in &str_owners {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 4 != 0 {
                if let Some(o) = eq_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 8 != 0 {
                if let Some(o) = quot_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }
            if lit_flags_i & 16 != 0 {
                if let Some(o) = bool_owner {
                    if o < i {
                        dep_set.insert(o);
                    }
                }
            }

            let mut dep_vec: Vec<usize> = dep_set.into_iter().collect();
            let mut dep_hashes: Vec<[u8; 32]> = dep_vec.iter().map(|&j| merkle[j]).collect();
            dep_hashes.sort_unstable();
            let mut ctx = Context::new(&SHA256);
            ctx.update(b"MK");
            ctx.update(&sh);
            ctx.update(&(dep_hashes.len() as u32).to_le_bytes());
            for dh in &dep_hashes {
                ctx.update(dh);
            }
            let mk: [u8; 32] = ctx.finish().as_ref().try_into().unwrap();
            dep_vec.shrink_to_fit();
            (sh, raw_deps_i, lit_flags_i, b, dep_vec, mk)
        };
        self_hash.push(sh);
        merkle.push(mk);
        deps.push(dep_vec);
        raw_deps_out.push(raw_deps_i);
        lit_flags_out.push(lit_flags_i);
        bounds_out.push(b);

        match view.decl(i as u32).unwrap() {
            DeclRef::Axiom { name, .. }
            | DeclRef::Def { name, .. }
            | DeclRef::Thm { name, .. }
            | DeclRef::Opaque { name, .. } => {
                register(
                    name,
                    i,
                    &mut owner_by_hash,
                    &mut has_duplicate_decl,
                    &mut nat_owner,
                    &mut str_owners,
                    &mut eq_owner,
                    &mut bool_owner,
                );
            }
            DeclRef::Quot => {
                quot_owner = Some(i);
                // Seed from `name_hashes[0]` (Anon = sha256(&[0])), NOT [0u8; 32]!
                for path in [&["Quot"][..], &["Quot", "mk"], &["Quot", "lift"], &["Quot", "ind"]] {
                    let mut cur = name_hashes[0];
                    let mut buf = Vec::with_capacity(64);
                    for seg in path {
                        buf.clear();
                        buf.push(1u8);
                        buf.extend_from_slice(&cur);
                        buf.extend_from_slice(&(seg.len() as u32).to_le_bytes());
                        buf.extend_from_slice(seg.as_bytes());
                        cur = sha256_bytes(&buf);
                    }
                    if owner_by_hash.insert(cur, i).is_some() {
                        has_duplicate_decl = true;
                    }
                }
            }
            DeclRef::Induct {
                ind_type_start,
                ind_type_len,
                ..
            } => {
                let mut buf = Vec::with_capacity(64);
                for t in 0..ind_type_len {
                    let it = view.ind_type(ind_type_start + t).unwrap();
                    register(
                        it.name,
                        i,
                        &mut owner_by_hash,
                        &mut has_duplicate_decl,
                        &mut nat_owner,
                        &mut str_owners,
                        &mut eq_owner,
                        &mut bool_owner,
                    );
                    for c in 0..it.ctor_len {
                        let ctor = view.ind_ctor(it.ctor_start + c).unwrap();
                        register(
                            ctor.name,
                            i,
                            &mut owner_by_hash,
                            &mut has_duplicate_decl,
                            &mut nat_owner,
                            &mut str_owners,
                            &mut eq_owner,
                            &mut bool_owner,
                        );
                    }
                    buf.clear();
                    buf.push(1u8);
                    buf.extend_from_slice(&name_hashes[it.name as usize]);
                    buf.extend_from_slice(&3u32.to_le_bytes());
                    buf.extend_from_slice(b"rec");
                    let rec_h = sha256_bytes(&buf);
                    owner_by_hash.entry(rec_h).or_insert(i);
                }
            }
            DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            } => {
                for m in 0..mut_def_len {
                    let md = view.mut_def(mut_def_start + m).unwrap();
                    register(
                        md.name,
                        i,
                        &mut owner_by_hash,
                        &mut has_duplicate_decl,
                        &mut nat_owner,
                        &mut str_owners,
                        &mut eq_owner,
                        &mut bool_owner,
                    );
                }
            }
        }
    }

    (
        DeclPlan {
            self_hash,
            merkle,
            deps,
            raw_deps: raw_deps_out,
            lit_flags: lit_flags_out,
            bounds: bounds_out,
            owner_by_hash,
            nat_owner,
            str_owners,
            eq_owner,
            quot_owner,
            bool_owner,
            has_duplicate_decl,
        },
        delta_reused,
    )
}

enum IdMap {
    Dense(Vec<u32>),
    Sparse(U32Map<u32>),
}

impl IdMap {
    #[inline]
    fn get(&self, k: u32) -> u32 {
        match self {
            Self::Dense(v) => v[k as usize],
            Self::Sparse(m) => m.get(&k).copied().unwrap_or(u32::MAX),
        }
    }
    #[inline]
    fn set(&mut self, k: u32, val: u32) {
        match self {
            Self::Dense(v) => v[k as usize] = val,
            Self::Sparse(m) => {
                m.insert(k, val);
            }
        }
    }
}

/// Build a minimal dependency-closed `.lkir` slice for `in_cone`.
fn build_minimal_slice(
    view: &IrView<'_>,
    in_cone: &[bool],
    is_hit: &[bool],
    cone_decls: usize,
) -> Vec<u8> {
    struct SliceBuilder<'a> {
        view: &'a IrView<'a>,
        name_map: IdMap,
        level_map: IdMap,
        expr_map: IdMap,
        str_bytes: Vec<u8>,
        str_intern: HashMap<&'a [u8], (u32, u32)>,
        names: Vec<(u8, u32, u64, u32)>,
        levels: Vec<(u8, u32, u32)>,
        level_lists: Vec<u32>,
        name_lists: Vec<u32>,
        exprs: Vec<(u8, u32, u32, u32, u32, u32)>,
        ind_ctors: Vec<(u32, u32)>,
        ind_types: Vec<(u32, u32, u32, u32)>,
        mut_defs: Vec<(u32, u32, u32, u32, u32, u32, u32, u8)>,
        decls: Vec<(u8, u32, u32, u32, u32, u32, u32, u32)>,
    }

    impl<'a> SliceBuilder<'a> {
        fn new(view: &'a IrView<'a>, sparse: bool) -> Self {
            let (mut nm, mut lm, em) = if sparse {
                (
                    IdMap::Sparse(U32Map::default()),
                    IdMap::Sparse(U32Map::default()),
                    IdMap::Sparse(U32Map::default()),
                )
            } else {
                (
                    IdMap::Dense(vec![u32::MAX; view.n_names() as usize]),
                    IdMap::Dense(vec![u32::MAX; view.n_levels() as usize]),
                    IdMap::Dense(vec![u32::MAX; view.n_exprs() as usize]),
                )
            };
            nm.set(0, 0);
            lm.set(0, 0);
            Self {
                view,
                name_map: nm,
                level_map: lm,
                expr_map: em,
                str_bytes: Vec::new(),
                str_intern: HashMap::new(),
                names: vec![(0, 0, 0, 0)],
                levels: vec![(0, 0, 0)],
                level_lists: Vec::new(),
                name_lists: Vec::new(),
                exprs: Vec::new(),
                ind_ctors: Vec::new(),
                ind_types: Vec::new(),
                mut_defs: Vec::new(),
                decls: Vec::new(),
            }
        }

        fn intern_str(&mut self, s: &'a str) -> (u32, u32) {
            let b = s.as_bytes();
            if let Some(&p) = self.str_intern.get(b) {
                return p;
            }
            let off = self.str_bytes.len() as u32;
            let len = b.len() as u32;
            self.str_bytes.extend_from_slice(b);
            self.str_intern.insert(b, (off, len));
            (off, len)
        }

        fn map_name(&mut self, root: u32) -> u32 {
            let hit = self.name_map.get(root);
            if hit != u32::MAX {
                return hit;
            }
            let mut chain = Vec::new();
            let mut cur = root;
            while self.name_map.get(cur) == u32::MAX {
                chain.push(cur);
                cur = match self.view.name(cur).unwrap() {
                    NameRef::Anon => 0,
                    NameRef::Str { parent, .. } | NameRef::Num { parent, .. } => parent,
                };
            }
            for idx in chain.into_iter().rev() {
                let id = self.names.len() as u32;
                match self.view.name(idx).unwrap() {
                    NameRef::Anon => self.names.push((0, 0, 0, 0)),
                    NameRef::Str { parent, seg } => {
                        let p = self.name_map.get(parent);
                        let (off, len) = self.intern_str(seg);
                        self.names.push((1, p, off as u64, len));
                    }
                    NameRef::Num { parent, num } => {
                        let p = self.name_map.get(parent);
                        self.names.push((2, p, num, 0));
                    }
                }
                self.name_map.set(idx, id);
            }
            self.name_map.get(root)
        }

        fn map_level(&mut self, root: u32) -> u32 {
            let hit = self.level_map.get(root);
            if hit != u32::MAX {
                return hit;
            }
            let mut stack = vec![(root, false)];
            while let Some((idx, expanded)) = stack.pop() {
                if self.level_map.get(idx) != u32::MAX {
                    continue;
                }
                if !expanded {
                    stack.push((idx, true));
                    match self.view.level(idx).unwrap() {
                        LevelRef::Zero | LevelRef::Param(_) => {}
                        LevelRef::Succ(a) => {
                            if self.level_map.get(a) == u32::MAX {
                                stack.push((a, false));
                            }
                        }
                        LevelRef::Max(a, b) | LevelRef::IMax(a, b) => {
                            if self.level_map.get(b) == u32::MAX {
                                stack.push((b, false));
                            }
                            if self.level_map.get(a) == u32::MAX {
                                stack.push((a, false));
                            }
                        }
                    }
                } else {
                    let id = self.levels.len() as u32;
                    match self.view.level(idx).unwrap() {
                        LevelRef::Zero => self.levels.push((0, 0, 0)),
                        LevelRef::Succ(a) => self.levels.push((1, self.level_map.get(a), 0)),
                        LevelRef::Max(a, b) => {
                            self.levels
                                .push((2, self.level_map.get(a), self.level_map.get(b)));
                        }
                        LevelRef::IMax(a, b) => {
                            self.levels
                                .push((3, self.level_map.get(a), self.level_map.get(b)));
                        }
                        LevelRef::Param(n) => {
                            let mn = self.map_name(n);
                            self.levels.push((4, mn, 0));
                        }
                    }
                    self.level_map.set(idx, id);
                }
            }
            self.level_map.get(root)
        }

        fn map_expr(&mut self, root: u32) -> u32 {
            let hit = self.expr_map.get(root);
            if hit != u32::MAX {
                return hit;
            }
            let mut stack = vec![(root, false)];
            while let Some((idx, expanded)) = stack.pop() {
                if self.expr_map.get(idx) != u32::MAX {
                    continue;
                }
                if !expanded {
                    stack.push((idx, true));
                    match self.view.expr(idx).unwrap() {
                        ExprRef::BVar(_)
                        | ExprRef::Sort(_)
                        | ExprRef::Const { .. }
                        | ExprRef::LitNat(_)
                        | ExprRef::LitStr(_) => {}
                        ExprRef::App { fn_expr, arg_expr } => {
                            if self.expr_map.get(arg_expr) == u32::MAX {
                                stack.push((arg_expr, false));
                            }
                            if self.expr_map.get(fn_expr) == u32::MAX {
                                stack.push((fn_expr, false));
                            }
                        }
                        ExprRef::Lam { ty, body, .. } | ExprRef::Forall { ty, body, .. } => {
                            if self.expr_map.get(body) == u32::MAX {
                                stack.push((body, false));
                            }
                            if self.expr_map.get(ty) == u32::MAX {
                                stack.push((ty, false));
                            }
                        }
                        ExprRef::Let { ty, val, body, .. } => {
                            if self.expr_map.get(body) == u32::MAX {
                                stack.push((body, false));
                            }
                            if self.expr_map.get(val) == u32::MAX {
                                stack.push((val, false));
                            }
                            if self.expr_map.get(ty) == u32::MAX {
                                stack.push((ty, false));
                            }
                        }
                        ExprRef::Proj { struct_expr, .. } => {
                            if self.expr_map.get(struct_expr) == u32::MAX {
                                stack.push((struct_expr, false));
                            }
                        }
                    }
                } else {
                    let id = self.exprs.len() as u32;
                    match self.view.expr(idx).unwrap() {
                        ExprRef::BVar(b) => self.exprs.push((0, b, 0, 0, 0, 0)),
                        ExprRef::Sort(l) => {
                            let ml = self.map_level(l);
                            self.exprs.push((1, ml, 0, 0, 0, 0));
                        }
                        ExprRef::Const {
                            name,
                            levels_start,
                            levels_len,
                        } => {
                            let mn = self.map_name(name);
                            let ls_start = self.level_lists.len() as u32;
                            for l in self.view.level_list_iter(levels_start, levels_len) {
                                let ml = self.map_level(l);
                                self.level_lists.push(ml);
                            }
                            self.exprs.push((2, mn, ls_start, levels_len, 0, 0));
                        }
                        ExprRef::App { fn_expr, arg_expr } => {
                            self.exprs.push((
                                3,
                                self.expr_map.get(fn_expr),
                                self.expr_map.get(arg_expr),
                                0,
                                0,
                                0,
                            ));
                        }
                        ExprRef::Lam { bi, name, ty, body } => {
                            let mn = self.map_name(name);
                            self.exprs.push((
                                4,
                                bi as u32,
                                mn,
                                self.expr_map.get(ty),
                                self.expr_map.get(body),
                                0,
                            ));
                        }
                        ExprRef::Forall { bi, name, ty, body } => {
                            let mn = self.map_name(name);
                            self.exprs.push((
                                5,
                                bi as u32,
                                mn,
                                self.expr_map.get(ty),
                                self.expr_map.get(body),
                                0,
                            ));
                        }
                        ExprRef::Let {
                            non_dep,
                            name,
                            ty,
                            val,
                            body,
                        } => {
                            let mn = self.map_name(name);
                            self.exprs.push((
                                6,
                                u32::from(non_dep),
                                mn,
                                self.expr_map.get(ty),
                                self.expr_map.get(val),
                                self.expr_map.get(body),
                            ));
                        }
                        ExprRef::Proj {
                            type_name,
                            field_idx,
                            struct_expr,
                        } => {
                            let mn = self.map_name(type_name);
                            self.exprs.push((
                                7,
                                mn,
                                field_idx,
                                self.expr_map.get(struct_expr),
                                0,
                                0,
                            ));
                        }
                        ExprRef::LitNat(s) => {
                            let (off, len) = self.intern_str(s);
                            self.exprs.push((8, off, len, 0, 0, 0));
                        }
                        ExprRef::LitStr(s) => {
                            let (off, len) = self.intern_str(s);
                            self.exprs.push((9, off, len, 0, 0, 0));
                        }
                    }
                    self.expr_map.set(idx, id);
                }
            }
            self.expr_map.get(root)
        }

        fn map_name_list(&mut self, start: u32, len: u32) -> (u32, u32) {
            let out_start = self.name_lists.len() as u32;
            for n in self.view.name_list_iter(start, len) {
                let mn = self.map_name(n);
                self.name_lists.push(mn);
            }
            (out_start, len)
        }
    }

    let sparse = cone_decls * 4 < (view.n_decls() as usize);
    let mut b = SliceBuilder::new(view, sparse);
    for i in 0..view.n_decls() as usize {
        if !in_cone[i] {
            continue;
        }
        let d = view.decl(i as u32).unwrap();
        let downgrade = is_hit[i]
            && matches!(
                d,
                DeclRef::Thm { .. } | DeclRef::Opaque { is_unsafe: false, .. }
            );
        match d {
            DeclRef::Axiom {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                b.decls.push((0, u32::from(is_unsafe), mn, lps, lpl, mty, 0, 0));
            }
            DeclRef::Thm {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                if downgrade {
                    b.decls.push((0, 0, mn, lps, lpl, mty, 0, 0));
                } else {
                    let mval = b.map_expr(val);
                    b.decls.push((2, 0, mn, lps, lpl, mty, mval, 0));
                }
            }
            DeclRef::Opaque {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                if downgrade {
                    b.decls.push((0, 0, mn, lps, lpl, mty, 0, 0));
                } else {
                    let mval = b.map_expr(val);
                    b.decls.push((3, u32::from(is_unsafe), mn, lps, lpl, mty, mval, 0));
                }
            }
            DeclRef::Def {
                safety,
                hints,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                let mval = b.map_expr(val);
                let (hk, hh) = (hints.kind_u32(), hints.height_u32());
                b.decls
                    .push((1, (safety as u32) | (hk << 8), mn, lps, lpl, mty, mval, hh));
            }
            DeclRef::Quot => {
                b.decls.push((4, 0, 0, 0, 0, 0, 0, 0));
            }
            DeclRef::Induct {
                is_unsafe,
                lparams_start,
                lparams_len,
                num_params,
                ind_type_start,
                ind_type_len,
            } => {
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mut new_types = Vec::with_capacity(ind_type_len as usize);
                for t in 0..ind_type_len {
                    let it = view.ind_type(ind_type_start + t).unwrap();
                    let tname = b.map_name(it.name);
                    let tty = b.map_expr(it.ty);
                    let c_start = b.ind_ctors.len() as u32;
                    for c in 0..it.ctor_len {
                        let ctor = view.ind_ctor(it.ctor_start + c).unwrap();
                        let cname = b.map_name(ctor.name);
                        let cty = b.map_expr(ctor.ty);
                        b.ind_ctors.push((cname, cty));
                    }
                    new_types.push((tname, tty, c_start, it.ctor_len));
                }
                let t_start = b.ind_types.len() as u32;
                b.ind_types.extend(new_types);
                b.decls.push((
                    5,
                    u32::from(is_unsafe),
                    lps,
                    lpl,
                    num_params,
                    t_start,
                    ind_type_len,
                    0,
                ));
            }
            DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            } => {
                let m_start = b.mut_defs.len() as u32;
                for m in 0..mut_def_len {
                    let md = view.mut_def(mut_def_start + m).unwrap();
                    let mn = b.map_name(md.name);
                    let (lps, lpl) = b.map_name_list(md.lparams_start, md.lparams_len);
                    let mty = b.map_expr(md.ty);
                    let mval = b.map_expr(md.val);
                    let (hk, hh) = (md.hints.kind_u32(), md.hints.height_u32());
                    b.mut_defs
                        .push((mn, lps, lpl, mty, mval, hk, hh, md.safety as u8));
                }
                b.decls.push((6, m_start, mut_def_len, 0, 0, 0, 0, 0));
            }
        }
    }

    let hdr = IrHeader {
        version: IR_VERSION,
        flags: 0,
        n_strings_bytes: b.str_bytes.len() as u32,
        n_names: b.names.len() as u32,
        n_levels: b.levels.len() as u32,
        n_level_lists: b.level_lists.len() as u32,
        n_name_lists: b.name_lists.len() as u32,
        n_exprs: b.exprs.len() as u32,
        n_ind_ctors: b.ind_ctors.len() as u32,
        n_ind_types: b.ind_types.len() as u32,
        n_mut_defs: b.mut_defs.len() as u32,
        n_decls: b.decls.len() as u32,
    };
    let total = hdr.total_bytes().expect("slice fits in memory");
    let mut out = vec![0u8; total];
    let mut w = BufWriter::new(&mut out);
    w.write_header(&hdr).unwrap();
    w.write_bytes(&b.str_bytes).unwrap();
    for (tag, parent, off_or_num, len) in b.names {
        match tag {
            0 => w.write_name_anon().unwrap(),
            1 => w.write_name_str(parent, off_or_num as u32, len).unwrap(),
            _ => w.write_name_num(parent, off_or_num).unwrap(),
        }
    }
    for (tag, a, c) in b.levels {
        match tag {
            0 => w.write_level_zero().unwrap(),
            1 => w.write_level_succ(a).unwrap(),
            2 => w.write_level_max(a, c).unwrap(),
            3 => w.write_level_imax(a, c).unwrap(),
            _ => w.write_level_param(a).unwrap(),
        }
    }
    w.write_u32s(&b.level_lists).unwrap();
    w.write_u32s(&b.name_lists).unwrap();
    for (tag, a0, a1, a2, a3, a4) in b.exprs {
        match tag {
            0 => w.write_expr_bvar(a0).unwrap(),
            1 => w.write_expr_sort(a0).unwrap(),
            2 => w.write_expr_const(a0, a1, a2).unwrap(),
            3 => w.write_expr_app(a0, a1).unwrap(),
            4 => w
                .write_expr_lam(
                    lamb_kernel_core::ir::BinderInfo::from_u32(a0).unwrap(),
                    a1,
                    a2,
                    a3,
                )
                .unwrap(),
            5 => w
                .write_expr_forall(
                    lamb_kernel_core::ir::BinderInfo::from_u32(a0).unwrap(),
                    a1,
                    a2,
                    a3,
                )
                .unwrap(),
            6 => w.write_expr_let(a0 != 0, a1, a2, a3, a4).unwrap(),
            7 => w.write_expr_proj(a0, a1, a2).unwrap(),
            8 => w.write_expr_lit_nat(a0, a1).unwrap(),
            _ => w.write_expr_lit_str(a0, a1).unwrap(),
        }
    }
    for (name, ty) in b.ind_ctors {
        w.write_ind_ctor(name, ty).unwrap();
    }
    for (name, ty, cs, cl) in b.ind_types {
        w.write_ind_type(name, ty, cs, cl).unwrap();
    }
    for (name, lps, lpl, ty, val, hk, hh, safety) in b.mut_defs {
        let hints = lamb_kernel_core::ir::RedHints::from_parts(hk, hh).unwrap();
        let sf = match safety {
            0 => DeclSafety::Safe,
            1 => DeclSafety::Partial,
            _ => DeclSafety::Unsafe,
        };
        w.write_mut_def(name, lps, lpl, ty, val, hints, sf).unwrap();
    }
    for (tag, a0, a1, a2, a3, a4, a5, a6) in b.decls {
        match tag {
            0 => w.write_decl_axiom(a0 != 0, a1, a2, a3, a4).unwrap(),
            1 => {
                let sf = match a0 & 0xff {
                    0 => DeclSafety::Safe,
                    1 => DeclSafety::Partial,
                    _ => DeclSafety::Unsafe,
                };
                let hints = lamb_kernel_core::ir::RedHints::from_parts(a0 >> 8, a6).unwrap();
                w.write_decl_def(sf, hints, a1, a2, a3, a4, a5).unwrap();
            }
            2 => w.write_decl_thm(a1, a2, a3, a4, a5).unwrap(),
            3 => w.write_decl_opaque(a0 != 0, a1, a2, a3, a4, a5).unwrap(),
            4 => w.write_decl_quot().unwrap(),
            5 => w.write_decl_induct(a0 != 0, a1, a2, a3, a4, a5).unwrap(),
            _ => w.write_decl_mutual_def(a0, a1).unwrap(),
        }
    }
    out
}

#[allow(dead_code)]
fn _unused_path(_: &Path) {}

fn decl_is_sorry_axiom_src(src: IrSrc<'_>, idx: u32) -> bool {
    matches!(src.decl(idx), Some(DeclRef::Axiom { name, .. }) if src.name_matches_path(name, &["sorryAx"]))
}

#[allow(clippy::too_many_arguments)]
fn hash_expr_dag_src(
    buf: &mut Vec<u8>,
    ctx: &mut Context,
    src: IrSrc<'_>,
    overlay: Option<&SectionOverlay<'_>>,
    name_hash_at: &impl Fn(u32) -> [u8; 32],
    level_hash_at: &impl Fn(u32) -> [u8; 32],
    seen: &mut SeenTable,
    next_expr_id: &mut u32,
    estack: &mut Vec<(u32, bool)>,
    raw_deps: &mut Vec<u32>,
    lit_flags: &mut u8,
    bounds: &mut DeclRefBounds,
    root: u32,
) {
    estack.clear();
    estack.push((root, false));
    while let Some((idx, expanded)) = estack.pop() {
        if let Some(id) = seen.get(idx) {
            if !expanded {
                buf.push(0xFE);
                buf.extend_from_slice(&id.to_le_bytes());
            }
            continue;
        }
        if !expanded {
            bounds.track_expr(idx);
            estack.push((idx, true));
            match src.expr(idx).unwrap() {
                ExprRef::BVar(_)
                | ExprRef::Sort(_)
                | ExprRef::Const { .. }
                | ExprRef::LitNat(_)
                | ExprRef::LitStr(_) => {}
                ExprRef::App { fn_expr, arg_expr } => {
                    estack.push((arg_expr, false));
                    estack.push((fn_expr, false));
                }
                ExprRef::Lam { ty, body, .. } | ExprRef::Forall { ty, body, .. } => {
                    estack.push((body, false));
                    estack.push((ty, false));
                }
                ExprRef::Let { ty, val, body, .. } => {
                    estack.push((body, false));
                    estack.push((val, false));
                    estack.push((ty, false));
                }
                ExprRef::Proj { struct_expr, .. } => {
                    estack.push((struct_expr, false));
                }
            }
        } else {
            let id = *next_expr_id;
            *next_expr_id += 1;
            seen.insert(idx, id);
            match src.expr(idx).unwrap() {
                ExprRef::BVar(b) => {
                    buf.push(0);
                    buf.extend_from_slice(&b.to_le_bytes());
                }
                ExprRef::Sort(l) => {
                    bounds.track_level(l);
                    buf.push(1);
                    buf.extend_from_slice(&level_hash_at(l));
                }
                ExprRef::Const {
                    name,
                    levels_start,
                    levels_len,
                } => {
                    bounds.track_name(name);
                    bounds.track_ll(levels_start + levels_len);
                    raw_deps.push(name);
                    buf.push(2);
                    buf.extend_from_slice(&name_hash_at(name));
                    buf.extend_from_slice(&levels_len.to_le_bytes());
                    for j in 0..levels_len {
                        let l = src.level_list_at(levels_start + j).unwrap();
                        bounds.track_level(l);
                        buf.extend_from_slice(&level_hash_at(l));
                    }
                }
                ExprRef::App { .. } => buf.push(3),
                ExprRef::Lam { bi, name, .. } => {
                    bounds.track_name(name);
                    buf.extend_from_slice(&[4, bi as u8]);
                }
                ExprRef::Forall { bi, name, .. } => {
                    bounds.track_name(name);
                    buf.extend_from_slice(&[5, bi as u8]);
                }
                ExprRef::Let { non_dep, name, .. } => {
                    bounds.track_name(name);
                    buf.extend_from_slice(&[6, u8::from(non_dep)]);
                }
                ExprRef::Proj {
                    type_name,
                    field_idx,
                    ..
                } => {
                    bounds.track_name(type_name);
                    raw_deps.push(type_name);
                    buf.push(7);
                    buf.extend_from_slice(&name_hash_at(type_name));
                    buf.extend_from_slice(&field_idx.to_le_bytes());
                }
                ExprRef::LitNat(s) => {
                    *lit_flags |= 1;
                    buf.push(8);
                    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
                    buf.extend_from_slice(s.as_bytes());
                    if let Some(ov) = overlay {
                        bounds.track_str_end(ov.expr_str_end(idx));
                    } else {
                        bounds.track_str_end(u32::MAX);
                    }
                }
                ExprRef::LitStr(s) => {
                    *lit_flags |= 2;
                    buf.push(9);
                    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
                    buf.extend_from_slice(s.as_bytes());
                    if let Some(ov) = overlay {
                        bounds.track_str_end(ov.expr_str_end(idx));
                    } else {
                        bounds.track_str_end(u32::MAX);
                    }
                }
            }
            if buf.len() >= 16_384 {
                ctx.update(buf);
                buf.clear();
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn hash_one_decl_src(
    src: IrSrc<'_>,
    overlay: Option<&SectionOverlay<'_>>,
    name_hash_at: &impl Fn(u32) -> [u8; 32],
    level_hash_at: &impl Fn(u32) -> [u8; 32],
    exe_sha: &[u8; 32],
    compat_lean4: bool,
    budget: u32,
    memo_pow2: u32,
    idx: u32,
    seen: &mut SeenTable,
    estack: &mut Vec<(u32, bool)>,
    buf: &mut Vec<u8>,
) -> ([u8; 32], Vec<u32>, u8, DeclRefBounds) {
    let mut ctx = Context::new(&SHA256);
    seen.reset();
    buf.clear();
    buf.extend_from_slice(SCHEMA_TAG);
    buf.extend_from_slice(exe_sha);
    buf.push(u8::from(compat_lean4));
    buf.extend_from_slice(&0u32.to_le_bytes());
    buf.extend_from_slice(&budget.to_le_bytes());
    buf.extend_from_slice(&memo_pow2.to_le_bytes());
    let mut raw_deps = Vec::new();
    let mut lit_flags = 0u8;
    let mut next_expr_id = 0u32;
    let mut bounds = DeclRefBounds::default();

    let push_lps = |buf: &mut Vec<u8>, bounds: &mut DeclRefBounds, start: u32, len: u32| {
        bounds.track_nl(start + len);
        buf.extend_from_slice(&len.to_le_bytes());
        for j in 0..len {
            let lp = src.name_list_at(start + j).unwrap();
            bounds.track_name(lp);
            buf.extend_from_slice(&name_hash_at(lp));
        }
    };

    match src.decl(idx).unwrap() {
        DeclRef::Axiom {
            is_unsafe,
            name,
            lparams_start,
            lparams_len,
            ty,
        } => {
            bounds.track_name(name);
            buf.extend_from_slice(&[10, u8::from(is_unsafe)]);
            buf.extend_from_slice(&name_hash_at(name));
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            if src.name_matches_path(name, &["Quot", "sound"]) {
                lit_flags |= 8;
            }
            hash_expr_dag_src(
                buf, &mut ctx, src, overlay, name_hash_at, level_hash_at, seen,
                &mut next_expr_id, estack, &mut raw_deps, &mut lit_flags, &mut bounds, ty,
            );
        }
        DeclRef::Def {
            safety,
            hints,
            name,
            lparams_start,
            lparams_len,
            ty,
            val,
        } => {
            bounds.track_name(name);
            let (hk, hh) = (hints.kind_u32(), hints.height_u32());
            buf.extend_from_slice(&[11, safety as u8]);
            buf.extend_from_slice(&hk.to_le_bytes());
            buf.extend_from_slice(&hh.to_le_bytes());
            buf.extend_from_slice(&name_hash_at(name));
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            if src.name_matches_path(name, &["Nat", "beq"])
                || src.name_matches_path(name, &["Nat", "ble"])
            {
                lit_flags |= 16;
            }
            for e in [ty, val] {
                hash_expr_dag_src(
                    buf, &mut ctx, src, overlay, name_hash_at, level_hash_at, seen,
                    &mut next_expr_id, estack, &mut raw_deps, &mut lit_flags, &mut bounds, e,
                );
            }
        }
        DeclRef::Thm {
            name,
            lparams_start,
            lparams_len,
            ty,
            val,
        } => {
            bounds.track_name(name);
            buf.push(12);
            buf.extend_from_slice(&name_hash_at(name));
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            for e in [ty, val] {
                hash_expr_dag_src(
                    buf, &mut ctx, src, overlay, name_hash_at, level_hash_at, seen,
                    &mut next_expr_id, estack, &mut raw_deps, &mut lit_flags, &mut bounds, e,
                );
            }
        }
        DeclRef::Opaque {
            is_unsafe,
            name,
            lparams_start,
            lparams_len,
            ty,
            val,
        } => {
            bounds.track_name(name);
            buf.extend_from_slice(&[13, u8::from(is_unsafe)]);
            buf.extend_from_slice(&name_hash_at(name));
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            for e in [ty, val] {
                hash_expr_dag_src(
                    buf, &mut ctx, src, overlay, name_hash_at, level_hash_at, seen,
                    &mut next_expr_id, estack, &mut raw_deps, &mut lit_flags, &mut bounds, e,
                );
            }
        }
        DeclRef::Quot => {
            buf.push(14);
            lit_flags |= 4;
        }
        DeclRef::Induct {
            is_unsafe,
            lparams_start,
            lparams_len,
            num_params,
            ind_type_start,
            ind_type_len,
        } => {
            bounds.max_it_end = bounds.max_it_end.max(ind_type_start + ind_type_len);
            buf.extend_from_slice(&[15, u8::from(is_unsafe)]);
            push_lps(buf, &mut bounds, lparams_start, lparams_len);
            buf.extend_from_slice(&num_params.to_le_bytes());
            buf.extend_from_slice(&ind_type_len.to_le_bytes());
            for t in 0..ind_type_len {
                let it = src.ind_type(ind_type_start + t).unwrap();
                bounds.track_name(it.name);
                bounds.max_ic_end = bounds.max_ic_end.max(it.ctor_start + it.ctor_len);
                buf.extend_from_slice(&name_hash_at(it.name));
                hash_expr_dag_src(
                    buf, &mut ctx, src, overlay, name_hash_at, level_hash_at, seen,
                    &mut next_expr_id, estack, &mut raw_deps, &mut lit_flags, &mut bounds, it.ty,
                );
                buf.extend_from_slice(&it.ctor_len.to_le_bytes());
                for c in 0..it.ctor_len {
                    let ctor = src.ind_ctor(it.ctor_start + c).unwrap();
                    bounds.track_name(ctor.name);
                    buf.extend_from_slice(&name_hash_at(ctor.name));
                    hash_expr_dag_src(
                        buf, &mut ctx, src, overlay, name_hash_at, level_hash_at, seen,
                        &mut next_expr_id, estack, &mut raw_deps, &mut lit_flags, &mut bounds,
                        ctor.ty,
                    );
                }
            }
        }
        DeclRef::MutualDef {
            mut_def_start,
            mut_def_len,
        } => {
            bounds.max_md_end = bounds.max_md_end.max(mut_def_start + mut_def_len);
            buf.push(16);
            buf.extend_from_slice(&mut_def_len.to_le_bytes());
            for m in 0..mut_def_len {
                let md = src.mut_def(mut_def_start + m).unwrap();
                bounds.track_name(md.name);
                let (hk, hh) = (md.hints.kind_u32(), md.hints.height_u32());
                buf.push(md.safety as u8);
                buf.extend_from_slice(&hk.to_le_bytes());
                buf.extend_from_slice(&hh.to_le_bytes());
                buf.extend_from_slice(&name_hash_at(md.name));
                push_lps(buf, &mut bounds, md.lparams_start, md.lparams_len);
                for e in [md.ty, md.val] {
                    hash_expr_dag_src(
                        buf, &mut ctx, src, overlay, name_hash_at, level_hash_at, seen,
                        &mut next_expr_id, estack, &mut raw_deps, &mut lit_flags, &mut bounds, e,
                    );
                }
            }
        }
    }
    if !buf.is_empty() {
        ctx.update(buf);
    }
    let self_hash: [u8; 32] = ctx.finish().as_ref().try_into().unwrap();
    (self_hash, raw_deps, lit_flags, bounds)
}

fn build_minimal_slice_src<'a>(
    src: IrSrc<'a>,
    in_cone: &[bool],
    is_hit: &[bool],
    cone_decls: usize,
) -> Vec<u8> {
    struct RawSliceBuilder<'a> {
        src: IrSrc<'a>,
        name_map: IdMap,
        level_map: IdMap,
        expr_map: IdMap,
        str_bytes: Vec<u8>,
        str_intern: HashMap<&'a [u8], (u32, u32)>,
        names: Vec<(u8, u32, u64, u32)>,
        levels: Vec<(u8, u32, u32)>,
        level_lists: Vec<u32>,
        name_lists: Vec<u32>,
        exprs: Vec<(u8, u32, u32, u32, u32, u32)>,
        ind_ctors: Vec<(u32, u32)>,
        ind_types: Vec<(u32, u32, u32, u32)>,
        mut_defs: Vec<(u32, u32, u32, u32, u32, u32, u32, u8)>,
        decls: Vec<(u8, u32, u32, u32, u32, u32, u32, u32)>,
    }
    impl<'a> RawSliceBuilder<'a> {
        fn new(src: IrSrc<'a>, sparse: bool) -> Self {
            let (mut nm, mut lm, em) = if sparse {
                (
                    IdMap::Sparse(U32Map::default()),
                    IdMap::Sparse(U32Map::default()),
                    IdMap::Sparse(U32Map::default()),
                )
            } else {
                (
                    IdMap::Dense(vec![u32::MAX; src.n_names() as usize]),
                    IdMap::Dense(vec![u32::MAX; src.n_levels() as usize]),
                    IdMap::Dense(vec![u32::MAX; src.n_exprs() as usize]),
                )
            };
            nm.set(0, 0);
            lm.set(0, 0);
            Self {
                src,
                name_map: nm,
                level_map: lm,
                expr_map: em,
                str_bytes: Vec::new(),
                str_intern: HashMap::new(),
                names: vec![(0, 0, 0, 0)],
                levels: vec![(0, 0, 0)],
                level_lists: Vec::new(),
                name_lists: Vec::new(),
                exprs: Vec::new(),
                ind_ctors: Vec::new(),
                ind_types: Vec::new(),
                mut_defs: Vec::new(),
                decls: Vec::new(),
            }
        }
        fn intern_str(&mut self, s: &'a str) -> (u32, u32) {
            let b = s.as_bytes();
            if let Some(&p) = self.str_intern.get(b) {
                return p;
            }
            let off = self.str_bytes.len() as u32;
            let len = b.len() as u32;
            self.str_bytes.extend_from_slice(b);
            self.str_intern.insert(b, (off, len));
            (off, len)
        }
        fn map_name(&mut self, root: u32) -> u32 {
            let hit = self.name_map.get(root);
            if hit != u32::MAX {
                return hit;
            }
            let mut chain = Vec::new();
            let mut cur = root;
            while self.name_map.get(cur) == u32::MAX {
                chain.push(cur);
                cur = match self.src.name(cur).unwrap() {
                    NameRef::Anon => 0,
                    NameRef::Str { parent, .. } | NameRef::Num { parent, .. } => parent,
                };
            }
            for idx in chain.into_iter().rev() {
                let id = self.names.len() as u32;
                match self.src.name(idx).unwrap() {
                    NameRef::Anon => self.names.push((0, 0, 0, 0)),
                    NameRef::Str { parent, seg } => {
                        let p = self.name_map.get(parent);
                        let (off, len) = self.intern_str(seg);
                        self.names.push((1, p, off as u64, len));
                    }
                    NameRef::Num { parent, num } => {
                        let p = self.name_map.get(parent);
                        self.names.push((2, p, num, 0));
                    }
                }
                self.name_map.set(idx, id);
            }
            self.name_map.get(root)
        }
        fn map_level(&mut self, root: u32) -> u32 {
            let hit = self.level_map.get(root);
            if hit != u32::MAX {
                return hit;
            }
            let mut stack = vec![(root, false)];
            while let Some((idx, expanded)) = stack.pop() {
                if self.level_map.get(idx) != u32::MAX {
                    continue;
                }
                if !expanded {
                    stack.push((idx, true));
                    match self.src.level(idx).unwrap() {
                        LevelRef::Zero | LevelRef::Param(_) => {}
                        LevelRef::Succ(a) => {
                            if self.level_map.get(a) == u32::MAX {
                                stack.push((a, false));
                            }
                        }
                        LevelRef::Max(a, b) | LevelRef::IMax(a, b) => {
                            if self.level_map.get(b) == u32::MAX {
                                stack.push((b, false));
                            }
                            if self.level_map.get(a) == u32::MAX {
                                stack.push((a, false));
                            }
                        }
                    }
                } else {
                    let id = self.levels.len() as u32;
                    match self.src.level(idx).unwrap() {
                        LevelRef::Zero => self.levels.push((0, 0, 0)),
                        LevelRef::Succ(a) => self.levels.push((1, self.level_map.get(a), 0)),
                        LevelRef::Max(a, b) => {
                            self.levels.push((2, self.level_map.get(a), self.level_map.get(b)));
                        }
                        LevelRef::IMax(a, b) => {
                            self.levels.push((3, self.level_map.get(a), self.level_map.get(b)));
                        }
                        LevelRef::Param(n) => {
                            let mn = self.map_name(n);
                            self.levels.push((4, mn, 0));
                        }
                    }
                    self.level_map.set(idx, id);
                }
            }
            self.level_map.get(root)
        }
        fn map_expr(&mut self, root: u32) -> u32 {
            let hit = self.expr_map.get(root);
            if hit != u32::MAX {
                return hit;
            }
            let mut stack = vec![(root, false)];
            while let Some((idx, expanded)) = stack.pop() {
                if self.expr_map.get(idx) != u32::MAX {
                    continue;
                }
                if !expanded {
                    stack.push((idx, true));
                    match self.src.expr(idx).unwrap() {
                        ExprRef::BVar(_)
                        | ExprRef::Sort(_)
                        | ExprRef::Const { .. }
                        | ExprRef::LitNat(_)
                        | ExprRef::LitStr(_) => {}
                        ExprRef::App { fn_expr, arg_expr } => {
                            if self.expr_map.get(arg_expr) == u32::MAX {
                                stack.push((arg_expr, false));
                            }
                            if self.expr_map.get(fn_expr) == u32::MAX {
                                stack.push((fn_expr, false));
                            }
                        }
                        ExprRef::Lam { ty, body, .. } | ExprRef::Forall { ty, body, .. } => {
                            if self.expr_map.get(body) == u32::MAX {
                                stack.push((body, false));
                            }
                            if self.expr_map.get(ty) == u32::MAX {
                                stack.push((ty, false));
                            }
                        }
                        ExprRef::Let { ty, val, body, .. } => {
                            if self.expr_map.get(body) == u32::MAX {
                                stack.push((body, false));
                            }
                            if self.expr_map.get(val) == u32::MAX {
                                stack.push((val, false));
                            }
                            if self.expr_map.get(ty) == u32::MAX {
                                stack.push((ty, false));
                            }
                        }
                        ExprRef::Proj { struct_expr, .. } => {
                            if self.expr_map.get(struct_expr) == u32::MAX {
                                stack.push((struct_expr, false));
                            }
                        }
                    }
                } else {
                    let id = self.exprs.len() as u32;
                    match self.src.expr(idx).unwrap() {
                        ExprRef::BVar(b) => self.exprs.push((0, b, 0, 0, 0, 0)),
                        ExprRef::Sort(l) => {
                            let ml = self.map_level(l);
                            self.exprs.push((1, ml, 0, 0, 0, 0));
                        }
                        ExprRef::Const {
                            name,
                            levels_start,
                            levels_len,
                        } => {
                            let mn = self.map_name(name);
                            let ls_start = self.level_lists.len() as u32;
                            for j in 0..levels_len {
                                let l = self.src.level_list_at(levels_start + j).unwrap();
                                let ml = self.map_level(l);
                                self.level_lists.push(ml);
                            }
                            self.exprs.push((2, mn, ls_start, levels_len, 0, 0));
                        }
                        ExprRef::App { fn_expr, arg_expr } => {
                            self.exprs.push((
                                3,
                                self.expr_map.get(fn_expr),
                                self.expr_map.get(arg_expr),
                                0,
                                0,
                                0,
                            ));
                        }
                        ExprRef::Lam { bi, name, ty, body } => {
                            let mn = self.map_name(name);
                            self.exprs.push((
                                4,
                                bi as u32,
                                mn,
                                self.expr_map.get(ty),
                                self.expr_map.get(body),
                                0,
                            ));
                        }
                        ExprRef::Forall { bi, name, ty, body } => {
                            let mn = self.map_name(name);
                            self.exprs.push((
                                5,
                                bi as u32,
                                mn,
                                self.expr_map.get(ty),
                                self.expr_map.get(body),
                                0,
                            ));
                        }
                        ExprRef::Let {
                            non_dep,
                            name,
                            ty,
                            val,
                            body,
                        } => {
                            let mn = self.map_name(name);
                            self.exprs.push((
                                6,
                                u32::from(non_dep),
                                mn,
                                self.expr_map.get(ty),
                                self.expr_map.get(val),
                                self.expr_map.get(body),
                            ));
                        }
                        ExprRef::Proj {
                            type_name,
                            field_idx,
                            struct_expr,
                        } => {
                            let mn = self.map_name(type_name);
                            self.exprs.push((
                                7,
                                mn,
                                field_idx,
                                self.expr_map.get(struct_expr),
                                0,
                                0,
                            ));
                        }
                        ExprRef::LitNat(s) => {
                            let (off, len) = self.intern_str(s);
                            self.exprs.push((8, off, len, 0, 0, 0));
                        }
                        ExprRef::LitStr(s) => {
                            let (off, len) = self.intern_str(s);
                            self.exprs.push((9, off, len, 0, 0, 0));
                        }
                    }
                    self.expr_map.set(idx, id);
                }
            }
            self.expr_map.get(root)
        }
        fn map_name_list(&mut self, start: u32, len: u32) -> (u32, u32) {
            let out_start = self.name_lists.len() as u32;
            for j in 0..len {
                let n = self.src.name_list_at(start + j).unwrap();
                let mn = self.map_name(n);
                self.name_lists.push(mn);
            }
            (out_start, len)
        }
    }

    let sparse = cone_decls * 4 < (src.n_decls() as usize);
    let mut b = RawSliceBuilder::new(src, sparse);
    for i in 0..src.n_decls() as usize {
        if !in_cone[i] {
            continue;
        }
        let d = src.decl(i as u32).unwrap();
        let downgrade = is_hit[i]
            && matches!(
                d,
                DeclRef::Thm { .. } | DeclRef::Opaque { is_unsafe: false, .. }
            );
        match d {
            DeclRef::Axiom {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                b.decls.push((0, u32::from(is_unsafe), mn, lps, lpl, mty, 0, 0));
            }
            DeclRef::Thm {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                if downgrade {
                    b.decls.push((0, 0, mn, lps, lpl, mty, 0, 0));
                } else {
                    let mval = b.map_expr(val);
                    b.decls.push((2, 0, mn, lps, lpl, mty, mval, 0));
                }
            }
            DeclRef::Opaque {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                if downgrade {
                    b.decls.push((0, 0, mn, lps, lpl, mty, 0, 0));
                } else {
                    let mval = b.map_expr(val);
                    b.decls.push((3, u32::from(is_unsafe), mn, lps, lpl, mty, mval, 0));
                }
            }
            DeclRef::Def {
                safety,
                hints,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let mn = b.map_name(name);
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mty = b.map_expr(ty);
                let mval = b.map_expr(val);
                let (hk, hh) = (hints.kind_u32(), hints.height_u32());
                b.decls
                    .push((1, (safety as u32) | (hk << 8), mn, lps, lpl, mty, mval, hh));
            }
            DeclRef::Quot => b.decls.push((4, 0, 0, 0, 0, 0, 0, 0)),
            DeclRef::Induct {
                is_unsafe,
                lparams_start,
                lparams_len,
                num_params,
                ind_type_start,
                ind_type_len,
            } => {
                let (lps, lpl) = b.map_name_list(lparams_start, lparams_len);
                let mut new_types = Vec::with_capacity(ind_type_len as usize);
                for t in 0..ind_type_len {
                    let it = src.ind_type(ind_type_start + t).unwrap();
                    let tname = b.map_name(it.name);
                    let tty = b.map_expr(it.ty);
                    let c_start = b.ind_ctors.len() as u32;
                    for c in 0..it.ctor_len {
                        let ctor = src.ind_ctor(it.ctor_start + c).unwrap();
                        let cname = b.map_name(ctor.name);
                        let cty = b.map_expr(ctor.ty);
                        b.ind_ctors.push((cname, cty));
                    }
                    new_types.push((tname, tty, c_start, it.ctor_len));
                }
                let t_start = b.ind_types.len() as u32;
                b.ind_types.extend(new_types);
                b.decls.push((
                    5,
                    u32::from(is_unsafe),
                    lps,
                    lpl,
                    num_params,
                    t_start,
                    ind_type_len,
                    0,
                ));
            }
            DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            } => {
                let m_start = b.mut_defs.len() as u32;
                for m in 0..mut_def_len {
                    let md = src.mut_def(mut_def_start + m).unwrap();
                    let mn = b.map_name(md.name);
                    let (lps, lpl) = b.map_name_list(md.lparams_start, md.lparams_len);
                    let mty = b.map_expr(md.ty);
                    let mval = b.map_expr(md.val);
                    let (hk, hh) = (md.hints.kind_u32(), md.hints.height_u32());
                    b.mut_defs
                        .push((mn, lps, lpl, mty, mval, hk, hh, md.safety as u8));
                }
                b.decls.push((6, m_start, mut_def_len, 0, 0, 0, 0, 0));
            }
        }
    }

    let hdr = IrHeader {
        version: IR_VERSION,
        flags: 0,
        n_strings_bytes: b.str_bytes.len() as u32,
        n_names: b.names.len() as u32,
        n_levels: b.levels.len() as u32,
        n_level_lists: b.level_lists.len() as u32,
        n_name_lists: b.name_lists.len() as u32,
        n_exprs: b.exprs.len() as u32,
        n_ind_ctors: b.ind_ctors.len() as u32,
        n_ind_types: b.ind_types.len() as u32,
        n_mut_defs: b.mut_defs.len() as u32,
        n_decls: b.decls.len() as u32,
    };
    let total = hdr.total_bytes().expect("slice fits in memory");
    let mut out = vec![0u8; total];
    let mut w = BufWriter::new(&mut out);
    w.write_header(&hdr).unwrap();
    w.write_bytes(&b.str_bytes).unwrap();
    for (tag, parent, off_or_num, len) in b.names {
        match tag {
            0 => w.write_name_anon().unwrap(),
            1 => w.write_name_str(parent, off_or_num as u32, len).unwrap(),
            _ => w.write_name_num(parent, off_or_num).unwrap(),
        }
    }
    for (tag, a, c) in b.levels {
        match tag {
            0 => w.write_level_zero().unwrap(),
            1 => w.write_level_succ(a).unwrap(),
            2 => w.write_level_max(a, c).unwrap(),
            3 => w.write_level_imax(a, c).unwrap(),
            _ => w.write_level_param(a).unwrap(),
        }
    }
    w.write_u32s(&b.level_lists).unwrap();
    w.write_u32s(&b.name_lists).unwrap();
    for (tag, a0, a1, a2, a3, a4) in b.exprs {
        match tag {
            0 => w.write_expr_bvar(a0).unwrap(),
            1 => w.write_expr_sort(a0).unwrap(),
            2 => w.write_expr_const(a0, a1, a2).unwrap(),
            3 => w.write_expr_app(a0, a1).unwrap(),
            4 => w
                .write_expr_lam(
                    lamb_kernel_core::ir::BinderInfo::from_u32(a0).unwrap(),
                    a1,
                    a2,
                    a3,
                )
                .unwrap(),
            5 => w
                .write_expr_forall(
                    lamb_kernel_core::ir::BinderInfo::from_u32(a0).unwrap(),
                    a1,
                    a2,
                    a3,
                )
                .unwrap(),
            6 => w.write_expr_let(a0 != 0, a1, a2, a3, a4).unwrap(),
            7 => w.write_expr_proj(a0, a1, a2).unwrap(),
            8 => w.write_expr_lit_nat(a0, a1).unwrap(),
            _ => w.write_expr_lit_str(a0, a1).unwrap(),
        }
    }
    for (name, ty) in b.ind_ctors {
        w.write_ind_ctor(name, ty).unwrap();
    }
    for (name, ty, cs, cl) in b.ind_types {
        w.write_ind_type(name, ty, cs, cl).unwrap();
    }
    for (name, lps, lpl, ty, val, hk, hh, safety) in b.mut_defs {
        let hints = lamb_kernel_core::ir::RedHints::from_parts(hk, hh).unwrap();
        let sf = match safety {
            0 => DeclSafety::Safe,
            1 => DeclSafety::Partial,
            _ => DeclSafety::Unsafe,
        };
        w.write_mut_def(name, lps, lpl, ty, val, hints, sf).unwrap();
    }
    for (tag, a0, a1, a2, a3, a4, a5, a6) in b.decls {
        match tag {
            0 => w.write_decl_axiom(a0 != 0, a1, a2, a3, a4).unwrap(),
            1 => {
                let sf = match a0 & 0xff {
                    0 => DeclSafety::Safe,
                    1 => DeclSafety::Partial,
                    _ => DeclSafety::Unsafe,
                };
                let hints = lamb_kernel_core::ir::RedHints::from_parts(a0 >> 8, a6).unwrap();
                w.write_decl_def(sf, hints, a1, a2, a3, a4, a5).unwrap();
            }
            2 => w.write_decl_thm(a1, a2, a3, a4, a5).unwrap(),
            3 => w.write_decl_opaque(a0 != 0, a1, a2, a3, a4, a5).unwrap(),
            4 => w.write_decl_quot().unwrap(),
            5 => w.write_decl_induct(a0 != 0, a1, a2, a3, a4, a5).unwrap(),
            _ => w.write_decl_mutual_def(a0, a1).unwrap(),
        }
    }
    out
}
