#![forbid(unsafe_code)]

//! Single-scope work-stealing `.olean` loader (bounded `<= 8` threads) with
//! zero-`NamePool` `const_by_hash` indexing so unreachable imported constants
//! never enter the global string/name pool. Zero `unsafe`.

use crate::fast_region::FastRegionChain as RegionChain;
use crate::index::{FastMap, FastSet, NamePool, PoolName, PtrMap, PtrSet, Stack, Visiting};
use crate::{Loaded, LEAN_435_GIT};
use lamb_kernel_core::ir::{BinderInfo, DeclSafety, RedHints, MAX_NAT_LIT_DIGITS};
use lamb_olean_adapter::region::CompactedRegion;
use lamb_olean_adapter::{
    DeclNode, ExportMode, ExprNode, IndCtorNode, IndTypeNode, LevelNode, MutDefItemNode, OleanError,
};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::{Condvar, Mutex};
use std::thread;

const HASH_MUL: u64 = 0x517c_c1b7_2722_0a95;
const HASH_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline(always)]
fn mix(h: u64, w: u64) -> u64 {
    (h ^ w).wrapping_mul(HASH_MUL)
}

#[inline(always)]
fn hash_str_step(parent_h: u64, bytes: &[u8]) -> u64 {
    let mut h = mix(mix(parent_h, 1), bytes.len() as u64);
    let mut i = 0usize;
    let len = bytes.len();
    while i + 8 <= len {
        h = mix(h, u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap()));
        i += 8;
    }
    if i < len {
        let mut tail = [0u8; 8];
        tail[..len - i].copy_from_slice(&bytes[i..]);
        h = mix(h, u64::from_le_bytes(tail));
    }
    h ^ (h >> 32)
}

#[inline(always)]
fn hash_num_step(parent_h: u64, n: u64) -> u64 {
    let h = mix(mix(parent_h, 2), n);
    h ^ (h >> 32)
}

fn hash_pool_name(pool: &NamePool, id: u32) -> u64 {
    let mut chain = Stack::new();
    let mut cur = id;
    while cur != 0 {
        chain.push(cur);
        cur = match pool.entry(cur) {
            PoolName::Anon => 0,
            PoolName::Str { p, .. } | PoolName::Num { p, .. } => p,
        };
    }
    let mut h = HASH_SEED;
    for nid in chain.into_iter().rev() {
        h = match pool.entry(nid) {
            PoolName::Anon => HASH_SEED,
            PoolName::Str { off, len, .. } => hash_str_step(h, pool.str_at(off, len).as_bytes()),
            PoolName::Num { n, .. } => hash_num_step(h, n),
        };
    }
    h
}

/// Fast open-addressed `u64 -> u64` table for compacted-region pointer hash memoization.
struct PtrU64Map {
    keys: Vec<u64>,
    vals: Vec<u64>,
    mask: usize,
    len: usize,
}

impl PtrU64Map {
    fn with_capacity(est: usize) -> Self {
        let cap = est.saturating_mul(2).next_power_of_two().max(64);
        Self {
            keys: vec![0; cap],
            vals: vec![0; cap],
            mask: cap - 1,
            len: 0,
        }
    }
    #[inline(always)]
    fn slot(&self, key: u64) -> usize {
        (((key >> 3).wrapping_mul(HASH_SEED)) as usize) & self.mask
    }
    #[cold]
    fn rehash(&mut self, new_cap: usize) {
        let ok = std::mem::replace(&mut self.keys, vec![0; new_cap]);
        let ov = std::mem::replace(&mut self.vals, vec![0; new_cap]);
        self.mask = new_cap - 1;
        for (k, v) in ok.into_iter().zip(ov) {
            if k != 0 {
                let mut i = self.slot(k);
                while self.keys[i] != 0 {
                    i = (i + 1) & self.mask;
                }
                self.keys[i] = k;
                self.vals[i] = v;
            }
        }
    }
    #[inline(always)]
    fn get(&self, key: u64) -> Option<u64> {
        let mut i = self.slot(key);
        loop {
            let k = self.keys[i];
            if k == key {
                return Some(self.vals[i]);
            }
            if k == 0 {
                return None;
            }
            i = (i + 1) & self.mask;
        }
    }
    #[inline(always)]
    fn insert(&mut self, key: u64, val: u64) {
        if (self.len + 1) * 4 >= (self.mask + 1) * 3 {
            self.rehash((self.mask + 1) * 2);
        }
        let mut i = self.slot(key);
        loop {
            let k = self.keys[i];
            if k == 0 {
                self.keys[i] = key;
                self.vals[i] = val;
                self.len += 1;
                return;
            }
            if k == key {
                self.vals[i] = val;
                return;
            }
            i = (i + 1) & self.mask;
        }
    }
}

/// Compute exact deterministic 64-bit hash of a Lean `Name` directly from `RegionChain`,
/// validating bounds, NUL-termination, UTF-8, and rejecting cycles without touching `NamePool`.
#[inline(always)]
fn hash_name_in_region(
    chain: &RegionChain,
    root_ptr: u64,
    memo: &mut PtrU64Map,
) -> Result<u64, OleanError> {
    if RegionChain::is_scalar(root_ptr) {
        if RegionChain::unbox_scalar(root_ptr) == 0 {
            return Ok(HASH_SEED);
        }
        return Err(OleanError::Format(format!(
            "invalid scalar Name tag {}",
            RegionChain::unbox_scalar(root_ptr)
        )));
    }
    if let Some(h) = memo.get(root_ptr) {
        return Ok(h);
    }
    let first = chain.read_ctor(root_ptr)?;
    if first.tag == 1 && first.num_objs == 2 {
        let p0 = first.obj(0)?;
        let ph_opt = if RegionChain::is_scalar(p0) {
            (RegionChain::unbox_scalar(p0) == 0).then_some(HASH_SEED)
        } else {
            memo.get(p0)
        };
        if let Some(ph) = ph_opt {
            let s = chain.read_string(first.obj(1)?)?;
            if s.is_empty() {
                return Err(OleanError::Format("empty Name.str segment".into()));
            }
            let h = hash_str_step(ph, s.as_bytes());
            memo.insert(root_ptr, h);
            return Ok(h);
        }
    }

    enum Pending<'a> {
        Str(u64, &'a [u8]),
        Num(u64, u64),
    }
    let mut stack = Stack::new();
    let mut visiting = Visiting::default();
    let mut cur = root_ptr;
    let base_h = loop {
        if RegionChain::is_scalar(cur) {
            if RegionChain::unbox_scalar(cur) == 0 {
                break HASH_SEED;
            }
            return Err(OleanError::Format(format!(
                "invalid scalar Name tag {}",
                RegionChain::unbox_scalar(cur)
            )));
        }
        if let Some(h) = memo.get(cur) {
            break h;
        }
        if !visiting.insert(cur) {
            return Err(OleanError::Format(format!(
                "cyclic pointer 0x{:x} in Lean Name",
                cur
            )));
        }
        let ctor = chain.read_ctor(cur)?;
        match ctor.tag {
            0 => {
                memo.insert(cur, HASH_SEED);
                break HASH_SEED;
            }
            1 => {
                if ctor.num_objs != 2 {
                    return Err(OleanError::Format(format!(
                        "corrupt Name.str at 0x{:x}: num_objs={}",
                        cur, ctor.num_objs
                    )));
                }
                let p0 = ctor.obj(0)?;
                let s = chain.read_string(ctor.obj(1)?)?;
                if s.is_empty() {
                    return Err(OleanError::Format("empty Name.str segment".into()));
                }
                stack.push(Pending::Str(cur, s.as_bytes()));
                cur = p0;
            }
            2 => {
                if ctor.num_objs != 2 {
                    return Err(OleanError::Format(format!(
                        "corrupt Name.num at 0x{:x}: num_objs={}",
                        cur, ctor.num_objs
                    )));
                }
                let p0 = ctor.obj(0)?;
                let n = chain.read_nat_u64(ctor.obj(1)?)?;
                stack.push(Pending::Num(cur, n));
                cur = p0;
            }
            other => {
                return Err(OleanError::Format(format!(
                    "invalid Name tag {} at 0x{:x}",
                    other, cur
                )));
            }
        }
    };

    let mut h = base_h;
    for item in stack.into_iter().rev() {
        match item {
            Pending::Str(ptr, seg) => {
                h = hash_str_step(h, seg);
                memo.insert(ptr, h);
            }
            Pending::Num(ptr, num) => {
                h = hash_num_step(h, num);
                memo.insert(ptr, h);
            }
        }
    }
    Ok(h)
}

fn names_eq_region_region(
    c1: &RegionChain,
    mut p1: u64,
    c2: &RegionChain,
    mut p2: u64,
) -> Result<bool, OleanError> {
    loop {
        let s1 = RegionChain::is_scalar(p1);
        let s2 = RegionChain::is_scalar(p2);
        if s1 || s2 {
            return Ok(s1 && s2 && p1 == p2);
        }
        let ct1 = c1.read_ctor(p1)?;
        let ct2 = c2.read_ctor(p2)?;
        if ct1.tag != ct2.tag {
            return Ok(false);
        }
        match ct1.tag {
            0 => return Ok(true),
            1 => {
                if c1.read_string_bytes(ct1.obj(1)?)? != c2.read_string_bytes(ct2.obj(1)?)? {
                    return Ok(false);
                }
                p1 = ct1.obj(0)?;
                p2 = ct2.obj(0)?;
            }
            2 => {
                if c1.read_nat_u64(ct1.obj(1)?)? != c2.read_nat_u64(ct2.obj(1)?)? {
                    return Ok(false);
                }
                p1 = ct1.obj(0)?;
                p2 = ct2.obj(0)?;
            }
            _ => return Ok(false),
        }
    }
}

fn names_eq_pool_region(
    pool: &NamePool,
    mut id: u32,
    c: &RegionChain,
    mut p: u64,
) -> Result<bool, OleanError> {
    loop {
        if id == 0 {
            return Ok(RegionChain::is_scalar(p) && RegionChain::unbox_scalar(p) == 0
                || (!RegionChain::is_scalar(p) && c.read_ctor(p)?.tag == 0));
        }
        if RegionChain::is_scalar(p) {
            return Ok(false);
        }
        let ct = c.read_ctor(p)?;
        match (pool.entry(id), ct.tag) {
            (PoolName::Str { p: pp, off, len }, 1) => {
                if pool.str_at(off, len).as_bytes() != c.read_string_bytes(ct.obj(1)?)? {
                    return Ok(false);
                }
                id = pp;
                p = ct.obj(0)?;
            }
            (PoolName::Num { p: pp, n }, 2) => {
                if n != c.read_nat_u64(ct.obj(1)?)? {
                    return Ok(false);
                }
                id = pp;
                p = ct.obj(0)?;
            }
            _ => return Ok(false),
        }
    }
}

#[inline]
fn append_suffix(path: &Path, suffix: &str) -> PathBuf {
    let mut os: OsString = path.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

fn decode_mod_rel_path(chain: &RegionChain, mut ptr: u64) -> Result<(String, PathBuf), OleanError> {
    let mut segs: Vec<&str> = Vec::new();
    let mut visiting = Visiting::default();
    loop {
        if RegionChain::is_scalar(ptr) {
            if RegionChain::unbox_scalar(ptr) == 0 {
                break;
            }
            return Err(OleanError::Format("invalid scalar Name tag".into()));
        }
        if !visiting.insert(ptr) {
            return Err(OleanError::Format("cyclic pointer in module Name".into()));
        }
        let ctor = chain.read_ctor(ptr)?;
        match ctor.tag {
            0 => break,
            1 => {
                if ctor.num_objs != 2 {
                    return Err(OleanError::Format("corrupt Name.str".into()));
                }
                let s = chain.read_string(ctor.obj(1)?)?;
                if s.is_empty()
                    || s == "."
                    || s == ".."
                    || s.contains('/')
                    || s.contains('\\')
                    || s.contains('\0')
                {
                    return Err(OleanError::Format(format!(
                        "unsafe module path segment '{}'",
                        s
                    )));
                }
                segs.push(s);
                ptr = ctor.obj(0)?;
            }
            2 => {
                return Err(OleanError::Format(
                    "numeric segment not allowed in module path".into(),
                ));
            }
            other => {
                return Err(OleanError::Format(format!("invalid Name tag {other}")));
            }
        }
    }
    if segs.is_empty() {
        return Err(OleanError::Format("anonymous module name".into()));
    }
    segs.reverse();
    let mut key = String::with_capacity(segs.iter().map(|s| s.len() + 1).sum());
    let mut rel = PathBuf::new();
    for (i, s) in segs.iter().enumerate() {
        if i > 0 {
            key.push('\x1f');
        }
        key.push_str(s);
        if i + 1 == segs.len() {
            rel.push(format!("{s}.olean"));
        } else {
            rel.push(s);
        }
    }
    Ok((key, rel))
}

fn mod_key_from_dotted(dotted: &str) -> Result<(String, PathBuf), OleanError> {
    if dotted.is_empty() {
        return Err(OleanError::Format("empty module/constant name".into()));
    }
    let mut key = String::with_capacity(dotted.len());
    let mut rel = PathBuf::new();
    let segs: Vec<&str> = dotted.split('.').collect();
    for (i, &s) in segs.iter().enumerate() {
        if s.is_empty() || s == "." || s == ".." || s.contains('/') || s.contains('\\') || s.contains('\0') {
            return Err(OleanError::Format(format!("unsafe module path segment '{s}'")));
        }
        if i > 0 {
            key.push('\x1f');
        }
        key.push_str(s);
        if i + 1 == segs.len() {
            rel.push(format!("{s}.olean"));
        } else {
            rel.push(s);
        }
    }
    Ok((key, rel))
}

#[inline(always)]
fn read_ci(chain: &RegionChain, cptr: u64) -> Result<(u8, u64), OleanError> {
    let ctor = chain.read_ctor(cptr)?;
    if ctor.tag > 7 || ctor.num_objs != 1 {
        return Err(OleanError::Format(format!(
            "corrupt ConstantInfo at 0x{:x}: tag={} objs={}",
            cptr, ctor.tag, ctor.num_objs
        )));
    }
    Ok((ctor.tag, ctor.obj(0)?))
}

#[derive(Clone, Copy)]
struct ConstEntry {
    hash: u64,
    mod_idx: u32,
    name_ptr: u64,
    ci_tag: u8,
    val_ptr: u64,
    next: u32, // u32::MAX = end of bucket chain
}

struct ParModule {
    chain: RegionChain,
    name_memo: PtrMap,
    level_memo: PtrMap,
    expr_memo: PtrMap,
    imports: Vec<(String, PathBuf)>,
    consts: Vec<(u64, u64, u8, u64)>, // (name_hash, name_ptr, ci_tag, val_ptr)
    official_435: bool,
    files: Vec<PathBuf>,
}

fn find_olean_file(rel: &Path, search_paths: &[PathBuf]) -> Result<PathBuf, OleanError> {
    for dir in search_paths {
        let cand = dir.join(rel);
        if cand.is_file() {
            return Ok(cand);
        }
    }
    Err(OleanError::Io(format!(
        "module '{}' not found in search paths",
        rel.display()
    )))
}

fn load_one_module(rel: &Path, search_paths: &[PathBuf]) -> Result<ParModule, OleanError> {
    let olean_path = find_olean_file(rel, search_paths)?;
    let main = CompactedRegion::from_mmap(&olean_path)?;
    let mut files = Vec::with_capacity(3);
    files.push(olean_path.clone());
    let official_435 =
        main.header.lean_version == "4.35.0" && main.header.git_hash == LEAN_435_GIT;
    let mut chain = RegionChain::new(main);
    let main_root = chain.read_ctor(chain.main_root_ptr())?;
    if main_root.tag != 0 || main_root.num_objs != 5 || main_root.scalars().is_empty() {
        return Err(OleanError::Format(format!(
            "corrupt primary ModuleData in '{}'",
            olean_path.display()
        )));
    }
    if main_root.scalar_u8(0)? != 0 {
        let server_path = append_suffix(&olean_path, ".server");
        let priv_path = append_suffix(&olean_path, ".private");
        files.push(server_path.clone());
        if server_path.is_file() {
            chain.push_dependent(CompactedRegion::from_mmap_dependent(&server_path)?)?;
        }
        files.push(priv_path.clone());
        if priv_path.is_file() {
            chain.push_dependent(CompactedRegion::from_mmap_dependent(&priv_path)?)?;
        }
    }
    let root_ptr = chain.active_root_ptr();
    let root = chain.read_ctor(root_ptr)?;
    if root.tag != 0 || root.num_objs != 5 || root.scalars().is_empty() {
        return Err(OleanError::Format(format!(
            "corrupt ModuleData root at 0x{:x}",
            root_ptr
        )));
    }
    let imp_arr = chain.read_array(root.obj(0)?)?;
    let cnames_arr = chain.read_array(root.obj(1)?)?;
    let consts_arr = chain.read_array(root.obj(2)?)?;
    if cnames_arr.len() != consts_arr.len() {
        return Err(OleanError::Format(format!(
            "ModuleData constNames len {} != constants len {}",
            cnames_arr.len(),
            consts_arr.len()
        )));
    }

    let mut imports = Vec::with_capacity(imp_arr.len());
    for i in 0..imp_arr.len() {
        let imp_ptr = imp_arr.get(i)?;
        let imp_ctor = chain.read_ctor(imp_ptr)?;
        if imp_ctor.tag != 0 || imp_ctor.num_objs != 1 || imp_ctor.scalars().len() < 3 {
            return Err(OleanError::Format(format!("corrupt Import at 0x{:x}", imp_ptr)));
        }
        imports.push(decode_mod_rel_path(&chain, imp_ctor.obj(0)?)?);
    }

    let n = cnames_arr.len();
    let mut hash_memo = PtrU64Map::with_capacity(n * 2);
    let mut consts = Vec::with_capacity(n);
    for i in 0..n {
        let np = cnames_arr.get(i)?;
        let nh = hash_name_in_region(&chain, np, &mut hash_memo)?;
        let (ci_tag, val_ptr) = read_ci(&chain, consts_arr.get(i)?)?;
        consts.push((nh, np, ci_tag, val_ptr));
    }

    Ok(ParModule {
        chain,
        name_memo: PtrMap::with_capacity(64),
        level_memo: PtrMap::new(),
        expr_memo: PtrMap::new(),
        imports,
        consts,
        official_435,
        files,
    })
}

#[inline(always)]
fn decode_name_into(
    chain: &RegionChain,
    root_ptr: u64,
    pool: &mut NamePool,
    memo: &mut PtrMap,
) -> Result<u32, OleanError> {
    if RegionChain::is_scalar(root_ptr) {
        if RegionChain::unbox_scalar(root_ptr) == 0 {
            return Ok(0);
        }
        return Err(OleanError::Format("invalid scalar Name tag".into()));
    }
    if let Some(id) = memo.get_copy(root_ptr) {
        return Ok(id);
    }
    let first = chain.read_ctor(root_ptr)?;
    if first.tag == 1 && first.num_objs == 2 {
        let p0 = first.obj(0)?;
        let pid_opt = if RegionChain::is_scalar(p0) {
            (RegionChain::unbox_scalar(p0) == 0).then_some(0u32)
        } else {
            memo.get_copy(p0)
        };
        if let Some(pid) = pid_opt {
            let seg = chain.read_string_bytes(first.obj(1)?)?;
            let id = pool.intern_str_bytes(pid, seg)?;
            memo.insert(root_ptr, id);
            return Ok(id);
        }
    }
    enum Pending<'a> {
        Str(u64, &'a [u8]),
        Num(u64, u64),
    }
    let mut stack = Stack::new();
    let mut visiting = Visiting::default();
    let mut cur = root_ptr;
    let base_id = loop {
        if RegionChain::is_scalar(cur) {
            if RegionChain::unbox_scalar(cur) == 0 {
                break 0u32;
            }
            return Err(OleanError::Format("invalid scalar Name tag".into()));
        }
        if let Some(id) = memo.get_copy(cur) {
            break id;
        }
        if !visiting.insert(cur) {
            return Err(OleanError::Format(format!("cyclic pointer 0x{:x} in Lean Name", cur)));
        }
        let ctor = chain.read_ctor(cur)?;
        match ctor.tag {
            0 => {
                memo.insert(cur, 0);
                break 0u32;
            }
            1 => {
                if ctor.num_objs != 2 {
                    return Err(OleanError::Format("corrupt Name.str".into()));
                }
                let p0 = ctor.obj(0)?;
                let seg = chain.read_string_bytes(ctor.obj(1)?)?;
                stack.push(Pending::Str(cur, seg));
                cur = p0;
            }
            2 => {
                if ctor.num_objs != 2 {
                    return Err(OleanError::Format("corrupt Name.num".into()));
                }
                let p0 = ctor.obj(0)?;
                let num = chain.read_nat_u64(ctor.obj(1)?)?;
                stack.push(Pending::Num(cur, num));
                cur = p0;
            }
            other => return Err(OleanError::Format(format!("invalid Name tag {other}"))),
        }
    };
    let mut pid = base_id;
    for item in stack.into_iter().rev() {
        match item {
            Pending::Str(ptr, seg) => {
                pid = pool.intern_str_bytes(pid, seg)?;
                memo.insert(ptr, pid);
            }
            Pending::Num(ptr, num) => {
                pid = pool.intern_num(pid, num)?;
                memo.insert(ptr, pid);
            }
        }
    }
    Ok(pid)
}

struct ConstTable {
    buckets: Vec<u32>,
    mask: usize,
    entries: Vec<ConstEntry>,
    first_mod: Vec<u32>,
}

impl ConstTable {
    fn new(est: usize) -> Self {
        let cap = est.saturating_mul(2).next_power_of_two().max(64);
        Self {
            buckets: vec![u32::MAX; cap],
            mask: cap - 1,
            entries: Vec::with_capacity(est),
            first_mod: Vec::with_capacity(est),
        }
    }

    fn lookup_by_pool(&self, pool: &NamePool, modules: &[ParModule], gid: u32) -> Result<Option<usize>, OleanError> {
        let h = hash_pool_name(pool, gid);
        let mut cur = self.buckets[(h as usize) & self.mask];
        while cur != u32::MAX {
            let e = self.entries[cur as usize];
            if e.hash == h && names_eq_pool_region(pool, gid, &modules[e.mod_idx as usize].chain, e.name_ptr)? {
                return Ok(Some(cur as usize));
            }
            cur = e.next;
        }
        Ok(None)
    }

    fn insert_or_update(
        &mut self,
        modules: &mut [ParModule],
        mod_idx: u32,
        hash: u64,
        name_ptr: u64,
        ci_tag: u8,
        val_ptr: u64,
        list_scratch: &mut Vec<u64>,
    ) -> Result<(), OleanError> {
        let slot = (hash as usize) & self.mask;
        let mut cur = self.buckets[slot];
        while cur != u32::MAX {
            let prev = self.entries[cur as usize];
            if prev.hash == hash
                && names_eq_region_region(
                    &modules[mod_idx as usize].chain,
                    name_ptr,
                    &modules[prev.mod_idx as usize].chain,
                    prev.name_ptr,
                )?
            {
                if should_replace(modules, mod_idx, name_ptr, ci_tag, val_ptr, prev, list_scratch)? {
                    self.entries[cur as usize].mod_idx = mod_idx;
                    self.entries[cur as usize].name_ptr = name_ptr;
                    self.entries[cur as usize].ci_tag = ci_tag;
                    self.entries[cur as usize].val_ptr = val_ptr;
                }
                return Ok(());
            }
            cur = prev.next;
        }
        let id = self.entries.len() as u32;
        let head = self.buckets[slot];
        self.entries.push(ConstEntry {
            hash,
            mod_idx,
            name_ptr,
            ci_tag,
            val_ptr,
            next: head,
        });
        self.first_mod.push(mod_idx);
        self.buckets[slot] = id;
        Ok(())
    }
}

fn decode_name_list_raw(
    chain: &RegionChain,
    ptr: u64,
    out: &mut Vec<u64>,
) -> Result<(), OleanError> {
    chain.read_list_ptrs_into(ptr, out)
}

fn name_lists_eq_regions(
    c1: &RegionChain,
    p1: u64,
    c2: &RegionChain,
    p2: u64,
    s1: &mut Vec<u64>,
) -> Result<bool, OleanError> {
    let mut s2 = Vec::new();
    c1.read_list_ptrs_into(p1, s1)?;
    c2.read_list_ptrs_into(p2, &mut s2)?;
    if s1.len() != s2.len() {
        return Ok(false);
    }
    for (&a, &b) in s1.iter().zip(&s2) {
        if !names_eq_region_region(c1, a, c2, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn should_replace(
    modules: &[ParModule],
    new_mod: u32,
    new_cname_ptr: u64,
    new_tag: u8,
    new_val: u64,
    prev: ConstEntry,
    list_scratch: &mut Vec<u64>,
) -> Result<bool, OleanError> {
    if new_tag != 2 {
        return Ok(false);
    }
    let nc = &modules[new_mod as usize].chain;
    let pc = &modules[prev.mod_idx as usize].chain;
    match prev.ci_tag {
        0 => {
            if pc.read_ctor(prev.val_ptr)?.scalar_u8(0)? != 0 {
                return Ok(false);
            }
            let new_all_ptr = nc.read_ctor(new_val)?.obj(2)?;
            decode_name_list_raw(nc, new_all_ptr, list_scratch)?;
            if list_scratch.len() != 1
                || !names_eq_region_region(nc, list_scratch[0], nc, new_cname_ptr)?
            {
                return Ok(false);
            }
            let new_lps_ptr = nc.read_ctor(nc.read_ctor(new_val)?.obj(0)?)?.obj(1)?;
            let prev_lps_ptr = pc.read_ctor(pc.read_ctor(prev.val_ptr)?.obj(0)?)?.obj(1)?;
            name_lists_eq_regions(nc, new_lps_ptr, pc, prev_lps_ptr, list_scratch)
        }
        2 => {
            let new_all_ptr = nc.read_ctor(new_val)?.obj(2)?;
            let prev_all_ptr = pc.read_ctor(prev.val_ptr)?.obj(2)?;
            name_lists_eq_regions(nc, new_all_ptr, pc, prev_all_ptr, list_scratch)
        }
        _ => Ok(false),
    }
}

fn decode_safety(b: u8) -> Result<DeclSafety, OleanError> {
    match b {
        0 => Ok(DeclSafety::Unsafe),
        1 => Ok(DeclSafety::Safe),
        2 => Ok(DeclSafety::Partial),
        other => Err(OleanError::Format(format!("invalid DefinitionSafety byte {other}"))),
    }
}

fn decode_binder_info(b: u8) -> Result<BinderInfo, OleanError> {
    BinderInfo::from_u32(b as u32)
        .ok_or_else(|| OleanError::Format(format!("invalid BinderInfo byte {b}")))
}

fn decode_hints(chain: &RegionChain, ptr: u64) -> Result<RedHints, OleanError> {
    if RegionChain::is_scalar(ptr) {
        match RegionChain::unbox_scalar(ptr) {
            0 => Ok(RedHints::Opaque),
            1 => Ok(RedHints::Abbrev),
            other => Err(OleanError::Format(format!("invalid scalar ReducibilityHints {other}"))),
        }
    } else {
        let ctor = chain.read_ctor(ptr)?;
        match ctor.tag {
            0 => Ok(RedHints::Opaque),
            1 => Ok(RedHints::Abbrev),
            2 => Ok(RedHints::Regular(ctor.scalar_u32(0)?)),
            other => Err(OleanError::Format(format!("invalid ReducibilityHints tag {other}"))),
        }
    }
}

fn format_name(pool: &NamePool, mut id: u32) -> String {
    let mut segs = Vec::new();
    while id != 0 {
        match pool.entry(id) {
            PoolName::Anon => break,
            PoolName::Str { p, off, len } => {
                segs.push(pool.str_at(off, len).to_owned());
                id = p;
            }
            PoolName::Num { p, n } => {
                segs.push(n.to_string());
                id = p;
            }
        }
    }
    segs.reverse();
    segs.join(".")
}

struct ParExporter {
    pool: NamePool,
    modules: Vec<ParModule>,
    ctable: ConstTable,
    target_mod_idx: u32,
    mode: ExportMode,

    nat_id: u32,
    str_dep_ids: [u32; 4],
    eq_id: u32,
    quot_id: u32,
    slot_by_gid: Vec<u32>, // u32::MAX = unqueried, u32::MAX - 1 = absent

    levels: Vec<LevelNode>,
    level_intern: FastMap<LevelNode, u32>,
    exprs: Vec<ExprNode>,
    expr_intern: FastMap<ExprNode, u32>,
    decls: Vec<DeclNode>,

    emitted_leaders: FastSet<u32>,
    in_progress: FastSet<u32>,
    quot_emitted: bool,

    scratch_lvl_visiting: PtrSet,
    scratch_expr_visiting: PtrSet,
    scratch_list_ptrs: Vec<u64>,
    scratch_seen_ir: Vec<u32>,
    scratch_seen_gen: u32,
    scratch_seen_const: FastSet<u32>,
    scratch_ir_stack: Vec<u32>,
}

impl ParExporter {
    #[inline(always)]
    fn lookup_slot(&mut self, gid: u32) -> Result<Option<usize>, OleanError> {
        let idx = gid as usize;
        if idx >= self.slot_by_gid.len() {
            self.slot_by_gid.resize(idx + 1, u32::MAX);
        }
        let cached = self.slot_by_gid[idx];
        if cached == u32::MAX {
            let res = self.ctable.lookup_by_pool(&self.pool, &self.modules, gid)?;
            self.slot_by_gid[idx] = res.map_or(u32::MAX - 1, |s| s as u32);
            Ok(res)
        } else if cached == u32::MAX - 1 {
            Ok(None)
        } else {
            Ok(Some(cached as usize))
        }
    }

    #[inline(always)]
    fn entry_for(&mut self, gid: u32) -> Result<Option<ConstEntry>, OleanError> {
        Ok(self.lookup_slot(gid)?.map(|s| self.ctable.entries[s]))
    }

    fn intern_level_node(&mut self, node: LevelNode) -> Result<u32, OleanError> {
        if let Some(&id) = self.level_intern.get(&node) {
            return Ok(id);
        }
        let id = u32::try_from(self.levels.len())
            .map_err(|_| OleanError::Format("level table overflow".into()))?;
        self.levels.push(node.clone());
        self.level_intern.insert(node, id);
        Ok(id)
    }

    fn intern_expr_node(&mut self, node: ExprNode) -> Result<u32, OleanError> {
        if let Some(&id) = self.expr_intern.get(&node) {
            return Ok(id);
        }
        let id = u32::try_from(self.exprs.len())
            .map_err(|_| OleanError::Format("expr table overflow".into()))?;
        self.exprs.push(node.clone());
        self.expr_intern.insert(node, id);
        Ok(id)
    }

    fn decode_name(&mut self, mod_idx: usize, ptr: u64) -> Result<u32, OleanError> {
        let m = &mut self.modules[mod_idx];
        decode_name_into(&m.chain, ptr, &mut self.pool, &mut m.name_memo)
    }

    fn decode_name_list(&mut self, mod_idx: usize, ptr: u64) -> Result<Vec<u32>, OleanError> {
        let mut lp = std::mem::take(&mut self.scratch_list_ptrs);
        let r = self.modules[mod_idx].chain.read_list_ptrs_into(ptr, &mut lp);
        if let Err(e) = r {
            self.scratch_list_ptrs = lp;
            return Err(e);
        }
        let mut out = Vec::with_capacity(lp.len());
        for &p in &lp {
            match self.decode_name(mod_idx, p) {
                Ok(id) => out.push(id),
                Err(e) => {
                    self.scratch_list_ptrs = lp;
                    return Err(e);
                }
            }
        }
        self.scratch_list_ptrs = lp;
        Ok(out)
    }

    fn decode_level(&mut self, mod_idx: usize, root_ptr: u64) -> Result<u32, OleanError> {
        if RegionChain::is_scalar(root_ptr) {
            return if RegionChain::unbox_scalar(root_ptr) == 0 {
                Ok(0)
            } else {
                Err(OleanError::Format("invalid scalar Level tag".into()))
            };
        }
        if let Some(id) = self.modules[mod_idx].level_memo.get_copy(root_ptr) {
            return Ok(id);
        }
        let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
        let mut visiting = std::mem::take(&mut self.scratch_lvl_visiting);
        visiting.clear();
        let res = (|| -> Result<u32, OleanError> {
            while let Some((ptr, expanded)) = stack.pop() {
                if RegionChain::is_scalar(ptr) {
                    if RegionChain::unbox_scalar(ptr) != 0 {
                        return Err(OleanError::Format("invalid scalar Level tag".into()));
                    }
                    continue;
                }
                if self.modules[mod_idx].level_memo.contains_key(&ptr) {
                    visiting.remove(&ptr);
                    continue;
                }
                if !expanded {
                    if !visiting.insert(ptr) {
                        return Err(OleanError::Format(format!("cyclic Level 0x{:x}", ptr)));
                    }
                    stack.push((ptr, true));
                    let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                    match ctor.tag {
                        0 => {}
                        1 => {
                            if ctor.num_objs != 1 {
                                return Err(OleanError::Format("corrupt Level.succ".into()));
                            }
                            let a = ctor.obj(0)?;
                            if !RegionChain::is_scalar(a)
                                && !self.modules[mod_idx].level_memo.contains_key(&a)
                            {
                                if visiting.contains(&a) {
                                    return Err(OleanError::Format("cyclic Level".into()));
                                }
                                stack.push((a, false));
                            }
                        }
                        2 | 3 => {
                            if ctor.num_objs != 2 {
                                return Err(OleanError::Format("corrupt Level.max/imax".into()));
                            }
                            for child in [ctor.obj(1)?, ctor.obj(0)?] {
                                if !RegionChain::is_scalar(child)
                                    && !self.modules[mod_idx].level_memo.contains_key(&child)
                                {
                                    if visiting.contains(&child) {
                                        return Err(OleanError::Format("cyclic Level".into()));
                                    }
                                    stack.push((child, false));
                                }
                            }
                        }
                        4 => {
                            if ctor.num_objs != 1 {
                                return Err(OleanError::Format("corrupt Level.param".into()));
                            }
                        }
                        5 => return Err(OleanError::Format("forbidden Level.mvar".into())),
                        other => return Err(OleanError::Format(format!("invalid Level tag {other}"))),
                    }
                } else {
                    let (tag, o0, o1) = {
                        let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                        let o0 = if ctor.num_objs >= 1 { ctor.obj(0)? } else { 0 };
                        let o1 = if ctor.num_objs >= 2 { ctor.obj(1)? } else { 0 };
                        (ctor.tag, o0, o1)
                    };
                    let lk = |m: &ParModule, p: u64| -> Result<u32, OleanError> {
                        if RegionChain::is_scalar(p) {
                            if RegionChain::unbox_scalar(p) == 0 {
                                Ok(0)
                            } else {
                                Err(OleanError::Format("invalid scalar Level".into()))
                            }
                        } else {
                            m.level_memo
                                .get_copy(p)
                                .ok_or_else(|| OleanError::Format("missing child level".into()))
                        }
                    };
                    let node = match tag {
                        0 => LevelNode::Zero,
                        1 => LevelNode::Succ(lk(&self.modules[mod_idx], o0)?),
                        2 => LevelNode::Max(lk(&self.modules[mod_idx], o0)?, lk(&self.modules[mod_idx], o1)?),
                        3 => LevelNode::IMax(lk(&self.modules[mod_idx], o0)?, lk(&self.modules[mod_idx], o1)?),
                        4 => LevelNode::Param(self.decode_name(mod_idx, o0)?),
                        _ => unreachable!(),
                    };
                    let id = self.intern_level_node(node)?;
                    self.modules[mod_idx].level_memo.insert(ptr, id);
                    visiting.remove(&ptr);
                }
            }
            self.modules[mod_idx]
                .level_memo
                .get_copy(root_ptr)
                .ok_or_else(|| OleanError::Format("failed to decode Level".into()))
        })();
        self.scratch_lvl_visiting = visiting;
        res
    }

    fn decode_expr(&mut self, mod_idx: usize, root_ptr: u64) -> Result<u32, OleanError> {
        if let Some(id) = self.modules[mod_idx].expr_memo.get_copy(root_ptr) {
            return Ok(id);
        }
        let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
        let mut visiting = std::mem::take(&mut self.scratch_expr_visiting);
        visiting.clear();
        let res = (|| -> Result<u32, OleanError> {
            while let Some((ptr, expanded)) = stack.pop() {
                if self.modules[mod_idx].expr_memo.contains_key(&ptr) {
                    visiting.remove(&ptr);
                    continue;
                }
                if !expanded {
                    if !visiting.insert(ptr) {
                        return Err(OleanError::Format(format!("cyclic Expr 0x{:x}", ptr)));
                    }
                    stack.push((ptr, true));
                    let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                    let mut children = [0u64; 3];
                    let mut nc = 0usize;
                    match ctor.tag {
                        0 if ctor.num_objs == 1 => {}
                        1 => return Err(OleanError::Format("forbidden Expr.fvar".into())),
                        2 => return Err(OleanError::Format("forbidden Expr.mvar".into())),
                        3 if ctor.num_objs == 1 => {}
                        4 if ctor.num_objs == 2 => {}
                        5 if ctor.num_objs == 2 => {
                            children[0] = ctor.obj(1)?;
                            children[1] = ctor.obj(0)?;
                            nc = 2;
                        }
                        6 | 7 if ctor.num_objs == 3 && ctor.scalars().len() >= 9 => {
                            children[0] = ctor.obj(2)?;
                            children[1] = ctor.obj(1)?;
                            nc = 2;
                        }
                        8 if ctor.num_objs == 4 && ctor.scalars().len() >= 9 => {
                            children[0] = ctor.obj(3)?;
                            children[1] = ctor.obj(2)?;
                            children[2] = ctor.obj(1)?;
                            nc = 3;
                        }
                        9 if ctor.num_objs == 1 => {}
                        10 if ctor.num_objs == 2 => {
                            children[0] = ctor.obj(1)?;
                            nc = 1;
                        }
                        11 if ctor.num_objs == 3 => {
                            children[0] = ctor.obj(2)?;
                            nc = 1;
                        }
                        t => return Err(OleanError::Format(format!("invalid/corrupt Expr tag {t}"))),
                    }
                    for &child in &children[..nc] {
                        if !self.modules[mod_idx].expr_memo.contains_key(&child) {
                            if visiting.contains(&child) {
                                return Err(OleanError::Format("cyclic Expr".into()));
                            }
                            stack.push((child, false));
                        }
                    }
                } else {
                    let (tag, objs, sc8) = {
                        let ctor = self.modules[mod_idx].chain.read_ctor(ptr)?;
                        let mut objs = [0u64; 4];
                        for i in 0..ctor.num_objs.min(4) {
                            objs[i] = ctor.obj(i)?;
                        }
                        let sc8 = if ctor.scalars().len() > 8 { ctor.scalar_u8(8)? } else { 0 };
                        (ctor.tag, objs, sc8)
                    };
                    if tag == 10 {
                        let inner = self.modules[mod_idx].expr_memo[&objs[1]];
                        self.modules[mod_idx].expr_memo.insert(ptr, inner);
                        visiting.remove(&ptr);
                        continue;
                    }
                    let node = match tag {
                        0 => {
                            let i = self.modules[mod_idx].chain.read_nat_u64(objs[0])?;
                            if i >= u32::MAX as u64 {
                                return Err(OleanError::Format("bvar overflow".into()));
                            }
                            ExprNode::BVar(i as u32)
                        }
                        3 => ExprNode::Sort(self.decode_level(mod_idx, objs[0])?),
                        4 => {
                            let nm = self.decode_name(mod_idx, objs[0])?;
                            let mut lp = std::mem::take(&mut self.scratch_list_ptrs);
                            if let Err(e) = self.modules[mod_idx].chain.read_list_ptrs_into(objs[1], &mut lp) {
                                self.scratch_list_ptrs = lp;
                                return Err(e);
                            }
                            let mut ls = Vec::with_capacity(lp.len());
                            for &p in &lp {
                                match self.decode_level(mod_idx, p) {
                                    Ok(l) => ls.push(l),
                                    Err(e) => {
                                        self.scratch_list_ptrs = lp;
                                        return Err(e);
                                    }
                                }
                            }
                            self.scratch_list_ptrs = lp;
                            ExprNode::Const { name: nm, ls }
                        }
                        5 => ExprNode::App {
                            fn_idx: self.modules[mod_idx].expr_memo[&objs[0]],
                            arg_idx: self.modules[mod_idx].expr_memo[&objs[1]],
                        },
                        6 => ExprNode::Lam {
                            name: self.decode_name(mod_idx, objs[0])?,
                            bi: decode_binder_info(sc8)?,
                            ty: self.modules[mod_idx].expr_memo[&objs[1]],
                            body: self.modules[mod_idx].expr_memo[&objs[2]],
                        },
                        7 => ExprNode::Forall {
                            name: self.decode_name(mod_idx, objs[0])?,
                            bi: decode_binder_info(sc8)?,
                            ty: self.modules[mod_idx].expr_memo[&objs[1]],
                            body: self.modules[mod_idx].expr_memo[&objs[2]],
                        },
                        8 => ExprNode::Let {
                            name: self.decode_name(mod_idx, objs[0])?,
                            non_dep: sc8 != 0,
                            ty: self.modules[mod_idx].expr_memo[&objs[1]],
                            val: self.modules[mod_idx].expr_memo[&objs[2]],
                            body: self.modules[mod_idx].expr_memo[&objs[3]],
                        },
                        9 => {
                            let lc = self.modules[mod_idx].chain.read_ctor(objs[0])?;
                            if lc.num_objs != 1 {
                                return Err(OleanError::Format("corrupt Literal".into()));
                            }
                            match lc.tag {
                                0 => {
                                    let dec = self.modules[mod_idx].chain.read_nat_decimal(lc.obj(0)?)?;
                                    if dec.len() > MAX_NAT_LIT_DIGITS {
                                        return Err(OleanError::Format("nat literal overflow".into()));
                                    }
                                    ExprNode::LitNat(dec)
                                }
                                1 => ExprNode::LitStr(
                                    self.modules[mod_idx].chain.read_string(lc.obj(0)?)?.to_string(),
                                ),
                                other => return Err(OleanError::Format(format!("invalid Literal tag {other}"))),
                            }
                        }
                        11 => {
                            let sname = self.decode_name(mod_idx, objs[0])?;
                            let idx = u32::try_from(self.modules[mod_idx].chain.read_nat_u64(objs[1])?)
                                .map_err(|_| OleanError::Format("proj index overflow".into()))?;
                            ExprNode::Proj {
                                sname,
                                idx,
                                s: self.modules[mod_idx].expr_memo[&objs[2]],
                            }
                        }
                        _ => unreachable!(),
                    };
                    let id = self.intern_expr_node(node)?;
                    self.modules[mod_idx].expr_memo.insert(ptr, id);
                    visiting.remove(&ptr);
                }
            }
            self.modules[mod_idx]
                .expr_memo
                .get_copy(root_ptr)
                .ok_or_else(|| OleanError::Format("failed to decode Expr".into()))
        })();
        self.scratch_expr_visiting = visiting;
        res
    }

    fn decode_and_collect_deps(
        &mut self,
        mod_idx: usize,
        root_ptr: u64,
        out_deps: &mut Vec<u32>,
    ) -> Result<u32, OleanError> {
        let root_id = self.decode_expr(mod_idx, root_ptr)?;
        if self.scratch_seen_ir.len() < self.exprs.len() {
            self.scratch_seen_ir.resize(self.exprs.len(), 0);
        }
        self.scratch_seen_gen = self.scratch_seen_gen.wrapping_add(1);
        if self.scratch_seen_gen == 0 {
            self.scratch_seen_ir.fill(0);
            self.scratch_seen_gen = 1;
        }
        let gen = self.scratch_seen_gen;
        let mut seen_const = std::mem::take(&mut self.scratch_seen_const);
        seen_const.clear();
        let mut stack = std::mem::take(&mut self.scratch_ir_stack);
        stack.clear();
        stack.push(root_id);
        let mut need_nat = false;
        let mut need_str = false;
        while let Some(eid) = stack.pop() {
            if self.scratch_seen_ir[eid as usize] == gen {
                continue;
            }
            self.scratch_seen_ir[eid as usize] = gen;
            match &self.exprs[eid as usize] {
                ExprNode::BVar(_) | ExprNode::Sort(_) => {}
                ExprNode::Const { name, .. } => {
                    if seen_const.insert(*name) {
                        out_deps.push(*name);
                    }
                }
                ExprNode::App { fn_idx, arg_idx } => {
                    stack.push(*arg_idx);
                    stack.push(*fn_idx);
                }
                ExprNode::Lam { ty, body, .. } | ExprNode::Forall { ty, body, .. } => {
                    stack.push(*body);
                    stack.push(*ty);
                }
                ExprNode::Let { ty, val, body, .. } => {
                    stack.push(*body);
                    stack.push(*val);
                    stack.push(*ty);
                }
                ExprNode::LitNat(_) => need_nat = true,
                ExprNode::LitStr(_) => need_str = true,
                ExprNode::Proj { sname, s, .. } => {
                    if seen_const.insert(*sname) {
                        out_deps.push(*sname);
                    }
                    stack.push(*s);
                }
            }
        }
        self.scratch_ir_stack = stack;
        if need_nat && self.lookup_slot(self.nat_id)?.is_some() && seen_const.insert(self.nat_id) {
            out_deps.push(self.nat_id);
        }
        if need_str {
            for nm in self.str_dep_ids {
                if self.lookup_slot(nm)?.is_some() && seen_const.insert(nm) {
                    out_deps.push(nm);
                }
            }
        }
        self.scratch_seen_const = seen_const;
        Ok(root_id)
    }

    fn resolve_leader(&mut self, raw_name: u32) -> Result<Option<u32>, OleanError> {
        let Some(cref) = self.entry_for(raw_name)? else {
            return Ok(None);
        };
        let mi = cref.mod_idx as usize;
        match cref.ci_tag {
            5 => {
                let all_ptr = self.modules[mi].chain.read_ctor(cref.val_ptr)?.obj(3)?;
                let all = self.decode_name_list(mi, all_ptr)?;
                Ok(Some(all.first().copied().unwrap_or(raw_name)))
            }
            6 => {
                let ind_ptr = self.modules[mi].chain.read_ctor(cref.val_ptr)?.obj(1)?;
                let ind_nm = self.decode_name(mi, ind_ptr)?;
                if let Some(icref) = self.entry_for(ind_nm)? {
                    if icref.ci_tag == 5 {
                        let im = icref.mod_idx as usize;
                        let all_ptr = self.modules[im].chain.read_ctor(icref.val_ptr)?.obj(3)?;
                        let all = self.decode_name_list(im, all_ptr)?;
                        return Ok(Some(all.first().copied().unwrap_or(ind_nm)));
                    }
                }
                Ok(Some(ind_nm))
            }
            7 => {
                let all_ptr = self.modules[mi].chain.read_ctor(cref.val_ptr)?.obj(1)?;
                let all = self.decode_name_list(mi, all_ptr)?;
                Ok(Some(all.first().copied().unwrap_or(raw_name)))
            }
            4 => Ok(Some(self.quot_id)),
            1 => {
                let (sb, all_ptr) = {
                    let v = self.modules[mi].chain.read_ctor(cref.val_ptr)?;
                    (v.scalar_u8(0)?, v.obj(3)?)
                };
                if decode_safety(sb)? != DeclSafety::Safe {
                    let all = self.decode_name_list(mi, all_ptr)?;
                    if all.len() > 1 && all.contains(&raw_name) {
                        return Ok(Some(all[0]));
                    }
                }
                Ok(Some(raw_name))
            }
            0 | 2 | 3 => Ok(Some(raw_name)),
            other => Err(OleanError::Format(format!("invalid ConstantInfo tag {other}"))),
        }
    }

    fn read_cval_ptrs(&self, cref: ConstEntry) -> Result<(u64, u64, u64), OleanError> {
        let chain = &self.modules[cref.mod_idx as usize].chain;
        let v = chain.read_ctor(cref.val_ptr)?;
        let cv = chain.read_ctor(v.obj(0)?)?;
        if cv.tag != 0 || cv.num_objs != 3 {
            return Err(OleanError::Format("corrupt ConstantVal".into()));
        }
        Ok((cv.obj(0)?, cv.obj(1)?, cv.obj(2)?))
    }

    fn is_in_target_mod(&mut self, gid: u32) -> Result<bool, OleanError> {
        Ok(self.lookup_slot(gid)?.is_some_and(|s| self.ctable.first_mod[s] == self.target_mod_idx))
    }

    fn export_const(&mut self, raw_name: u32) -> Result<(), OleanError> {
        let Some(root_leader) = self.resolve_leader(raw_name)? else {
            return Ok(());
        };
        if self.emitted_leaders.contains(&root_leader) {
            return Ok(());
        }
        enum Work {
            Start(u32),
            Emit(u32),
        }
        let mut stack = vec![Work::Start(root_leader)];
        while let Some(item) = stack.pop() {
            match item {
                Work::Start(leader) => {
                    if self.emitted_leaders.contains(&leader) || self.in_progress.contains(&leader) {
                        continue;
                    }
                    let Some(cref) = self.entry_for(leader)? else {
                        return Err(OleanError::Format(format!(
                            "constant disappeared from env: {}",
                            format_name(&self.pool, leader)
                        )));
                    };
                    let mi = cref.mod_idx as usize;
                    self.in_progress.insert(leader);
                    stack.push(Work::Emit(leader));
                    let mut dep_names = Vec::new();
                    match cref.ci_tag {
                        0 => {
                            let (_, _, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let _ = self.decode_and_collect_deps(mi, ty_ptr, &mut dep_names)?;
                        }
                        4 => {
                            if !self.quot_emitted {
                                dep_names.push(self.eq_id);
                            }
                        }
                        2 | 3 => {
                            let emit_full = self.mode == ExportMode::Full || self.is_in_target_mod(leader)?;
                            let (_, _, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let _ = self.decode_and_collect_deps(mi, ty_ptr, &mut dep_names)?;
                            if emit_full {
                                let vp = self.modules[mi].chain.read_ctor(cref.val_ptr)?.obj(1)?;
                                let _ = self.decode_and_collect_deps(mi, vp, &mut dep_names)?;
                            }
                        }
                        1 => {
                            let (sb, all_ptr, val_expr_ptr) = {
                                let v = self.modules[mi].chain.read_ctor(cref.val_ptr)?;
                                (v.scalar_u8(0)?, v.obj(3)?, v.obj(1)?)
                            };
                            if decode_safety(sb)? != DeclSafety::Safe {
                                let all = self.decode_name_list(mi, all_ptr)?;
                                // Lean 4 can emit standalone `*.rec._@*` helper defs whose `all`
                                // field carries the parent inductive name(s) instead of `leader`.
                                let all_names = if all.is_empty() || !all.contains(&leader) {
                                    vec![leader]
                                } else {
                                    all
                                };
                                for &n in &all_names {
                                    let Some(dref) = self.entry_for(n)? else {
                                        return Err(OleanError::Format("mutual def member missing".into()));
                                    };
                                    if dref.ci_tag != 1 {
                                        let summary: Vec<String> = all_names
                                            .iter()
                                            .map(|&m| {
                                                let t = self.entry_for(m).ok().flatten().map(|e| e.ci_tag);
                                                format!("{}:{t:?}", format_name(&self.pool, m))
                                            })
                                            .collect();
                                        return Err(OleanError::Format(format!(
                                            "mutual def member is not defnInfo: leader={} member={} tag={} all={summary:?}",
                                            format_name(&self.pool, leader),
                                            format_name(&self.pool, n),
                                            dref.ci_tag
                                        )));
                                    }
                                    let dmi = dref.mod_idx as usize;
                                    let (_, _, ty_ptr) = self.read_cval_ptrs(dref)?;
                                    let dvp = self.modules[dmi].chain.read_ctor(dref.val_ptr)?.obj(1)?;
                                    let _ = self.decode_and_collect_deps(dmi, ty_ptr, &mut dep_names)?;
                                    let _ = self.decode_and_collect_deps(dmi, dvp, &mut dep_names)?;
                                }
                            } else {
                                let (_, _, ty_ptr) = self.read_cval_ptrs(cref)?;
                                let _ = self.decode_and_collect_deps(mi, ty_ptr, &mut dep_names)?;
                                let _ = self.decode_and_collect_deps(mi, val_expr_ptr, &mut dep_names)?;
                            }
                        }
                        5 => {
                            let all_ptr = self.modules[mi].chain.read_ctor(cref.val_ptr)?.obj(3)?;
                            let all = self.decode_name_list(mi, all_ptr)?;
                            let all_names = if all.is_empty() { vec![leader] } else { all };
                            for n in all_names {
                                let Some(iref) = self.entry_for(n)? else {
                                    return Err(OleanError::Format("mutual inductive member missing".into()));
                                };
                                if iref.ci_tag != 5 {
                                    return Err(OleanError::Format("mutual inductive member not inductInfo".into()));
                                }
                                let imi = iref.mod_idx as usize;
                                let (_, _, ity_ptr) = self.read_cval_ptrs(iref)?;
                                let _ = self.decode_and_collect_deps(imi, ity_ptr, &mut dep_names)?;
                                let ctors_ptr = self.modules[imi].chain.read_ctor(iref.val_ptr)?.obj(4)?;
                                let ctors = self.decode_name_list(imi, ctors_ptr)?;
                                for cn in ctors {
                                    let Some(ctor_ref) = self.entry_for(cn)? else {
                                        return Err(OleanError::Format("constructor missing".into()));
                                    };
                                    if ctor_ref.ci_tag != 6 {
                                        return Err(OleanError::Format("constructor not ctorInfo".into()));
                                    }
                                    let cmi = ctor_ref.mod_idx as usize;
                                    let (_, _, cty_ptr) = self.read_cval_ptrs(ctor_ref)?;
                                    let _ = self.decode_and_collect_deps(cmi, cty_ptr, &mut dep_names)?;
                                }
                            }
                        }
                        6 | 7 => {}
                        other => return Err(OleanError::Format(format!("invalid ConstantInfo tag {other}"))),
                    }
                    let mut dep_leaders = Vec::with_capacity(dep_names.len());
                    for d in dep_names {
                        if let Some(dl) = self.resolve_leader(d)? {
                            if dl != leader {
                                dep_leaders.push(dl);
                            }
                        }
                    }
                    for dl in dep_leaders.into_iter().rev() {
                        stack.push(Work::Start(dl));
                    }
                }
                Work::Emit(leader) => {
                    let cref = self.entry_for(leader)?.unwrap();
                    let mi = cref.mod_idx as usize;
                    match cref.ci_tag {
                        0 => {
                            let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let is_unsafe = self.modules[mi].chain.read_ctor(cref.val_ptr)?.scalar_u8(0)? != 0;
                            let name = self.decode_name(mi, nm_ptr)?;
                            let lparams = self.decode_name_list(mi, lps_ptr)?;
                            let ty = self.decode_expr(mi, ty_ptr)?;
                            self.decls.push(DeclNode::Axiom { name, lparams, ty, is_unsafe });
                            self.emitted_leaders.insert(leader);
                        }
                        4 => {
                            if !self.quot_emitted {
                                self.decls.push(DeclNode::Quot);
                                self.quot_emitted = true;
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        2 => {
                            let emit_full = self.mode == ExportMode::Full || self.is_in_target_mod(leader)?;
                            let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let name = self.decode_name(mi, nm_ptr)?;
                            let lparams = self.decode_name_list(mi, lps_ptr)?;
                            let ty = self.decode_expr(mi, ty_ptr)?;
                            if emit_full {
                                let vp = self.modules[mi].chain.read_ctor(cref.val_ptr)?.obj(1)?;
                                let val = self.decode_expr(mi, vp)?;
                                self.decls.push(DeclNode::Thm { name, lparams, ty, val });
                            } else {
                                self.decls.push(DeclNode::Axiom { name, lparams, ty, is_unsafe: false });
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        3 => {
                            let emit_full = self.mode == ExportMode::Full || self.is_in_target_mod(leader)?;
                            let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                            let (vp, is_unsafe) = {
                                let v = self.modules[mi].chain.read_ctor(cref.val_ptr)?;
                                (v.obj(1)?, v.scalar_u8(0)? != 0)
                            };
                            let name = self.decode_name(mi, nm_ptr)?;
                            let lparams = self.decode_name_list(mi, lps_ptr)?;
                            let ty = self.decode_expr(mi, ty_ptr)?;
                            if emit_full {
                                let val = self.decode_expr(mi, vp)?;
                                self.decls.push(DeclNode::Opaque { name, lparams, ty, val, is_unsafe });
                            } else {
                                self.decls.push(DeclNode::Axiom { name, lparams, ty, is_unsafe });
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        1 => {
                            let (sb, all_ptr) = {
                                let v = self.modules[mi].chain.read_ctor(cref.val_ptr)?;
                                (v.scalar_u8(0)?, v.obj(3)?)
                            };
                            let safety = decode_safety(sb)?;
                            if safety != DeclSafety::Safe {
                                let all = self.decode_name_list(mi, all_ptr)?;
                                let all_names = if all.is_empty() || !all.contains(&leader) {
                                    vec![leader]
                                } else {
                                    all
                                };
                                let mut items = Vec::with_capacity(all_names.len());
                                for &n in &all_names {
                                    let dref = self.entry_for(n)?.unwrap();
                                    let dmi = dref.mod_idx as usize;
                                    let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(dref)?;
                                    let (vp, hp, dsb) = {
                                        let v = self.modules[dmi].chain.read_ctor(dref.val_ptr)?;
                                        (v.obj(1)?, v.obj(2)?, v.scalar_u8(0)?)
                                    };
                                    let hints = decode_hints(&self.modules[dmi].chain, hp)?;
                                    let d_safety = decode_safety(dsb)?;
                                    let name = self.decode_name(dmi, nm_ptr)?;
                                    let lparams = self.decode_name_list(dmi, lps_ptr)?;
                                    let ty = self.decode_expr(dmi, ty_ptr)?;
                                    let val = self.decode_expr(dmi, vp)?;
                                    items.push(MutDefItemNode { name, lparams, ty, val, hints, safety: d_safety });
                                }
                                self.decls.push(DeclNode::MutualDef { items });
                            } else {
                                let (nm_ptr, lps_ptr, ty_ptr) = self.read_cval_ptrs(cref)?;
                                let (vp, hp) = {
                                    let v = self.modules[mi].chain.read_ctor(cref.val_ptr)?;
                                    (v.obj(1)?, v.obj(2)?)
                                };
                                let hints = decode_hints(&self.modules[mi].chain, hp)?;
                                let name = self.decode_name(mi, nm_ptr)?;
                                let lparams = self.decode_name_list(mi, lps_ptr)?;
                                let ty = self.decode_expr(mi, ty_ptr)?;
                                let val = self.decode_expr(mi, vp)?;
                                self.decls.push(DeclNode::Def { name, lparams, ty, val, hints, safety });
                            }
                            self.emitted_leaders.insert(leader);
                        }
                        5 => {
                            let (_, iv_lps_ptr, _) = self.read_cval_ptrs(cref)?;
                            let (np_ptr, all_ptr, is_unsafe) = {
                                let v = self.modules[mi].chain.read_ctor(cref.val_ptr)?;
                                (v.obj(1)?, v.obj(3)?, v.scalar_u8(1)? != 0)
                            };
                            let num_params = u32::try_from(self.modules[mi].chain.read_nat_u64(np_ptr)?)
                                .map_err(|_| OleanError::Format("numParams overflow".into()))?;
                            let lparams = self.decode_name_list(mi, iv_lps_ptr)?;
                            let all = self.decode_name_list(mi, all_ptr)?;
                            let all_names = if all.is_empty() { vec![leader] } else { all };
                            let mut ir_types = Vec::with_capacity(all_names.len());
                            for n in all_names {
                                let iref = self.entry_for(n)?.unwrap();
                                let imi = iref.mod_idx as usize;
                                let (inm_ptr, _, ity_ptr) = self.read_cval_ptrs(iref)?;
                                let ctors_ptr = self.modules[imi].chain.read_ctor(iref.val_ptr)?.obj(4)?;
                                let inm = self.decode_name(imi, inm_ptr)?;
                                let ity = self.decode_expr(imi, ity_ptr)?;
                                let ctor_names = self.decode_name_list(imi, ctors_ptr)?;
                                let mut ir_ctors = Vec::with_capacity(ctor_names.len());
                                for cn in ctor_names {
                                    let cref_c = self.entry_for(cn)?.unwrap();
                                    let cmi = cref_c.mod_idx as usize;
                                    let (cnm_ptr, _, cty_ptr) = self.read_cval_ptrs(cref_c)?;
                                    let cnm = self.decode_name(cmi, cnm_ptr)?;
                                    let cty = self.decode_expr(cmi, cty_ptr)?;
                                    ir_ctors.push(IndCtorNode { name: cnm, ty: cty });
                                }
                                ir_types.push(IndTypeNode { name: inm, ty: ity, ctors: ir_ctors });
                            }
                            self.decls.push(DeclNode::Induct { lparams, num_params, is_unsafe, types: ir_types });
                            self.emitted_leaders.insert(leader);
                        }
                        6 | 7 => {}
                        _ => {}
                    }
                    self.in_progress.remove(&leader);
                }
            }
        }
        Ok(())
    }
}

struct CrawlState {
    queue: Vec<(String, PathBuf)>,
    queued: FastSet<String>,
    loaded: FastMap<String, ParModule>,
    in_flight: usize,
    err: Option<OleanError>,
}

pub(crate) fn export_module_parallel(
    module: &str,
    search_paths: &[&Path],
    mode: ExportMode,
    jobs: usize,
) -> Result<Loaded, OleanError> {
    let (target_key, target_rel) = mod_key_from_dotted(module)?;
    let search_owned: Vec<PathBuf> = search_paths.iter().map(|p| p.to_path_buf()).collect();
    let max_threads = jobs.clamp(1, 8);

    // 1. Single-scope dynamic work-stealing DAG crawl (ZERO wave thread-respawns!).
    let mut loaded_by_key: FastMap<String, ParModule> = if max_threads == 1 {
        let mut loaded = FastMap::default();
        let mut queued = FastSet::default();
        let mut stack = vec![(target_key.clone(), target_rel)];
        queued.insert(target_key.clone());
        while let Some((k, rel)) = stack.pop() {
            let m = load_one_module(&rel, &search_owned)?;
            for (ik, irel) in &m.imports {
                if queued.insert(ik.clone()) {
                    stack.push((ik.clone(), irel.clone()));
                }
            }
            loaded.insert(k, m);
        }
        loaded
    } else {
        let mut queued = FastSet::default();
        queued.insert(target_key.clone());
        let shared = (
            Mutex::new(CrawlState {
                queue: vec![(target_key.clone(), target_rel)],
                queued,
                loaded: FastMap::default(),
                in_flight: 0,
                err: None,
            }),
            Condvar::new(),
        );
        let worker_fn = || {
            let (mtx, cv) = &shared;
            loop {
                let task = {
                    let mut st = mtx.lock().unwrap();
                    loop {
                        if st.err.is_some() {
                            return;
                        }
                        if let Some(item) = st.queue.pop() {
                            st.in_flight += 1;
                            break Some(item);
                        }
                        if st.in_flight == 0 {
                            cv.notify_all();
                            return;
                        }
                        st = cv.wait(st).unwrap();
                    }
                };
                let (k, rel) = task.unwrap();
                let res = load_one_module(&rel, &search_owned);
                let mut st = mtx.lock().unwrap();
                st.in_flight -= 1;
                match res {
                    Ok(m) => {
                        let mut pushed = 0usize;
                        for (ik, irel) in &m.imports {
                            if st.queued.insert(ik.clone()) {
                                st.queue.push((ik.clone(), irel.clone()));
                                pushed += 1;
                            }
                        }
                        st.loaded.insert(k, m);
                        if pushed > 0 || (st.queue.is_empty() && st.in_flight == 0) {
                            cv.notify_all();
                        }
                    }
                    Err(e) => {
                        if st.err.is_none() {
                            st.err = Some(e);
                        }
                        cv.notify_all();
                        return;
                    }
                }
            }
        };
        let helpers = max_threads.min(8) - 1;
        thread::scope(|s| {
            let mut hs = Vec::with_capacity(helpers);
            for _ in 0..helpers {
                hs.push(s.spawn(worker_fn));
            }
            worker_fn();
            for h in hs {
                let _ = h.join();
            }
        });
        let st = shared.0.into_inner().unwrap();
        if let Some(e) = st.err {
            return Err(e);
        }
        st.loaded
    };

    // 2. Exact `importModulesCore` DFS postorder + cycle rejection.
    let mut modules: Vec<ParModule> = Vec::with_capacity(loaded_by_key.len());
    let mut mod_idx_by_key: FastMap<String, usize> = FastMap::default();
    let mut in_prog: FastSet<String> = FastSet::default();
    enum Frame {
        Enter(String),
        Finish(String),
    }
    let mut dfs = vec![Frame::Enter(target_key.clone())];
    while let Some(fr) = dfs.pop() {
        match fr {
            Frame::Enter(k) => {
                if mod_idx_by_key.contains_key(&k) {
                    continue;
                }
                if !in_prog.insert(k.clone()) {
                    return Err(OleanError::Format(format!(
                        "cyclic module import involving '{}'",
                        k.replace('\x1f', ".")
                    )));
                }
                let imps: Vec<String> = loaded_by_key[&k].imports.iter().map(|(ik, _)| ik.clone()).collect();
                dfs.push(Frame::Finish(k));
                for ik in imps.into_iter().rev() {
                    if !mod_idx_by_key.contains_key(&ik) {
                        dfs.push(Frame::Enter(ik));
                    }
                }
            }
            Frame::Finish(k) => {
                in_prog.remove(&k);
                let m = loaded_by_key.remove(&k).unwrap();
                let idx = modules.len();
                modules.push(m);
                mod_idx_by_key.insert(k, idx);
            }
        }
    }

    let target_mod_idx = *mod_idx_by_key
        .get(&target_key)
        .ok_or_else(|| OleanError::Format("target module missing after import".into()))?;
    let lean_version = modules[target_mod_idx].chain.lean_version().to_string();

    let mut official_435 = true;
    let mut loaded_files = Vec::new();
    let mut total_consts = 0usize;
    for m in &modules {
        official_435 &= m.official_435;
        loaded_files.extend(m.files.iter().cloned());
        total_consts += m.consts.len();
    }

    // 3. Build flat zero-`NamePool` `ConstTable` in exact `finalizeImport` postorder!
    let mut ctable = ConstTable::new(total_consts.max(64));
    let mut list_scratch = Vec::with_capacity(16);
    for mod_idx in 0..modules.len() {
        let len = modules[mod_idx].consts.len();
        for i in 0..len {
            let (nh, np, ci_tag, val_ptr) = modules[mod_idx].consts[i];
            ctable.insert_or_update(&mut modules, mod_idx as u32, nh, np, ci_tag, val_ptr, &mut list_scratch)?;
        }
    }

    // 4. Decode ONLY the target module's constant names + reachable transitive deps!
    let mut pool = NamePool::with_capacity(512, 16_384);
    let mut intern_dotted = |dotted: &str| -> Result<u32, OleanError> {
        let mut cur = 0u32;
        for seg in dotted.split('.') {
            cur = pool.intern_str(cur, seg)?;
        }
        Ok(cur)
    };
    let nat_id = intern_dotted("Nat")?;
    let str_dep_ids = [
        intern_dotted("String")?,
        intern_dotted("String.ofList")?,
        intern_dotted("String.mk")?,
        intern_dotted("Char.ofNat")?,
    ];
    let eq_id = intern_dotted("Eq")?;
    let quot_id = intern_dotted("Quot")?;

    let target_ptrs: Vec<u64> = modules[target_mod_idx].consts.iter().map(|c| c.1).collect();
    let mut target_const_names = Vec::with_capacity(target_ptrs.len());
    {
        let tm = &mut modules[target_mod_idx];
        for np in target_ptrs {
            target_const_names.push(decode_name_into(&tm.chain, np, &mut pool, &mut tm.name_memo)?);
        }
    }

    let mut level_intern = FastMap::default();
    level_intern.insert(LevelNode::Zero, 0);
    let mut exporter = ParExporter {
        pool,
        modules,
        ctable,
        target_mod_idx: target_mod_idx as u32,
        mode,
        nat_id,
        str_dep_ids,
        eq_id,
        quot_id,
        slot_by_gid: Vec::with_capacity(1024),
        levels: vec![LevelNode::Zero],
        level_intern,
        exprs: Vec::new(),
        expr_intern: FastMap::default(),
        decls: Vec::new(),
        emitted_leaders: FastSet::default(),
        in_progress: FastSet::default(),
        quot_emitted: false,
        scratch_lvl_visiting: PtrSet::default(),
        scratch_expr_visiting: PtrSet::default(),
        scratch_list_ptrs: list_scratch,
        scratch_seen_ir: Vec::new(),
        scratch_seen_gen: 0,
        scratch_seen_const: FastSet::default(),
        scratch_ir_stack: Vec::with_capacity(128),
    };

    for cname in target_const_names {
        exporter.export_const(cname)?;
    }

    let modules_loaded = exporter.modules.len();
    Ok(Loaded {
        raw_pool: exporter.pool,
        levels: exporter.levels,
        exprs: exporter.exprs,
        decls: exporter.decls,
        modules_loaded,
        lean_version,
        official_435,
        loaded_files,
    })
}
