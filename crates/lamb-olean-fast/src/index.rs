//! Loader indexes. Module-local pointers are transient. String storage is
//! allocated exactly once per distinct (parent, segment) in the global pool.
use lamb_olean_adapter::{NameNode, OleanError};
use std::collections::{hash_map::RandomState, HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};
use std::ops::Index;

const HASH_MUL: u64 = 0x517c_c1b7_2722_0a95;
const PTR_MUL: u64 = 0x9e37_79b9_7f4a_7c15;

thread_local! {
    /// Per-thread unguessable seed initialized once from OS randomness, avoiding
    /// repeated `RandomState::new()` calls inside per-module maps and short stacks.
    static TLS_SEED: u64 = RandomState::new().hash_one(PTR_MUL);
}

#[inline(always)]
fn tls_seed() -> u64 {
    TLS_SEED.with(|&s| s)
}

#[inline(always)]
fn mix64(h: u64, w: u64) -> u64 {
    (h ^ w).wrapping_mul(HASH_MUL)
}

#[inline(always)]
fn hash_bytes(mut h: u64, bytes: &[u8]) -> u64 {
    h = mix64(h, bytes.len() as u64);
    let mut i = 0usize;
    let len = bytes.len();
    while i + 8 <= len {
        let w = u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
        h = mix64(h, w);
        i += 8;
    }
    if i < len {
        let mut tail = [0u8; 8];
        tail[..len - i].copy_from_slice(&bytes[i..]);
        h = mix64(h, u64::from_le_bytes(tail));
    }
    h ^ (h >> 32)
}

/// Fast keyed multiply-xorshift hasher (zero extra deps, zero per-map syscall,
/// collision-resistant via thread-local random seed).
#[derive(Clone, Copy)]
pub struct FastBuildHasher {
    seed: u64,
}

impl Default for FastBuildHasher {
    #[inline(always)]
    fn default() -> Self {
        Self { seed: tls_seed() }
    }
}

pub struct FastHasher(u64);

impl Hasher for FastHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        self.0 = mix64(self.0, bytes.len() as u64);
        let chunks = bytes.chunks_exact(8);
        let rem = chunks.remainder();
        for c in chunks {
            self.0 = mix64(self.0, u64::from_le_bytes(c.try_into().unwrap()));
        }
        if !rem.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rem.len()].copy_from_slice(rem);
            self.0 = mix64(self.0, u64::from_le_bytes(tail));
        }
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.0 = mix64(self.0, i as u64);
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = mix64(self.0, i);
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.0 = mix64(self.0, i as u64);
    }
}

impl BuildHasher for FastBuildHasher {
    type Hasher = FastHasher;
    #[inline(always)]
    fn build_hasher(&self) -> Self::Hasher {
        FastHasher(self.seed)
    }
}

pub type FastMap<K, V> = HashMap<K, V, FastBuildHasher>;
pub type FastSet<K> = HashSet<K, FastBuildHasher>;

/// Flat open-addressed `u64 -> u32` table for non-zero compacted-region pointers.
/// Sentinel `key == 0` marks an empty slot (region pointers are always non-zero
/// and 8-byte aligned).
pub struct PtrMap {
    keys: Vec<u64>,
    vals: Vec<u32>,
    mask: usize,
    len: usize,
    seed: u64,
}

impl Default for PtrMap {
    fn default() -> Self {
        Self::with_capacity(64)
    }
}

impl PtrMap {
    #[inline]
    pub fn new() -> Self {
        Self::with_capacity(64)
    }

    #[inline]
    pub fn with_capacity(est: usize) -> Self {
        let cap = (est.saturating_mul(2)).next_power_of_two().max(32);
        Self {
            keys: vec![0; cap],
            vals: vec![0; cap],
            mask: cap - 1,
            len: 0,
            seed: tls_seed(),
        }
    }

    #[inline(always)]
    fn slot(&self, key: u64) -> usize {
        (((key >> 3).wrapping_mul(PTR_MUL) ^ self.seed) as usize) & self.mask
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        let needed = self.len.saturating_add(additional);
        if needed * 4 >= (self.mask + 1) * 3 {
            let cap = (needed.saturating_mul(2)).next_power_of_two().max(self.mask + 2);
            self.rehash(cap);
        }
    }

    #[cold]
    fn rehash(&mut self, new_cap: usize) {
        let old_keys = std::mem::replace(&mut self.keys, vec![0; new_cap]);
        let old_vals = std::mem::replace(&mut self.vals, vec![0; new_cap]);
        self.mask = new_cap - 1;
        for (k, v) in old_keys.into_iter().zip(old_vals) {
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
    pub fn get_copy(&self, key: u64) -> Option<u32> {
        debug_assert_ne!(key, 0);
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
    pub fn get(&self, key: &u64) -> Option<&u32> {
        let key = *key;
        debug_assert_ne!(key, 0);
        let mut i = self.slot(key);
        loop {
            let k = self.keys[i];
            if k == key {
                return Some(&self.vals[i]);
            }
            if k == 0 {
                return None;
            }
            i = (i + 1) & self.mask;
        }
    }

    #[inline(always)]
    pub fn contains_key(&self, key: &u64) -> bool {
        self.get_copy(*key).is_some()
    }

    #[inline(always)]
    pub fn insert(&mut self, key: u64, val: u32) {
        debug_assert_ne!(key, 0);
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

impl Index<&u64> for PtrMap {
    type Output = u32;
    #[inline(always)]
    fn index(&self, key: &u64) -> &u32 {
        self.get(key).expect("ptr validated in memo")
    }
}

/// Flat open-addressed `u64` set for non-zero, non-`u64::MAX` compacted-region pointers.
/// Sentinel `0` = empty, `u64::MAX` = tombstone.
pub struct PtrSet {
    keys: Vec<u64>,
    mask: usize,
    len: usize,
    filled: usize,
    seed: u64,
}

impl Default for PtrSet {
    fn default() -> Self {
        Self::with_capacity(64)
    }
}

impl PtrSet {
    #[inline]
    pub fn with_capacity(est: usize) -> Self {
        let cap = (est.saturating_mul(2)).next_power_of_two().max(32);
        Self {
            keys: vec![0; cap],
            mask: cap - 1,
            len: 0,
            filled: 0,
            seed: tls_seed(),
        }
    }

    #[inline(always)]
    fn slot(&self, key: u64) -> usize {
        (((key >> 3).wrapping_mul(PTR_MUL) ^ self.seed) as usize) & self.mask
    }

    #[inline]
    pub fn clear(&mut self) {
        if self.filled != 0 {
            self.keys.fill(0);
            self.len = 0;
            self.filled = 0;
        }
    }

    #[cold]
    fn rehash(&mut self, new_cap: usize) {
        let old = std::mem::replace(&mut self.keys, vec![0; new_cap]);
        self.mask = new_cap - 1;
        self.filled = 0;
        for k in old {
            if k != 0 && k != u64::MAX {
                let mut i = self.slot(k);
                while self.keys[i] != 0 {
                    i = (i + 1) & self.mask;
                }
                self.keys[i] = k;
                self.filled += 1;
            }
        }
    }

    #[inline(always)]
    pub fn contains(&self, key: &u64) -> bool {
        let key = *key;
        let mut i = self.slot(key);
        loop {
            let k = self.keys[i];
            if k == key {
                return true;
            }
            if k == 0 {
                return false;
            }
            i = (i + 1) & self.mask;
        }
    }

    #[inline(always)]
    pub fn insert(&mut self, key: u64) -> bool {
        debug_assert!(key != 0 && key != u64::MAX);
        if (self.filled + 1) * 4 >= (self.mask + 1) * 3 {
            let cap = if self.len * 2 < self.mask + 1 {
                self.mask + 1
            } else {
                (self.mask + 1) * 2
            };
            self.rehash(cap);
        }
        let mut i = self.slot(key);
        let mut tomb: Option<usize> = None;
        loop {
            let k = self.keys[i];
            if k == key {
                return false;
            }
            if k == 0 {
                let dst = tomb.unwrap_or(i);
                if tomb.is_none() {
                    self.filled += 1;
                }
                self.keys[dst] = key;
                self.len += 1;
                return true;
            }
            if k == u64::MAX && tomb.is_none() {
                tomb = Some(i);
            }
            i = (i + 1) & self.mask;
        }
    }

    #[inline(always)]
    pub fn remove(&mut self, key: &u64) -> bool {
        let key = *key;
        let mut i = self.slot(key);
        loop {
            let k = self.keys[i];
            if k == key {
                self.keys[i] = u64::MAX;
                self.len -= 1;
                return true;
            }
            if k == 0 {
                return false;
            }
            i = (i + 1) & self.mask;
        }
    }
}

#[derive(Clone, Copy)]
pub enum PoolName {
    Anon,
    Str { p: u32, off: u32, len: u32 },
    Num { p: u32, n: u64 },
}

/// Flat open-addressed `NamePool` with a single contiguous byte arena (zero
/// per-segment `malloc`/`cfree` during `.olean` loading) and packed
/// `(hash_tag << 32) | id` buckets. UTF-8 is validated on every newly inserted
/// segment; hits are guaranteed valid by induction.
pub struct NamePool {
    entries: Vec<PoolName>,
    bytes: String,
    slots: Vec<u64>,
    hashes: Vec<u64>,
    mask: usize,
    seed: u64,
}

impl NamePool {
    pub fn new() -> Self {
        Self::with_capacity(2048, 65_536)
    }

    pub fn with_capacity(slot_cap: usize, byte_cap: usize) -> Self {
        let cap = slot_cap.next_power_of_two().max(64);
        Self {
            entries: vec![PoolName::Anon],
            bytes: String::with_capacity(byte_cap),
            slots: vec![0; cap],
            hashes: vec![0],
            mask: cap - 1,
            seed: tls_seed(),
        }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline(always)]
    pub fn entry(&self, id: u32) -> PoolName {
        self.entries[id as usize]
    }

    #[inline(always)]
    pub fn str_at(&self, off: u32, len: u32) -> &str {
        let start = off as usize;
        let end = start + len as usize;
        // O(1) char-boundary slice on guaranteed-UTF-8 `String` (zero full-string scan, zero unsafe).
        &self.bytes[start..end]
    }

    pub fn materialize_names(&self) -> Vec<NameNode> {
        self.entries
            .iter()
            .map(|&e| match e {
                PoolName::Anon => NameNode::Anon,
                PoolName::Str { p, off, len } => NameNode::Str {
                    p,
                    s: self.str_at(off, len).to_owned(),
                },
                PoolName::Num { p, n } => NameNode::Num { p, n },
            })
            .collect()
    }

    #[inline(always)]
    fn hash_str(seed: u64, p: u32, s: &[u8]) -> u64 {
        hash_bytes(mix64(mix64(seed, 1), p as u64), s)
    }

    #[inline(always)]
    fn hash_num(seed: u64, p: u32, n: u64) -> u64 {
        let h = mix64(mix64(mix64(seed, 2), p as u64), n);
        h ^ (h >> 32)
    }

    #[cold]
    fn grow(&mut self) -> Result<(), OleanError> {
        let new_cap = self
            .slots
            .len()
            .checked_mul(2)
            .ok_or_else(|| OleanError::Format("name table overflow".into()))?;
        let mut slots = vec![0u64; new_cap];
        let mask = new_cap - 1;
        for (id, &h) in self.hashes.iter().enumerate().skip(1) {
            let tag = h & 0xffff_ffff_0000_0000;
            let mut idx = (h as usize) & mask;
            while slots[idx] != 0 {
                idx = (idx + 1) & mask;
            }
            slots[idx] = tag | (id as u64);
        }
        self.slots = slots;
        self.mask = mask;
        Ok(())
    }

    #[inline(always)]
    pub fn intern_str(&mut self, p: u32, s: &str) -> Result<u32, OleanError> {
        let raw = s.as_bytes();
        if raw.is_empty() {
            return Err(OleanError::Format("empty Name.str segment".into()));
        }
        let h = Self::hash_str(self.seed, p, raw);
        let tag = h & 0xffff_ffff_0000_0000;
        let mut idx = (h as usize) & self.mask;
        loop {
            let entry = self.slots[idx];
            if entry == 0 {
                break;
            }
            if (entry & 0xffff_ffff_0000_0000) == tag {
                let id = (entry & 0xffff_ffff) as usize;
                if self.hashes[id] == h {
                    if let PoolName::Str {
                        p: parent,
                        off,
                        len,
                    } = self.entries[id]
                    {
                        if parent == p
                            && len as usize == raw.len()
                            && &self.bytes.as_bytes()[off as usize..off as usize + len as usize]
                                == raw
                        {
                            return Ok(id as u32);
                        }
                    }
                }
            }
            idx = (idx + 1) & self.mask;
        }
        let id = u32::try_from(self.entries.len())
            .map_err(|_| OleanError::Format("name table overflow".into()))?;
        let off = u32::try_from(self.bytes.len())
            .map_err(|_| OleanError::Format("name byte arena overflow".into()))?;
        let len = u32::try_from(raw.len())
            .map_err(|_| OleanError::Format("name segment overflow".into()))?;
        self.bytes.push_str(s);
        self.entries.push(PoolName::Str { p, off, len });
        self.hashes.push(h);
        if self.entries.len() * 4 >= (self.mask + 1) * 3 {
            self.grow()?;
        } else {
            self.slots[idx] = tag | (id as u64);
        }
        Ok(id)
    }

    #[inline(always)]
    pub fn intern_str_bytes(&mut self, p: u32, raw: &[u8]) -> Result<u32, OleanError> {
        if raw.is_empty() {
            return Err(OleanError::Format("empty Name.str segment".into()));
        }
        let h = Self::hash_str(self.seed, p, raw);
        let tag = h & 0xffff_ffff_0000_0000;
        let mut idx = (h as usize) & self.mask;
        loop {
            let entry = self.slots[idx];
            if entry == 0 {
                break;
            }
            if (entry & 0xffff_ffff_0000_0000) == tag {
                let id = (entry & 0xffff_ffff) as usize;
                if self.hashes[id] == h {
                    if let PoolName::Str {
                        p: parent,
                        off,
                        len,
                    } = self.entries[id]
                    {
                        if parent == p
                            && len as usize == raw.len()
                            && &self.bytes.as_bytes()[off as usize..off as usize + len as usize]
                                == raw
                        {
                            return Ok(id as u32);
                        }
                    }
                }
            }
            idx = (idx + 1) & self.mask;
        }
        // Validate UTF-8 once per unique segment (hits are already valid by induction).
        let s = core::str::from_utf8(raw)
            .map_err(|_| OleanError::Format("invalid UTF-8 in Lean string".into()))?;
        let id = u32::try_from(self.entries.len())
            .map_err(|_| OleanError::Format("name table overflow".into()))?;
        let off = u32::try_from(self.bytes.len())
            .map_err(|_| OleanError::Format("name byte arena overflow".into()))?;
        let len = u32::try_from(raw.len())
            .map_err(|_| OleanError::Format("name segment overflow".into()))?;
        self.bytes.push_str(s);
        self.entries.push(PoolName::Str { p, off, len });
        self.hashes.push(h);
        if self.entries.len() * 4 >= (self.mask + 1) * 3 {
            self.grow()?;
        } else {
            self.slots[idx] = tag | (id as u64);
        }
        Ok(id)
    }

    #[inline(always)]
    pub fn intern_num(&mut self, p: u32, n: u64) -> Result<u32, OleanError> {
        let h = Self::hash_num(self.seed, p, n);
        let tag = h & 0xffff_ffff_0000_0000;
        let mut idx = (h as usize) & self.mask;
        loop {
            let entry = self.slots[idx];
            if entry == 0 {
                break;
            }
            if (entry & 0xffff_ffff_0000_0000) == tag {
                let id = (entry & 0xffff_ffff) as usize;
                if self.hashes[id] == h {
                    if let PoolName::Num { p: parent, n: num } = self.entries[id] {
                        if parent == p && num == n {
                            return Ok(id as u32);
                        }
                    }
                }
            }
            idx = (idx + 1) & self.mask;
        }
        let id = u32::try_from(self.entries.len())
            .map_err(|_| OleanError::Format("name table overflow".into()))?;
        self.entries.push(PoolName::Num { p, n });
        self.hashes.push(h);
        if self.entries.len() * 4 >= (self.mask + 1) * 3 {
            self.grow()?;
        } else {
            self.slots[idx] = tag | (id as u64);
        }
        Ok(id)
    }
}

/// Most names and lists are <= 8 elements beyond a previously visited parent.
/// Longer chains lazily spill to a flat `PtrSet` (zero allocation on short paths).
const SHORT: usize = 8;

#[derive(Default)]
pub struct Visiting {
    short: [u64; SHORT],
    count: usize,
    spill: Option<PtrSet>,
}

impl Visiting {
    #[inline(always)]
    pub fn insert(&mut self, ptr: u64) -> bool {
        if self.short[..self.count].contains(&ptr) {
            return false;
        }
        if self.count == SHORT {
            return self.spill.get_or_insert_with(PtrSet::default).insert(ptr);
        }
        self.short[self.count] = ptr;
        self.count += 1;
        true
    }
}

pub struct Stack<T> {
    short: [Option<T>; SHORT],
    spill: Vec<T>,
    count: usize,
}

impl<T> Stack<T> {
    #[inline(always)]
    pub fn new() -> Self {
        Self {
            short: [const { None }; SHORT],
            spill: Vec::new(),
            count: 0,
        }
    }

    #[inline(always)]
    pub fn push(&mut self, item: T) {
        if self.count == SHORT {
            self.spill.push(item);
        } else {
            self.short[self.count] = Some(item);
            self.count += 1;
        }
    }

    #[inline(always)]
    pub fn into_iter(self) -> impl DoubleEndedIterator<Item = T> {
        self.short
            .into_iter()
            .take(self.count)
            .flatten()
            .chain(self.spill)
    }
}

/// Name IDs are dense. All ConstantInfo keys come from the module name
/// arrays already decoded at allocation. Later references may introduce
/// additional names, which correctly return None on lookup.
pub struct ByName<T>(Vec<Option<T>>);

impl<T: Copy> ByName<T> {
    pub fn new(count: usize) -> Self {
        Self(vec![None; count])
    }

    #[allow(dead_code)]
    #[inline(always)]
    pub fn ensure(&mut self, key: u32) {
        let idx = key as usize;
        if idx >= self.0.len() {
            self.0.resize(idx + 1, None);
        }
    }

    #[inline(always)]
    pub fn get(&self, key: &u32) -> Option<&T> {
        self.0.get(*key as usize)?.as_ref()
    }

    #[inline(always)]
    pub fn contains_key(&self, key: &u32) -> bool {
        self.get(key).is_some()
    }

    #[inline(always)]
    pub fn insert(&mut self, key: u32, value: T) {
        self.0[key as usize] = Some(value);
    }

    #[inline(always)]
    pub fn insert_first(&mut self, key: u32, value: T) {
        self.0[key as usize].get_or_insert(value);
    }
}

impl<T: Copy> Index<&u32> for ByName<T> {
    type Output = T;

    #[inline(always)]
    fn index(&self, key: &u32) -> &T {
        self.get(key)
            .expect("constant validated during dependency traversal")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stable_ids_across_resizes() {
        let mut names = NamePool::new();
        for _ in 0..2 {
            for i in 0..8200 {
                let p = i % 2;
                assert_eq!(names.intern_str(p, &i.to_string()).unwrap(), 2 * i + 1);
                assert_eq!(names.intern_num(p, u64::from(i)).unwrap(), 2 * i + 2);
            }
        }
        assert_eq!(names.len(), 16401);
        assert!(names.intern_str(0, "").is_err());
        assert_ne!(
            names.intern_num(1, 1 << 36).unwrap(),
            names.intern_num(1, 0).unwrap()
        );
    }

    #[test]
    fn long_paths_are_iterative_and_detect_all_cycles() {
        let mut stack = Stack::new();
        let mut visited = Visiting::default();
        for i in 1..=500 {
            stack.push(i);
            assert!(visited.insert(i));
        }
        for j in 1..=500 {
            assert!(!visited.insert(j));
        }
        assert!(stack.into_iter().rev().eq((1..=500).rev()));
    }

    #[test]
    fn ptr_map_and_ptr_set_handle_growth_and_tombstones() {
        let mut m = PtrMap::new();
        for i in 1..=4000u64 {
            let p = i * 8;
            assert!(m.get_copy(p).is_none());
            m.insert(p, i as u32);
        }
        for i in 1..=4000u64 {
            let p = i * 8;
            assert_eq!(m.get_copy(p), Some(i as u32));
        }
        let mut s = PtrSet::default();
        for i in 1..=2000u64 {
            assert!(s.insert(i * 8));
        }
        for i in 1..=1000u64 {
            assert!(s.remove(&(i * 8)));
            assert!(!s.contains(&(i * 8)));
        }
        for i in 1001..=2000u64 {
            assert!(s.contains(&(i * 8)));
        }
        for i in 1..=1000u64 {
            assert!(s.insert(i * 8));
        }
        s.clear();
        assert!(!s.contains(&8));
    }
}
