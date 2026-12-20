//! Loader indexes. Module-local pointers are transient. String storage is
//! allocated exactly once per distinct (parent, segment) in the global pool.
use lamb_olean_adapter::{NameNode, OleanError};
use std::collections::{hash_map::RandomState, HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};
use std::ops::Index;

/// Fast keyed multiply-xorshift hasher (zero extra deps, immune to static
/// collision inputs when seeded from `RandomState`).
#[derive(Clone, Copy)]
pub struct FastBuildHasher {
    seed: u64,
}

impl Default for FastBuildHasher {
    fn default() -> Self {
        Self {
            seed: RandomState::new().hash_one(0x9e37_79b9_7f4a_7c15u64),
        }
    }
}

pub struct FastHasher(u64);

impl FastHasher {
    #[inline(always)]
    fn mix(&mut self, word: u64) {
        self.0 = (self.0 ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for FastHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        self.mix(bytes.len() as u64);
        let chunks = bytes.chunks_exact(8);
        let rem = chunks.remainder();
        for c in chunks {
            self.mix(u64::from_le_bytes(c.try_into().unwrap()));
        }
        if !rem.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rem.len()].copy_from_slice(rem);
            self.mix(u64::from_le_bytes(tail));
        }
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.mix(i as u64);
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.mix(i);
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.mix(i as u64);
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

#[derive(Clone, Copy, Hash)]
enum Part<'a> {
    Str(u32, &'a str),
    Num(u32, u64),
}

impl Part<'_> {
    fn matches(self, node: &NameNode) -> bool {
        match (self, node) {
            (Self::Str(p, s), NameNode::Str { p: parent, s: text }) => p == *parent && s == text,
            (Self::Num(p, n), NameNode::Num { p: parent, n: num }) => p == *parent && n == *num,
            _ => false,
        }
    }
}

/// A keyed hash chooses a bucket. Every hit still compares the parent ID,
/// segment kind, and exact bytes or full 64-bit numeric value.
pub struct NamePool {
    pub names: Vec<NameNode>,
    buckets: Vec<u32>,
    links: Vec<(u64, u32)>,
    hasher: FastBuildHasher,
}

impl NamePool {
    pub fn new() -> Self {
        Self {
            names: vec![NameNode::Anon],
            buckets: vec![0; 1024],
            links: vec![(0, 0)],
            hasher: FastBuildHasher::default(),
        }
    }

    pub fn intern_str(&mut self, p: u32, s: &str) -> Result<u32, OleanError> {
        if s.is_empty() {
            return Err(OleanError::Format("empty Name.str segment".into()));
        }
        self.intern(Part::Str(p, s))
    }

    pub fn intern_num(&mut self, p: u32, n: u64) -> Result<u32, OleanError> {
        self.intern(Part::Num(p, n))
    }

    fn intern(&mut self, part: Part<'_>) -> Result<u32, OleanError> {
        let hash = self.hasher.hash_one(part);
        let mut id = self.buckets[hash as usize & (self.buckets.len() - 1)];
        while id != 0 {
            let (prior, next) = self.links[id as usize];
            if prior == hash && part.matches(&self.names[id as usize]) {
                return Ok(id);
            }
            id = next;
        }
        let id = u32::try_from(self.names.len())
            .map_err(|_| OleanError::Format("name table overflow".into()))?;
        if self.names.len() == self.buckets.len() {
            let len = self
                .buckets
                .len()
                .checked_mul(2)
                .ok_or_else(|| OleanError::Format("name table overflow".into()))?;
            self.buckets = vec![0; len];
            for (i, (key, next)) in self.links.iter_mut().enumerate().skip(1) {
                let head = &mut self.buckets[*key as usize & (len - 1)];
                *next = *head;
                *head = i as u32;
            }
        }
        self.names.push(match part {
            Part::Str(p, s) => NameNode::Str { p, s: s.to_owned() },
            Part::Num(p, n) => NameNode::Num { p, n },
        });
        let bucket = hash as usize & (self.buckets.len() - 1);
        self.links.push((hash, self.buckets[bucket]));
        self.buckets[bucket] = id;
        Ok(id)
    }
}

/// Most names are one or two segments beyond a previously visited parent.
/// Bound the linear search. Longer chains keep the original hash-set cycle
/// test and an unbounded iterative stack, including for malformed inputs.
const SHORT: usize = 8;

#[derive(Default)]
pub struct Visiting {
    short: [u64; SHORT],
    count: usize,
    spill: FastSet<u64>,
}

impl Visiting {
    pub fn insert(&mut self, ptr: u64) -> bool {
        if self.short[..self.count].contains(&ptr) {
            return false;
        }
        if self.count == SHORT {
            return self.spill.insert(ptr);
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
    pub fn new() -> Self {
        Self {
            short: [const { None }; SHORT],
            spill: Vec::new(),
            count: 0,
        }
    }

    pub fn push(&mut self, item: T) {
        if self.count == SHORT {
            self.spill.push(item);
        } else {
            self.short[self.count] = Some(item);
            self.count += 1;
        }
    }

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

    pub fn get(&self, key: &u32) -> Option<&T> {
        self.0.get(*key as usize)?.as_ref()
    }

    pub fn contains_key(&self, key: &u32) -> bool {
        self.get(key).is_some()
    }

    pub fn insert(&mut self, key: u32, value: T) {
        self.0[key as usize] = Some(value);
    }

    pub fn insert_first(&mut self, key: u32, value: T) {
        self.0[key as usize].get_or_insert(value);
    }
}

impl<T: Copy> Index<&u32> for ByName<T> {
    type Output = T;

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
        assert_eq!(names.names.len(), 16401);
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
        for i in 0..500 {
            stack.push(i);
            assert!(visited.insert(i));
        }
        for j in 0..500 {
            assert!(!visited.insert(j));
        }
        assert!(stack.into_iter().rev().eq((0..500).rev()));
    }
}
