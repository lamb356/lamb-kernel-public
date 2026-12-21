//! Single-file and batch scheduling over immutable modules.
//!
//! Each job owns its evaluation frames and memo tables. Every reference
//! points into the prefix of the original declaration order. Results are
//! speculative until all the judgments in that order have been established.
//! A failure discards the whole speculative result, including its counters.
use crate::{
    cache::Counts,
    env::{SharedEnv, APP, BIG, CONST, LAM, LET, NAT, PI, PROJ, SORT, STR},
    lower::{self, DedupMeta},
    prelude,
    primitives::{
        LevelView, CONST_DEF, CONST_INDUCT, CONST_CTOR, CONST_OPAQUE,
        CONST_QUOT, CONST_REC, CONST_THM, SENTINEL,
    },
    term::{Eval, MASK, SHIFT},
    CheckConfig, CheckOutcome, Input,
};
use lamb_kernel_core::ir::IrView as Wire;
use lamb_kernel_core::{DEFAULT_ARENA_WORDS, DEFAULT_MEMO_POW2};
use std::collections::{BinaryHeap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{
    atomic::{
        AtomicBool, AtomicU64, AtomicUsize,
        Ordering::{AcqRel, Acquire, Relaxed, Release},
    },
    Arc, Mutex, OnceLock, RwLock,
};
use std::{thread, time::Instant};

// Kept for compile-time verification of available primitive constants.
#[allow(unused_imports)]
use crate::primitives::CONST_AXIOM;

const DYNAMIC: u32 = 1 << 31;

/// Execution options for `check_with_options` and `schedule_with_options`.
///
/// Leaving `RunOptions::default()` preserves v1 semantics and output exactly.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RunOptions {
    /// Hook flag for `--compat lean4` (plumbed to `plan.rs` / `lower.rs`).
    pub compat_lean4: bool,
    /// Enable sound cross-file declaration deduplication in batch runs.
    pub dedup: bool,
}

/// Cross-file deduplication counters accumulated across a batch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DedupStats {
    pub decls_reused: u64,
    pub decls_checked: u64,
    pub exprs_skipped: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct H128(u64, u64);

#[derive(Default)]
struct H128Hasher(u64);

impl Hasher for H128Hasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, _: &[u8]) {
        unreachable!("H128Hasher only hashes H128")
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 ^= i.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
}

type H128Map<V> = HashMap<H128, V, BuildHasherDefault<H128Hasher>>;

impl H128 {
    #[inline]
    fn new(domain: u64) -> Self {
        Self(
            0x243f_6a88_85a3_08d3 ^ domain,
            0x1319_8a2e_0370_7344 ^ domain.rotate_left(17),
        )
    }

    #[inline]
    fn mix(&mut self, x: u64) {
        let z = u128::from(self.0 ^ x).wrapping_mul(u128::from(self.1 ^ 0x9e37_79b9_7f4a_7c15));
        let lo = z as u64;
        let hi = (z >> 64) as u64;
        self.0 = lo ^ hi;
        self.1 = self.1.rotate_left(27).wrapping_add(lo);
    }

    #[inline]
    fn u32(&mut self, v: u32) {
        self.mix(u64::from(v));
    }

    #[inline]
    fn h(&mut self, o: H128) {
        let z = u128::from(self.0 ^ o.0).wrapping_mul(u128::from(self.1 ^ o.1 ^ 0x9e37_79b9_7f4a_7c15));
        let lo = z as u64;
        let hi = (z >> 64) as u64;
        self.0 = lo ^ hi;
        self.1 = self.1.rotate_left(27).wrapping_add(lo) ^ o.1;
    }
}

#[inline(always)]
fn mix64(h: u64, x: u64) -> u64 {
    let z = u128::from(h.wrapping_add(0x9e37_79b9_7f4a_7c15) ^ x)
        .wrapping_mul(0xa076_1d64_78bd_642f_u128);
    (z as u64) ^ ((z >> 64) as u64)
}

#[inline(always)]
fn mix64_bytes(mut h: u64, bs: &[u8]) -> u64 {
    h = mix64(h, bs.len() as u64);
    let mut i = 0;
    while i + 8 <= bs.len() {
        let chunk = u64::from_le_bytes([
            bs[i], bs[i + 1], bs[i + 2], bs[i + 3], bs[i + 4], bs[i + 5], bs[i + 6], bs[i + 7],
        ]);
        h = mix64(h, chunk);
        i += 8;
    }
    if i < bs.len() {
        let mut tail = [0u8; 8];
        tail[..bs.len() - i].copy_from_slice(&bs[i..]);
        h = mix64(h, u64::from_le_bytes(tail));
    }
    h
}

// Implicitly synthesized builtins (literals + Nat.beq/ble booleans).
// `nat_ops` and `quot` only trigger on explicit `Const` references already in the cone.
#[inline]
fn builtin_slots(env: &SharedEnv) -> [u32; 12] {
    let b = &env.builtins;
    [
        b.nat, b.string, b.zero, b.succ, b.bool_true, b.bool_false,
        b.char_ty, b.char_of_nat, b.list_nil, b.list_cons, b.string_mk, b.string_of_list,
    ]
}

#[inline]
fn is_value_entry(kind: u32) -> bool {
    matches!(kind, CONST_DEF | CONST_THM | CONST_OPAQUE)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Decoded {
    Var(u32),
    Const0(u32),
    Node(u32),
}

#[inline]
fn decode_code(code: u32) -> Decoded {
    if code & DYNAMIC != 0 {
        Decoded::Const0(code & MASK)
    } else if (code >> SHIFT) & 15 == 0 {
        Decoded::Var(code)
    } else {
        Decoded::Node(code & MASK)
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct EntryFp {
    h: u64,
    row: u32,
    pos: u32,
}

struct DirtyNodeMap {
    slots: Vec<(u32, u64)>,
    len: usize,
    mask: usize,
}

impl DirtyNodeMap {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            mask: 0,
        }
    }

    #[inline]
    fn clear(&mut self) {
        if self.len != 0 {
            self.slots.fill((u32::MAX, 0));
            self.len = 0;
        }
    }

    #[inline(always)]
    fn get(&self, key: u32) -> Option<u64> {
        if self.len == 0 {
            return None;
        }
        let mut i = (key.wrapping_mul(0x9e37_79b1) as usize) & self.mask;
        loop {
            let (k, v) = self.slots[i];
            if k == key {
                return Some(v);
            }
            if k == u32::MAX {
                return None;
            }
            i = (i + 1) & self.mask;
        }
    }

    #[inline]
    fn insert(&mut self, key: u32, val: u64) {
        if self.slots.is_empty() {
            self.slots = vec![(u32::MAX, 0); 128];
            self.mask = 127;
        } else if self.len * 2 >= self.slots.len() {
            let size = self.slots.len() * 2;
            let mask = size - 1;
            let mut next = vec![(u32::MAX, 0); size];
            for &(k, v) in &self.slots {
                if k == u32::MAX {
                    continue;
                }
                let mut i = (k.wrapping_mul(0x9e37_79b1) as usize) & mask;
                while next[i].0 != u32::MAX {
                    i = (i + 1) & mask;
                }
                next[i] = (k, v);
            }
            self.slots = next;
            self.mask = mask;
        }
        let mut i = (key.wrapping_mul(0x9e37_79b1) as usize) & self.mask;
        loop {
            let cur = self.slots[i].0;
            if cur == key {
                self.slots[i].1 = val;
                return;
            }
            if cur == u32::MAX {
                self.slots[i] = (key, val);
                self.len += 1;
                return;
            }
            i = (i + 1) & self.mask;
        }
    }
}

const POST_BIT: u32 = 1 << 31;

const HASH48_MASK: u64 = (1u64 << 48) - 1;

std::thread_local! {
    static NODE_H_CACHE: std::cell::RefCell<(Vec<u64>, u16)> =
        const { std::cell::RefCell::new((Vec::new(), 0)) };
}

#[inline(always)]
fn feed_child_h64<const CYCLIC: bool>(
    mut h: u64,
    dirty: &mut bool,
    c: u32,
    cur_row: u32,
    entry_fp: &[EntryFp],
    node_h: &[u64],
    gen_tag: u64,
    dirty_map: &DirtyNodeMap,
) -> u64 {
    if c & DYNAMIC != 0 {
        let ef = entry_fp[(c & MASK) as usize];
        if CYCLIC && ef.row == cur_row {
            *dirty = true;
            mix64(h, 0x20_0000_0000 | u64::from(ef.pos))
        } else {
            debug_assert_ne!(ef.row, cur_row);
            h = mix64(h, 0x30_0000_0000);
            mix64(h, ef.h)
        }
    } else if (c >> SHIFT) & 15 == 0 {
        mix64(h, 0x10_0000_0000 | u64::from(c))
    } else {
        let cid = c & MASK;
        let ch = node_h[cid as usize];
        let val = if (ch & !HASH48_MASK) == gen_tag {
            ch & HASH48_MASK
        } else if CYCLIC {
            *dirty = true;
            dirty_map.get(cid).expect("child hashed before parent")
        } else {
            unreachable!("non-cyclic child hashed before parent")
        };
        h = mix64(h, 0x40_0000_0000);
        mix64(h, val)
    }
}

#[allow(clippy::too_many_arguments)]
fn hash_code_h64<const CYCLIC: bool>(
    env: &SharedEnv,
    level_h: &[u64],
    code: u32,
    cur_row: u32,
    entry_fp: &[EntryFp],
    node_h: &mut [u64],
    gen_tag: u64,
    dirty_map: &mut DirtyNodeMap,
    stack: &mut Vec<(u32, crate::env::Node)>,
) -> u64 {
    let root = if code & DYNAMIC != 0 {
        let ef = entry_fp[(code & MASK) as usize];
        let h = mix64(0x302, 0);
        return if CYCLIC && ef.row == cur_row {
            mix64(mix64(h, 1), u64::from(ef.pos))
        } else {
            debug_assert_ne!(ef.row, cur_row);
            mix64(mix64(h, 0), ef.h)
        };
    } else if (code >> SHIFT) & 15 == 0 {
        return mix64(0x300, u64::from(code));
    } else {
        code & MASK
    };
    let nodes = env.nodes.as_slice();
    let lists = env.lists.as_slice();
    let strings = env.strings.as_slice();
    let root_cur = node_h[root as usize];
    if (root_cur & !HASH48_MASK) == gen_tag {
        return root_cur & HASH48_MASK;
    }
    if CYCLIC {
        if let Some(v) = dirty_map.get(root) {
            return v;
        }
    }
    stack.clear();
    stack.push((root, nodes[root as usize].node));
    while let Some((raw, n)) = stack.pop() {
        let post = raw & POST_BIT != 0;
        let id = raw & !POST_BIT;
        let idx = id as usize;
        let cur_h = node_h[idx];
        if (cur_h & !HASH48_MASK) == gen_tag || (CYCLIC && dirty_map.get(id).is_some()) {
            continue;
        }
        if !post {
            let mut pushed = false;
            let push_one = |c: u32,
                            pushed: &mut bool,
                            stack: &mut Vec<(u32, crate::env::Node)>,
                            node_h: &[u64],
                            dirty_map: &DirtyNodeMap| {
                if c & DYNAMIC == 0 && (c >> SHIFT) & 15 != 0 {
                    let cid = c & MASK;
                    if (node_h[cid as usize] & !HASH48_MASK) != gen_tag
                        && (!CYCLIC || dirty_map.get(cid).is_none())
                    {
                        if !*pushed {
                            stack.push((id | POST_BIT, n));
                            *pushed = true;
                        }
                        stack.push((cid, nodes[cid as usize].node));
                    }
                }
            };
            match n.tag {
                APP | LAM | PI => {
                    push_one(n.b, &mut pushed, stack, node_h, dirty_map);
                    push_one(n.a, &mut pushed, stack, node_h, dirty_map);
                }
                LET => {
                    push_one(n.c, &mut pushed, stack, node_h, dirty_map);
                    push_one(n.b, &mut pushed, stack, node_h, dirty_map);
                    push_one(n.a, &mut pushed, stack, node_h, dirty_map);
                }
                PROJ => push_one(n.c, &mut pushed, stack, node_h, dirty_map),
                _ => {}
            }
            if pushed {
                continue;
            }
        }
        let mut h = 0x243f_6a88_85a3_08d3_u64 ^ (0x310 + u64::from(n.tag));
        let mut dirty = false;
        match n.tag {
            SORT => h = mix64(h, level_h[n.a as usize]),
            CONST => {
                let ef = entry_fp[n.a as usize];
                if CYCLIC && ef.row == cur_row {
                    h = mix64(mix64(h, 1), u64::from(ef.pos));
                    dirty = true;
                } else {
                    debug_assert_ne!(ef.row, cur_row);
                    h = mix64(mix64(h, 0), ef.h);
                }
                h = mix64(h, u64::from(n.c));
                let start = n.b as usize;
                for &lv in &lists[start..start + n.c as usize] {
                    h = mix64(h, level_h[lv as usize]);
                }
            }
            APP | LAM | PI => {
                h = feed_child_h64::<CYCLIC>(h, &mut dirty, n.a, cur_row, entry_fp, node_h, gen_tag, dirty_map);
                h = feed_child_h64::<CYCLIC>(h, &mut dirty, n.b, cur_row, entry_fp, node_h, gen_tag, dirty_map);
            }
            LET => {
                h = feed_child_h64::<CYCLIC>(h, &mut dirty, n.a, cur_row, entry_fp, node_h, gen_tag, dirty_map);
                h = feed_child_h64::<CYCLIC>(h, &mut dirty, n.b, cur_row, entry_fp, node_h, gen_tag, dirty_map);
                h = feed_child_h64::<CYCLIC>(h, &mut dirty, n.c, cur_row, entry_fp, node_h, gen_tag, dirty_map);
            }
            PROJ => {
                let ef = entry_fp[n.a as usize];
                if CYCLIC && ef.row == cur_row {
                    h = mix64(mix64(h, 1), u64::from(ef.pos));
                    dirty = true;
                } else {
                    debug_assert_ne!(ef.row, cur_row);
                    h = mix64(mix64(h, 0), ef.h);
                }
                h = mix64(h, u64::from(n.b));
                h = feed_child_h64::<CYCLIC>(h, &mut dirty, n.c, cur_row, entry_fp, node_h, gen_tag, dirty_map);
            }
            NAT => h = mix64(h, u64::from(n.a)),
            BIG | STR => h = mix64_bytes(h, strings[n.a as usize].as_bytes()),
            _ => h = mix64(h, u64::from(n.a)),
        }
        let val = h & HASH48_MASK;
        if CYCLIC && dirty {
            dirty_map.insert(id, val);
        } else {
            node_h[idx] = gen_tag | val;
        }
    }
    let out = node_h[root as usize];
    if (out & !HASH48_MASK) == gen_tag {
        out & HASH48_MASK
    } else {
        debug_assert!(CYCLIC);
        dirty_map.get(root).expect("root hashed")
    }
}

#[inline(always)]
fn feed_slot_ref_h128(h: &mut H128, slot: u32, self_row: u32, entry_fp: &[EntryFp]) {
    if slot == 0 {
        h.u32(0);
    } else {
        let ef = entry_fp[slot as usize];
        if ef.row == self_row {
            h.u32(1);
            h.u32(ef.pos);
        } else {
            h.u32(2);
            h.mix(ef.h);
        }
    }
}

struct DedupSnap {
    env: Arc<SharedEnv>,
    meta: DedupMeta,
    name_h: Vec<u64>,
    level_h: Vec<u64>,
    row_heads: Vec<u32>,
    row_next: Vec<u32>,
    row_h: Vec<H128>,
    entry_h: Vec<H128>,
    builtins_h: H128,
}

impl DedupSnap {
    fn build(env: Arc<SharedEnv>, meta: DedupMeta) -> Self {
        let n_entries = env.entries.len();
        let n_decls = meta.n_decls as usize;
        // 1. Name Merkle hashes (backward-edged by construction).
        let mut name_h = Vec::with_capacity(meta.names.len());
        for &nn in &meta.names {
            let mut h = 0x243f_6a88_85a3_08d3_u64 ^ (0x100 + u64::from(nn.tag));
            if nn.tag != 0 {
                h = mix64(h, name_h[nn.parent as usize]);
                match nn.tag {
                    1 => h = mix64_bytes(h, meta.seg(nn)),
                    2 => h = mix64(h, u64::from(nn.val) | (u64::from(nn.hi) << 32)),
                    _ => {}
                }
            }
            name_h.push(h);
        }
        // 2. Level Merkle hashes (backward-edged by construction).
        let mut level_h = Vec::with_capacity(env.levels.len());
        for (i, &lv) in env.levels.iter().enumerate() {
            let h = match lv {
                LevelView::Zero => mix64(0x200, 0),
                LevelView::Param(_) => mix64(0x201, name_h[meta.level_param_name[i] as usize]),
                LevelView::Succ(a) => mix64(0x202, level_h[a as usize]),
                LevelView::Max(a, b) => mix64(mix64(0x203, level_h[a as usize]), level_h[b as usize]),
                LevelView::IMax(a, b) => mix64(mix64(0x204, level_h[a as usize]), level_h[b as usize]),
            };
            level_h.push(h);
        }
        // 3. Group entries by row in deterministic ascending slot order.
        let mut row_heads = vec![SENTINEL; n_decls];
        let mut row_tails = vec![SENTINEL; n_decls];
        let mut row_next = vec![SENTINEL; n_entries];
        let mut entry_fp = vec![EntryFp::default(); n_entries];
        for s in 1..n_entries {
            let r = env.entries[s].row;
            entry_fp[s].row = r;
            let ri = r as usize;
            if ri >= n_decls {
                continue;
            }
            if row_heads[ri] == SENTINEL {
                row_heads[ri] = s as u32;
            } else {
                row_next[row_tails[ri] as usize] = s as u32;
            }
            row_tails[ri] = s as u32;
        }
        // 4. Hash each row bottom-up using a TLS generation-tagged 8 B/node table
        // plus a tiny per-row DirtyNodeMap for cyclic Induct/Ctor/Rec rows only.
        let mut row_h = vec![H128::default(); n_decls];
        let mut entry_h = vec![H128::default(); n_entries];
        let (mut node_h, mut node_gen) = NODE_H_CACHE.with(|c| {
            let mut slot = c.borrow_mut();
            (std::mem::take(&mut slot.0), slot.1)
        });
        node_gen = node_gen.wrapping_add(1);
        if node_gen == 0 {
            node_h.fill(0);
            node_gen = 1;
        }
        if node_h.len() < env.nodes.len() {
            node_h.resize(env.nodes.len(), 0);
        }
        let gen_tag = u64::from(node_gen) << 48;
        let mut dirty_map = DirtyNodeMap::new();
        let mut row_slots = Vec::<u32>::with_capacity(8);
        let mut stack = Vec::<(u32, crate::env::Node)>::with_capacity(64);
        for r in 0..n_decls {
            let mut cur = row_heads[r];
            if cur == SENTINEL {
                continue;
            }
            row_slots.clear();
            while cur != SENTINEL {
                entry_fp[cur as usize].pos = row_slots.len() as u32;
                row_slots.push(cur);
                cur = row_next[cur as usize];
            }
            let cur_row = r as u32;
            let is_cyclic_row = row_slots.len() > 1
                || matches!(
                    env.entries[row_slots[0] as usize].kind(),
                    CONST_INDUCT | CONST_CTOR | CONST_REC
                );
            let self_row = if is_cyclic_row { cur_row } else { SENTINEL };
            if is_cyclic_row {
                dirty_map.clear();
            }
            let mut rh = H128::new(0x400 + u64::from(meta.compat_lean4));
            rh.u32(row_slots.len() as u32);
            for &s in &row_slots {
                let e = env.entries[s as usize];
                rh.u32(e.flags);
                rh.u32(e.height);
                rh.mix(name_h[meta.entry_name[s as usize] as usize]);
                let pstart = e.params as usize;
                let pend = pstart + e.arity() as usize;
                for &pnm in &meta.params_name[pstart..pend] {
                    rh.mix(name_h[pnm as usize]);
                }
                if e.ty != SENTINEL {
                    rh.u32(1);
                    let th = if is_cyclic_row {
                        hash_code_h64::<true>(&env, &level_h, e.ty, cur_row, &entry_fp, &mut node_h, gen_tag, &mut dirty_map, &mut stack)
                    } else {
                        hash_code_h64::<false>(&env, &level_h, e.ty, cur_row, &entry_fp, &mut node_h, gen_tag, &mut dirty_map, &mut stack)
                    };
                    rh.mix(th);
                } else {
                    rh.u32(0);
                }
                if is_value_entry(e.kind()) && e.value != SENTINEL {
                    rh.u32(1);
                    let vh = if is_cyclic_row {
                        hash_code_h64::<true>(&env, &level_h, e.value, cur_row, &entry_fp, &mut node_h, gen_tag, &mut dirty_map, &mut stack)
                    } else {
                        hash_code_h64::<false>(&env, &level_h, e.value, cur_row, &entry_fp, &mut node_h, gen_tag, &mut dirty_map, &mut stack)
                    };
                    rh.mix(vh);
                } else {
                    rh.u32(0);
                }
                match e.kind() {
                    CONST_INDUCT => {
                        let ind = &env.ind[e.value as usize];
                        rh.u32(ind.params);
                        rh.u32(ind.fields);
                        rh.u32(
                            u32::from(ind.prop)
                                | (u32::from(ind.positive_sort) << 1)
                                | (u32::from(ind.observed_proof) << 2)
                                | (u32::from(ind.is_rec) << 3),
                        );
                        rh.mix(level_h[ind.sort_level as usize]);
                        feed_slot_ref_h128(&mut rh, ind.ctor, self_row, &entry_fp);
                    }
                    CONST_CTOR => {
                        let ctor = &env.ctor[e.value as usize];
                        feed_slot_ref_h128(&mut rh, ctor.ind, self_row, &entry_fp);
                        rh.u32(ctor.fields);
                        rh.u32(ctor.params);
                    }
                    CONST_REC => {
                        let rec = &env.rec[e.value as usize];
                        feed_slot_ref_h128(&mut rh, rec.ind, self_row, &entry_fp);
                        rh.u32(rec.prefix);
                        rh.u32(rec.major);
                        if rec.k_type != SENTINEL {
                            rh.u32(1);
                            let kh = hash_code_h64::<true>(&env, &level_h, rec.k_type, cur_row, &entry_fp, &mut node_h, gen_tag, &mut dirty_map, &mut stack);
                            rh.mix(kh);
                        } else {
                            rh.u32(0);
                        }
                        rh.u32(rec.rules.len() as u32);
                        for rule in &rec.rules {
                            feed_slot_ref_h128(&mut rh, rule.ctor, self_row, &entry_fp);
                            rh.u32(rule.fields);
                            let rhh = hash_code_h64::<true>(&env, &level_h, rule.rhs, cur_row, &entry_fp, &mut node_h, gen_tag, &mut dirty_map, &mut stack);
                            rh.mix(rhh);
                        }
                    }
                    CONST_QUOT => rh.u32(e.value),
                    _ => {}
                }
            }
            row_h[r] = rh;
            for (pos, &s) in row_slots.iter().enumerate() {
                let mut eh = rh;
                eh.u32(pos as u32);
                entry_h[s as usize] = eh;
                entry_fp[s as usize].h = mix64(eh.0, eh.1);
            }
        }
        NODE_H_CACHE.with(|c| {
            let mut slot = c.borrow_mut();
            if node_h.capacity() >= slot.0.capacity() {
                slot.0 = node_h;
                slot.1 = node_gen;
            }
        });
        let mut builtins_h = H128::new(0x500 + u64::from(meta.compat_lean4));
        for s in builtin_slots(&env) {
            if s == 0 {
                builtins_h.u32(0);
            } else {
                builtins_h.u32(1);
                builtins_h.h(entry_h[s as usize]);
            }
        }
        Self {
            env,
            meta,
            name_h,
            level_h,
            row_heads,
            row_next,
            row_h,
            entry_h,
            builtins_h,
        }
    }

    #[inline]
    fn task_key(&self, slot: u32) -> H128 {
        let mut h = self.entry_h[slot as usize];
        h.h(self.builtins_h);
        h
    }
}

#[inline]
fn names_eq(sa: &DedupSnap, mut na: u32, sb: &DedupSnap, mut nb: u32) -> bool {
    if sa.name_h[na as usize] != sb.name_h[nb as usize] {
        return false;
    }
    loop {
        let a = sa.meta.names[na as usize];
        let b = sb.meta.names[nb as usize];
        if a.tag != b.tag {
            return false;
        }
        match a.tag {
            0 => return true,
            1 => {
                if sa.meta.seg(a) != sb.meta.seg(b) {
                    return false;
                }
            }
            2 => {
                if a.val != b.val || a.hi != b.hi {
                    return false;
                }
            }
            _ => return false,
        }
        na = a.parent;
        nb = b.parent;
    }
}

fn levels_eq(sa: &DedupSnap, la: u32, sb: &DedupSnap, lb: u32) -> bool {
    if sa.level_h[la as usize] != sb.level_h[lb as usize] {
        return false;
    }
    match (sa.env.levels[la as usize], sb.env.levels[lb as usize]) {
        (LevelView::Zero, LevelView::Zero) => return true,
        (LevelView::Param(_), LevelView::Param(_)) => {
            return names_eq(
                sa,
                sa.meta.level_param_name[la as usize],
                sb,
                sb.meta.level_param_name[lb as usize],
            );
        }
        (LevelView::Succ(ax), LevelView::Succ(by)) if sa.level_h[ax as usize] == sb.level_h[by as usize] => {
            if matches!(
                (sa.env.levels[ax as usize], sb.env.levels[by as usize]),
                (LevelView::Zero, LevelView::Zero)
            ) {
                return true;
            }
        }
        _ => {}
    }
    let mut local = [(0u32, 0u32); 16];
    let mut sp = 1usize;
    local[0] = (la, lb);
    let mut spill = Vec::new();
    let mut steps = 0usize;
    while sp != 0 || !spill.is_empty() {
        let (x, y) = if let Some(pair) = spill.pop() {
            pair
        } else {
            sp -= 1;
            local[sp]
        };
        steps += 1;
        if steps > 1024 {
            return false;
        }
        if sa.level_h[x as usize] != sb.level_h[y as usize] {
            return false;
        }
        match (sa.env.levels[x as usize], sb.env.levels[y as usize]) {
            (LevelView::Zero, LevelView::Zero) => {}
            (LevelView::Param(_), LevelView::Param(_)) => {
                if !names_eq(
                    sa,
                    sa.meta.level_param_name[x as usize],
                    sb,
                    sb.meta.level_param_name[y as usize],
                ) {
                    return false;
                }
            }
            (LevelView::Succ(ax), LevelView::Succ(by)) => {
                if sp < local.len() {
                    local[sp] = (ax, by);
                    sp += 1;
                } else {
                    spill.push((ax, by));
                }
            }
            (LevelView::Max(a1, a2), LevelView::Max(b1, b2))
            | (LevelView::IMax(a1, a2), LevelView::IMax(b1, b2)) => {
                if sp + 2 <= local.len() {
                    local[sp] = (a1, b1);
                    local[sp + 1] = (a2, b2);
                    sp += 2;
                } else {
                    spill.push((a1, b1));
                    spill.push((a2, b2));
                }
            }
            _ => return false,
        }
    }
    true
}

enum RowSlotMap<'a> {
    Single(u32),
    Small(&'a [u32]),
    Dense(&'a [u32]),
}

impl RowSlotMap<'_> {
    #[inline(always)]
    fn pos(&self, slot: u32) -> u32 {
        match *self {
            Self::Single(s) => if slot == s { 0 } else { u32::MAX },
            Self::Small(slots) => {
                for (i, &s) in slots.iter().enumerate() {
                    if s == slot {
                        return i as u32;
                    }
                }
                u32::MAX
            }
            Self::Dense(map) => map[slot as usize],
        }
    }
}

#[inline(always)]
fn slot_dep_eq(
    sa: &DedupSnap,
    ca: &[u32],
    slot_a: u32,
    row_a: u32,
    map_a: &RowSlotMap<'_>,
    sb: &DedupSnap,
    cb: &[u32],
    slot_b: u32,
    row_b: u32,
    map_b: &RowSlotMap<'_>,
) -> bool {
    if slot_a == 0 || slot_b == 0 {
        return slot_a == slot_b;
    }
    let same_a = sa.env.entries[slot_a as usize].row == row_a;
    let same_b = sb.env.entries[slot_b as usize].row == row_b;
    if same_a != same_b {
        return false;
    }
    if same_a {
        let pa = map_a.pos(slot_a);
        let pb = map_b.pos(slot_b);
        pa != u32::MAX && pa == pb
    } else {
        let id_a = ca[slot_a as usize];
        let id_b = cb[slot_b as usize];
        id_a != 0 && id_a == id_b
    }
}

struct PairSet {
    slots: Vec<u64>,
    len: usize,
    mask: usize,
}

impl PairSet {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            mask: 0,
        }
    }

    #[inline]
    fn clear(&mut self) {
        if self.len != 0 {
            self.slots.fill(u64::MAX);
            self.len = 0;
        }
    }

    #[inline]
    fn hash_pair(key: u64, mask: usize) -> usize {
        let h = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        ((h ^ (h >> 32)) as usize) & mask
    }

    #[inline]
    fn insert(&mut self, a: u32, b: u32) -> bool {
        if self.slots.is_empty() {
            self.slots = vec![u64::MAX; 256];
            self.mask = 255;
        } else if self.len * 2 >= self.slots.len() {
            let size = self.slots.len() * 2;
            let mask = size - 1;
            let mut next = vec![u64::MAX; size];
            for &k in &self.slots {
                if k == u64::MAX {
                    continue;
                }
                let mut i = Self::hash_pair(k, mask);
                while next[i] != u64::MAX {
                    i = (i + 1) & mask;
                }
                next[i] = k;
            }
            self.slots = next;
            self.mask = mask;
        }
        let key = u64::from(a) | (u64::from(b) << 32);
        let mut i = Self::hash_pair(key, self.mask);
        loop {
            let cur = self.slots[i];
            if cur == key {
                return false;
            }
            if cur == u64::MAX {
                self.slots[i] = key;
                self.len += 1;
                return true;
            }
            i = (i + 1) & self.mask;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn codes_eq(
    sa: &DedupSnap,
    ca: &[u32],
    code_a: u32,
    row_a: u32,
    map_a: &RowSlotMap<'_>,
    sb: &DedupSnap,
    cb: &[u32],
    code_b: u32,
    row_b: u32,
    map_b: &RowSlotMap<'_>,
    spill: &mut Vec<(u32, u32)>,
    visited: &mut PairSet,
) -> bool {
    let mut local = [(0u32, 0u32); 64];
    let mut sp = 1usize;
    local[0] = (code_a, code_b);
    spill.clear();
    visited.clear();
    let mut steps = 0usize;
    while sp != 0 || !spill.is_empty() {
        let (xa, xb) = if let Some(pair) = spill.pop() {
            pair
        } else {
            sp -= 1;
            local[sp]
        };
        steps += 1;
        if steps > 200_000 {
            return false;
        }
        match (decode_code(xa), decode_code(xb)) {
            (Decoded::Var(va), Decoded::Var(vb)) => {
                if va != vb {
                    return false;
                }
            }
            (Decoded::Const0(sla), Decoded::Const0(slb)) => {
                if !slot_dep_eq(sa, ca, sla, row_a, map_a, sb, cb, slb, row_b, map_b) {
                    return false;
                }
            }
            (Decoded::Node(ia), Decoded::Node(ib)) => {
                let na = sa.env.nodes[ia as usize].node;
                let nb = sb.env.nodes[ib as usize].node;
                if na.tag != nb.tag {
                    return false;
                }
                match na.tag {
                    SORT => {
                        if !levels_eq(sa, na.a, sb, nb.a) {
                            return false;
                        }
                    }
                    CONST => {
                        if na.c != nb.c
                            || !slot_dep_eq(sa, ca, na.a, row_a, map_a, sb, cb, nb.a, row_b, map_b)
                        {
                            return false;
                        }
                        let la = na.b as usize;
                        let lb = nb.b as usize;
                        for k in 0..na.c as usize {
                            if !levels_eq(sa, sa.env.lists[la + k], sb, sb.env.lists[lb + k]) {
                                return false;
                            }
                        }
                    }
                    APP | LAM | PI => {
                        if steps > 32 && na.multi_ref() && nb.multi_ref() && !visited.insert(ia, ib) {
                            continue;
                        }
                        if sp + 2 <= local.len() {
                            local[sp] = (na.a, nb.a);
                            local[sp + 1] = (na.b, nb.b);
                            sp += 2;
                        } else {
                            spill.push((na.a, nb.a));
                            spill.push((na.b, nb.b));
                        }
                    }
                    LET => {
                        if steps > 32 && na.multi_ref() && nb.multi_ref() && !visited.insert(ia, ib) {
                            continue;
                        }
                        if sp + 3 <= local.len() {
                            local[sp] = (na.a, nb.a);
                            local[sp + 1] = (na.b, nb.b);
                            local[sp + 2] = (na.c, nb.c);
                            sp += 3;
                        } else {
                            spill.push((na.a, nb.a));
                            spill.push((na.b, nb.b));
                            spill.push((na.c, nb.c));
                        }
                    }
                    PROJ => {
                        if steps > 32 && na.multi_ref() && nb.multi_ref() && !visited.insert(ia, ib) {
                            continue;
                        }
                        if na.b != nb.b
                            || !slot_dep_eq(sa, ca, na.a, row_a, map_a, sb, cb, nb.a, row_b, map_b)
                        {
                            return false;
                        }
                        if sp < local.len() {
                            local[sp] = (na.c, nb.c);
                            sp += 1;
                        } else {
                            spill.push((na.c, nb.c));
                        }
                    }
                    NAT => {
                        if na.a != nb.a {
                            return false;
                        }
                    }
                    BIG | STR => {
                        if sa.env.strings[na.a as usize] != sb.env.strings[nb.a as usize] {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    true
}

fn collect_row(snap: &DedupSnap, row: u32, out: &mut Vec<u32>) {
    out.clear();
    let mut cur = snap.row_heads[row as usize];
    while cur != SENTINEL {
        out.push(cur);
        cur = snap.row_next[cur as usize];
    }
}

fn rows_eq(
    sa: &DedupSnap,
    ca: &[u32],
    row_a: u32,
    sb: &DedupSnap,
    cb: &[u32],
    row_b: u32,
    slots_a: &mut Vec<u32>,
    slots_b: &mut Vec<u32>,
    spill: &mut Vec<(u32, u32)>,
    visited: &mut PairSet,
) -> bool {
    if sa.meta.compat_lean4 != sb.meta.compat_lean4
        || sa.row_h[row_a as usize] != sb.row_h[row_b as usize]
    {
        return false;
    }
    collect_row(sa, row_a, slots_a);
    collect_row(sb, row_b, slots_b);
    if slots_a.len() != slots_b.len() {
        return false;
    }
    let (map_a_buf, map_b_buf);
    let (map_a, map_b) = if slots_a.len() == 1 {
        (RowSlotMap::Single(slots_a[0]), RowSlotMap::Single(slots_b[0]))
    } else if slots_a.len() <= 32 {
        (RowSlotMap::Small(slots_a), RowSlotMap::Small(slots_b))
    } else {
        let mut ma = vec![u32::MAX; sa.env.entries.len()];
        let mut mb = vec![u32::MAX; sb.env.entries.len()];
        for (i, &s) in slots_a.iter().enumerate() {
            ma[s as usize] = i as u32;
        }
        for (i, &s) in slots_b.iter().enumerate() {
            mb[s as usize] = i as u32;
        }
        map_a_buf = ma;
        map_b_buf = mb;
        (RowSlotMap::Dense(&map_a_buf), RowSlotMap::Dense(&map_b_buf))
    };
    let dep_eq = |sla: u32, slb: u32| {
        slot_dep_eq(sa, ca, sla, row_a, &map_a, sb, cb, slb, row_b, &map_b)
    };
    for (&sla, &slb) in slots_a.iter().zip(slots_b.iter()) {
        let ea = sa.env.entries[sla as usize];
        let eb = sb.env.entries[slb as usize];
        if ea.flags != eb.flags || ea.height != eb.height {
            return false;
        }
        if !names_eq(
            sa,
            sa.meta.entry_name[sla as usize],
            sb,
            sb.meta.entry_name[slb as usize],
        ) {
            return false;
        }
        let arity = ea.arity() as usize;
        let pa = ea.params as usize;
        let pb = eb.params as usize;
        for k in 0..arity {
            if !names_eq(
                sa,
                sa.meta.params_name[pa + k],
                sb,
                sb.meta.params_name[pb + k],
            ) {
                return false;
            }
        }
        if (ea.ty == SENTINEL) != (eb.ty == SENTINEL) {
            return false;
        }
        if ea.ty != SENTINEL
            && !codes_eq(sa, ca, ea.ty, row_a, &map_a, sb, cb, eb.ty, row_b, &map_b, spill, visited)
        {
            return false;
        }
        let va = is_value_entry(ea.kind()) && ea.value != SENTINEL;
        let vb = is_value_entry(eb.kind()) && eb.value != SENTINEL;
        if va != vb {
            return false;
        }
        if va
            && !codes_eq(sa, ca, ea.value, row_a, &map_a, sb, cb, eb.value, row_b, &map_b, spill, visited)
        {
            return false;
        }
        match ea.kind() {
            CONST_INDUCT => {
                let ia = &sa.env.ind[ea.value as usize];
                let ib = &sb.env.ind[eb.value as usize];
                if ia.params != ib.params
                    || ia.fields != ib.fields
                    || ia.prop != ib.prop
                    || ia.is_rec != ib.is_rec
                    || ia.positive_sort != ib.positive_sort
                    || ia.observed_proof != ib.observed_proof
                    || !levels_eq(sa, ia.sort_level, sb, ib.sort_level)
                    || !dep_eq(ia.ctor, ib.ctor)
                {
                    return false;
                }
            }
            CONST_CTOR => {
                let cta = &sa.env.ctor[ea.value as usize];
                let ctb = &sb.env.ctor[eb.value as usize];
                if cta.fields != ctb.fields
                    || cta.params != ctb.params
                    || !dep_eq(cta.ind, ctb.ind)
                {
                    return false;
                }
            }
            CONST_REC => {
                let ra = &sa.env.rec[ea.value as usize];
                let rb = &sb.env.rec[eb.value as usize];
                if ra.prefix != rb.prefix
                    || ra.major != rb.major
                    || (ra.k_type == SENTINEL) != (rb.k_type == SENTINEL)
                    || ra.rules.len() != rb.rules.len()
                    || !dep_eq(ra.ind, rb.ind)
                {
                    return false;
                }
                if ra.k_type != SENTINEL
                    && !codes_eq(sa, ca, ra.k_type, row_a, &map_a, sb, cb, rb.k_type, row_b, &map_b, spill, visited)
                {
                    return false;
                }
                for (rla, rlb) in ra.rules.iter().zip(&rb.rules) {
                    if rla.fields != rlb.fields
                        || !dep_eq(rla.ctor, rlb.ctor)
                        || !codes_eq(sa, ca, rla.rhs, row_a, &map_a, sb, cb, rlb.rhs, row_b, &map_b, spill, visited)
                    {
                        return false;
                    }
                }
            }
            CONST_QUOT => {
                if ea.value != eb.value {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn builtins_canon_eq(
    sa: &DedupSnap,
    ca: &[u32],
    sb: &DedupSnap,
    cb: &[u32],
) -> bool {
    if sa.builtins_h != sb.builtins_h {
        return false;
    }
    for (ba, bb) in builtin_slots(&sa.env)
        .into_iter()
        .zip(builtin_slots(&sb.env))
    {
        if (ba == 0) != (bb == 0) {
            return false;
        }
        if ba != 0 {
            let ida = ca[ba as usize];
            let idb = cb[bb as usize];
            if ida == 0 || ida != idb {
                return false;
            }
        }
    }
    true
}

struct VerifiedRow {
    snap_idx: usize,
    row: u32,
    canon_ids: Vec<u32>,
}

struct VerifiedTask {
    snap_idx: usize,
    canon_id: u32,
    subs: u64,
}

#[derive(Default)]
struct DedupState {
    next_canon: u32,
    snaps: Vec<(Arc<DedupSnap>, Vec<u32>)>,
    rows: H128Map<Vec<VerifiedRow>>,
    tasks: H128Map<Vec<VerifiedTask>>,
    stats: DedupStats,
}

/// Thread-safe cross-file declaration deduplication cache.
///
/// Only fully verified modules publish entries into this cache, and every
/// hash lookup is confirmed by exact structural equality over names, levels,
/// terms, metadata, transitive dependency `CanonId`s, and implicit builtins.
pub struct DedupCache {
    epoch: AtomicU64,
    state: RwLock<DedupState>,
}

impl Default for DedupCache {
    fn default() -> Self {
        Self::new()
    }
}

impl DedupCache {
    pub fn new() -> Self {
        Self {
            epoch: AtomicU64::new(0),
            state: RwLock::new(DedupState {
                next_canon: 1,
                ..DedupState::default()
            }),
        }
    }

    #[inline]
    fn epoch(&self) -> u64 {
        self.epoch.load(Acquire)
    }

    pub fn stats(&self) -> DedupStats {
        self.state.read().unwrap().stats
    }

    fn probe_unresolved(
        &self,
        snap: &DedupSnap,
        unresolved_rows: &mut Vec<u32>,
        unresolved_tasks: &mut Vec<u32>,
        sub_limit: u64,
        canon: &mut [u32],
        skip: &mut [bool],
    ) {
        if unresolved_rows.is_empty() && unresolved_tasks.is_empty() {
            return;
        }
        let st = self.state.read().unwrap();
        let mut slots = Vec::with_capacity(8);
        let mut sa_buf = Vec::with_capacity(8);
        let mut sb_buf = Vec::with_capacity(8);
        let mut spill = Vec::with_capacity(16);
        let mut visited = PairSet::new();
        // 1. Only probe rows not yet matched in an earlier epoch.
        unresolved_rows.retain(|&r| {
            let head = snap.row_heads[r as usize];
            if head == SENTINEL || canon[head as usize] != 0 {
                return false;
            }
            let Some(cands) = st.rows.get(&snap.row_h[r as usize]) else {
                return true;
            };
            let mut matched = None;
            for c in cands {
                let (csnap, ccanon) = &st.snaps[c.snap_idx];
                if rows_eq(
                    csnap,
                    ccanon,
                    c.row,
                    snap,
                    canon,
                    r,
                    &mut sa_buf,
                    &mut sb_buf,
                    &mut spill,
                    &mut visited,
                ) {
                    matched = Some(&c.canon_ids);
                    break;
                }
            }
            if let Some(ids) = matched {
                collect_row(snap, r, &mut slots);
                for (&s, &cid) in slots.iter().zip(ids) {
                    canon[s as usize] = cid;
                }
                false
            } else {
                true
            }
        });
        // 2. Only probe tasks not yet skipped.
        unresolved_tasks.retain(|&s| {
            if skip[s as usize] {
                return false;
            }
            let cid = canon[s as usize];
            if cid == 0 {
                return true;
            }
            let key = snap.task_key(s);
            let Some(cands) = st.tasks.get(&key) else {
                return true;
            };
            for c in cands {
                if c.canon_id != cid || c.subs >= sub_limit {
                    continue;
                }
                let (csnap, ccanon) = &st.snaps[c.snap_idx];
                if builtins_canon_eq(csnap, ccanon, snap, canon) {
                    skip[s as usize] = true;
                    return false;
                }
            }
            true
        });
    }

    #[cfg(test)]
    fn probe(&self, snap: &DedupSnap, task_slots: &[u32], sub_limit: u64) -> (Vec<u32>, Vec<bool>) {
        let mut canon = vec![0u32; snap.env.entries.len()];
        let mut skip = vec![false; snap.env.entries.len()];
        if self.epoch() != 0 {
            let mut unresolved_rows: Vec<u32> = (0..snap.row_h.len() as u32)
                .filter(|&r| snap.row_heads[r as usize] != SENTINEL)
                .collect();
            let mut unresolved_tasks = task_slots.to_vec();
            self.probe_unresolved(snap, &mut unresolved_rows, &mut unresolved_tasks, sub_limit, &mut canon, &mut skip);
        }
        (canon, skip)
    }

    fn publish(
        &self,
        snap: Arc<DedupSnap>,
        mut canon: Vec<u32>,
        task_subs: &[(u32, u64)],
        reused: u64,
        checked: u64,
        skipped_exprs: u64,
    ) {
        // Resolve existing rows under a shared read lock first so writers barely block readers.
        let mut slots = Vec::with_capacity(8);
        let mut sa_buf = Vec::with_capacity(8);
        let mut sb_buf = Vec::with_capacity(8);
        let mut spill = Vec::with_capacity(16);
        let mut visited = PairSet::new();
        {
            let st = self.state.read().unwrap();
            for r in 0..snap.row_h.len() {
                let head = snap.row_heads[r];
                if head == SENTINEL || canon[head as usize] != 0 {
                    continue;
                }
                let Some(cands) = st.rows.get(&snap.row_h[r]) else {
                    continue;
                };
                for c in cands {
                    let (csnap, ccanon) = &st.snaps[c.snap_idx];
                    if rows_eq(
                        csnap,
                        ccanon,
                        c.row,
                        &snap,
                        &canon,
                        r as u32,
                        &mut sa_buf,
                        &mut sb_buf,
                        &mut spill,
                        &mut visited,
                    ) {
                        collect_row(&snap, r as u32, &mut slots);
                        for (&s, &cid) in slots.iter().zip(&c.canon_ids) {
                            canon[s as usize] = cid;
                        }
                        break;
                    }
                }
            }
        }
        let mut st = self.state.write().unwrap();
        st.stats.decls_reused += reused;
        st.stats.decls_checked += checked;
        st.stats.exprs_skipped += skipped_exprs;
        let snap_idx = st.snaps.len();
        let mut added_any = false;
        for r in 0..snap.row_h.len() {
            let head = snap.row_heads[r];
            if head == SENTINEL || canon[head as usize] != 0 {
                continue;
            }
            collect_row(&snap, r as u32, &mut slots);
            let rh = snap.row_h[r];
            let existing = st.rows.get(&rh).and_then(|cands| {
                cands.iter().find_map(|c| {
                    let (csnap, ccanon): (&DedupSnap, &[u32]) = if c.snap_idx == snap_idx {
                        (&snap, &canon)
                    } else {
                        let (s, cc) = &st.snaps[c.snap_idx];
                        (s, cc)
                    };
                    rows_eq(
                        csnap,
                        ccanon,
                        c.row,
                        &snap,
                        &canon,
                        r as u32,
                        &mut sa_buf,
                        &mut sb_buf,
                        &mut spill,
                        &mut visited,
                    )
                    .then_some(c.canon_ids.clone())
                })
            });
            if let Some(ids) = existing {
                for (&s, &cid) in slots.iter().zip(&ids) {
                    canon[s as usize] = cid;
                }
                continue;
            }
            let mut ids = Vec::with_capacity(slots.len());
            for &s in &slots {
                let cid = st.next_canon;
                st.next_canon = st.next_canon.checked_add(1).expect("canon id overflow");
                canon[s as usize] = cid;
                ids.push(cid);
            }
            st.rows.entry(rh).or_default().push(VerifiedRow {
                snap_idx,
                row: r as u32,
                canon_ids: ids,
            });
            added_any = true;
        }
        // Only register tasks whose substitution cost was freshly measured in this file.
        for &(slot, subs) in task_subs {
            let cid = canon[slot as usize];
            if cid == 0 {
                continue;
            }
            let key = snap.task_key(slot);
            let exists = st.tasks.get(&key).is_some_and(|cands| {
                cands.iter().any(|c| {
                    if c.canon_id != cid || c.subs > subs {
                        return false;
                    }
                    let (csnap, ccanon): (&DedupSnap, &[u32]) = if c.snap_idx == snap_idx {
                        (&snap, &canon)
                    } else {
                        let (s, cc) = &st.snaps[c.snap_idx];
                        (s, cc)
                    };
                    builtins_canon_eq(csnap, ccanon, &snap, &canon)
                })
            });
            if !exists {
                st.tasks.entry(key).or_default().push(VerifiedTask {
                    snap_idx,
                    canon_id: cid,
                    subs,
                });
                added_any = true;
            }
        }
        if added_any {
            // Keep the snapshot alive so future rows/tasks can verify canon_eq against it.
            st.snaps.push((snap, canon));
            drop(st);
            self.epoch.fetch_add(1, Release);
        }
    }
}

#[derive(Default)]
struct Total {
    checked: usize,
    reused: u64,
    fresh: u64,
    skipped_exprs: u64,
    visits: u64,
    terms: usize,
    levels: usize,
    eq: Counts,
    whnf: Counts,
    infer: Counts,
    elapsed: u128,
    task_subs: Vec<(u32, u64)>,
}

impl Counts {
    fn add(&mut self, other: Counts) {
        self.hits += other.hits;
        self.misses += other.misses;
        self.evictions += other.evictions;
    }
}

struct ModuleDedupState {
    canon: Vec<u32>,
    skip: Vec<bool>,
    unresolved_rows: Vec<u32>,
    unresolved_tasks: Vec<u32>,
}

struct Module {
    env: Arc<SharedEnv>,
    base: CheckOutcome,
    start: Instant,
    next: AtomicUsize,
    declined: AtomicBool,
    published: AtomicBool,
    totals: Mutex<Total>,
    dedup_snap: Option<Arc<DedupSnap>>,
    dedup_epoch: AtomicU64,
    dedup_state: Mutex<ModuleDedupState>,
}

fn admit(view: &Input<'_>, budget: u32, config: CheckConfig) -> bool {
    // A user-selected tight budget or memo layout is part of the scalar
    // resource contract. Leave those cases to the exact arena allocator.
    let estimate = u64::from(view.n_exprs()) * 32
        + u64::from(view.n_names()) * 16
        + u64::from(view.n_decls()) * 64
        + u64::from(view.n_levels()) * 8
        + (1 << 19);
    config.memo_pow2 == DEFAULT_MEMO_POW2
        && budget >= DEFAULT_ARENA_WORDS
        && estimate <= u64::from(budget)
        && view.n_exprs() < (1 << 22)
        && view.n_names() < (1 << 20)
        && view.n_decls() < (1 << 18)
        && view.n_levels() < (1 << 14)
        && view.n_level_lists() < (1 << 22)
        && view.n_name_lists() < (1 << 20)
        && view.n_decls() > 0
}

std::thread_local! {
    static EVAL_SCRATCH: std::cell::RefCell<(Vec<u32>, crate::term::EvalScratch)> =
        std::cell::RefCell::new((Vec::new(), crate::term::EvalScratch::default()));
}

impl Module {
    fn prepare(
        view: &Input<'_>,
        budget: u32,
        config: CheckConfig,
        parallel: bool,
        opts: RunOptions,
        dedup: Option<&DedupCache>,
    ) -> Option<Self> {
        let start = Instant::now();
        if !admit(view, budget, config) || !prelude::valid_prelude(view) {
            return None;
        }
        let use_dedup = opts.dedup && dedup.is_some();
        let (env, base, meta) =
            lower::lower_with_options(view, budget, config, parallel, opts.compat_lean4, use_dedup)
                .ok()?;
        let env = Arc::new(env);
        let (dedup_snap, dedup_epoch, dedup_state) =
            if let (Some(cache), Some(meta)) = (dedup, meta) {
                let ep = cache.epoch();
                let snap = Arc::new(DedupSnap::build(Arc::clone(&env), meta));
                let mut unresolved_rows: Vec<u32> = (0..snap.row_h.len() as u32)
                    .filter(|&r| snap.row_heads[r as usize] != SENTINEL)
                    .collect();
                let mut unresolved_tasks: Vec<u32> = env.tasks.iter().map(|t| t.id).collect();
                let mut canon = vec![0u32; snap.env.entries.len()];
                let mut skip = vec![false; snap.env.entries.len()];
                if ep != 0 {
                    cache.probe_unresolved(
                        &snap,
                        &mut unresolved_rows,
                        &mut unresolved_tasks,
                        env.substitution_limit,
                        &mut canon,
                        &mut skip,
                    );
                }
                (
                    Some(snap),
                    AtomicU64::new(ep),
                    Mutex::new(ModuleDedupState {
                        canon,
                        skip,
                        unresolved_rows,
                        unresolved_tasks,
                    }),
                )
            } else {
                (
                    None,
                    AtomicU64::new(0),
                    Mutex::new(ModuleDedupState {
                        canon: Vec::new(),
                        skip: Vec::new(),
                        unresolved_rows: Vec::new(),
                        unresolved_tasks: Vec::new(),
                    }),
                )
            };
        Some(Self {
            env,
            base,
            start,
            next: AtomicUsize::new(0),
            declined: AtomicBool::new(false),
            published: AtomicBool::new(false),
            totals: Mutex::default(),
            dedup_snap,
            dedup_epoch,
            dedup_state,
        })
    }

    fn try_publish(&self, dedup: &DedupCache) {
        if self.declined.load(Relaxed) || self.published.load(Relaxed) {
            return;
        }
        let Some(snap) = self.dedup_snap.as_ref() else {
            return;
        };
        let (reused, fresh, skipped_exprs, task_subs) = {
            let mut t = self.totals.lock().unwrap();
            if t.checked != self.env.tasks.len() {
                return;
            }
            let words = self.env.words() + t.terms + t.levels;
            let Ok(peak) = u32::try_from(words) else {
                return;
            };
            if self.base.arena_words_peak.max(peak) > self.base.arena_words_budget {
                return;
            }
            if self.published.swap(true, AcqRel) {
                return;
            }
            (t.reused, t.fresh, t.skipped_exprs, std::mem::take(&mut t.task_subs))
        };
        let canon = self.dedup_state.lock().unwrap().canon.clone();
        dedup.publish(Arc::clone(snap), canon, &task_subs, reused, fresh, skipped_exprs);
    }

    fn drain(&self, dedup: Option<&DedupCache>) {
        let tasks = &self.env.groups;
        if self.next.load(Relaxed) >= tasks.len() || self.declined.load(Relaxed) {
            if let Some(cache) = dedup {
                self.try_publish(cache);
            }
            return;
        }
        let mut i = self.next.fetch_add(1, Relaxed);
        if i >= tasks.len() || self.declined.load(Relaxed) {
            return;
        }
        let is_large = self.env.nodes.len() > 32768;
        let (scratch, mut buf) = EVAL_SCRATCH.with(|c| {
            let mut slot = c.borrow_mut();
            let b = std::mem::take(&mut slot.0);
            let s = if is_large { std::mem::take(&mut slot.1) } else { crate::term::EvalScratch::default() };
            (s, b)
        });
        if buf.len() < crate::term::UNIVERSE_WORDS {
            buf.resize(crate::term::UNIVERSE_WORDS, 0);
        }
        let Ok(mut eval) = Eval::with_scratch(&self.env, &mut buf[..crate::term::UNIVERSE_WORDS], scratch) else {
            EVAL_SCRATCH.with(|c| {
                let mut slot = c.borrow_mut();
                slot.0 = buf;
            });
            self.declined.store(true, Relaxed);
            return;
        };
        let has_dedup = self.dedup_snap.is_some();
        let mut checked = 0usize;
        let mut reused = 0u64;
        let mut fresh = 0u64;
        let mut skipped_exprs = 0u64;
        let mut local_subs = if has_dedup {
            Vec::with_capacity(64)
        } else {
            Vec::new()
        };
        let mut local_skip = Vec::new();
        let mut local_epoch = u64::MAX;
        while let Some(group) = tasks.get(i) {
            if has_dedup {
                if let (Some(cache), Some(snap)) = (dedup, self.dedup_snap.as_ref()) {
                    let cur = cache.epoch();
                    if cur > self.dedup_epoch.load(Acquire) {
                        let mut ds = self.dedup_state.lock().unwrap();
                        if cur > self.dedup_epoch.load(Relaxed) {
                            let ds_ref = &mut *ds;
                            cache.probe_unresolved(
                                snap,
                                &mut ds_ref.unresolved_rows,
                                &mut ds_ref.unresolved_tasks,
                                self.env.substitution_limit,
                                &mut ds_ref.canon,
                                &mut ds_ref.skip,
                            );
                            self.dedup_epoch.store(cur, Release);
                        }
                        local_skip.resize(ds.skip.len(), false);
                        local_skip.copy_from_slice(&ds.skip);
                        local_epoch = cur;
                    } else if local_epoch != cur {
                        let ds = self.dedup_state.lock().unwrap();
                        local_skip.resize(ds.skip.len(), false);
                        local_skip.copy_from_slice(&ds.skip);
                        local_epoch = cur;
                    }
                }
            }
            let mut need_reset = true;
            for task in &self.env.tasks[group.first..group.end] {
                if self.declined.load(Relaxed) {
                    let s = eval.into_scratch();
                    EVAL_SCRATCH.with(|c| {
                        let mut slot = c.borrow_mut();
                        slot.0 = buf;
                        if is_large { slot.1 = s; }
                    });
                    return;
                }
                if has_dedup && local_skip.get(task.id as usize).copied().unwrap_or(false) {
                    checked += 1;
                    reused += 1;
                    skipped_exprs += u64::from(task.cost);
                    continue;
                }
                if eval.declaration(task.id, need_reset).is_err() {
                    let s = eval.into_scratch();
                    EVAL_SCRATCH.with(|c| {
                        let mut slot = c.borrow_mut();
                        slot.0 = buf;
                        if is_large { slot.1 = s; }
                    });
                    self.declined.store(true, Relaxed);
                    return;
                }
                need_reset = false;
                checked += 1;
                fresh += 1;
                if has_dedup {
                    local_subs.push((task.id, eval.substitutions));
                }
            }
            i = self.next.fetch_add(1, Relaxed);
        }
        {
            let mut total = self.totals.lock().unwrap();
            total.checked += checked;
            total.reused += reused;
            total.fresh += fresh;
            total.skipped_exprs += skipped_exprs;
            total.visits += eval.visited;
            // Separate maxima make the logical peak independent of scheduling.
            let levels = eval.univ.peak();
            total.levels = total.levels.max(levels);
            total.terms = total.terms.max(eval.words() - levels);
            total.eq.add(eval.eq_memo.counts);
            total.whnf.add(eval.whnf_memo.counts);
            total.infer.add(eval.infer_memo.counts);
            total.elapsed = self.start.elapsed().as_nanos();
            if !local_subs.is_empty() {
                total.task_subs.extend(local_subs);
            }
        }
        let s = eval.into_scratch();
        EVAL_SCRATCH.with(|c| {
            let mut slot = c.borrow_mut();
            slot.0 = buf;
            if is_large { slot.1 = s; }
        });
        if let Some(cache) = dedup {
            self.try_publish(cache);
        }
    }

    fn finish(self, dedup: Option<&DedupCache>) -> Option<(CheckOutcome, u128)> {
        if let Some(cache) = dedup {
            self.try_publish(cache);
        }
        let t = self.totals.lock().ok()?;
        if self.declined.load(Relaxed) || t.checked != self.env.tasks.len() {
            return None;
        }
        let mut out = self.base;
        let words = self.env.words() + t.terms + t.levels;
        out.arena_words_peak = out.arena_words_peak.max(u32::try_from(words).ok()?);
        if out.arena_words_peak > out.arena_words_budget {
            return None;
        }
        out.exprs_visited += t.visits;
        out.memo_hits += t.eq.hits;
        out.memo_misses += t.eq.misses;
        out.memo_evictions += t.eq.evictions;
        out.whnf_hits += t.whnf.hits;
        out.whnf_misses += t.whnf.misses;
        out.whnf_evictions += t.whnf.evictions;
        out.infer_hits += t.infer.hits;
        out.infer_misses += t.infer.misses;
        out.infer_evictions += t.infer.evictions;
        Some((out, t.elapsed))
    }
}

// Failing to start a helper cannot strand a task. The calling thread
// participates in the same queue, and each iteration claims its own work.
fn pool(jobs: usize, work: impl Fn() + Sync) {
    if jobs <= 1 {
        return work();
    }
    thread::scope(|s| {
        for _ in 1..jobs.min(16) {
            if thread::Builder::new()
                .stack_size(4 << 20)
                .spawn_scoped(s, &work)
                .is_err()
            {
                break;
            }
        }
        work();
    })
}

/// Check a validated module. Only return Some on complete success. On None
/// the caller must use the original scalar checker, starting from row zero.
pub fn check(
    view: &Wire<'_>,
    budget: u32,
    config: CheckConfig,
    axioms: &mut [u32],
    jobs: usize,
) -> Option<CheckOutcome> {
    check_tables(
        &Input::Wire(*view),
        budget,
        config,
        axioms,
        jobs,
        RunOptions::default(),
    )
}

/// Check a validated module with explicit runtime options (`compat_lean4`, etc.).
pub fn check_with_options(
    view: &Wire<'_>,
    budget: u32,
    config: CheckConfig,
    axioms: &mut [u32],
    jobs: usize,
    opts: RunOptions,
) -> Option<CheckOutcome> {
    check_tables(&Input::Wire(*view), budget, config, axioms, jobs, opts)
}

/// Scalar fallback checker over a validated wire IR view using the patched
/// `lamb-kernel-fast` `decls`/`vm` rules (leaving `lamb-kernel-core` frozen).
pub fn check_scalar_wire(
    view: &Wire<'_>,
    arena: &mut [u32],
    config: CheckConfig,
    axioms: &mut [u32],
) -> CheckOutcome {
    let rows: Vec<u32> = (0..view.n_decls()).collect();
    let wrapped = crate::ir::IrView {
        all: Input::Wire(*view),
        rows: &rows,
    };
    crate::decls::check_ir_view(&wrapped, arena, config, axioms)
}

/// The same checks over a validated canonical document, with no LKIR byte buffer.
#[cfg(feature = "typed")]
pub fn check_typed(
    view: &crate::typed::IrView<'_>,
    budget: u32,
    config: CheckConfig,
    axioms: &mut [u32],
    jobs: usize,
) -> Option<CheckOutcome> {
    check_tables(
        &Input::Typed(view),
        budget,
        config,
        axioms,
        jobs,
        RunOptions::default(),
    )
}

fn check_tables(
    view: &Input<'_>,
    budget: u32,
    config: CheckConfig,
    axioms: &mut [u32],
    jobs: usize,
    opts: RunOptions,
) -> Option<CheckOutcome> {
    let module = Module::prepare(view, budget, config, jobs > 1, opts, None)?;
    let n = module.env.axioms.len();
    if n > axioms.len() {
        return None;
    }
    let width = jobs
        .min(module.env.groups.len())
        .min((view.n_exprs() as usize / 4096).max(1));
    pool(width, || module.drain(None));
    let env = Arc::clone(&module.env);
    let (out, _) = module.finish(None)?;
    axioms[..n].copy_from_slice(&env.axioms);
    Some(out)
}

/// Check independently validated inputs in a single pool. The caller owns
/// the bytes and supplies one loader and one side computation (the wire
/// digest) per file. These may run concurrently on the same immutable bytes.
/// Sizes only rank work. Neither callback supplies evidence of well-typing.
/// A missing result requires scalar replay of that input.
pub fn schedule<'a>(
    sizes: &[u64],
    budget: u32,
    config: CheckConfig,
    jobs: usize,
    load: impl Fn(usize) -> Option<Wire<'a>> + Sync,
    digest: impl Fn(usize) + Sync,
) -> Vec<Option<(CheckOutcome, u128)>> {
    schedule_with_options(
        sizes,
        budget,
        config,
        jobs,
        RunOptions::default(),
        None,
        load,
        digest,
    )
}

/// Like `schedule`, with optional `compat_lean4` and cross-file `DedupCache`.
#[allow(clippy::too_many_arguments)]
pub fn schedule_with_options<'a>(
    sizes: &[u64],
    budget: u32,
    config: CheckConfig,
    jobs: usize,
    opts: RunOptions,
    dedup: Option<&DedupCache>,
    load: impl Fn(usize) -> Option<Wire<'a>> + Sync,
    digest: impl Fn(usize) + Sync,
) -> Vec<Option<(CheckOutcome, u128)>> {
    let width = jobs.clamp(1, 16);
    if let [size] = sizes {
        let module = thread::scope(|scope| {
            let hash = if width > 1 && *size >= 65536 {
                thread::Builder::new()
                    .spawn_scoped(scope, || digest(0))
                    .ok()
            } else {
                None
            };
            let helper = width > 1 + usize::from(hash.is_some());
            let m = load(0).and_then(|v| {
                Module::prepare(&Input::Wire(v), budget, config, helper, opts, dedup)
            });
            if hash.is_none() {
                digest(0);
            }
            m
        });
        return vec![module.and_then(|m| {
            let lanes = width
                .min(m.env.groups.len())
                .min((*size as usize / (48 << 10)).max(1));
            pool(lanes, || m.drain(dedup));
            m.finish(dedup)
        })];
    }
    #[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
    enum Job {
        Digest,
        Help,
        Prepare,
    }
    let digest_prio = |size: u64| size / 8;
    let defer_digest = sizes.len() >= width;
    let mut order: Vec<usize> = (0..sizes.len()).collect();
    order.sort_unstable_by(|&a, &b| sizes[b].cmp(&sizes[a]).then_with(|| a.cmp(&b)));
    let mut ready = BinaryHeap::new();
    for (i, &size) in sizes.iter().enumerate() {
        ready.push((size, Job::Prepare, i));
        if !defer_digest {
            ready.push((digest_prio(size), Job::Digest, i));
        }
    }
    let ready = Mutex::new(ready);
    let modules: Vec<OnceLock<Option<Module>>> = (0..sizes.len()).map(|_| OnceLock::new()).collect();
    pool(width, || {
        loop {
            let job = ready.lock().unwrap().pop();
            let Some((_, kind, i)) = job else {
                break;
            };
            match kind {
                Job::Prepare => {
                    let parallel = sizes.len() * 2 <= width && sizes[i] >= (256 << 10);
                    let mut ran_init = false;
                    let result = modules[i].get_or_init(|| {
                        ran_init = true;
                        let view = load(i);
                        if defer_digest {
                            ready
                                .lock()
                                .unwrap()
                                .push((digest_prio(sizes[i]), Job::Digest, i));
                        }
                        Module::prepare(&Input::Wire(view?), budget, config, parallel, opts, dedup)
                    });
                    if defer_digest && !ran_init {
                        digest(i);
                    }
                    if let Some(module) = result {
                        let n = width.min(module.env.groups.len());
                        if n > 1 {
                            let mut q = ready.lock().unwrap();
                            for k in 2..=n {
                                q.push((sizes[i] / k as u64, Job::Help, i));
                            }
                        }
                        module.drain(dedup);
                    }
                }
                Job::Digest => digest(i),
                Job::Help => {
                    if let Some(Some(module)) = modules[i].get() {
                        module.drain(dedup);
                    }
                }
            }
        }
        for &i in &order {
            if let Some(m) = modules[i].get_or_init(|| {
                Module::prepare(&Input::Wire(load(i)?), budget, config, false, opts, dedup)
            }) {
                m.drain(dedup);
            }
        }
    });
    modules
        .into_iter()
        .map(|m| m.into_inner().flatten()?.finish(dedup))
        .collect()
}

#[cfg(test)]
mod dedup_tests {
    use super::*;
    use crate::env::{Builtins, Inductive, Node};
    use crate::lower::NameNode;
    use crate::plan::{Entry, ARITY_SHIFT, NON_SAFE};

    fn make_name_meta(names: &[&str], n_decls: u32, n_entries: usize) -> DedupMeta {
        let mut nodes = vec![NameNode { parent: 0, off: 0, val: 0, hi: 0, tag: 0 }];
        let mut bytes = Vec::new();
        for &s in names {
            let off = bytes.len() as u32;
            bytes.extend_from_slice(s.as_bytes());
            nodes.push(NameNode {
                parent: 0,
                off,
                val: s.len() as u32,
                hi: 0,
                tag: 1,
            });
        }
        DedupMeta {
            compat_lean4: false,
            names: nodes,
            name_bytes: bytes,
            entry_name: vec![0; n_entries],
            params_name: Vec::new(),
            level_param_name: vec![SENTINEL],
            n_decls,
        }
    }

    fn make_def_snap(
        name: &str,
        body_nat: u32,
        dep_body_nat: Option<u32>,
        extra_dep_diff: bool,
    ) -> DedupSnap {
        let has_dep = dep_body_nat.is_some();
        let n_decls = if has_dep { 2 } else { 1 };
        let mut env = SharedEnv::default();
        env.levels.push(LevelView::Zero);
        env.entries.push(Entry {
            row: SENTINEL,
            flags: NON_SAFE,
            ..Entry::default()
        });
        let sort0 = env.append(Node::new(SORT, 0, 0, 0)).unwrap();
        let names_two = ["NatDep", name];
        let names_one = [name];
        let mut meta = make_name_meta(
            if has_dep { &names_two } else { &names_one },
            n_decls,
            n_decls as usize + 1,
        );
        let mut row = 0u32;
        if let Some(dn) = dep_body_nat {
            let dval = env.append(Node::new(NAT, dn, 0, 0)).unwrap();
            let dslot = env.entries.len() as u32;
            env.entries.push(Entry {
                row,
                name: 1,
                flags: CONST_DEF | (0 << ARITY_SHIFT),
                params: 0,
                ty: sort0,
                value: dval,
                height: 0,
                cases: 0,
            });
            meta.entry_name[dslot as usize] = 1;
            env.builtins = Builtins {
                nat: if extra_dep_diff { dslot } else { 0 },
                ..Builtins::default()
            };
            row += 1;
        }
        let body = if has_dep {
            let cnode = env.append(Node::new(CONST, 1, 0, 0)).unwrap();
            let nnode = env.append(Node::new(NAT, body_nat, 0, 0)).unwrap();
            env.append(Node::new(APP, cnode, nnode, 0)).unwrap()
        } else {
            env.append(Node::new(NAT, body_nat, 0, 0)).unwrap()
        };
        let slot = env.entries.len() as u32;
        let name_id = if has_dep { 2 } else { 1 };
        env.entries.push(Entry {
            row,
            name: name_id,
            flags: CONST_DEF | (0 << ARITY_SHIFT),
            params: 0,
            ty: sort0,
            value: body,
            height: 0,
            cases: 0,
        });
        meta.entry_name[slot as usize] = name_id;
        env.mark_non_prop();
        env.encode();
        DedupSnap::build(Arc::new(env), meta)
    }

    fn force_all_hashes_equal(dst: &mut DedupSnap, src: &DedupSnap) {
        let fake_h = H128(0xdead_beef_cafe_babe, 0x0123_4567_89ab_cdef);
        dst.row_h.fill(fake_h);
        dst.entry_h.fill(fake_h);
        dst.name_h.fill(0x55aa_55aa_55aa_55aa);
        dst.level_h.fill(0xaa55_aa55_aa55_aa55);
        dst.builtins_h = src.builtins_h;
    }

    #[test]
    fn dedup_forced_collision_never_aliases_distinct_def() {
        let mut a = make_def_snap("f", 1, None, false);
        let mut b = make_def_snap("f", 2, None, false);
        let fake_b = H128(0x9999_8888_7777_6666, 0x1111_2222_3333_4444);
        a.builtins_h = fake_b;
        force_all_hashes_equal(&mut a, &b);
        a.builtins_h = fake_b;
        force_all_hashes_equal(&mut b, &a);
        assert_eq!(a.row_h[0], b.row_h[0]);

        let cache = DedupCache::new();
        let a = Arc::new(a);
        let canon_a = vec![0u32; a.env.entries.len()];
        cache.publish(Arc::clone(&a), canon_a, &[(1, 10)], 0, 1, 0);

        let (canon_b, skip_b) = cache.probe(&b, &[1], 1000);
        assert_eq!(canon_b[1], 0, "colliding distinct Def must never alias");
        assert!(!skip_b[1], "colliding distinct Def must never be skipped");
    }

    #[test]
    fn dedup_forced_collision_rejects_changed_dependency() {
        let mut a = make_def_snap("g", 7, Some(10), false);
        let mut b = make_def_snap("g", 7, Some(20), false);
        let fake_b = H128(0x4242_4242_4242_4242, 0x2424_2424_2424_2424);
        a.builtins_h = fake_b;
        force_all_hashes_equal(&mut a, &b);
        a.builtins_h = fake_b;
        force_all_hashes_equal(&mut b, &a);

        let cache = DedupCache::new();
        let a = Arc::new(a);
        let canon_a = vec![0u32; a.env.entries.len()];
        cache.publish(Arc::clone(&a), canon_a, &[(1, 5), (2, 5)], 0, 2, 0);

        let (canon_b, skip_b) = cache.probe(&b, &[1, 2], 1000);
        assert_eq!(canon_b[1], 0, "changed dependency must not alias");
        assert_eq!(canon_b[2], 0, "theorem referencing changed dep must not alias");
        assert!(!skip_b[2], "theorem referencing changed dep must not be skipped");
    }

    #[test]
    fn dedup_forced_collision_rejects_builtin_mismatch() {
        let mut a = make_def_snap("h", 7, Some(10), false);
        let mut b = make_def_snap("h", 7, Some(10), true);
        // Force identical builtins_h even though builtin slot `nat` differs (0 vs 1).
        let fake_b = H128(0x7777_7777_7777_7777, 0x8888_8888_8888_8888);
        a.builtins_h = fake_b;
        b.builtins_h = fake_b;

        let cache = DedupCache::new();
        let a = Arc::new(a);
        let canon_a = vec![0u32; a.env.entries.len()];
        cache.publish(Arc::clone(&a), canon_a, &[(1, 5), (2, 5)], 0, 2, 0);

        let (canon_b, skip_b) = cache.probe(&b, &[2], 1000);
        assert_ne!(canon_b[2], 0, "structural row matches");
        assert!(!skip_b[2], "builtin mismatch must prevent task skip even on hash collision");
    }

    #[test]
    fn dedup_forced_collision_rejects_cyclic_induct_mismatch() {
        let build_ind = |fields: u32| {
            let mut env = SharedEnv::default();
            env.levels.push(LevelView::Zero);
            env.entries.push(Entry { row: SENTINEL, flags: NON_SAFE, ..Entry::default() });
            let sort0 = env.append(Node::new(SORT, 0, 0, 0)).unwrap();
            env.ind.push(Inductive {
                fields,
                ctor: 2,
                params: 0,
                prop: true,
                is_rec: false,
                positive_sort: false,
                observed_proof: false,
                sort_level: 0,
            });
            env.ctor.push(crate::env::Constructor { ind: 1, fields, params: 0 });
            env.entries.push(Entry {
                row: 0,
                name: 1,
                flags: CONST_INDUCT,
                params: 0,
                ty: sort0,
                value: 0,
                height: 0,
                cases: 0,
            });
            env.entries.push(Entry {
                row: 0,
                name: 2,
                flags: CONST_CTOR,
                params: 0,
                ty: sort0,
                value: 0,
                height: 0,
                cases: 0,
            });
            let mut meta = make_name_meta(&["I", "I.mk"], 1, 3);
            meta.entry_name[1] = 1;
            meta.entry_name[2] = 2;
            env.mark_non_prop();
            env.encode();
            DedupSnap::build(Arc::new(env), meta)
        };
        let mut a = build_ind(1);
        let mut b = build_ind(2);
        let fake_b = H128(0x1357_2468_1357_2468, 0x2468_1357_2468_1357);
        a.builtins_h = fake_b;
        force_all_hashes_equal(&mut a, &b);
        a.builtins_h = fake_b;
        force_all_hashes_equal(&mut b, &a);
        let cache = DedupCache::new();
        let a = Arc::new(a);
        cache.publish(Arc::clone(&a), vec![0; 3], &[], 0, 0, 0);
        let (canon_b, _) = cache.probe(&b, &[], 1000);
        assert_eq!(canon_b[1], 0);
        assert_eq!(canon_b[2], 0);
    }

    #[test]
    fn dedup_matches_identical_structure_with_reordered_nodes() {
        let a = make_def_snap("same", 42, Some(9), false);
        // Build b with an extra dead node so expression indices differ from a.
        let mut env_b = SharedEnv::default();
        env_b.levels.push(LevelView::Zero);
        env_b.entries.push(Entry { row: SENTINEL, flags: NON_SAFE, ..Entry::default() });
        let _dead = env_b.append(Node::new(NAT, 999, 0, 0)).unwrap();
        let sort0 = env_b.append(Node::new(SORT, 0, 0, 0)).unwrap();
        let dval = env_b.append(Node::new(NAT, 9, 0, 0)).unwrap();
        let cnode = env_b.append(Node::new(CONST, 1, 0, 0)).unwrap();
        let nnode = env_b.append(Node::new(NAT, 42, 0, 0)).unwrap();
        let body = env_b.append(Node::new(APP, cnode, nnode, 0)).unwrap();
        env_b.entries.push(Entry {
            row: 0, name: 1, flags: CONST_DEF, params: 0, ty: sort0, value: dval, height: 0, cases: 0,
        });
        env_b.entries.push(Entry {
            row: 1, name: 2, flags: CONST_DEF, params: 0, ty: sort0, value: body, height: 0, cases: 0,
        });
        let mut meta_b = make_name_meta(&["NatDep", "same"], 2, 3);
        meta_b.entry_name[1] = 1;
        meta_b.entry_name[2] = 2;
        env_b.mark_non_prop();
        env_b.encode();
        let b = DedupSnap::build(Arc::new(env_b), meta_b);

        let cache = DedupCache::new();
        let a = Arc::new(a);
        cache.publish(Arc::clone(&a), vec![0; 3], &[(1, 3), (2, 5)], 0, 2, 0);
        let (canon_b, skip_b) = cache.probe(&b, &[1, 2], 100);
        assert_ne!(canon_b[1], 0);
        assert_ne!(canon_b[2], 0);
        assert!(skip_b[1]);
        assert!(skip_b[2]);
    }
}
