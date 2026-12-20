//! Iterative, zero-recursion, zero-alloc expression DAG operations:
//! `collect_app_spine`, `lift_bvars`, `instantiate_many`, `abstract_fvars`,
//! `subst_expr_levels`, `contains_fvar`, `check_expr_level_params`,
//! `check_safety_refs`, and `syntactically_contains_any_const`.

use crate::level;
use crate::primitives::{
    BumpArena, EnvTable, ExprView, FlatStack, HashConsExpr, HashConsLevel, EXPR_FVAR_RANGE_SAT,
    SENTINEL,
};
use crate::ErrorKind;

// ---------------------------------------------------------------------------
// Generation-Stamped Reusable Arena DAG Scratch Table (zero memset per op!)
// ---------------------------------------------------------------------------

#[inline]
fn dag_hash(k0: u32, k1: u32) -> u32 {
    let z = ((k0 as u64) << 32) | (k1 as u64);
    ((z ^ (z >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd) >> 32) as u32
}

#[inline]
const fn need_fvar_range(fid: u32) -> u32 {
    if fid < EXPR_FVAR_RANGE_SAT {
        fid + 1
    } else {
        EXPR_FVAR_RANGE_SAT
    }
}

/// Persistent arena-backed generation-stamped open-addressed scratch table (`4` words/slot:
/// `[gen, k0, k1, val]`). Resetting between `expr_ops` calls is `gen += 1` (zero `memset`!).
#[derive(Debug, Clone, Copy)]
pub struct DagScratch {
    base: u32,
    cap: u32,
    gen: u32,
}

impl DagScratch {
    pub fn new_in(arena: &mut BumpArena<'_>, cap_pow2: u32) -> Result<Self, ErrorKind> {
        if cap_pow2 == 0 {
            return Ok(Self {
                base: 0,
                cap: 0,
                gen: 0,
            });
        }
        if !cap_pow2.is_power_of_two() {
            return Err(ErrorKind::ArenaOom);
        }
        let words = cap_pow2.checked_mul(4).ok_or(ErrorKind::ArenaOom)?;
        let base = arena.alloc_perm_zeroed(words)?;
        Ok(Self {
            base,
            cap: cap_pow2,
            gen: 0,
        })
    }

    #[inline]
    fn begin(&mut self, arena: &mut BumpArena<'_>) -> Result<u32, ErrorKind> {
        if self.cap == 0 {
            return Ok(0);
        }
        if self.gen == u32::MAX {
            arena.fill_words(self.base, self.cap * 4, 0)?;
            self.gen = 1;
        } else {
            self.gen += 1;
        }
        Ok(self.gen)
    }
}

struct DagCache {
    tbl_off: u32,
    tbl_cap: u32,
    tbl_mask: u32,
    grow_thresh: u32,
    gen: u32,
    tbl_count: u32,
}

impl DagCache {
    #[inline]
    fn local() -> Self {
        Self {
            tbl_off: SENTINEL,
            tbl_cap: 0,
            tbl_mask: 0,
            grow_thresh: 0,
            gen: 1,
            tbl_count: 0,
        }
    }

    #[inline]
    fn from_scratch(arena: &mut BumpArena<'_>, scratch: &mut DagScratch) -> Result<Self, ErrorKind> {
        let g = scratch.begin(arena)?;
        if g == 0 {
            Ok(Self::local())
        } else {
            Ok(Self {
                tbl_off: scratch.base,
                tbl_cap: scratch.cap,
                tbl_mask: scratch.cap - 1,
                grow_thresh: (scratch.cap * 7) / 10,
                gen: g,
                tbl_count: 0,
            })
        }
    }

    #[inline]
    fn get(&self, arena: &BumpArena<'_>, k0: u32, k1: u32) -> Result<Option<u32>, ErrorKind> {
        if self.tbl_count == 0 || self.tbl_off == SENTINEL {
            return Ok(None);
        }
        let start = self.tbl_off as usize;
        let len = (self.tbl_cap as usize) << 2;
        let tbl = arena
            .words()
            .get(start..start + len)
            .ok_or(ErrorKind::ArenaOom)?;
        let mask = self.tbl_mask;
        let mut slot = dag_hash(k0, k1) & mask;
        let mut probes = 0u32;
        let g = self.gen;
        while probes < self.tbl_cap {
            let off = (slot as usize) << 2;
            let s = tbl.get(off..off + 4).ok_or(ErrorKind::ArenaOom)?;
            if s[0] != g {
                return Ok(None);
            }
            if s[1] == k0 && s[2] == k1 {
                return Ok(Some(s[3]));
            }
            slot = (slot + 1) & mask;
            probes += 1;
        }
        Ok(None)
    }

    #[inline]
    fn insert(
        &mut self,
        arena: &mut BumpArena<'_>,
        k0: u32,
        k1: u32,
        val: u32,
    ) -> Result<(), ErrorKind> {
        if self.tbl_off == SENTINEL {
            if arena.free_words() < 64 * 4 + 32 {
                return Ok(());
            }
            let off = arena.alloc_scratch_zeroed(64 * 4)?;
            self.tbl_off = off;
            self.tbl_cap = 64;
            self.tbl_mask = 63;
            self.grow_thresh = 44;
            self.gen = 1;
            self.tbl_count = 0;
        } else if self.tbl_count >= self.grow_thresh {
            if !self.try_grow(arena)? {
                let slot = dag_hash(k0, k1) & self.tbl_mask;
                let s = arena.read_mut::<4>(self.tbl_off + (slot << 2))?;
                *s = [self.gen, k0, k1, val];
                return Ok(());
            }
        }
        self.insert_into_table(arena, k0, k1, val)
    }

    /// Returns `Ok(true)` if newly inserted, `Ok(false)` if already present.
    #[inline]
    fn insert_visited(&mut self, arena: &mut BumpArena<'_>, key: u32) -> Result<bool, ErrorKind> {
        if self.tbl_off == SENTINEL {
            if arena.free_words() < 64 * 4 + 32 {
                return Ok(true);
            }
            let off = arena.alloc_scratch_zeroed(64 * 4)?;
            self.tbl_off = off;
            self.tbl_cap = 64;
            self.tbl_mask = 63;
            self.grow_thresh = 44;
            self.gen = 1;
            self.tbl_count = 0;
        } else if self.tbl_count >= self.grow_thresh {
            let _ = self.try_grow(arena)?;
        }
        let mask = self.tbl_mask;
        let mut slot = dag_hash(key, 0) & mask;
        let mut probes = 0u32;
        let g = self.gen;
        while probes < self.tbl_cap {
            let s = arena.read_mut::<4>(self.tbl_off + (slot << 2))?;
            if s[0] != g {
                *s = [g, key, 0, 1];
                self.tbl_count += 1;
                return Ok(true);
            }
            if s[1] == key {
                return Ok(false);
            }
            slot = (slot + 1) & mask;
            probes += 1;
        }
        Ok(true)
    }

    #[cold]
    #[inline(never)]
    fn try_grow(&mut self, arena: &mut BumpArena<'_>) -> Result<bool, ErrorKind> {
        let Some(next_cap) = self.tbl_cap.checked_mul(2) else {
            return Ok(false);
        };
        let need = next_cap.saturating_mul(4).saturating_add(64);
        if next_cap > (1 << 20) || arena.free_words() < need {
            return Ok(false);
        }
        let old_off = self.tbl_off;
        let old_cap = self.tbl_cap;
        let old_gen = self.gen;
        let new_off = arena.alloc_scratch_zeroed(next_cap * 4)?;
        self.tbl_off = new_off;
        self.tbl_cap = next_cap;
        self.tbl_mask = next_cap - 1;
        self.grow_thresh = (next_cap * 7) / 10;
        self.gen = 1;
        self.tbl_count = 0;
        let mut i = 0u32;
        while i < old_cap {
            let s = arena.read_arr::<4>(old_off + (i << 2))?;
            if s[0] == old_gen {
                self.insert_into_table(arena, s[1], s[2], s[3])?;
            }
            i += 1;
        }
        Ok(true)
    }

    #[inline]
    fn insert_into_table(
        &mut self,
        arena: &mut BumpArena<'_>,
        k0: u32,
        k1: u32,
        val: u32,
    ) -> Result<(), ErrorKind> {
        let start = self.tbl_off as usize;
        let len = (self.tbl_cap as usize) << 2;
        let tbl = arena
            .words_mut()
            .get_mut(start..start + len)
            .ok_or(ErrorKind::ArenaOom)?;
        let mask = self.tbl_mask;
        let mut slot = dag_hash(k0, k1) & mask;
        let mut probes = 0u32;
        let g = self.gen;
        while probes < self.tbl_cap {
            let off = (slot as usize) << 2;
            let s = tbl.get_mut(off..off + 4).ok_or(ErrorKind::ArenaOom)?;
            if s[0] != g {
                s[0] = g;
                s[1] = k0;
                s[2] = k1;
                s[3] = val;
                self.tbl_count += 1;
                return Ok(());
            }
            if s[1] == k0 && s[2] == k1 {
                s[3] = val;
                return Ok(());
            }
            slot = (slot + 1) & mask;
            probes += 1;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// App spine collection into arena scratch
// ---------------------------------------------------------------------------

/// Collect the nested `App` spine `(head, args_scratch_off, args_len)`.
/// When `e` is not an `App`, returns `(e, 0, 0)` with zero scratch allocation.
pub fn collect_app_spine(
    arena: &mut BumpArena<'_>,
    exprs: &HashConsExpr,
    e: u32,
) -> Result<(u32, u32, u32), ErrorKind> {
    let mut count = 0u32;
    let mut cur = e;
    while let ExprView::App { fn_id, .. } = exprs.view(arena, cur)? {
        count = count.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
        cur = fn_id;
    }
    if count == 0 {
        return Ok((e, 0, 0));
    }
    let head = cur;
    let args_off = arena.alloc_scratch(count)?;
    cur = e;
    let mut pos = count;
    while let ExprView::App { fn_id, arg_id } = exprs.view(arena, cur)? {
        pos -= 1;
        arena.set(args_off + pos, arg_id)?;
        cur = fn_id;
    }
    Ok((head, args_off, count))
}

/// Fast head lookup of an `App` chain without allocating scratch.
#[inline]
pub fn get_app_head(
    arena: &BumpArena<'_>,
    exprs: &HashConsExpr,
    mut e: u32,
) -> Result<u32, ErrorKind> {
    while let ExprView::App { fn_id, .. } = exprs.view(arena, e)? {
        e = fn_id;
    }
    Ok(e)
}

// ---------------------------------------------------------------------------
// Unified CPS continuation tags for `lift_bvars`, `instantiate`, `abstract`, `subst_levels`
// ---------------------------------------------------------------------------

const EC_APP_FN: u32 = 1;
const EC_APP_ARG: u32 = 2;
const EC_LAM_TY: u32 = 3;
const EC_LAM_BODY: u32 = 4;
const EC_FORALL_TY: u32 = 5;
const EC_FORALL_BODY: u32 = 6;
const EC_LET_TY: u32 = 7;
const EC_LET_VAL: u32 = 8;
const EC_LET_BODY: u32 = 9;
const EC_PROJ: u32 = 10;
const EC_APP_FN_CLOSED_ARG: u32 = 11;
const EC_APP_FN_READY_ARG: u32 = 12;

/// Helper to push compound traversal frames for `(cur, depth)` onto `FlatStack`.
/// Returns `Ok(Some((child, child_depth)))` if descended, or `Ok(None)` if leaf.
fn descend_compound(
    arena: &mut BumpArena<'_>,
    exprs: &HashConsExpr,
    stack: &mut FlatStack,
    cur: u32,
    depth: u32,
) -> Result<Option<(u32, u32)>, ErrorKind> {
    match exprs.view(arena, cur)? {
        ExprView::App { fn_id, arg_id } => {
            stack.push_arr(arena, &[cur, depth, arg_id, EC_APP_FN])?;
            Ok(Some((fn_id, depth)))
        }
        ExprView::Lam { ty, body, .. } => {
            stack.push_arr(arena, &[cur, depth, body, EC_LAM_TY])?;
            Ok(Some((ty, depth)))
        }
        ExprView::Forall { ty, body, .. } => {
            stack.push_arr(arena, &[cur, depth, body, EC_FORALL_TY])?;
            Ok(Some((ty, depth)))
        }
        ExprView::Let { ty, val, body, .. } => {
            stack.push_arr(arena, &[cur, depth, val, body, EC_LET_TY])?;
            Ok(Some((ty, depth)))
        }
        ExprView::Proj { sname, idx, s } => {
            stack.push_arr(arena, &[cur, depth, sname, idx, EC_PROJ])?;
            Ok(Some((s, depth)))
        }
        _ => Ok(None),
    }
}

/// Deliver `ret` up the `FlatStack` continuations, recording results in `cache`.
/// Returns `Ok(Some((next_cur, next_depth)))` if another sibling child must be evaluated,
/// or `Ok(None)` when `stack.len() == base_sp` (final result is in `*ret`).
fn deliver_compound(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    cache: &mut DagCache,
    base_sp: u32,
    ret: &mut u32,
    inc_depth_under_binder: bool,
) -> Result<Option<(u32, u32)>, ErrorKind> {
    while stack.len() > base_sp {
        let tag = stack.pop(arena)?;
        match tag {
            EC_APP_FN => {
                let [cur, depth, arg_id] = stack.pop_arr::<3>(arena)?;
                stack.push_arr(arena, &[cur, depth, *ret, EC_APP_ARG])?;
                return Ok(Some((arg_id, depth)));
            }
            EC_APP_ARG => {
                let [cur, depth, nf] = stack.pop_arr::<3>(arena)?;
                let na = *ret;
                let node = arena.read_ref::<3>(cur)?;
                *ret = if nf == node[1] && na == node[2] {
                    cur
                } else {
                    exprs.mk_app(arena, nf, na)?
                };
                cache.insert(arena, cur, depth, *ret)?;
            }
            EC_APP_FN_CLOSED_ARG => {
                let [cur, depth, arg_id] = stack.pop_arr::<3>(arena)?;
                let nf = *ret;
                let orig_fn = arena.get(cur + 1)?;
                *ret = if nf == orig_fn {
                    cur
                } else {
                    exprs.mk_app(arena, nf, arg_id)?
                };
                cache.insert(arena, cur, depth, *ret)?;
            }
            EC_APP_FN_READY_ARG => {
                let [cur, depth, na] = stack.pop_arr::<3>(arena)?;
                let nf = *ret;
                let node = arena.read_ref::<3>(cur)?;
                *ret = if nf == node[1] && na == node[2] {
                    cur
                } else {
                    exprs.mk_app(arena, nf, na)?
                };
                cache.insert(arena, cur, depth, *ret)?;
            }
            EC_LAM_TY => {
                let [cur, depth, body] = stack.pop_arr::<3>(arena)?;
                let next_d = if inc_depth_under_binder {
                    depth.checked_add(1).ok_or(ErrorKind::StackOverflow)?
                } else {
                    depth
                };
                stack.push_arr(arena, &[cur, depth, *ret, EC_LAM_BODY])?;
                return Ok(Some((body, next_d)));
            }
            EC_LAM_BODY => {
                let [cur, depth, nt] = stack.pop_arr::<3>(arena)?;
                let nb = *ret;
                let node = arena.read_ref::<3>(cur)?;
                *ret = if nt == node[1] && nb == node[2] {
                    cur
                } else {
                    exprs.mk_lam(arena, 0, 0, nt, nb)?
                };
                cache.insert(arena, cur, depth, *ret)?;
            }
            EC_FORALL_TY => {
                let [cur, depth, body] = stack.pop_arr::<3>(arena)?;
                let next_d = if inc_depth_under_binder {
                    depth.checked_add(1).ok_or(ErrorKind::StackOverflow)?
                } else {
                    depth
                };
                stack.push_arr(arena, &[cur, depth, *ret, EC_FORALL_BODY])?;
                return Ok(Some((body, next_d)));
            }
            EC_FORALL_BODY => {
                let [cur, depth, nt] = stack.pop_arr::<3>(arena)?;
                let nb = *ret;
                let node = arena.read_ref::<3>(cur)?;
                *ret = if nt == node[1] && nb == node[2] {
                    cur
                } else {
                    exprs.mk_forall(arena, 0, 0, nt, nb)?
                };
                cache.insert(arena, cur, depth, *ret)?;
            }
            EC_LET_TY => {
                let [cur, depth, val, body] = stack.pop_arr::<4>(arena)?;
                stack.push_arr(arena, &[cur, depth, *ret, body, EC_LET_VAL])?;
                return Ok(Some((val, depth)));
            }
            EC_LET_VAL => {
                let [cur, depth, nt, body] = stack.pop_arr::<4>(arena)?;
                let next_d = if inc_depth_under_binder {
                    depth.checked_add(1).ok_or(ErrorKind::StackOverflow)?
                } else {
                    depth
                };
                stack.push_arr(arena, &[cur, depth, nt, *ret, EC_LET_BODY])?;
                return Ok(Some((body, next_d)));
            }
            EC_LET_BODY => {
                let [cur, depth, nt, nv] = stack.pop_arr::<4>(arena)?;
                let nb = *ret;
                let node = arena.read_ref::<4>(cur)?;
                *ret = if nt == node[1] && nv == node[2] && nb == node[3] {
                    cur
                } else {
                    exprs.mk_let(arena, 0, false, nt, nv, nb)?
                };
                cache.insert(arena, cur, depth, *ret)?;
            }
            EC_PROJ => {
                let [cur, depth, sname, idx] = stack.pop_arr::<4>(arena)?;
                let ns = *ret;
                let orig_s = arena.get(cur + 3)?;
                *ret = if ns == orig_s {
                    cur
                } else {
                    exprs.mk_proj(arena, sname, idx, ns)?
                };
                cache.insert(arena, cur, depth, *ret)?;
            }
            _ => return Err(ErrorKind::StackOverflow),
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// 1. lift_bvars (uses local scratch cache so it is safely reentrant from instantiate!)
// ---------------------------------------------------------------------------

#[cold]
#[inline(never)]
pub fn lift_bvars(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    e: u32,
    cutoff: u32,
    amount: u32,
) -> Result<u32, ErrorKind> {
    if amount == 0 || exprs.lbr(arena, e)? <= cutoff {
        return Ok(e);
    }
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<u32, ErrorKind> {
        let mut cache = DagCache::local();
        let mut cur = e;
        let mut cur_cutoff = cutoff;
        loop {
            let mut ret = loop {
                if exprs.lbr(arena, cur)? <= cur_cutoff {
                    break cur;
                }
                if let Some(hit) = cache.get(arena, cur, cur_cutoff)? {
                    break hit;
                }
                if let ExprView::BVar(i) = exprs.view(arena, cur)? {
                    let r = if i >= cur_cutoff {
                        let shifted = i.checked_add(amount).ok_or(ErrorKind::StackOverflow)?;
                        exprs.mk_bvar(arena, shifted)?
                    } else {
                        cur
                    };
                    cache.insert(arena, cur, cur_cutoff, r)?;
                    break r;
                }
                match descend_compound(arena, exprs, stack, cur, cur_cutoff)? {
                    Some((nc, nd)) => {
                        cur = nc;
                        cur_cutoff = nd;
                    }
                    None => break cur,
                }
            };
            match deliver_compound(arena, exprs, stack, &mut cache, base_sp, &mut ret, true)? {
                Some((nc, nd)) => {
                    cur = nc;
                    cur_cutoff = nd;
                }
                None => return Ok(ret),
            }
        }
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}

// ---------------------------------------------------------------------------
// 2. instantiate_many / instantiate1 (unified DAG core + fast leaf/spine paths)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum InstSubst {
    Single(u32),
    Many {
        off: u32,
        len: u32,
        reverse: bool,
    },
}

impl InstSubst {
    #[inline]
    fn resolve_bvar(
        self,
        arena: &mut BumpArena<'_>,
        exprs: &mut HashConsExpr,
        stack: &mut FlatStack,
        cur: u32,
        i: u32,
        depth: u32,
    ) -> Result<u32, ErrorKind> {
        if i < depth {
            return Ok(cur);
        }
        match self {
            InstSubst::Single(subst) => {
                if i == depth {
                    if depth == 0 || exprs.lbr(arena, subst)? == 0 {
                        Ok(subst)
                    } else {
                        lift_bvars(arena, exprs, stack, subst, 0, depth)
                    }
                } else {
                    exprs.mk_bvar(arena, i - 1)
                }
            }
            InstSubst::Many { off, len, reverse } => {
                let rel = i - depth;
                if rel < len {
                    let idx = if reverse { len - 1 - rel } else { rel };
                    let sub = arena.get(off + idx)?;
                    if depth == 0 || exprs.lbr(arena, sub)? == 0 {
                        Ok(sub)
                    } else {
                        lift_bvars(arena, exprs, stack, sub, 0, depth)
                    }
                } else {
                    exprs.mk_bvar(arena, i - len)
                }
            }
        }
    }
}

/// Specialized zero-scratch single-substitution `instantiate1` with O(1) leaf & 1-level `App`
/// fast paths before touching `FlatStack` or `DagScratch`.
#[inline]
pub fn instantiate1(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    subst: u32,
) -> Result<u32, ErrorKind> {
    if exprs.lbr(arena, e)? == 0 {
        return Ok(e);
    }
    match exprs.view(arena, e)? {
        ExprView::BVar(0) => return Ok(subst),
        ExprView::BVar(i) => return exprs.mk_bvar(arena, i - 1),
        ExprView::App { fn_id, arg_id } => {
            if exprs.lbr(arena, fn_id)? == 0 {
                if let ExprView::BVar(i) = exprs.view(arena, arg_id)? {
                    let na = if i == 0 {
                        subst
                    } else {
                        exprs.mk_bvar(arena, i - 1)?
                    };
                    return exprs.mk_app(arena, fn_id, na);
                }
            } else if exprs.lbr(arena, arg_id)? == 0 {
                if let ExprView::BVar(i) = exprs.view(arena, fn_id)? {
                    let nf = if i == 0 {
                        subst
                    } else {
                        exprs.mk_bvar(arena, i - 1)?
                    };
                    return exprs.mk_app(arena, nf, arg_id);
                }
            }
        }
        _ => {}
    }
    instantiate_core(arena, exprs, stack, scratch, e, InstSubst::Single(subst))
}

/// Instantiate `BVar(0..substs_len)` with `arena[substs_off..+substs_len]`.
/// When `reverse == true`: `BVar(0) -> substs[k-1]`, `BVar(k-1) -> substs[0]` (telescope order, zero copy).
#[inline]
pub fn instantiate_many_rev(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    substs_off: u32,
    substs_len: u32,
) -> Result<u32, ErrorKind> {
    instantiate_many_arena_ext(arena, exprs, stack, scratch, e, substs_off, substs_len, true)
}

fn instantiate_many_arena_ext(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    substs_off: u32,
    substs_len: u32,
    reverse: bool,
) -> Result<u32, ErrorKind> {
    if substs_len == 0 || exprs.lbr(arena, e)? == 0 {
        return Ok(e);
    }
    if substs_len == 1 {
        let s = arena.get(substs_off)?;
        return instantiate1(arena, exprs, stack, scratch, e, s);
    }
    // O(1) fast path for top-level BVar & left-nested App spines (up to 16 args) with BVar/closed args
    match exprs.view(arena, e)? {
        ExprView::BVar(i) => {
            if i < substs_len {
                let idx = if reverse { substs_len - 1 - i } else { i };
                return arena.get(substs_off + idx);
            }
            return exprs.mk_bvar(arena, i - substs_len);
        }
        ExprView::App { .. } => {
            let mut spine_args = [0u32; 16];
            let mut n_args = 0usize;
            let mut head = e;
            let mut simple = true;
            while n_args < 16 {
                if let ExprView::App { fn_id, arg_id } = exprs.view(arena, head)? {
                    if exprs.lbr(arena, arg_id)? == 0 {
                        spine_args[n_args] = arg_id;
                        n_args += 1;
                        head = fn_id;
                    } else if let ExprView::BVar(i) = exprs.view(arena, arg_id)? {
                        let na = if i < substs_len {
                            let idx = if reverse { substs_len - 1 - i } else { i };
                            arena.get(substs_off + idx)?
                        } else {
                            exprs.mk_bvar(arena, i - substs_len)?
                        };
                        spine_args[n_args] = na;
                        n_args += 1;
                        head = fn_id;
                    } else {
                        simple = false;
                        break;
                    }
                    if exprs.lbr(arena, head)? == 0 {
                        break;
                    }
                } else {
                    break;
                }
            }
            if simple {
                let resolved_head = if exprs.lbr(arena, head)? == 0 {
                    Some(head)
                } else if let ExprView::BVar(i) = exprs.view(arena, head)? {
                    Some(if i < substs_len {
                        let idx = if reverse { substs_len - 1 - i } else { i };
                        arena.get(substs_off + idx)?
                    } else {
                        exprs.mk_bvar(arena, i - substs_len)?
                    })
                } else {
                    None
                };
                if let Some(mut acc) = resolved_head {
                    let mut k = n_args.min(spine_args.len());
                    while k > 0 {
                        k -= 1;
                        if let Some(&arg_v) = spine_args.get(k) {
                            acc = exprs.mk_app(arena, acc, arg_v)?;
                        }
                    }
                    return Ok(acc);
                }
            }
        }
        _ => {}
    }
    instantiate_core(
        arena,
        exprs,
        stack,
        scratch,
        e,
        InstSubst::Many {
            off: substs_off,
            len: substs_len,
            reverse,
        },
    )
}

fn instantiate_core(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    subst: InstSubst,
) -> Result<u32, ErrorKind> {
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<u32, ErrorKind> {
        let mut cache = DagCache::from_scratch(arena, scratch)?;
        let mut cur = e;
        let mut depth = 0u32;
        loop {
            let mut ret = loop {
                let n = arena.read_ref::<5>(cur)?;
                if n[4] <= depth {
                    break cur;
                }
                let tag = n[0] & 0xf;
                let a = n[1];
                let b = n[2];
                let c = n[3];
                if tag == crate::primitives::EXPR_BVAR {
                    break subst.resolve_bvar(arena, exprs, stack, cur, a, depth)?;
                }
                if let Some(hit) = cache.get(arena, cur, depth)? {
                    break hit;
                }
                match tag {
                    crate::primitives::EXPR_APP => {
                        let fn_id = a;
                        let arg_id = b;
                        if exprs.lbr(arena, fn_id)? <= depth {
                            let an = arena.read_ref::<2>(arg_id)?;
                            if (an[0] & 0xf) == crate::primitives::EXPR_BVAR {
                                let na =
                                    subst.resolve_bvar(arena, exprs, stack, arg_id, an[1], depth)?;
                                let r = if na == arg_id {
                                    cur
                                } else {
                                    exprs.mk_app(arena, fn_id, na)?
                                };
                                break r;
                            }
                            stack.push_arr(arena, &[cur, depth, fn_id, EC_APP_ARG])?;
                            cur = arg_id;
                        } else {
                            let an = arena.read_ref::<5>(arg_id)?;
                            if an[4] <= depth {
                                let fn_n = arena.read_ref::<2>(fn_id)?;
                                if (fn_n[0] & 0xf) == crate::primitives::EXPR_BVAR {
                                    let nf = subst.resolve_bvar(
                                        arena, exprs, stack, fn_id, fn_n[1], depth,
                                    )?;
                                    let r = if nf == fn_id {
                                        cur
                                    } else {
                                        exprs.mk_app(arena, nf, arg_id)?
                                    };
                                    break r;
                                }
                                stack.push_arr(
                                    arena,
                                    &[cur, depth, arg_id, EC_APP_FN_CLOSED_ARG],
                                )?;
                                cur = fn_id;
                            } else if (an[0] & 0xf) == crate::primitives::EXPR_BVAR {
                                let na =
                                    subst.resolve_bvar(arena, exprs, stack, arg_id, an[1], depth)?;
                                stack.push_arr(arena, &[cur, depth, na, EC_APP_FN_READY_ARG])?;
                                cur = fn_id;
                            } else {
                                stack.push_arr(arena, &[cur, depth, arg_id, EC_APP_FN])?;
                                cur = fn_id;
                            }
                        }
                    }
                    crate::primitives::EXPR_LAM => {
                        if exprs.lbr(arena, a)? <= depth {
                            let next_d = depth.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                            stack.push_arr(arena, &[cur, depth, a, EC_LAM_BODY])?;
                            cur = b;
                            depth = next_d;
                        } else {
                            stack.push_arr(arena, &[cur, depth, b, EC_LAM_TY])?;
                            cur = a;
                        }
                    }
                    crate::primitives::EXPR_FORALL => {
                        if exprs.lbr(arena, a)? <= depth {
                            let next_d = depth.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                            stack.push_arr(arena, &[cur, depth, a, EC_FORALL_BODY])?;
                            cur = b;
                            depth = next_d;
                        } else {
                            stack.push_arr(arena, &[cur, depth, b, EC_FORALL_TY])?;
                            cur = a;
                        }
                    }
                    crate::primitives::EXPR_LET => {
                        stack.push_arr(arena, &[cur, depth, b, c, EC_LET_TY])?;
                        cur = a;
                    }
                    crate::primitives::EXPR_PROJ => {
                        stack.push_arr(arena, &[cur, depth, a, b, EC_PROJ])?;
                        cur = c;
                    }
                    _ => break cur,
                }
            };
            match deliver_compound(arena, exprs, stack, &mut cache, base_sp, &mut ret, true)? {
                Some((nc, nd)) => {
                    cur = nc;
                    depth = nd;
                }
                None => return Ok(ret),
            }
        }
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}

// ---------------------------------------------------------------------------
// 3. abstract_fvars / abstract_fvar1 (unified DAG core + O(1) fvar_range pruning)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum AbsTarget {
    Single(u32),
    Many { off: u32, len: u32 },
}

impl AbsTarget {
    #[inline]
    fn resolve_fvar(
        self,
        arena: &mut BumpArena<'_>,
        exprs: &mut HashConsExpr,
        cur: u32,
        fid: u32,
        depth: u32,
    ) -> Result<u32, ErrorKind> {
        match self {
            AbsTarget::Single(target) => {
                if fid == target {
                    exprs.mk_bvar(arena, depth)
                } else {
                    Ok(cur)
                }
            }
            AbsTarget::Many { off, len } => {
                let mut pos = 0u32;
                while pos < len {
                    let idx = len - 1 - pos;
                    if arena.get(off + idx)? == fid {
                        let db = depth.checked_add(pos).ok_or(ErrorKind::StackOverflow)?;
                        return exprs.mk_bvar(arena, db);
                    }
                    pos += 1;
                }
                Ok(cur)
            }
        }
    }
}

#[inline]
pub fn abstract_fvar1(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    fid: u32,
) -> Result<u32, ErrorKind> {
    let min_need = need_fvar_range(fid);
    if exprs.fvar_range(arena, e)? < min_need {
        return Ok(e);
    }
    if let ExprView::FVar(f) = exprs.view(arena, e)? {
        return if f == fid {
            exprs.mk_bvar(arena, 0)
        } else {
            Ok(e)
        };
    }
    abstract_core(arena, exprs, stack, scratch, e, AbsTarget::Single(fid), min_need)
}

/// Abstract `fvars` (`fvars[last]` becomes `BVar(0)`, `fvars[0]` becomes `BVar(len - 1)`).
pub fn abstract_fvars_arena(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    fvars_off: u32,
    fvars_len: u32,
) -> Result<u32, ErrorKind> {
    if fvars_len == 0 || !exprs.has_fvar(arena, e)? {
        return Ok(e);
    }
    if fvars_len == 1 {
        let fid = arena.get(fvars_off)?;
        return abstract_fvar1(arena, exprs, stack, scratch, e, fid);
    }
    let mut min_need = EXPR_FVAR_RANGE_SAT;
    let mut j = 0u32;
    while j < fvars_len {
        let n = need_fvar_range(arena.get(fvars_off + j)?);
        if n < min_need {
            min_need = n;
        }
        j += 1;
    }
    if exprs.fvar_range(arena, e)? < min_need {
        return Ok(e);
    }
    abstract_core(
        arena,
        exprs,
        stack,
        scratch,
        e,
        AbsTarget::Many {
            off: fvars_off,
            len: fvars_len,
        },
        min_need,
    )
}

fn abstract_core(
    arena: &mut BumpArena<'_>,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    target: AbsTarget,
    min_need: u32,
) -> Result<u32, ErrorKind> {
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<u32, ErrorKind> {
        let mut cache = DagCache::from_scratch(arena, scratch)?;
        let mut cur = e;
        let mut depth = 0u32;
        loop {
            let mut ret = loop {
                if exprs.fvar_range(arena, cur)? < min_need {
                    break cur;
                }
                let view = exprs.view(arena, cur)?;
                if let ExprView::FVar(f) = view {
                    break target.resolve_fvar(arena, exprs, cur, f, depth)?;
                }
                if let Some(hit) = cache.get(arena, cur, depth)? {
                    break hit;
                }
                match view {
                    ExprView::App { fn_id, arg_id } => {
                        if exprs.fvar_range(arena, fn_id)? < min_need {
                            if let ExprView::FVar(f) = exprs.view(arena, arg_id)? {
                                let na = target.resolve_fvar(arena, exprs, arg_id, f, depth)?;
                                let r = if na == arg_id {
                                    cur
                                } else {
                                    exprs.mk_app(arena, fn_id, na)?
                                };
                                cache.insert(arena, cur, depth, r)?;
                                break r;
                            }
                            stack.push_arr(arena, &[cur, depth, fn_id, EC_APP_ARG])?;
                            cur = arg_id;
                        } else if exprs.fvar_range(arena, arg_id)? < min_need {
                            stack.push_arr(arena, &[cur, depth, arg_id, EC_APP_FN_CLOSED_ARG])?;
                            cur = fn_id;
                        } else {
                            stack.push_arr(arena, &[cur, depth, arg_id, EC_APP_FN])?;
                            cur = fn_id;
                        }
                    }
                    ExprView::Lam { ty, body, .. } => {
                        if exprs.fvar_range(arena, ty)? < min_need {
                            let next_d = depth.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                            stack.push_arr(arena, &[cur, depth, ty, EC_LAM_BODY])?;
                            cur = body;
                            depth = next_d;
                        } else {
                            stack.push_arr(arena, &[cur, depth, body, EC_LAM_TY])?;
                            cur = ty;
                        }
                    }
                    ExprView::Forall { ty, body, .. } => {
                        if exprs.fvar_range(arena, ty)? < min_need {
                            let next_d = depth.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                            stack.push_arr(arena, &[cur, depth, ty, EC_FORALL_BODY])?;
                            cur = body;
                            depth = next_d;
                        } else {
                            stack.push_arr(arena, &[cur, depth, body, EC_FORALL_TY])?;
                            cur = ty;
                        }
                    }
                    ExprView::Let { ty, val, body, .. } => {
                        stack.push_arr(arena, &[cur, depth, val, body, EC_LET_TY])?;
                        cur = ty;
                    }
                    ExprView::Proj { sname, idx, s } => {
                        stack.push_arr(arena, &[cur, depth, sname, idx, EC_PROJ])?;
                        cur = s;
                    }
                    _ => break cur,
                }
            };
            match deliver_compound(arena, exprs, stack, &mut cache, base_sp, &mut ret, true)? {
                Some((nc, nd)) => {
                    cur = nc;
                    depth = nd;
                }
                None => return Ok(ret),
            }
        }
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}

// ---------------------------------------------------------------------------
// 4. subst_expr_levels
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
pub fn subst_expr_levels(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    exprs: &mut HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    e: u32,
    params_off: u32,
    params_len: u32,
    args_off: u32,
    args_len: u32,
) -> Result<u32, ErrorKind> {
    if params_len == 0 || !exprs.has_lparam(arena, e)? {
        return Ok(e);
    }
    // O(1) identity universe substitution short-circuit (e.g. `foo.{u, v}` calling `bar.{u, v}`)
    if params_len == args_len {
        let mut is_id = true;
        let mut ii = 0u32;
        while ii < params_len {
            let p_nm = arena.get(params_off + ii)?;
            let arg_l = arena.get(args_off + ii)?;
            if levels.view(arena, arg_l)? != crate::primitives::LevelView::Param(p_nm) {
                is_id = false;
                break;
            }
            ii += 1;
        }
        if is_id {
            return Ok(e);
        }
    }
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<u32, ErrorKind> {
        let mut cache = DagCache::from_scratch(arena, scratch)?;
        let mut cur = e;
        loop {
            let mut ret = loop {
                if !exprs.has_lparam(arena, cur)? {
                    break cur;
                }
                if let Some(hit) = cache.get(arena, cur, 0)? {
                    break hit;
                }
                match exprs.view(arena, cur)? {
                    ExprView::Sort(l) => {
                        let nl = level::subst_level_arena(
                            arena,
                            levels,
                            stack,
                            l,
                            params_off,
                            params_len,
                            args_off,
                            args_len,
                        )?;
                        let r = if nl == l {
                            cur
                        } else {
                            exprs.mk_sort(arena, levels, nl)?
                        };
                        cache.insert(arena, cur, 0, r)?;
                        break r;
                    }
                    ExprView::Const {
                        name,
                        ls_off,
                        ls_len,
                    } => {
                        let r = if ls_len == 0 {
                            cur
                        } else if ls_len == 1 {
                            let old_l = arena.get(ls_off)?;
                            let new_l = level::subst_level_arena(
                                arena,
                                levels,
                                stack,
                                old_l,
                                params_off,
                                params_len,
                                args_off,
                                args_len,
                            )?;
                            if new_l == old_l {
                                cur
                            } else {
                                exprs.mk_const(arena, levels, name, &[new_l])?
                            }
                        } else if ls_len == 2 {
                            let old0 = arena.get(ls_off)?;
                            let old1 = arena.get(ls_off + 1)?;
                            let new0 = level::subst_level_arena(
                                arena,
                                levels,
                                stack,
                                old0,
                                params_off,
                                params_len,
                                args_off,
                                args_len,
                            )?;
                            let new1 = level::subst_level_arena(
                                arena,
                                levels,
                                stack,
                                old1,
                                params_off,
                                params_len,
                                args_off,
                                args_len,
                            )?;
                            if new0 == old0 && new1 == old1 {
                                cur
                            } else {
                                exprs.mk_const(arena, levels, name, &[new0, new1])?
                            }
                        } else {
                            let m2 = arena.mark();
                            let out = (|| -> Result<u32, ErrorKind> {
                                let tmp_off = arena.alloc_scratch(ls_len)?;
                                let mut changed = false;
                                let mut i = 0u32;
                                while i < ls_len {
                                    let old_l = arena.get(ls_off + i)?;
                                    let new_l = level::subst_level_arena(
                                        arena,
                                        levels,
                                        stack,
                                        old_l,
                                        params_off,
                                        params_len,
                                        args_off,
                                        args_len,
                                    )?;
                                    if new_l != old_l {
                                        changed = true;
                                    }
                                    arena.set(tmp_off + i, new_l)?;
                                    i += 1;
                                }
                                if !changed {
                                    Ok(cur)
                                } else {
                                    exprs.mk_const_from_arena_slice(
                                        arena, levels, name, tmp_off, ls_len,
                                    )
                                }
                            })();
                            arena.reset(m2);
                            out?
                        };
                        cache.insert(arena, cur, 0, r)?;
                        break r;
                    }
                    ExprView::App { fn_id, arg_id } => {
                        if !exprs.has_lparam(arena, fn_id)? {
                            stack.push_arr(arena, &[cur, 0, fn_id, EC_APP_ARG])?;
                            cur = arg_id;
                        } else if !exprs.has_lparam(arena, arg_id)? {
                            stack.push_arr(arena, &[cur, 0, arg_id, EC_APP_FN_CLOSED_ARG])?;
                            cur = fn_id;
                        } else {
                            stack.push_arr(arena, &[cur, 0, arg_id, EC_APP_FN])?;
                            cur = fn_id;
                        }
                    }
                    ExprView::Lam { ty, body, .. } => {
                        if !exprs.has_lparam(arena, ty)? {
                            stack.push_arr(arena, &[cur, 0, ty, EC_LAM_BODY])?;
                            cur = body;
                        } else {
                            stack.push_arr(arena, &[cur, 0, body, EC_LAM_TY])?;
                            cur = ty;
                        }
                    }
                    ExprView::Forall { ty, body, .. } => {
                        if !exprs.has_lparam(arena, ty)? {
                            stack.push_arr(arena, &[cur, 0, ty, EC_FORALL_BODY])?;
                            cur = body;
                        } else {
                            stack.push_arr(arena, &[cur, 0, body, EC_FORALL_TY])?;
                            cur = ty;
                        }
                    }
                    _ => match descend_compound(arena, exprs, stack, cur, 0)? {
                        Some((nc, _)) => cur = nc,
                        None => break cur,
                    },
                }
            };
            match deliver_compound(arena, exprs, stack, &mut cache, base_sp, &mut ret, false)? {
                Some((nc, _)) => cur = nc,
                None => return Ok(ret),
            }
        }
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}

// ---------------------------------------------------------------------------
// 5. Iterative DAG predicates / validators (reusing DagScratch, zero VisitedSet!)
// ---------------------------------------------------------------------------

pub fn contains_fvar(
    arena: &mut BumpArena<'_>,
    exprs: &HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    root: u32,
    target_fid: u32,
) -> Result<bool, ErrorKind> {
    let need = need_fvar_range(target_fid);
    if exprs.fvar_range(arena, root)? < need {
        return Ok(false);
    }
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<bool, ErrorKind> {
        let mut seen = DagCache::from_scratch(arena, scratch)?;
        stack.push(arena, root)?;
        while stack.len() > base_sp {
            let cur = stack.pop(arena)?;
            if exprs.fvar_range(arena, cur)? < need || !seen.insert_visited(arena, cur)? {
                continue;
            }
            match exprs.view(arena, cur)? {
                ExprView::FVar(fid) => {
                    if fid == target_fid {
                        return Ok(true);
                    }
                }
                ExprView::App { fn_id, arg_id } => {
                    stack.push(arena, fn_id)?;
                    stack.push(arena, arg_id)?;
                }
                ExprView::Lam { ty, body, .. } | ExprView::Forall { ty, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, body)?;
                }
                ExprView::Let { ty, val, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, val)?;
                    stack.push(arena, body)?;
                }
                ExprView::Proj { s, .. } => stack.push(arena, s)?,
                _ => {}
            }
        }
        Ok(false)
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}

#[allow(clippy::too_many_arguments)]
pub fn check_expr_level_params(
    arena: &mut BumpArena<'_>,
    levels: &HashConsLevel,
    exprs: &HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    root: u32,
    allowed_off: u32,
    allowed_len: u32,
) -> Result<(), ErrorKind> {
    if !exprs.has_lparam(arena, root)? {
        return Ok(());
    }
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<(), ErrorKind> {
        let mut seen = DagCache::from_scratch(arena, scratch)?;
        stack.push(arena, root)?;
        while stack.len() > base_sp {
            let cur = stack.pop(arena)?;
            if !exprs.has_lparam(arena, cur)? || !seen.insert_visited(arena, cur)? {
                continue;
            }
            match exprs.view(arena, cur)? {
                ExprView::Sort(l) => {
                    level::check_level_params(arena, levels, stack, l, allowed_off, allowed_len)?;
                }
                ExprView::Const { ls_off, ls_len, .. } => {
                    let mut i = 0u32;
                    while i < ls_len {
                        let l = arena.get(ls_off + i)?;
                        level::check_level_params(
                            arena,
                            levels,
                            stack,
                            l,
                            allowed_off,
                            allowed_len,
                        )?;
                        i += 1;
                    }
                }
                ExprView::App { fn_id, arg_id } => {
                    stack.push(arena, fn_id)?;
                    stack.push(arena, arg_id)?;
                }
                ExprView::Lam { ty, body, .. } | ExprView::Forall { ty, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, body)?;
                }
                ExprView::Let { ty, val, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, val)?;
                    stack.push(arena, body)?;
                }
                ExprView::Proj { s, .. } => stack.push(arena, s)?,
                _ => {}
            }
        }
        Ok(())
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}

#[allow(clippy::too_many_arguments)]
#[cold]
#[inline(never)]
pub fn check_safety_refs(
    arena: &mut BumpArena<'_>,
    exprs: &HashConsExpr,
    env: &EnvTable,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    root: u32,
    forbid_partial: bool,
    allow_self_off: u32,
    allow_self_len: u32,
) -> Result<(), ErrorKind> {
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<(), ErrorKind> {
        let mut seen = DagCache::from_scratch(arena, scratch)?;
        stack.push(arena, root)?;
        while stack.len() > base_sp {
            let cur = stack.pop(arena)?;
            if !seen.insert_visited(arena, cur)? {
                continue;
            }
            match exprs.view(arena, cur)? {
                ExprView::Const { name, .. } => {
                    let mut is_self = false;
                    let mut i = 0u32;
                    while i < allow_self_len {
                        if arena.get(allow_self_off + i)? == name {
                            is_self = true;
                            break;
                        }
                        i += 1;
                    }
                    if is_self {
                        continue;
                    }
                    if let Some(entry_off) = env.lookup(arena, name)? {
                        let hdr = env.read_header(arena, entry_off)?;
                        if hdr.is_unsafe_only() {
                            return Err(ErrorKind::UnsafeInSafe);
                        }
                        if forbid_partial && hdr.is_non_safe() {
                            return Err(ErrorKind::PartialInSafe);
                        }
                    }
                }
                ExprView::App { fn_id, arg_id } => {
                    stack.push(arena, fn_id)?;
                    stack.push(arena, arg_id)?;
                }
                ExprView::Lam { ty, body, .. } | ExprView::Forall { ty, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, body)?;
                }
                ExprView::Let { ty, val, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, val)?;
                    stack.push(arena, body)?;
                }
                ExprView::Proj { s, .. } => stack.push(arena, s)?,
                _ => {}
            }
        }
        Ok(())
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}

#[cold]
#[inline(never)]
pub fn syntactically_contains_any_const(
    arena: &mut BumpArena<'_>,
    exprs: &HashConsExpr,
    stack: &mut FlatStack,
    scratch: &mut DagScratch,
    root: u32,
    targets_off: u32,
    targets_len: u32,
) -> Result<bool, ErrorKind> {
    if targets_len == 0 {
        return Ok(false);
    }
    let mark = arena.mark();
    let base_sp = stack.len();
    let res = (|| -> Result<bool, ErrorKind> {
        let mut seen = DagCache::from_scratch(arena, scratch)?;
        stack.push(arena, root)?;
        while stack.len() > base_sp {
            let cur = stack.pop(arena)?;
            if !seen.insert_visited(arena, cur)? {
                continue;
            }
            match exprs.view(arena, cur)? {
                ExprView::Const { name, .. } => {
                    let mut i = 0u32;
                    while i < targets_len {
                        if arena.get(targets_off + i)? == name {
                            return Ok(true);
                        }
                        i += 1;
                    }
                }
                ExprView::App { fn_id, arg_id } => {
                    stack.push(arena, fn_id)?;
                    stack.push(arena, arg_id)?;
                }
                ExprView::Lam { ty, body, .. } | ExprView::Forall { ty, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, body)?;
                }
                ExprView::Let { ty, val, body, .. } => {
                    stack.push(arena, ty)?;
                    stack.push(arena, val)?;
                    stack.push(arena, body)?;
                }
                ExprView::Proj { s, .. } => stack.push(arena, s)?,
                _ => {}
            }
        }
        Ok(false)
    })();
    stack.truncate(base_sp);
    arena.reset(mark);
    res
}
