//! Iterative, zero-recursion, zero-alloc Lean 4 universe level algebra:
//! normalization, substitution, exact `level_leq`, exact `level_eq`, and param checking.

use crate::primitives::{BumpArena, FlatStack, HashConsLevel, LevelView, SENTINEL};
use crate::ErrorKind;

const MAX_LEVEL_SPLIT_DEPTH: u32 = 16;
const MAX_LEVEL_WORKLIST_STEPS: u32 = 4096;

// CPS continuation tags for `normalize` / `subst_level`
const CONT_SUCC: u32 = 1;
const CONT_MAX_L: u32 = 2;
const CONT_MAX_R: u32 = 3;
const CONT_IMAX_L: u32 = 4;
const CONT_IMAX_R: u32 = 5;

#[inline]
pub fn mk_norm_succ(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    a: u32,
) -> Result<u32, ErrorKind> {
    let na = normalize(arena, levels, stack, a)?;
    levels.mk_succ(arena, na)
}

/// Normalize `max(a, b)` assuming `a` and `b` are already normalized. Pure loop (zero stack).
pub fn mk_norm_max_inner(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    mut a: u32,
    mut b: u32,
) -> Result<u32, ErrorKind> {
    let mut succs: u32 = 0;
    let base = loop {
        if a == b {
            break a;
        }
        if levels.is_zero(arena, a)? {
            break b;
        }
        if levels.is_zero(arena, b)? {
            break a;
        }
        match (levels.view(arena, a)?, levels.view(arena, b)?) {
            (LevelView::Succ(a1), LevelView::Succ(b1)) => {
                a = a1;
                b = b1;
                succs = succs.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
            }
            _ => break levels.mk_max_raw(arena, a, b, true)?,
        }
    };
    let mut res = base;
    let mut i = 0u32;
    while i < succs {
        res = levels.mk_succ(arena, res)?;
        i += 1;
    }
    Ok(res)
}

/// Normalize `imax(na, nb)` assuming `na` and `nb` are already normalized.
pub fn mk_norm_imax_inner(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    na: u32,
    nb: u32,
) -> Result<u32, ErrorKind> {
    if levels.is_zero(arena, nb)? {
        return Ok(levels.lvl_zero());
    }
    if levels.is_not_zero(arena, nb)? {
        return mk_norm_max_inner(arena, levels, na, nb);
    }
    if levels.is_zero(arena, na)? {
        return Ok(nb);
    }
    if na == nb {
        return Ok(na);
    }
    levels.mk_imax_raw(arena, na, nb, true)
}

#[allow(dead_code)]
pub fn mk_norm_imax(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    a: u32,
    b: u32,
) -> Result<u32, ErrorKind> {
    let na = normalize(arena, levels, stack, a)?;
    let nb = normalize(arena, levels, stack, b)?;
    mk_norm_imax_inner(arena, levels, na, nb)
}

/// Iterative level normalization using explicit CPS continuations on `FlatStack`.
pub fn normalize(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    l: u32,
) -> Result<u32, ErrorKind> {
    if levels.is_normalized(arena, l)? {
        return Ok(l);
    }
    let base_sp = stack.len();
    let res = normalize_impl(arena, levels, stack, base_sp, l);
    stack.truncate(base_sp);
    res
}

fn normalize_impl(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    base_sp: u32,
    mut cur: u32,
) -> Result<u32, ErrorKind> {
    loop {
        let mut ret = loop {
            if levels.is_normalized(arena, cur)? {
                break cur;
            }
            match levels.view(arena, cur)? {
                LevelView::Zero | LevelView::Param(_) => break cur,
                LevelView::Succ(a) => {
                    stack.push(arena, CONT_SUCC)?;
                    cur = a;
                }
                LevelView::Max(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, CONT_MAX_L)?;
                    cur = a;
                }
                LevelView::IMax(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, CONT_IMAX_L)?;
                    cur = a;
                }
            }
        };

        let mut descend = false;
        while stack.len() > base_sp {
            let tag = stack.pop(arena)?;
            match tag {
                CONT_SUCC => {
                    ret = levels.mk_succ(arena, ret)?;
                }
                CONT_MAX_L => {
                    let b = stack.pop(arena)?;
                    stack.push(arena, ret)?;
                    stack.push(arena, CONT_MAX_R)?;
                    cur = b;
                    descend = true;
                    break;
                }
                CONT_MAX_R => {
                    let na = stack.pop(arena)?;
                    ret = mk_norm_max_inner(arena, levels, na, ret)?;
                }
                CONT_IMAX_L => {
                    let b = stack.pop(arena)?;
                    stack.push(arena, ret)?;
                    stack.push(arena, CONT_IMAX_R)?;
                    cur = b;
                    descend = true;
                    break;
                }
                CONT_IMAX_R => {
                    let na = stack.pop(arena)?;
                    ret = mk_norm_imax_inner(arena, levels, na, ret)?;
                }
                _ => return Err(ErrorKind::StackOverflow),
            }
        }
        if !descend {
            return Ok(ret);
        }
    }
}

/// Iterative universe parameter substitution where `params` and `args` live in `arena`.
#[allow(clippy::too_many_arguments)]
pub fn subst_level_arena(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    l: u32,
    params_off: u32,
    params_len: u32,
    args_off: u32,
    args_len: u32,
) -> Result<u32, ErrorKind> {
    if params_len == 0 || !levels.has_param(arena, l)? {
        return normalize(arena, levels, stack, l);
    }
    // O(1) direct Param & Succ(Param) fast paths without touching FlatStack
    match levels.view(arena, l)? {
        LevelView::Param(n) => {
            let mut i = 0u32;
            while i < params_len {
                if arena.get(params_off + i)? == n {
                    let rep = if i < args_len {
                        arena.get(args_off + i)?
                    } else {
                        levels.lvl_zero()
                    };
                    return normalize(arena, levels, stack, rep);
                }
                i += 1;
            }
            return Ok(l);
        }
        LevelView::Succ(inner) => {
            if let LevelView::Param(n) = levels.view(arena, inner)? {
                let mut i = 0u32;
                while i < params_len {
                    if arena.get(params_off + i)? == n {
                        let rep = if i < args_len {
                            arena.get(args_off + i)?
                        } else {
                            levels.lvl_zero()
                        };
                        let nrep = normalize(arena, levels, stack, rep)?;
                        return levels.mk_succ(arena, nrep);
                    }
                    i += 1;
                }
                return Ok(l);
            }
        }
        _ => {}
    }
    let base_sp = stack.len();
    let res = subst_level_arena_impl(
        arena,
        levels,
        stack,
        base_sp,
        l,
        params_off,
        params_len,
        args_off,
        args_len,
    );
    stack.truncate(base_sp);
    res
}

#[allow(clippy::too_many_arguments)]
fn subst_level_arena_impl(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    base_sp: u32,
    mut cur: u32,
    params_off: u32,
    params_len: u32,
    args_off: u32,
    args_len: u32,
) -> Result<u32, ErrorKind> {
    loop {
        let mut ret = loop {
            if !levels.has_param(arena, cur)? {
                break normalize(arena, levels, stack, cur)?;
            }
            match levels.view(arena, cur)? {
                LevelView::Zero => break levels.lvl_zero(),
                LevelView::Param(n) => {
                    let mut found = SENTINEL;
                    let mut i = 0u32;
                    while i < params_len {
                        if arena.get(params_off + i)? == n {
                            found = i;
                            break;
                        }
                        i += 1;
                    }
                    if found != SENTINEL {
                        let rep = if found < args_len {
                            arena.get(args_off + found)?
                        } else {
                            levels.lvl_zero()
                        };
                        break normalize(arena, levels, stack, rep)?;
                    } else {
                        break cur;
                    }
                }
                LevelView::Succ(a) => {
                    stack.push(arena, CONT_SUCC)?;
                    cur = a;
                }
                LevelView::Max(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, CONT_MAX_L)?;
                    cur = a;
                }
                LevelView::IMax(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, CONT_IMAX_L)?;
                    cur = a;
                }
            }
        };

        let mut descend = false;
        while stack.len() > base_sp {
            let tag = stack.pop(arena)?;
            match tag {
                CONT_SUCC => {
                    ret = levels.mk_succ(arena, ret)?;
                }
                CONT_MAX_L => {
                    let b = stack.pop(arena)?;
                    stack.push(arena, ret)?;
                    stack.push(arena, CONT_MAX_R)?;
                    cur = b;
                    descend = true;
                    break;
                }
                CONT_MAX_R => {
                    let na = stack.pop(arena)?;
                    ret = mk_norm_max_inner(arena, levels, na, ret)?;
                }
                CONT_IMAX_L => {
                    let b = stack.pop(arena)?;
                    stack.push(arena, ret)?;
                    stack.push(arena, CONT_IMAX_R)?;
                    cur = b;
                    descend = true;
                    break;
                }
                CONT_IMAX_R => {
                    let na = stack.pop(arena)?;
                    ret = mk_norm_imax_inner(arena, levels, na, ret)?;
                }
                _ => return Err(ErrorKind::StackOverflow),
            }
        }
        if !descend {
            return Ok(ret);
        }
    }
}

/// Convenience substitution of a single parameter `param_name -> replacement`.
pub fn subst_level_single(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    l: u32,
    param_name: u32,
    replacement: u32,
) -> Result<u32, ErrorKind> {
    let mark = arena.mark();
    let res = (|| -> Result<u32, ErrorKind> {
        let p_off = arena.alloc_scratch(2)?;
        arena.set(p_off, param_name)?;
        arena.set(p_off + 1, replacement)?;
        subst_level_arena(arena, levels, stack, l, p_off, 1, p_off + 1, 1)
    })();
    arena.reset(mark);
    res
}

fn find_any_param(
    arena: &mut BumpArena<'_>,
    levels: &HashConsLevel,
    stack: &mut FlatStack,
    root: u32,
) -> Result<Option<u32>, ErrorKind> {
    if !levels.has_param(arena, root)? {
        return Ok(None);
    }
    let base_sp = stack.len();
    let res = (|| -> Result<Option<u32>, ErrorKind> {
        stack.push(arena, root)?;
        while stack.len() > base_sp {
            let cur = stack.pop(arena)?;
            if !levels.has_param(arena, cur)? {
                continue;
            }
            match levels.view(arena, cur)? {
                LevelView::Zero => {}
                LevelView::Param(n) => return Ok(Some(n)),
                LevelView::Succ(a) => stack.push(arena, a)?,
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, a)?;
                }
            }
        }
        Ok(None)
    })();
    stack.truncate(base_sp);
    res
}

/// Find a parameter occurring inside the RHS of an `IMax` (innermost first).
fn find_imax_rhs_param(
    arena: &mut BumpArena<'_>,
    levels: &HashConsLevel,
    stack: &mut FlatStack,
    root: u32,
) -> Result<Option<u32>, ErrorKind> {
    if !levels.has_imax(arena, root)? || !levels.has_param(arena, root)? {
        return Ok(None);
    }
    const MODE_IMAX: u32 = 0;
    const MODE_ANY: u32 = 1;
    let base_sp = stack.len();
    let res = (|| -> Result<Option<u32>, ErrorKind> {
        stack.push(arena, root)?;
        stack.push(arena, MODE_IMAX)?;
        while stack.len() > base_sp {
            let mode = stack.pop(arena)?;
            let cur = stack.pop(arena)?;
            if mode == MODE_ANY {
                if let Some(p) = find_any_param(arena, levels, stack, cur)? {
                    return Ok(Some(p));
                }
                continue;
            }
            if !levels.has_imax(arena, cur)? || !levels.has_param(arena, cur)? {
                continue;
            }
            match levels.view(arena, cur)? {
                LevelView::Zero | LevelView::Param(_) => {}
                LevelView::Succ(a) => {
                    stack.push(arena, a)?;
                    stack.push(arena, MODE_IMAX)?;
                }
                LevelView::Max(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, MODE_IMAX)?;
                    stack.push(arena, a)?;
                    stack.push(arena, MODE_IMAX)?;
                }
                LevelView::IMax(a, b) => {
                    // Pop order: first IMax(b), then Any(b), then IMax(a)
                    stack.push(arena, a)?;
                    stack.push(arena, MODE_IMAX)?;
                    stack.push(arena, b)?;
                    stack.push(arena, MODE_ANY)?;
                    stack.push(arena, b)?;
                    stack.push(arena, MODE_IMAX)?;
                }
            }
        }
        Ok(None)
    })();
    stack.truncate(base_sp);
    res
}

/// Flatten an `IMax`-free level into `(base_or_sentinel, succ_offset)` atoms stored in scratch.
/// Returns `Ok(None)` if an `IMax` node is encountered (fail-closed guard).
fn flatten_max_atoms(
    arena: &mut BumpArena<'_>,
    levels: &HashConsLevel,
    stack: &mut FlatStack,
    root: u32,
) -> Result<Option<(u32, u32)>, ErrorKind> {
    // First pass: count atoms (or write directly onto stack and copy to scratch)
    let base_sp = stack.len();
    let res = (|| -> Result<Option<(u32, u32)>, ErrorKind> {
        // Count atoms first via iterative DFS, also checking no IMax exists
        let mut count = 0u32;
        stack.push(arena, root)?;
        while stack.len() > base_sp {
            let cur = stack.pop(arena)?;
            match levels.view(arena, cur)? {
                LevelView::Zero | LevelView::Param(_) => {
                    count = count.checked_add(1).ok_or(ErrorKind::StackOverflow)?;
                }
                LevelView::Succ(a) => stack.push(arena, a)?,
                LevelView::Max(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, a)?;
                }
                LevelView::IMax(_, _) => return Ok(None),
            }
        }
        let words = count.checked_mul(2).ok_or(ErrorKind::ArenaOom)?;
        let out_off = arena.alloc_scratch(words)?;
        let mut out_idx = 0u32;
        stack.push(arena, root)?;
        stack.push(arena, 0u32)?;
        while stack.len() > base_sp {
            let offset = stack.pop(arena)?;
            let cur = stack.pop(arena)?;
            match levels.view(arena, cur)? {
                LevelView::Zero => {
                    arena.set(out_off + out_idx * 2, SENTINEL)?;
                    arena.set(out_off + out_idx * 2 + 1, offset)?;
                    out_idx += 1;
                }
                LevelView::Param(n) => {
                    arena.set(out_off + out_idx * 2, n)?;
                    arena.set(out_off + out_idx * 2 + 1, offset)?;
                    out_idx += 1;
                }
                LevelView::Succ(a) => {
                    stack.push(arena, a)?;
                    stack.push(arena, offset.saturating_add(1))?;
                }
                LevelView::Max(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, offset)?;
                    stack.push(arena, a)?;
                    stack.push(arena, offset)?;
                }
                LevelView::IMax(_, _) => return Ok(None),
            }
        }
        Ok(Some((out_off, out_idx)))
    })();
    stack.truncate(base_sp);
    res
}

/// Exact iterative decision procedure for `lhs <= rhs` under all universe valuations.
pub fn level_leq(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    lhs: u32,
    rhs: u32,
) -> Result<bool, ErrorKind> {
    let a = normalize(arena, levels, stack, lhs)?;
    let b = normalize(arena, levels, stack, rhs)?;
    level_leq_norm(arena, levels, stack, a, b)
}

fn level_leq_norm(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    a_init: u32,
    b_init: u32,
) -> Result<bool, ErrorKind> {
    if a_init == b_init || levels.is_zero(arena, a_init)? {
        return Ok(true);
    }
    let work_sp = stack.len();
    let res = (|| -> Result<bool, ErrorKind> {
        stack.push(arena, a_init)?;
        stack.push(arena, b_init)?;
        stack.push(arena, 0u32)?;
        let mut steps = 0u32;

        while stack.len() > work_sp {
            steps += 1;
            if steps > MAX_LEVEL_WORKLIST_STEPS {
                return Ok(false);
            }
            let split_depth = stack.pop(arena)?;
            let b = stack.pop(arena)?;
            let a = stack.pop(arena)?;

            if a == b || levels.is_zero(arena, a)? {
                continue;
            }
            if levels.has_imax(arena, a)? || levels.has_imax(arena, b)? {
                if split_depth >= MAX_LEVEL_SPLIT_DEPTH {
                    return Ok(false);
                }
                let p_opt = match find_imax_rhs_param(arena, levels, stack, a)? {
                    Some(p) => Some(p),
                    None => find_imax_rhs_param(arena, levels, stack, b)?,
                };
                let Some(p) = p_opt else {
                    return Ok(false);
                };
                let zero = levels.lvl_zero();
                let a0 = subst_level_single(arena, levels, stack, a, p, zero)?;
                let b0 = subst_level_single(arena, levels, stack, b, p, zero)?;
                let p_node = levels.mk_param(arena, p)?;
                let p_succ = levels.mk_succ(arena, p_node)?;
                let a1 = subst_level_single(arena, levels, stack, a, p, p_succ)?;
                let b1 = subst_level_single(arena, levels, stack, b, p, p_succ)?;
                stack.push(arena, a1)?;
                stack.push(arena, b1)?;
                stack.push(arena, split_depth + 1)?;
                stack.push(arena, a0)?;
                stack.push(arena, b0)?;
                stack.push(arena, split_depth + 1)?;
                continue;
            }

            let mark = arena.mark();
            let covered_all = (|| -> Result<bool, ErrorKind> {
                let Some((l_off, l_len)) = flatten_max_atoms(arena, levels, stack, a)? else {
                    return Ok(false);
                };
                let Some((r_off, r_len)) = flatten_max_atoms(arena, levels, stack, b)? else {
                    return Ok(false);
                };
                let mut i = 0u32;
                while i < l_len {
                    let base_l = arena.get(l_off + i * 2)?;
                    let k_l = arena.get(l_off + i * 2 + 1)?;
                    let mut covered = false;
                    let mut j = 0u32;
                    while j < r_len {
                        let base_r = arena.get(r_off + j * 2)?;
                        let k_r = arena.get(r_off + j * 2 + 1)?;
                        if base_l == SENTINEL {
                            if k_r >= k_l {
                                covered = true;
                                break;
                            }
                        } else if base_r == base_l && k_r >= k_l {
                            covered = true;
                            break;
                        }
                        j += 1;
                    }
                    if !covered {
                        return Ok(false);
                    }
                    i += 1;
                }
                Ok(true)
            })();
            arena.reset(mark);
            if !covered_all? {
                return Ok(false);
            }
        }
        Ok(true)
    })();
    stack.truncate(work_sp);
    res
}

/// Exact universe level equality: `a == b` iff `a <= b && b <= a`.
pub fn level_eq(
    arena: &mut BumpArena<'_>,
    levels: &mut HashConsLevel,
    stack: &mut FlatStack,
    a: u32,
    b: u32,
) -> Result<bool, ErrorKind> {
    if a == b {
        return Ok(true);
    }
    let na = normalize(arena, levels, stack, a)?;
    let nb = normalize(arena, levels, stack, b)?;
    if na == nb {
        return Ok(true);
    }
    if !level_leq_norm(arena, levels, stack, na, nb)? {
        return Ok(false);
    }
    level_leq_norm(arena, levels, stack, nb, na)
}

/// Iteratively verify every `Level::Param(n)` in `l` appears in `arena[allowed_off..+allowed_len]`.
pub fn check_level_params(
    arena: &mut BumpArena<'_>,
    levels: &HashConsLevel,
    stack: &mut FlatStack,
    l: u32,
    allowed_off: u32,
    allowed_len: u32,
) -> Result<(), ErrorKind> {
    if !levels.has_param(arena, l)? {
        return Ok(());
    }
    let base_sp = stack.len();
    let res = (|| -> Result<(), ErrorKind> {
        stack.push(arena, l)?;
        while stack.len() > base_sp {
            let cur = stack.pop(arena)?;
            if !levels.has_param(arena, cur)? {
                continue;
            }
            match levels.view(arena, cur)? {
                LevelView::Zero => {}
                LevelView::Succ(a) => stack.push(arena, a)?,
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    stack.push(arena, b)?;
                    stack.push(arena, a)?;
                }
                LevelView::Param(n) => {
                    let mut found = false;
                    let mut i = 0u32;
                    while i < allowed_len {
                        if arena.get(allowed_off + i)? == n {
                            found = true;
                            break;
                        }
                        i += 1;
                    }
                    if !found {
                        return Err(ErrorKind::UnknownLevelParam);
                    }
                }
            }
        }
        Ok(())
    })();
    stack.truncate(base_sp);
    res
}
