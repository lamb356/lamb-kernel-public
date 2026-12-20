//! Conservative split for a terminal stratum of independent declarations.
//!
//! The public kernel API accepts whole modules. Removing an arbitrary row can
//! change the eager expression surface, hash-cons IDs, memo hits and even OOM.
//! Here every type/value is a sort or a monomorphic constant. A constant used
//! as a type has a sort as its declared type, and an alias has exactly its
//! target's declared type. Thus inference visits each leaf once, WHNF sees a
//! sort and equality is reflexive. No unfolding, placeholders or implicits.
//!
//! Every worker checks the referenced declarations in their original order.
//! Worker zero also checks the first occurrence of each distinct surface, so
//! it sees the entire set of permanent and lazy nodes. The other workers add
//! only fresh names, with metadata entirely inside the preallocated env slab.
//! Only successful checks can be joined. Any unsupported case, tight budget
//! or failure goes to the unmodified serial kernel for exact diagnostics.

use std::collections::HashSet;

use lamb_kernel_core::ir::{BufWriter, DeclRef, DeclSafety, ExprRef, IrView, LevelRef, NameRef};
use lamb_kernel_core::primitives::next_pow2_capped;
use lamb_kernel_core::{check_lkir_in_arena, CheckConfig, CheckOutcome};

use super::run_workers;

struct Row {
    name: u32,
    ty: u32,
    val: Option<u32>,
    constants: u64,
    referenced: bool,
    first: bool,
}

#[derive(PartialEq, Eq, Hash)]
enum Leaf {
    Sort(u32),
    Constant(u32),
}

impl Row {
    fn from_decl(decl: DeclRef) -> Option<Self> {
        let (name, ty, val, params) = match decl {
            DeclRef::Axiom {
                name,
                ty,
                lparams_len,
                is_unsafe: false,
                ..
            } => (name, ty, None, lparams_len),
            DeclRef::Def {
                name,
                ty,
                val,
                lparams_len,
                safety: DeclSafety::Safe,
                ..
            }
            | DeclRef::Thm {
                name,
                ty,
                val,
                lparams_len,
                ..
            }
            | DeclRef::Opaque {
                name,
                ty,
                val,
                lparams_len,
                is_unsafe: false,
                ..
            } => (name, ty, Some(val), lparams_len),
            _ => return None,
        };
        // The environment reserves 16 words/row; the header occupies eight.
        (params <= 8).then_some(Self {
            name,
            ty,
            val,
            constants: 0,
            referenced: false,
            first: false,
        })
    }

    fn visits(&self) -> u64 {
        2 + u64::from(self.val.is_some())
    }
}

fn classify(view: &IrView<'_>) -> Option<Vec<Row>> {
    // Name indices alone are not identities: a binary may contain aliases.
    // By induction on backward parent edges, unique records imply unique names.
    let mut names = HashSet::new();
    names.try_reserve(view.n_names() as usize).ok()?;
    for i in 1..view.n_names() {
        let key = match view.name(i)? {
            NameRef::Str { parent, seg } => (parent, Some(seg), 0),
            NameRef::Num { parent, num } => (parent, None, num),
            NameRef::Anon => return None,
        };
        if !names.insert(key) {
            return None;
        }
    }
    let has_max = (0..view.n_levels())
        .any(|i| matches!(view.level(i), Some(LevelRef::Max(..) | LevelRef::IMax(..))));
    drop(names);
    let mut declared: Vec<Option<usize>> = Vec::new();
    declared.try_reserve_exact(view.n_names() as usize).ok()?;
    declared.resize(view.n_names() as usize, None);
    let mut surfaces = HashSet::new();
    surfaces.try_reserve(2 * view.n_decls() as usize).ok()?;
    let mut rows: Vec<Row> = Vec::new();
    rows.try_reserve_exact(view.n_decls() as usize).ok()?;
    for i in 0..view.n_decls() {
        let decl = view.decl(i)?;
        let mut row = Row::from_decl(decl)?;
        for (expr, is_type) in [(Some(row.ty), true), (row.val, false)] {
            let Some(expr) = expr else { continue };
            let leaf = match view.expr(expr)? {
                ExprRef::Sort(l) => {
                    if !is_type {
                        let ExprRef::Sort(t) = view.expr(row.ty)? else {
                            return None;
                        };
                        // Only admit sort-valued aliases when the inferred
                        // successor is already in normal form (reflexive Eq).
                        if has_max || view.level(t)? != LevelRef::Succ(l) {
                            return None;
                        }
                    }
                    Leaf::Sort(l)
                }
                ExprRef::Const {
                    name,
                    levels_len: 0,
                    ..
                } => {
                    let target = rows.get_mut(declared[name as usize]?)?;
                    let target_ty = view.expr(target.ty)?;
                    if is_type && !matches!(target_ty, ExprRef::Sort(_))
                        || !is_type && target_ty != view.expr(row.ty)?
                    {
                        return None;
                    }
                    target.referenced = true;
                    row.constants += 1;
                    Leaf::Constant(name)
                }
                _ => return None,
            };
            // Match the kernel's hash-consing even when an exporter repeats
            // an identical leaf at different IR indices. Retain both storage
            // classes: Def values and types are eager, proofs are lazy.
            let eager = is_type || matches!(decl, DeclRef::Def { .. });
            row.first |= surfaces.insert((eager, leaf));
        }
        if declared[row.name as usize].replace(rows.len()).is_some() {
            return None;
        }
        rows.push(row);
    }
    Some(rows)
}

/// Only these allocations in KernelState::new depend on n_decls when there
/// is at least 2^21 words of headroom and the full metadata slab fits. Check
/// those conditions again against the *joined* peak before using the result.
fn layout(n: u32, config: CheckConfig) -> u32 {
    let buckets = next_pow2_capped(4 * n, 32, 1 << 16);
    let unfold = if config.memo_pow2 == 0 {
        0
    } else {
        3 * next_pow2_capped(2 * n, 512, 1 << 14)
    };
    16 * n + buckets + unfold
}

struct Shard<'a> {
    arena: &'a mut [u32],
    bin: Vec<u8>,
    visits: u64,
    new_const_uses: u64,
    outcome: Option<CheckOutcome>,
}

pub(super) fn check(
    view: &IrView<'_>,
    arena: &mut [u32],
    config: CheckConfig,
    axiom_ids: &mut [u32],
    jobs: usize,
) -> Option<CheckOutcome> {
    let n = view.n_decls();
    let budget = u32::try_from(arena.len()).ok()?;
    // Hash-cons tables must have their full 2x/4x capacity, so no lost
    // entries, ephemeral sweep or scratch growth can affect the union.
    let headroom = (1 << 21).max(n.checked_mul(512)?);
    if n < 2
        || budget < headroom
        || view.n_exprs() > 1 << 15
        || view.raw_bytes().len() > arena.len().saturating_mul(4)
    {
        return None;
    }
    let rows = classify(view)?;
    let leaves = rows.iter().filter(|r| !r.referenced);
    let independent = leaves.clone().filter(|r| !r.first).count();
    let width = jobs.min(1 + independent).min(leaves.clone().count());
    if width < 2 {
        return None;
    }
    // Only the trailing declaration array changes. All names, levels, DAG
    // nodes and their indices are preserved, and the core validates each file.
    let mut header = *view.header();
    header.n_decls = 0;
    let offset = header.total_bytes().ok()?;
    let (prefix, records) = view.raw_bytes().split_at(offset);
    let stride = records.len() / n as usize;
    // All extra arenas and reconstructed wires are optional. On a failed
    // reservation drop the partial split and reuse the caller's serial arena.
    let mut helpers = Vec::with_capacity(width - 1);
    for _ in 1..width {
        let mut scratch = Vec::new();
        scratch.try_reserve_exact(budget as usize).ok()?;
        scratch.resize(budget as usize, 0u32);
        helpers.push(scratch);
    }
    let mut shards: Vec<_> = std::iter::once(arena)
        .chain(helpers.iter_mut().map(Vec::as_mut_slice))
        .map(|arena| {
            let mut bin = Vec::new();
            bin.try_reserve_exact(view.raw_bytes().len()).ok()?;
            bin.extend_from_slice(prefix);
            Some(Shard {
                arena,
                bin,
                visits: 0,
                new_const_uses: 0,
                outcome: None,
            })
        })
        .collect::<Option<_>>()?;

    let mut common_visits = 0;
    let mut loads = vec![0u64; width];
    // Account for mandatory work even when it comes late in declaration
    // order. Every scheduled worker then owns at least one independent row.
    loads[0] = leaves.filter(|row| row.first).map(Row::visits).sum();
    for (row, record) in rows.iter().zip(records.chunks_exact(stride)) {
        let targets = if row.referenced {
            common_visits += row.visits();
            &mut shards[..]
        } else if row.first {
            &mut shards[..1]
        } else {
            let (i, load) = loads.iter_mut().enumerate().min_by_key(|(_, v)| **v)?;
            *load += row.visits();
            std::slice::from_mut(&mut shards[i])
        };
        for s in targets {
            s.bin.extend_from_slice(record);
            s.visits += row.visits();
            if !row.referenced {
                s.new_const_uses += row.constants;
            }
        }
    }
    for s in &mut shards {
        header.n_decls = ((s.bin.len() - offset) / stride) as u32;
        BufWriter::new(&mut s.bin).write_header(&header).ok()?;
    }
    run_workers(&mut shards, |s| {
        s.outcome = Some(check_lkir_in_arena(&s.bin, s.arena, config, &mut []));
    });
    let mut result = shards[0].outcome?;
    for (i, shard) in shards.iter().enumerate() {
        let oc = shard.outcome?;
        if !oc.accepted
            || oc.exprs_visited != shard.visits
            || oc.memo_hits != 0
            || oc.memo_misses != 0
            || oc.whnf_hits != 0
            || oc.whnf_misses != 0
            || oc.infer_evictions != 0
        {
            return None;
        }
        if i > 0 {
            result.has_sorry_ax |= oc.has_sorry_ax;
            result.exprs_visited += oc.exprs_visited - common_visits;
            // The first shard already inferred every distinct constant. Its
            // closed type lives in the expression node for all further uses.
            result.infer_hits += shard.new_const_uses;
        }
    }
    let extra = layout(n, config).checked_sub(layout(result.decls_checked, config))?;
    result.arena_words_peak = result.arena_words_peak.checked_add(extra)?;
    if budget.checked_sub(result.arena_words_peak)? < headroom
        || result.arena_words_peak > budget / 2
    {
        return None;
    }
    result.decls_checked = n;
    result.used_axioms_count = 0;
    for row in rows {
        if row.val.is_none() {
            if let Some(slot) = axiom_ids.get_mut(result.used_axioms_count as usize) {
                *slot = row.name;
            }
            result.used_axioms_count += 1;
        }
    }
    Some(result)
}
