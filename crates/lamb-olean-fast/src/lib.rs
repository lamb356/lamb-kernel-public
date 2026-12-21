#![forbid(unsafe_code)]

//! Untrusted host adapter for .olean checking. A validated canonical DAG is
//! consumed directly by the scalar declaration checker. The digest describes
//! the v1 record stream, without materializing or reading a .lkir byte vector.

use lamb_kernel_core::{CheckConfig, CheckOutcome, ErrorKind, MAX_MEMO_POW2};
use lamb_olean_adapter::{ir_codec, ExportMode, ExportResult, IrDoc, OleanError};
use std::{borrow::Cow, collections::BTreeSet, path::Path, time::Instant};

mod digest;
mod fast_region;
mod index;
mod olean_cache;
mod par_loader;
pub use olean_cache::OleanCache;
use lamb_kernel_fast::typed as ir;
mod fast_res {
    use super::*;
    use ir::{DeclSafety, IrView, RedHints};
    use lamb_kernel_core::ir::validate_nat_lit_bytes;
    use lamb_olean_adapter::{DeclNode, ExprNode, IndCtorNode, IndTypeNode, LevelNode, MutDefItemNode, NameNode};
    use std::collections::{HashMap, HashSet};

    #[cfg(not(feature = "daemon-compat-435"))]
    use super::prelude::protected;
    #[cfg(feature = "daemon-compat-435")]
    use super::prelude435::protected;

    /// Appended DAG delta decoded directly from the worker packet without cloning any template.
    pub struct FastPatch {
        pub names: Vec<NameNode>,
        pub levels: Vec<LevelNode>,
        pub exprs: Vec<ExprNode>,
        pub decls: Vec<DeclNode>,
    }

    type Key = Vec<NameNode>;

    #[derive(Default, PartialEq, Eq)]
    struct References {
        names: HashSet<Key>,
        nat: bool,
        string: bool,
    }

    fn key(doc: &IrDoc, mut i: u32) -> Key {
        let mut path = Vec::new();
        while i > 0 {
            match &doc.names[i as usize] {
                NameNode::Str { p, s } => {
                    path.push(NameNode::Str { p: 0, s: s.clone() });
                    i = *p;
                }
                NameNode::Num { p, n } => {
                    path.push(NameNode::Num { p: 0, n: *n });
                    i = *p;
                }
                NameNode::Anon => break,
            }
        }
        path
    }

    fn plain_name(doc: &IrDoc, mut i: u32) -> Option<String> {
        let mut segments = Vec::new();
        while i > 0 {
            match &doc.names[i as usize] {
                NameNode::Str { p, s } if !s.contains('.') => {
                    segments.push(s.as_str());
                    i = *p;
                }
                _ => return None,
            }
        }
        segments.reverse();
        Some(segments.join("."))
    }

    fn simple(d: &DeclNode) -> Option<u32> {
        match d {
            DeclNode::Def {
                name,
                safety: DeclSafety::Safe,
                ..
            }
            | DeclNode::Thm { name, .. } => Some(*name),
            _ => None,
        }
    }

    fn normalize_hints(hints: RedHints) -> RedHints {
        if matches!(hints, RedHints::Regular(_)) {
            RedHints::Regular(0)
        } else {
            hints
        }
    }

    fn signature_decl(decl: &DeclNode) -> DeclNode {
        let mut d = decl.clone();
        match &mut d {
            DeclNode::Def { ty, val, hints, .. } => {
                *val = *ty;
                *hints = normalize_hints(*hints);
            }
            DeclNode::Thm { ty, val, .. } => *val = *ty,
            _ => unreachable!("only simple declarations have sites"),
        }
        d
    }

    fn same_template_sig(template: &DeclNode, target: &DeclNode, tn: usize, te: usize) -> bool {
        match (template, target) {
            (
                DeclNode::Def {
                    name: n0,
                    lparams: lp0,
                    ty: t0,
                    hints: h0,
                    safety: s0,
                    ..
                },
                DeclNode::Def {
                    name: n1,
                    lparams: lp1,
                    ty: t1,
                    hints: h1,
                    safety: s1,
                    ..
                },
            ) => {
                n0 == n1
                    && (*n1 as usize) < tn
                    && t0 == t1
                    && (*t1 as usize) < te
                    && s0 == s1
                    && normalize_hints(*h0) == normalize_hints(*h1)
                    && lp0 == lp1
                    && lp1.iter().all(|&p| (p as usize) < tn)
            }
            (
                DeclNode::Thm {
                    name: n0,
                    lparams: lp0,
                    ty: t0,
                    ..
                },
                DeclNode::Thm {
                    name: n1,
                    lparams: lp1,
                    ty: t1,
                    ..
                },
            ) => {
                n0 == n1
                    && (*n1 as usize) < tn
                    && t0 == t1
                    && (*t1 as usize) < te
                    && lp0 == lp1
                    && lp1.iter().all(|&p| (p as usize) < tn)
            }
            _ => false,
        }
    }

    fn roots(d: &DeclNode, work: &mut Vec<u32>) {
        match d {
            DeclNode::Axiom { ty, .. } => work.push(*ty),
            DeclNode::Def { ty, val, .. }
            | DeclNode::Thm { ty, val, .. }
            | DeclNode::Opaque { ty, val, .. } => work.extend([*ty, *val]),
            DeclNode::Induct { types, .. } => {
                for ty in types {
                    work.push(ty.ty);
                    work.extend(ty.ctors.iter().map(|c| c.ty));
                }
            }
            DeclNode::MutualDef { items } => {
                for item in items {
                    work.extend([item.ty, item.val]);
                }
            }
            DeclNode::Quot => {}
        }
    }

    fn walk(
        doc: &IrDoc,
        work: &mut Vec<u32>,
        seen: &mut Vec<u32>,
        generation: u32,
        mut visit: impl FnMut(&ExprNode),
    ) {
        if seen.len() < doc.exprs.len() {
            seen.resize(doc.exprs.len(), 0);
        }
        while let Some(i) = work.pop() {
            let index = i as usize;
            if seen[index] == generation {
                continue;
            }
            seen[index] = generation;
            let e = &doc.exprs[index];
            visit(e);
            match e {
                ExprNode::App { fn_idx, arg_idx } => work.extend([*fn_idx, *arg_idx]),
                ExprNode::Lam { ty, body, .. } | ExprNode::Forall { ty, body, .. } => {
                    work.extend([*ty, *body])
                }
                ExprNode::Let { ty, val, body, .. } => work.extend([*ty, *val, *body]),
                ExprNode::Proj { s, .. } => work.push(*s),
                _ => {}
            }
        }
    }

    fn references(doc: &IrDoc, d: &DeclNode, seen: &mut Vec<u32>, generation: u32) -> References {
        let mut refs = References::default();
        let mut work = Vec::new();
        roots(d, &mut work);
        walk(doc, &mut work, seen, generation, |e| match e {
            ExprNode::Const { name, .. } | ExprNode::Proj { sname: name, .. } => {
                refs.names.insert(key(doc, *name));
            }
            ExprNode::LitNat(_) => refs.nat = true,
            ExprNode::LitStr(_) => refs.string = true,
            _ => {}
        });
        refs
    }

    #[inline]
    fn hash_mix(h: u64, v: u64) -> u64 {
        (h ^ v).wrapping_mul(0x517c_c1b7_2722_0a95)
    }

    #[inline]
    fn hash_str(s: &str) -> u64 {
        let mut h = 0xcbf2_9ce4_8422_2325u64 ^ (s.len() as u64);
        let chunks = s.as_bytes().chunks_exact(8);
        let rem = chunks.remainder();
        for c in chunks {
            h = hash_mix(h, u64::from_le_bytes(c.try_into().unwrap()));
        }
        if !rem.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rem.len()].copy_from_slice(rem);
            h = hash_mix(h, u64::from_le_bytes(tail));
        }
        h ^ (h >> 32)
    }

    /// Flat open-addressed intern table indexing directly into `items` (zero SipHash, zero key clones).
    struct InternTable {
        buckets: Vec<u32>,
    }

    impl InternTable {
        fn new(min_cap: usize) -> Self {
            let cap = min_cap.next_power_of_two().max(64);
            Self {
                buckets: vec![u32::MAX; cap],
            }
        }

        fn reset(&mut self, min_cap: usize) {
            let cap = min_cap.next_power_of_two().max(64);
            if self.buckets.len() < cap {
                self.buckets.resize(cap, u32::MAX);
            }
            self.buckets.fill(u32::MAX);
        }

        fn rehash<T>(&mut self, items: &[T], hash_item: impl Fn(&T) -> u64) {
            let new_cap = self.buckets.len() * 2;
            self.buckets = vec![u32::MAX; new_cap];
            let mask = new_cap - 1;
            for (i, item) in items.iter().enumerate() {
                let mut slot = (hash_item(item) as usize) & mask;
                while self.buckets[slot] != u32::MAX {
                    slot = (slot + 1) & mask;
                }
                self.buckets[slot] = i as u32;
            }
        }

        fn intern<T: PartialEq>(
            &mut self,
            items: &mut Vec<T>,
            val: T,
            hash: u64,
            hash_item: impl Fn(&T) -> u64,
        ) -> u32 {
            if items.len() * 4 >= self.buckets.len() * 3 {
                self.rehash(items, hash_item);
            }
            let mask = self.buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let cur = self.buckets[slot];
                if cur == u32::MAX {
                    let id = items.len() as u32;
                    items.push(val);
                    self.buckets[slot] = id;
                    return id;
                }
                if items[cur as usize] == val {
                    return cur;
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    fn hash_name(n: &NameNode) -> u64 {
        match n {
            NameNode::Anon => 0,
            NameNode::Str { p, s } => hash_mix(hash_mix(1, *p as u64), hash_str(s)),
            NameNode::Num { p, n } => hash_mix(hash_mix(2, *p as u64), *n),
        }
    }

    fn hash_level(l: &LevelNode) -> u64 {
        match *l {
            LevelNode::Zero => 0,
            LevelNode::Succ(a) => hash_mix(1, a as u64),
            LevelNode::Max(a, b) => hash_mix(hash_mix(2, a as u64), b as u64),
            LevelNode::IMax(a, b) => hash_mix(hash_mix(3, a as u64), b as u64),
            LevelNode::Param(n) => hash_mix(4, n as u64),
        }
    }

    fn hash_expr(e: &ExprNode) -> u64 {
        match e {
            ExprNode::BVar(v) => hash_mix(0, *v as u64),
            ExprNode::Sort(l) => hash_mix(1, *l as u64),
            ExprNode::Const { name, ls } => {
                let mut h = hash_mix(2, *name as u64);
                for &l in ls {
                    h = hash_mix(h, l as u64);
                }
                h
            }
            ExprNode::App { fn_idx, arg_idx } => hash_mix(hash_mix(3, *fn_idx as u64), *arg_idx as u64),
            ExprNode::Lam { name, bi, ty, body } => {
                hash_mix(hash_mix(hash_mix(4, *name as u64 | ((*bi as u64) << 32)), *ty as u64), *body as u64)
            }
            ExprNode::Forall { name, bi, ty, body } => {
                hash_mix(hash_mix(hash_mix(5, *name as u64 | ((*bi as u64) << 32)), *ty as u64), *body as u64)
            }
            ExprNode::Let { name, non_dep, ty, val, body } => {
                let tag = 6u64 | (u64::from(*non_dep) << 8) | ((*name as u64) << 32);
                hash_mix(hash_mix(hash_mix(tag, *ty as u64), *val as u64), *body as u64)
            }
            ExprNode::LitNat(s) => hash_mix(7, hash_str(s)),
            ExprNode::LitStr(s) => hash_mix(8, hash_str(s)),
            ExprNode::Proj { sname, idx, s } => {
                hash_mix(hash_mix(hash_mix(9, *sname as u64), *idx as u64), *s as u64)
            }
        }
    }

    pub(crate) struct CanonScratch {
        name_map: Vec<u32>,
        level_map: Vec<u32>,
        expr_map: Vec<u32>,
        name_tbl: InternTable,
        level_tbl: InternTable,
        expr_tbl: InternTable,
        chain: Vec<u32>,
        stack: Vec<(u32, bool)>,
    }

    impl CanonScratch {
        pub(crate) fn new() -> Self {
            Self {
                name_map: Vec::new(),
                level_map: Vec::new(),
                expr_map: Vec::new(),
                name_tbl: InternTable::new(128),
                level_tbl: InternTable::new(32),
                expr_tbl: InternTable::new(1024),
                chain: Vec::new(),
                stack: Vec::new(),
            }
        }

        /// Exact bottom-up postorder parity with `canon::project`, reading raw names
        /// directly from `index::NamePool` so unreachable imported names never allocate `String`s.
        pub(crate) fn project_from_pool(
            &mut self,
            pool: &index::NamePool,
            levels: &[LevelNode],
            exprs: &[ExprNode],
            decls: &[DeclNode],
        ) -> IrDoc {
            self.name_map.clear();
            self.name_map.resize(pool.len(), u32::MAX);
            if !self.name_map.is_empty() {
                self.name_map[0] = 0;
            }
            self.level_map.clear();
            self.level_map.resize(levels.len(), u32::MAX);
            if !self.level_map.is_empty() {
                self.level_map[0] = 0;
            }
            self.expr_map.clear();
            self.expr_map.resize(exprs.len(), u32::MAX);

            self.name_tbl.reset((decls.len().saturating_mul(8)).clamp(128, pool.len().saturating_mul(2).max(128)));
            self.level_tbl.reset((decls.len().saturating_mul(2)).clamp(32, levels.len().saturating_mul(2).max(32)));
            self.expr_tbl.reset((decls.len().saturating_mul(16)).clamp(256, exprs.len().saturating_mul(2).max(256)));

            let mut new_names = Vec::with_capacity((decls.len() * 4).min(pool.len()).max(8));
            let _ = self.name_tbl.intern(&mut new_names, NameNode::Anon, 0, hash_name);
            let mut new_levels = Vec::with_capacity(levels.len().max(8));
            let _ = self.level_tbl.intern(&mut new_levels, LevelNode::Zero, 0, hash_level);
            let mut new_exprs = Vec::with_capacity(exprs.len().max(8));

            let visit_name = |root: u32,
                              name_map: &mut [u32],
                              name_tbl: &mut InternTable,
                              new_names: &mut Vec<NameNode>,
                              chain: &mut Vec<u32>|
             -> u32 {
                let existing = name_map[root as usize];
                if existing != u32::MAX {
                    return existing;
                }
                chain.clear();
                let mut cur = root;
                while name_map[cur as usize] == u32::MAX {
                    chain.push(cur);
                    cur = match pool.entry(cur) {
                        index::PoolName::Anon => 0,
                        index::PoolName::Str { p, .. } | index::PoolName::Num { p, .. } => p,
                    };
                }
                for &idx in chain.iter().rev() {
                    let node = match pool.entry(idx) {
                        index::PoolName::Anon => NameNode::Anon,
                        index::PoolName::Str { p, off, len } => NameNode::Str {
                            p: name_map[p as usize],
                            s: pool.str_at(off, len).to_owned(),
                        },
                        index::PoolName::Num { p, n } => NameNode::Num {
                            p: name_map[p as usize],
                            n,
                        },
                    };
                    let h = hash_name(&node);
                    let id = name_tbl.intern(new_names, node, h, hash_name);
                    name_map[idx as usize] = id;
                }
                name_map[root as usize]
            };

            let visit_level = |root: u32,
                               name_map: &mut [u32],
                               name_tbl: &mut InternTable,
                               new_names: &mut Vec<NameNode>,
                               chain: &mut Vec<u32>,
                               level_map: &mut [u32],
                               level_tbl: &mut InternTable,
                               new_levels: &mut Vec<LevelNode>,
                               stack: &mut Vec<(u32, bool)>|
             -> u32 {
                let existing = level_map[root as usize];
                if existing != u32::MAX {
                    return existing;
                }
                stack.clear();
                stack.push((root, false));
                while let Some((idx, expanded)) = stack.pop() {
                    if level_map[idx as usize] != u32::MAX {
                        continue;
                    }
                    if !expanded {
                        stack.push((idx, true));
                        match levels[idx as usize] {
                            LevelNode::Zero | LevelNode::Param(_) => {}
                            LevelNode::Succ(a) => {
                                if level_map[a as usize] == u32::MAX {
                                    stack.push((a, false));
                                }
                            }
                            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                                if level_map[b as usize] == u32::MAX {
                                    stack.push((b, false));
                                }
                                if level_map[a as usize] == u32::MAX {
                                    stack.push((a, false));
                                }
                            }
                        }
                    } else {
                        let node = match levels[idx as usize] {
                            LevelNode::Zero => LevelNode::Zero,
                            LevelNode::Succ(a) => LevelNode::Succ(level_map[a as usize]),
                            LevelNode::Max(a, b) => {
                                LevelNode::Max(level_map[a as usize], level_map[b as usize])
                            }
                            LevelNode::IMax(a, b) => {
                                LevelNode::IMax(level_map[a as usize], level_map[b as usize])
                            }
                            LevelNode::Param(name) => LevelNode::Param(visit_name(
                                name, name_map, name_tbl, new_names, chain,
                            )),
                        };
                        let h = hash_level(&node);
                        let id = level_tbl.intern(new_levels, node, h, hash_level);
                        level_map[idx as usize] = id;
                    }
                }
                level_map[root as usize]
            };

            let mut expr_stack: Vec<(u32, bool)> = Vec::with_capacity(64);
            let mut visit_expr = |root: u32,
                                  name_map: &mut [u32],
                                  name_tbl: &mut InternTable,
                                  new_names: &mut Vec<NameNode>,
                                  chain: &mut Vec<u32>,
                                  level_map: &mut [u32],
                                  level_tbl: &mut InternTable,
                                  new_levels: &mut Vec<LevelNode>,
                                  stack: &mut Vec<(u32, bool)>,
                                  expr_map: &mut [u32],
                                  expr_tbl: &mut InternTable,
                                  new_exprs: &mut Vec<ExprNode>|
             -> u32 {
                let existing = expr_map[root as usize];
                if existing != u32::MAX {
                    return existing;
                }
                expr_stack.clear();
                expr_stack.push((root, false));
                while let Some((idx, expanded)) = expr_stack.pop() {
                    if expr_map[idx as usize] != u32::MAX {
                        continue;
                    }
                    if !expanded {
                        expr_stack.push((idx, true));
                        match &exprs[idx as usize] {
                            ExprNode::BVar(_)
                            | ExprNode::Sort(_)
                            | ExprNode::Const { .. }
                            | ExprNode::LitNat(_)
                            | ExprNode::LitStr(_) => {}
                            ExprNode::App { fn_idx, arg_idx } => {
                                if expr_map[*arg_idx as usize] == u32::MAX {
                                    expr_stack.push((*arg_idx, false));
                                }
                                if expr_map[*fn_idx as usize] == u32::MAX {
                                    expr_stack.push((*fn_idx, false));
                                }
                            }
                            ExprNode::Lam { ty, body, .. } | ExprNode::Forall { ty, body, .. } => {
                                if expr_map[*body as usize] == u32::MAX {
                                    expr_stack.push((*body, false));
                                }
                                if expr_map[*ty as usize] == u32::MAX {
                                    expr_stack.push((*ty, false));
                                }
                            }
                            ExprNode::Let { ty, val, body, .. } => {
                                if expr_map[*body as usize] == u32::MAX {
                                    expr_stack.push((*body, false));
                                }
                                if expr_map[*val as usize] == u32::MAX {
                                    expr_stack.push((*val, false));
                                }
                                if expr_map[*ty as usize] == u32::MAX {
                                    expr_stack.push((*ty, false));
                                }
                            }
                            ExprNode::Proj { s, .. } => {
                                if expr_map[*s as usize] == u32::MAX {
                                    expr_stack.push((*s, false));
                                }
                            }
                        }
                    } else {
                        let node = match &exprs[idx as usize] {
                            ExprNode::BVar(v) => ExprNode::BVar(*v),
                            ExprNode::Sort(l) => ExprNode::Sort(visit_level(
                                *l, name_map, name_tbl, new_names, chain, level_map, level_tbl,
                                new_levels, stack,
                            )),
                            ExprNode::Const { name, ls } => {
                                let nn = visit_name(*name, name_map, name_tbl, new_names, chain);
                                let mut nls = Vec::with_capacity(ls.len());
                                for &l in ls {
                                    nls.push(visit_level(
                                        l, name_map, name_tbl, new_names, chain, level_map,
                                        level_tbl, new_levels, stack,
                                    ));
                                }
                                ExprNode::Const { name: nn, ls: nls }
                            }
                            ExprNode::App { fn_idx, arg_idx } => ExprNode::App {
                                fn_idx: expr_map[*fn_idx as usize],
                                arg_idx: expr_map[*arg_idx as usize],
                            },
                            ExprNode::Lam { bi, ty, body, .. } => ExprNode::Lam {
                                name: 0,
                                bi: *bi,
                                ty: expr_map[*ty as usize],
                                body: expr_map[*body as usize],
                            },
                            ExprNode::Forall { bi, ty, body, .. } => ExprNode::Forall {
                                name: 0,
                                bi: *bi,
                                ty: expr_map[*ty as usize],
                                body: expr_map[*body as usize],
                            },
                            ExprNode::Let {
                                non_dep,
                                ty,
                                val,
                                body,
                                ..
                            } => ExprNode::Let {
                                name: 0,
                                non_dep: *non_dep,
                                ty: expr_map[*ty as usize],
                                val: expr_map[*val as usize],
                                body: expr_map[*body as usize],
                            },
                            ExprNode::LitNat(v) => ExprNode::LitNat(v.clone()),
                            ExprNode::LitStr(v) => ExprNode::LitStr(v.clone()),
                            ExprNode::Proj { sname, idx, s } => {
                                let ns = expr_map[*s as usize];
                                let nsn = visit_name(*sname, name_map, name_tbl, new_names, chain);
                                ExprNode::Proj {
                                    sname: nsn,
                                    idx: *idx,
                                    s: ns,
                                }
                            }
                        };
                        let h = hash_expr(&node);
                        let id = expr_tbl.intern(new_exprs, node, h, hash_expr);
                        expr_map[idx as usize] = id;
                    }
                }
                expr_map[root as usize]
            };

            let mut new_decls = Vec::with_capacity(decls.len());
            for d in decls {
                let nd = match d {
                    DeclNode::Axiom { name, lparams, ty, is_unsafe } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Axiom { name: nn, lparams: lps, ty: nty, is_unsafe: *is_unsafe }
                    }
                    DeclNode::Def { name, lparams, ty, val, hints, safety } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        let nval = visit_expr(*val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Def { name: nn, lparams: lps, ty: nty, val: nval, hints: *hints, safety: *safety }
                    }
                    DeclNode::Thm { name, lparams, ty, val } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        let nval = visit_expr(*val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Thm { name: nn, lparams: lps, ty: nty, val: nval }
                    }
                    DeclNode::Opaque { name, lparams, ty, val, is_unsafe } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        let nval = visit_expr(*val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Opaque { name: nn, lparams: lps, ty: nty, val: nval, is_unsafe: *is_unsafe }
                    }
                    DeclNode::Quot => DeclNode::Quot,
                    DeclNode::Induct { lparams, num_params, is_unsafe, types } => {
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let mut ntypes = Vec::with_capacity(types.len());
                        for t in types {
                            let tn = visit_name(t.name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                            let tty = visit_expr(t.ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                            let mut nctors = Vec::with_capacity(t.ctors.len());
                            for c in &t.ctors {
                                let cn = visit_name(c.name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                                let cty = visit_expr(c.ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                                nctors.push(IndCtorNode { name: cn, ty: cty });
                            }
                            ntypes.push(IndTypeNode { name: tn, ty: tty, ctors: nctors });
                        }
                        DeclNode::Induct { lparams: lps, num_params: *num_params, is_unsafe: *is_unsafe, types: ntypes }
                    }
                    DeclNode::MutualDef { items } => {
                        let mut nitems = Vec::with_capacity(items.len());
                        for it in items {
                            let mn = visit_name(it.name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                            let lps = it.lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                            let mty = visit_expr(it.ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                            let mval = visit_expr(it.val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                            nitems.push(MutDefItemNode { name: mn, lparams: lps, ty: mty, val: mval, hints: it.hints, safety: it.safety });
                        }
                        DeclNode::MutualDef { items: nitems }
                    }
                };
                new_decls.push(nd);
            }
            IrDoc {
                names: new_names,
                levels: new_levels,
                exprs: new_exprs,
                decls: new_decls,
            }
        }

        /// Exact bottom-up postorder parity with `canon::project`.
        pub(crate) fn project(&mut self, doc: &IrDoc, decls: &[DeclNode]) -> IrDoc {
            self.name_map.clear();
            self.name_map.resize(doc.names.len(), u32::MAX);
            if !self.name_map.is_empty() {
                self.name_map[0] = 0;
            }
            self.level_map.clear();
            self.level_map.resize(doc.levels.len(), u32::MAX);
            if !self.level_map.is_empty() {
                self.level_map[0] = 0;
            }
            self.expr_map.clear();
            self.expr_map.resize(doc.exprs.len(), u32::MAX);

            // Avoid allocating/clearing giant tables when only a slice of names/levels is reachable.
            self.name_tbl.reset((decls.len().saturating_mul(8)).clamp(128, doc.names.len().saturating_mul(2).max(128)));
            self.level_tbl.reset((decls.len().saturating_mul(2)).clamp(32, doc.levels.len().saturating_mul(2).max(32)));
            self.expr_tbl.reset((decls.len().saturating_mul(16)).clamp(256, doc.exprs.len().saturating_mul(2).max(256)));

            let mut new_names = Vec::with_capacity(doc.names.len());
            let _ = self.name_tbl.intern(&mut new_names, NameNode::Anon, 0, hash_name);
            let mut new_levels = Vec::with_capacity(doc.levels.len());
            let _ = self.level_tbl.intern(&mut new_levels, LevelNode::Zero, 0, hash_level);
            let mut new_exprs = Vec::with_capacity(doc.exprs.len());

            let visit_name = |root: u32,
                              name_map: &mut [u32],
                              name_tbl: &mut InternTable,
                              new_names: &mut Vec<NameNode>,
                              chain: &mut Vec<u32>|
             -> u32 {
                let existing = name_map[root as usize];
                if existing != u32::MAX {
                    return existing;
                }
                chain.clear();
                let mut cur = root;
                while name_map[cur as usize] == u32::MAX {
                    chain.push(cur);
                    cur = match &doc.names[cur as usize] {
                        NameNode::Anon => 0,
                        NameNode::Str { p, .. } | NameNode::Num { p, .. } => *p,
                    };
                }
                for &idx in chain.iter().rev() {
                    let node = match &doc.names[idx as usize] {
                        NameNode::Anon => NameNode::Anon,
                        NameNode::Str { p, s } => NameNode::Str {
                            p: name_map[*p as usize],
                            s: s.clone(),
                        },
                        NameNode::Num { p, n } => NameNode::Num {
                            p: name_map[*p as usize],
                            n: *n,
                        },
                    };
                    let h = hash_name(&node);
                    let id = name_tbl.intern(new_names, node, h, hash_name);
                    name_map[idx as usize] = id;
                }
                name_map[root as usize]
            };

            let visit_level = |root: u32,
                               name_map: &mut [u32],
                               name_tbl: &mut InternTable,
                               new_names: &mut Vec<NameNode>,
                               chain: &mut Vec<u32>,
                               level_map: &mut [u32],
                               level_tbl: &mut InternTable,
                               new_levels: &mut Vec<LevelNode>,
                               stack: &mut Vec<(u32, bool)>|
             -> u32 {
                let existing = level_map[root as usize];
                if existing != u32::MAX {
                    return existing;
                }
                stack.clear();
                stack.push((root, false));
                while let Some((idx, expanded)) = stack.pop() {
                    if level_map[idx as usize] != u32::MAX {
                        continue;
                    }
                    if !expanded {
                        stack.push((idx, true));
                        match doc.levels[idx as usize] {
                            LevelNode::Zero | LevelNode::Param(_) => {}
                            LevelNode::Succ(a) => {
                                if level_map[a as usize] == u32::MAX {
                                    stack.push((a, false));
                                }
                            }
                            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                                if level_map[b as usize] == u32::MAX {
                                    stack.push((b, false));
                                }
                                if level_map[a as usize] == u32::MAX {
                                    stack.push((a, false));
                                }
                            }
                        }
                    } else {
                        let node = match doc.levels[idx as usize] {
                            LevelNode::Zero => LevelNode::Zero,
                            LevelNode::Succ(a) => LevelNode::Succ(level_map[a as usize]),
                            LevelNode::Max(a, b) => {
                                LevelNode::Max(level_map[a as usize], level_map[b as usize])
                            }
                            LevelNode::IMax(a, b) => {
                                LevelNode::IMax(level_map[a as usize], level_map[b as usize])
                            }
                            LevelNode::Param(name) => LevelNode::Param(visit_name(
                                name, name_map, name_tbl, new_names, chain,
                            )),
                        };
                        let h = hash_level(&node);
                        let id = level_tbl.intern(new_levels, node, h, hash_level);
                        level_map[idx as usize] = id;
                    }
                }
                level_map[root as usize]
            };

            let mut expr_stack: Vec<(u32, bool)> = Vec::with_capacity(64);
            let mut visit_expr = |root: u32,
                                  name_map: &mut [u32],
                                  name_tbl: &mut InternTable,
                                  new_names: &mut Vec<NameNode>,
                                  chain: &mut Vec<u32>,
                                  level_map: &mut [u32],
                                  level_tbl: &mut InternTable,
                                  new_levels: &mut Vec<LevelNode>,
                                  stack: &mut Vec<(u32, bool)>,
                                  expr_map: &mut [u32],
                                  expr_tbl: &mut InternTable,
                                  new_exprs: &mut Vec<ExprNode>|
             -> u32 {
                let existing = expr_map[root as usize];
                if existing != u32::MAX {
                    return existing;
                }
                expr_stack.clear();
                expr_stack.push((root, false));
                while let Some((idx, expanded)) = expr_stack.pop() {
                    if expr_map[idx as usize] != u32::MAX {
                        continue;
                    }
                    if !expanded {
                        expr_stack.push((idx, true));
                        match &doc.exprs[idx as usize] {
                            ExprNode::BVar(_)
                            | ExprNode::Sort(_)
                            | ExprNode::Const { .. }
                            | ExprNode::LitNat(_)
                            | ExprNode::LitStr(_) => {}
                            ExprNode::App { fn_idx, arg_idx } => {
                                if expr_map[*arg_idx as usize] == u32::MAX {
                                    expr_stack.push((*arg_idx, false));
                                }
                                if expr_map[*fn_idx as usize] == u32::MAX {
                                    expr_stack.push((*fn_idx, false));
                                }
                            }
                            ExprNode::Lam { ty, body, .. } | ExprNode::Forall { ty, body, .. } => {
                                if expr_map[*body as usize] == u32::MAX {
                                    expr_stack.push((*body, false));
                                }
                                if expr_map[*ty as usize] == u32::MAX {
                                    expr_stack.push((*ty, false));
                                }
                            }
                            ExprNode::Let { ty, val, body, .. } => {
                                if expr_map[*body as usize] == u32::MAX {
                                    expr_stack.push((*body, false));
                                }
                                if expr_map[*val as usize] == u32::MAX {
                                    expr_stack.push((*val, false));
                                }
                                if expr_map[*ty as usize] == u32::MAX {
                                    expr_stack.push((*ty, false));
                                }
                            }
                            ExprNode::Proj { s, .. } => {
                                if expr_map[*s as usize] == u32::MAX {
                                    expr_stack.push((*s, false));
                                }
                            }
                        }
                    } else {
                        let node = match &doc.exprs[idx as usize] {
                            ExprNode::BVar(v) => ExprNode::BVar(*v),
                            ExprNode::Sort(l) => ExprNode::Sort(visit_level(
                                *l, name_map, name_tbl, new_names, chain, level_map, level_tbl,
                                new_levels, stack,
                            )),
                            ExprNode::Const { name, ls } => {
                                let nn = visit_name(*name, name_map, name_tbl, new_names, chain);
                                let mut nls = Vec::with_capacity(ls.len());
                                for &l in ls {
                                    nls.push(visit_level(
                                        l, name_map, name_tbl, new_names, chain, level_map,
                                        level_tbl, new_levels, stack,
                                    ));
                                }
                                ExprNode::Const { name: nn, ls: nls }
                            }
                            ExprNode::App { fn_idx, arg_idx } => ExprNode::App {
                                fn_idx: expr_map[*fn_idx as usize],
                                arg_idx: expr_map[*arg_idx as usize],
                            },
                            ExprNode::Lam { bi, ty, body, .. } => ExprNode::Lam {
                                name: 0,
                                bi: *bi,
                                ty: expr_map[*ty as usize],
                                body: expr_map[*body as usize],
                            },
                            ExprNode::Forall { bi, ty, body, .. } => ExprNode::Forall {
                                name: 0,
                                bi: *bi,
                                ty: expr_map[*ty as usize],
                                body: expr_map[*body as usize],
                            },
                            ExprNode::Let {
                                non_dep,
                                ty,
                                val,
                                body,
                                ..
                            } => ExprNode::Let {
                                name: 0,
                                non_dep: *non_dep,
                                ty: expr_map[*ty as usize],
                                val: expr_map[*val as usize],
                                body: expr_map[*body as usize],
                            },
                            ExprNode::LitNat(v) => ExprNode::LitNat(v.clone()),
                            ExprNode::LitStr(v) => ExprNode::LitStr(v.clone()),
                            ExprNode::Proj { sname, idx, s } => {
                                let ns = expr_map[*s as usize];
                                let nsn = visit_name(*sname, name_map, name_tbl, new_names, chain);
                                ExprNode::Proj {
                                    sname: nsn,
                                    idx: *idx,
                                    s: ns,
                                }
                            }
                        };
                        let h = hash_expr(&node);
                        let id = expr_tbl.intern(new_exprs, node, h, hash_expr);
                        expr_map[idx as usize] = id;
                    }
                }
                expr_map[root as usize]
            };

            let mut new_decls = Vec::with_capacity(decls.len());
            for d in decls {
                let nd = match d {
                    DeclNode::Axiom { name, lparams, ty, is_unsafe } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Axiom { name: nn, lparams: lps, ty: nty, is_unsafe: *is_unsafe }
                    }
                    DeclNode::Def { name, lparams, ty, val, hints, safety } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        let nval = visit_expr(*val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Def { name: nn, lparams: lps, ty: nty, val: nval, hints: *hints, safety: *safety }
                    }
                    DeclNode::Thm { name, lparams, ty, val } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        let nval = visit_expr(*val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Thm { name: nn, lparams: lps, ty: nty, val: nval }
                    }
                    DeclNode::Opaque { name, lparams, ty, val, is_unsafe } => {
                        let nn = visit_name(*name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let nty = visit_expr(*ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        let nval = visit_expr(*val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                        DeclNode::Opaque { name: nn, lparams: lps, ty: nty, val: nval, is_unsafe: *is_unsafe }
                    }
                    DeclNode::Quot => DeclNode::Quot,
                    DeclNode::Induct { lparams, num_params, is_unsafe, types } => {
                        let lps = lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                        let mut ntypes = Vec::with_capacity(types.len());
                        for t in types {
                            let tn = visit_name(t.name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                            let tty = visit_expr(t.ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                            let mut nctors = Vec::with_capacity(t.ctors.len());
                            for c in &t.ctors {
                                let cn = visit_name(c.name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                                let cty = visit_expr(c.ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                                nctors.push(IndCtorNode { name: cn, ty: cty });
                            }
                            ntypes.push(IndTypeNode { name: tn, ty: tty, ctors: nctors });
                        }
                        DeclNode::Induct { lparams: lps, num_params: *num_params, is_unsafe: *is_unsafe, types: ntypes }
                    }
                    DeclNode::MutualDef { items } => {
                        let mut nitems = Vec::with_capacity(items.len());
                        for it in items {
                            let mn = visit_name(it.name, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain);
                            let lps = it.lparams.iter().map(|&p| visit_name(p, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain)).collect();
                            let mty = visit_expr(it.ty, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                            let mval = visit_expr(it.val, &mut self.name_map, &mut self.name_tbl, &mut new_names, &mut self.chain, &mut self.level_map, &mut self.level_tbl, &mut new_levels, &mut self.stack, &mut self.expr_map, &mut self.expr_tbl, &mut new_exprs);
                            nitems.push(MutDefItemNode { name: mn, lparams: lps, ty: mty, val: mval, hints: it.hints, safety: it.safety });
                        }
                        DeclNode::MutualDef { items: nitems }
                    }
                };
                new_decls.push(nd);
            }
            IrDoc {
                names: new_names,
                levels: new_levels,
                exprs: new_exprs,
                decls: new_decls,
            }
        }
    }

    struct RefKeyIndex {
        /// Canonical reference paths (reversed: leaf -> root), indexed by slot.
        keys: Vec<Key>,
        buckets: Vec<u32>,
    }

    impl RefKeyIndex {
        fn build(names: &HashSet<Key>) -> Self {
            let keys: Vec<Key> = names.iter().cloned().collect();
            let cap = keys.len().saturating_mul(2).next_power_of_two().max(16);
            let mut buckets = vec![u32::MAX; cap];
            let mask = cap - 1;
            for (idx, k) in keys.iter().enumerate() {
                let mut slot = (Self::hash_key(k) as usize) & mask;
                while buckets[slot] != u32::MAX {
                    slot = (slot + 1) & mask;
                }
                buckets[slot] = idx as u32;
            }
            Self { keys, buckets }
        }

        fn hash_key(k: &[NameNode]) -> u64 {
            let mut h = 0xcbf2_9ce4_8422_2325u64 ^ (k.len() as u64);
            for seg in k {
                h = match seg {
                    NameNode::Str { s, .. } => hash_mix(hash_mix(h, 1), hash_str(s)),
                    NameNode::Num { n, .. } => hash_mix(hash_mix(h, 2), *n),
                    NameNode::Anon => h,
                };
            }
            h ^ (h >> 32)
        }

        fn lookup_doc_name(&self, doc: &IrDoc, name_id: u32) -> Option<u32> {
            let mut len = 0u64;
            let mut cur = name_id;
            while cur > 0 {
                match &doc.names[cur as usize] {
                    NameNode::Str { p, .. } | NameNode::Num { p, .. } => {
                        len += 1;
                        cur = *p;
                    }
                    NameNode::Anon => break,
                }
            }
            let mut h = 0xcbf2_9ce4_8422_2325u64 ^ len;
            cur = name_id;
            while cur > 0 {
                match &doc.names[cur as usize] {
                    NameNode::Str { p, s } => {
                        h = hash_mix(hash_mix(h, 1), hash_str(s));
                        cur = *p;
                    }
                    NameNode::Num { p, n } => {
                        h = hash_mix(hash_mix(h, 2), *n);
                        cur = *p;
                    }
                    NameNode::Anon => break,
                }
            }
            let mask = self.buckets.len() - 1;
            let mut slot = ((h ^ (h >> 32)) as usize) & mask;
            loop {
                let id = self.buckets[slot];
                if id == u32::MAX {
                    return None;
                }
                let candidate = &self.keys[id as usize];
                if candidate.len() as u64 == len && Self::matches_doc(candidate, doc, name_id) {
                    return Some(id);
                }
                slot = (slot + 1) & mask;
            }
        }

        fn matches_doc(candidate: &[NameNode], doc: &IrDoc, mut cur: u32) -> bool {
            for seg in candidate {
                if cur == 0 {
                    return false;
                }
                match (seg, &doc.names[cur as usize]) {
                    (NameNode::Str { s: a, .. }, NameNode::Str { p, s: b }) if a == b => cur = *p,
                    (NameNode::Num { n: a, .. }, NameNode::Num { p, n: b }) if a == b => cur = *p,
                    _ => return false,
                }
            }
            cur == 0
        }
    }

    struct TemplateState {
        doc: IrDoc,
        base_loose: Vec<u32>,
        base_level_lists_len: usize,
        tmpl_decl: DeclNode,
        tmpl_key_id: Vec<u32>,
        ref_index: RefKeyIndex,
        tmpl_ref_count: usize,
    }

    struct FastSite {
        image: vm::Image,
        deferred: Vec<usize>,
        rechecked: Vec<String>,
        signature: IrDoc,
        references: References,
        template: Option<TemplateState>,
    }

    pub struct FastResident {
        base: IrView<'static>,
        storage: Vec<u32>,
        by_name: HashMap<String, usize>,
        candidates: HashMap<usize, FastSite>,
        base_ir_sha256: String,
        used_axioms: Vec<String>,
        seen: Vec<u32>,
        seen_gen: u32,
        ref_hit: Vec<u32>,
        ref_gen: u32,
        work: Vec<u32>,
        canon_scratch: CanonScratch,
    }

    fn compute_loose(doc: &IrDoc) -> Option<(Vec<u32>, usize)> {
        let nn = u32::try_from(doc.names.len()).ok()?;
        let nl = u32::try_from(doc.levels.len()).ok()?;
        let mut loose = Vec::<u32>::with_capacity(doc.exprs.len());
        let mut level_lists_len = 0usize;
        for (i, e) in doc.exprs.iter().enumerate() {
            let child = |j: u32| loose.get(j as usize).copied();
            let bound = match e {
                ExprNode::BVar(b) => b.checked_add(1)?,
                ExprNode::Sort(l) => (*l < nl).then_some(0)?,
                ExprNode::Const { name, ls } => {
                    if *name == 0 || *name >= nn || !ls.iter().all(|&l| l < nl) {
                        return None;
                    }
                    level_lists_len = level_lists_len.checked_add(ls.len())?;
                    0
                }
                ExprNode::App { fn_idx, arg_idx } => child(*fn_idx)?.max(child(*arg_idx)?),
                ExprNode::Lam { name, ty, body, .. } | ExprNode::Forall { name, ty, body, .. } => {
                    (*name < nn).then_some(())?;
                    child(*ty)?.max(child(*body)?.saturating_sub(1))
                }
                ExprNode::Let { name, ty, val, body, .. } => {
                    (*name < nn).then_some(())?;
                    child(*ty)?.max(child(*val)?).max(child(*body)?.saturating_sub(1))
                }
                ExprNode::Proj { sname, s, .. } => {
                    (*sname > 0 && *sname < nn).then_some(())?;
                    child(*s)?
                }
                ExprNode::LitNat(v) => {
                    validate_nat_lit_bytes(v.as_bytes(), i as u32).ok()?;
                    0
                }
                ExprNode::LitStr(_) => 0,
            };
            loose.push(bound);
        }
        u32::try_from(level_lists_len).ok()?;
        Some((loose, level_lists_len))
    }

    fn validate_appended(
        doc: &IrDoc,
        tn: usize,
        tl: usize,
        te: usize,
        loose: &mut Vec<u32>,
        base_level_lists_len: usize,
        decls: &[DeclNode],
    ) -> Option<()> {
        let nn = u32::try_from(doc.names.len()).ok()?;
        let nl = u32::try_from(doc.levels.len()).ok()?;
        u32::try_from(doc.exprs.len()).ok()?;
        u32::try_from(decls.len()).ok()?;
        for (i, n) in doc.names.iter().enumerate().skip(tn) {
            match n {
                NameNode::Str { p, s } if (*p as usize) < i && !s.is_empty() => {}
                NameNode::Num { p, .. } if (*p as usize) < i => {}
                _ => return None,
            }
        }
        for (i, l) in doc.levels.iter().enumerate().skip(tl) {
            match *l {
                LevelNode::Succ(a) if (a as usize) < i => {}
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) if (a.max(b) as usize) < i => {}
                LevelNode::Param(n) if n > 0 && n < nn => {}
                _ => return None,
            }
        }
        let mut level_lists_len = base_level_lists_len;
        loose.reserve(doc.exprs.len() - te);
        for (i, e) in doc.exprs.iter().enumerate().skip(te) {
            let child = |j: u32| loose.get(j as usize).copied();
            let bound = match e {
                ExprNode::BVar(b) => b.checked_add(1)?,
                ExprNode::Sort(l) => (*l < nl).then_some(0)?,
                ExprNode::Const { name, ls } => {
                    if *name == 0 || *name >= nn || !ls.iter().all(|&l| l < nl) {
                        return None;
                    }
                    level_lists_len = level_lists_len.checked_add(ls.len())?;
                    0
                }
                ExprNode::App { fn_idx, arg_idx } => child(*fn_idx)?.max(child(*arg_idx)?),
                ExprNode::Lam { name, ty, body, .. } | ExprNode::Forall { name, ty, body, .. } => {
                    (*name < nn).then_some(())?;
                    child(*ty)?.max(child(*body)?.saturating_sub(1))
                }
                ExprNode::Let { name, ty, val, body, .. } => {
                    (*name < nn).then_some(())?;
                    child(*ty)?.max(child(*val)?).max(child(*body)?.saturating_sub(1))
                }
                ExprNode::Proj { sname, s, .. } => {
                    (*sname > 0 && *sname < nn).then_some(())?;
                    child(*s)?
                }
                ExprNode::LitNat(v) => {
                    validate_nat_lit_bytes(v.as_bytes(), i as u32).ok()?;
                    0
                }
                ExprNode::LitStr(_) => 0,
            };
            loose.push(bound);
        }
        u32::try_from(level_lists_len).ok()?;
        let mut params_len = 0usize;
        for d in decls {
            match d {
                DeclNode::Def { name, lparams, ty, val, .. }
                | DeclNode::Thm { name, lparams, ty, val } => {
                    if *name == 0 || *name >= nn {
                        return None;
                    }
                    if *loose.get(*ty as usize)? != 0 || *loose.get(*val as usize)? != 0 {
                        return None;
                    }
                    if !lparams.iter().all(|&p| p > 0 && p < nn) {
                        return None;
                    }
                    params_len = params_len.checked_add(lparams.len())?;
                }
                _ => return None,
            }
        }
        u32::try_from(params_len).ok()?;
        Some(())
    }

    impl FastResident {
        fn next_seen(&mut self) -> u32 {
            if self.seen_gen == u32::MAX {
                self.seen.fill(0);
                self.seen_gen = 1;
            } else {
                self.seen_gen += 1;
            }
            self.seen_gen
        }

        fn next_ref(&mut self) -> u32 {
            if self.ref_gen == u32::MAX {
                self.ref_hit.fill(0);
                self.ref_gen = 1;
            } else {
                self.ref_gen += 1;
            }
            self.ref_gen
        }

        pub fn base_ir_sha256(&self) -> &str {
            &self.base_ir_sha256
        }

        pub fn used_axioms(&self) -> &[String] {
            &self.used_axioms
        }

        fn new(
            base: IrView<'static>,
            report: &ModuleCheck,
            candidates: &[String],
            config: CheckConfig,
        ) -> Option<Self> {
            if !report.outcome.accepted
                || report.outcome.has_sorry_ax
                || candidates.is_empty()
                || report.outcome.decls_checked as usize != base.decls.len()
            {
                return None;
            }
            let protected = protected(&base);
            let mut by_name = HashMap::new();
            let mut owner = vec![None; base.doc.names.len()];
            let mut dependents = vec![Vec::new(); base.decls.len()];
            let mut seen = vec![0u32; base.doc.exprs.len()];
            let mut work = Vec::new();
            for (i, d) in base.doc.decls.iter().enumerate() {
                roots(d, &mut work);
                walk(&base.doc, &mut work, &mut seen, i as u32 + 1, |e| {
                    if let ExprNode::Const { name, .. } | ExprNode::Proj { sname: name, .. } = e {
                        if let Some(source) = owner[*name as usize] {
                            let edges: &mut Vec<usize> = &mut dependents[source];
                            if edges.last() != Some(&i) {
                                edges.push(i);
                            }
                        }
                    }
                });
                if let Some(name) = simple(d) {
                    owner[name as usize] = Some(i);
                    if let Some(text) = plain_name(&base.doc, name) {
                        if by_name.insert(text, i).is_some() {
                            return None;
                        }
                    }
                }
            }
            // Right-size the resident delta arena so replay copies a compact
            // snapshot instead of multi-MB memo tables. Within that compact
            // budget, prefer a larger memo table (14 -> 12 -> 10) when it fits
            // without growing the arena, avoiding ephemeral reclamation churn.
            let full_budget = report.outcome.arena_words_budget;
            let est = base
                .n_exprs()
                .saturating_mul(24)
                .saturating_add(base.n_names().saturating_mul(12))
                .saturating_add(base.n_decls().saturating_mul(24))
                .saturating_add(98_304);
            let fast_budget = est.clamp(196_608, full_budget);
            let fast_cfg = CheckConfig {
                memo_pow2: config.memo_pow2.min(10),
            };
            let mut plan = Vec::new();
            for candidate in candidates {
                if plan.len() >= 16 {
                    break;
                }
                let Some(&edit) = by_name.get(candidate) else {
                    continue;
                };
                if plan.iter().any(|(e, _, _)| *e == edit) {
                    continue;
                }
                let mut skip = vec![false; base.decls.len()];
                skip[edit] = true;
                let mut deferred = Vec::new();
                let mut rechecked = Vec::new();
                let mut eligible = true;
                for i in edit..base.decls.len() {
                    if !skip[i] {
                        continue;
                    }
                    let Some(name) = simple(&base.doc.decls[i]) else {
                        eligible = false;
                        break;
                    };
                    if protected[name as usize] || deferred.len() >= 128 {
                        eligible = false;
                        break;
                    }
                    deferred.push(i);
                    rechecked.push(display_name(&base, name));
                    for &j in &dependents[i] {
                        skip[j] = true;
                    }
                }
                if eligible {
                    plan.push((edit, skip, (deferred, rechecked)));
                }
            }
            if plan.is_empty() {
                return None;
            }
            let try_build = |budget: u32, cfg: CheckConfig| -> Option<(Vec<u32>, HashMap<usize, FastSite>)> {
                let mut storage = vec![0u32; budget as usize];
                let mut sites = HashMap::new();
                let mut bytes = 0usize;
                let mut seen_buf = Vec::new();
                let mut gen = 0u32;
                for (edit, skip, (deferred, rechecked)) in &plan {
                    if bytes >= 64 * 1024 * 1024 {
                        break;
                    }
                    let (image, used) = decls::independent(&base, &mut storage, cfg, skip).ok()?;
                    bytes = bytes.saturating_add(used);
                    let declaration = &base.doc.decls[*edit];
                    gen += 1;
                    sites.insert(
                        *edit,
                        FastSite {
                            signature: canon::project(&base.doc, &[signature_decl(declaration)]),
                            references: references(&base.doc, declaration, &mut seen_buf, gen),
                            image,
                            deferred: deferred.clone(),
                            rechecked: rechecked.clone(),
                            template: None,
                        },
                    );
                }
                (!sites.is_empty()).then_some((storage, sites))
            };
            let fast_budget_2 = fast_budget.saturating_mul(2).min(full_budget);
            let mut built = None;
            for mp in [14u32, 12, 10] {
                if mp <= config.memo_pow2 {
                    let cfg = CheckConfig { memo_pow2: mp };
                    if let Some(res) = try_build(fast_budget, cfg) {
                        built = Some(res);
                        break;
                    }
                }
            }
            let (storage, sites) = built
                .or_else(|| {
                    (fast_budget_2 > fast_budget)
                        .then(|| try_build(fast_budget_2, fast_cfg))
                        .flatten()
                })
                .or_else(|| try_build(full_budget, config))?;
            Some(Self {
                base,
                storage,
                by_name,
                candidates: sites,
                base_ir_sha256: report.ir_sha256.clone(),
                used_axioms: report.used_axioms.clone(),
                seen: Vec::new(),
                seen_gen: 0,
                ref_hit: Vec::new(),
                ref_gen: 0,
                work: Vec::with_capacity(64),
                canon_scratch: CanonScratch::new(),
            })
        }

        /// Validate and bind worker wire templates once at warm time so replay
        /// never clones the template DAG.
        pub fn register_templates(&mut self, templates: Vec<(String, IrDoc)>) {
            for (name, doc) in templates {
                let Some(&edit) = self.by_name.get(&name) else {
                    continue;
                };
                if !self.candidates.contains_key(&edit) || doc.decls.len() != 1 {
                    continue;
                }
                if IrView::new(Cow::Borrowed(&doc)).is_none() {
                    continue;
                }
                let projected = self.canon_scratch.project(&doc, &doc.decls);
                if projected != canon::project(&self.base.doc, &self.base.doc.decls[edit..=edit]) {
                    continue;
                }
                let Some((base_loose, base_level_lists_len)) = compute_loose(&doc) else {
                    continue;
                };
                let site = self.candidates.get_mut(&edit).unwrap();
                let ref_index = RefKeyIndex::build(&site.references.names);
                let mut tmpl_key_id = vec![u32::MAX; doc.names.len()];
                for id in 1..doc.names.len() {
                    if let Some(slot) = ref_index.lookup_doc_name(&doc, id as u32) {
                        tmpl_key_id[id] = slot;
                    }
                }
                let tmpl_ref_count = ref_index.keys.len();
                let tmpl_decl = doc.decls[0].clone();
                if self.ref_hit.len() < tmpl_ref_count {
                    self.ref_hit.resize(tmpl_ref_count, 0);
                }
                site.template = Some(TemplateState {
                    doc,
                    base_loose,
                    base_level_lists_len,
                    tmpl_decl,
                    tmpl_key_id,
                    ref_index,
                    tmpl_ref_count,
                });
            }
        }

        /// Validate and check a fresh incremental DAG patch directly against
        /// the pre-validated site template without cloning the template nodes.
        pub fn replay_patch(&mut self, site_name: &str, patch: FastPatch) -> Option<DeltaCheck> {
            let started = Instant::now();
            let edit = *self.by_name.get(site_name)?;
            let gen = self.next_seen();
            let rgen = self.next_ref();
            let bump_gen = |seen: &mut Vec<u32>, seen_gen: &mut u32| -> u32 {
                if *seen_gen == u32::MAX {
                    seen.fill(0);
                    *seen_gen = 1;
                } else {
                    *seen_gen += 1;
                }
                *seen_gen
            };
            let site = self.candidates.get_mut(&edit)?;
            let tmpl = site.template.as_mut()?;
            let tn = tmpl.doc.names.len();
            let tl = tmpl.doc.levels.len();
            let te = tmpl.doc.exprs.len();
            let (target, imports) = patch.decls.split_last()?;
            if imports.len() > 8 {
                return None;
            }
            struct Restore<'a> {
                doc: &'a mut IrDoc,
                loose: &'a mut Vec<u32>,
                tn: usize,
                tl: usize,
                te: usize,
            }
            impl Drop for Restore<'_> {
                fn drop(&mut self) {
                    self.doc.names.truncate(self.tn);
                    self.doc.levels.truncate(self.tl);
                    self.doc.exprs.truncate(self.te);
                    self.loose.truncate(self.te);
                }
            }
            tmpl.doc.names.extend(patch.names);
            tmpl.doc.levels.extend(patch.levels);
            tmpl.doc.exprs.extend(patch.exprs);
            let guard = Restore {
                doc: &mut tmpl.doc,
                loose: &mut tmpl.base_loose,
                tn,
                tl,
                te,
            };
            validate_appended(
                guard.doc,
                guard.tn,
                guard.tl,
                guard.te,
                guard.loose,
                tmpl.base_level_lists_len,
                &patch.decls,
            )?;
            let target_name = simple(target)?;
            let changed = plain_name(guard.doc, target_name)?;
            if self.by_name.get(&changed) != Some(&edit) {
                return None;
            }
            if !same_template_sig(&tmpl.tmpl_decl, target, guard.tn, guard.te) {
                let sig = self.canon_scratch.project(guard.doc, &[signature_decl(target)]);
                if sig != site.signature {
                    return None;
                }
            }
            let mut extra = Vec::new();
            let mut new_imports = Vec::new();
            if imports.is_empty() {
                // Fast exact reference equality against the template's precomputed
                // canonical name-key slots; resolve appended duplicate names via
                // zero-allocation RefKeyIndex lookup without rebuilding HashSet.
                let mut hits = 0usize;
                let mut nat = false;
                let mut string = false;
                self.work.clear();
                roots(target, &mut self.work);
                if self.seen.len() < guard.doc.exprs.len() {
                    self.seen.resize(guard.doc.exprs.len(), 0);
                }
                while let Some(i) = self.work.pop() {
                    let idx = i as usize;
                    if self.seen[idx] == gen {
                        continue;
                    }
                    self.seen[idx] = gen;
                    match &guard.doc.exprs[idx] {
                        ExprNode::Const { name, .. } | ExprNode::Proj { sname: name, .. } => {
                            let nid = *name as usize;
                            let slot = if nid < guard.tn {
                                let s = tmpl.tmpl_key_id[nid];
                                if s == u32::MAX {
                                    return None;
                                }
                                s as usize
                            } else {
                                tmpl.ref_index.lookup_doc_name(guard.doc, *name)? as usize
                            };
                            if self.ref_hit[slot] != rgen {
                                self.ref_hit[slot] = rgen;
                                hits += 1;
                            }
                        }
                        ExprNode::LitNat(_) => nat = true,
                        ExprNode::LitStr(_) => string = true,
                        ExprNode::App { fn_idx, arg_idx } => {
                            self.work.extend([*fn_idx, *arg_idx])
                        }
                        ExprNode::Lam { ty, body, .. } | ExprNode::Forall { ty, body, .. } => {
                            self.work.extend([*ty, *body])
                        }
                        ExprNode::Let { ty, val, body, .. } => {
                            self.work.extend([*ty, *val, *body])
                        }
                        ExprNode::BVar(_) | ExprNode::Sort(_) => {}
                    }
                }
                if hits != tmpl.tmpl_ref_count
                    || nat != site.references.nat
                    || string != site.references.string
                {
                    return None;
                }
            } else {
                // Full import validation path with `protected()` check.
                let mut dependencies = references(guard.doc, target, &mut self.seen, gen);
                let orig_decls = std::mem::replace(&mut guard.doc.decls, patch.decls.clone());
                let protected_res = IrView::new(Cow::Borrowed(guard.doc)).map(|w| protected(&w));
                guard.doc.decls = orig_decls;
                let protected = protected_res?;
                for d in imports {
                    let DeclNode::Def {
                        name,
                        safety: DeclSafety::Safe,
                        ..
                    } = d
                    else {
                        return None;
                    };
                    let identity = key(guard.doc, *name);
                    let g2 = bump_gen(&mut self.seen, &mut self.seen_gen);
                    if protected[*name as usize]
                        || !dependencies.names.remove(&identity)
                        || references(guard.doc, d, &mut self.seen, g2) != References::default()
                    {
                        return None;
                    }
                    let label = plain_name(guard.doc, *name)?;
                    if let Some(&i) = self.by_name.get(&label) {
                        if site.deferred.contains(&i)
                            || canon::project(&self.base.doc, &self.base.doc.decls[i..=i])
                                != self.canon_scratch.project(guard.doc, std::slice::from_ref(d))
                        {
                            return None;
                        }
                    } else {
                        extra.push(d.clone());
                        new_imports.push(label);
                    }
                }
                if dependencies != site.references {
                    return None;
                }
            }
            let changed_ir = validated(
                self.canon_scratch
                    .project(guard.doc, std::slice::from_ref(target)),
            )
            .ok()?;
            let (changed_ir_sha256, changed_bytes) = digest::canonical(&changed_ir).ok()?;
            let (delta, delta_ir_sha256, delta_bytes) = if extra.is_empty() {
                (changed_ir, changed_ir_sha256.clone(), changed_bytes)
            } else {
                extra.push(target.clone());
                let delta = validated(self.canon_scratch.project(guard.doc, &extra)).ok()?;
                let (sha, len) = digest::canonical(&delta).ok()?;
                (delta, sha, len)
            };
            drop(guard);
            let state = (site.image)(&mut self.storage).ok()?;
            let outcome = decls::replay(state, &self.base, &delta, &site.deferred, edit).ok()?;
            Some(DeltaCheck {
                rechecked: site.rechecked.clone(),
                reused_decls: self.base.decls.len() - site.deferred.len(),
                outcome,
                changed,
                changed_ir_sha256,
                delta_ir_sha256,
                delta_bytes,
                new_imports,
                kernel_check_ns: started.elapsed().as_nanos(),
            })
        }
    }

    pub fn seed_module_fast(
        module: &str,
        paths: &[&Path],
        budget: u32,
        config: CheckConfig,
        candidates: &[String],
    ) -> Result<(ModuleCheck, Option<FastResident>), OleanError> {
        let (report, base, _) =
            load_and_check(module, paths, ExportMode::Slice, budget, config, None)?;
        let resident = FastResident::new(base, &report, candidates, config);
        Ok((report, resident))
    }

    #[cfg(feature = "daemon-compat-435")]
    pub fn seed_official_435_fast(
        module: &str,
        paths: &[&Path],
        budget: u32,
        config: CheckConfig,
        candidates: &[String],
        worker_git: &str,
    ) -> Result<(ModuleCheck, Option<FastResident>, bool), OleanError> {
        let (report, base, extended) = load_and_check(
            module,
            paths,
            ExportMode::Slice,
            budget,
            config,
            Some(worker_git),
        )?;
        let resident = FastResident::new(base, &report, candidates, config);
        Ok((report, resident, extended))
    }
}
pub use fast_res::{seed_module_fast, FastPatch, FastResident};
#[cfg(feature = "daemon-compat-435")]
pub use fast_res::seed_official_435_fast;
mod resident;
#[cfg(feature = "daemon-compat-435")]
pub use resident::seed_official_435;
pub use resident::{seed_module, DeltaCheck, Resident};

#[rustfmt::skip]
#[path = "../../lamb-kernel-core/src/expr_ops.rs"]
mod expr_ops;
#[rustfmt::skip]
#[path = "../../lamb-kernel-core/src/level.rs"]
mod level;
#[cfg(test)]
#[rustfmt::skip]
#[path = "../../lamb-kernel-cli/src/prelude.rs"]
mod frozen_prelude;

include!(concat!(env!("OUT_DIR"), "/native.rs"));

/// Git identity embedded in official Lean 4.35.0 release artifacts.
pub const LEAN_435_GIT: &str = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc";

struct Loaded {
    official_435: bool,
    raw_pool: index::NamePool,
    levels: Vec<lamb_olean_adapter::LevelNode>,
    exprs: Vec<lamb_olean_adapter::ExprNode>,
    decls: Vec<lamb_olean_adapter::DeclNode>,
    modules_loaded: usize,
    lean_version: String,
    loaded_files: Vec<std::path::PathBuf>,
}

/// All fields needed to render a v1 olean --check report. lkir_bytes is
/// the exact byte count of the equivalent canonical encoding.
#[derive(Clone, Debug)]
pub struct ModuleCheck {
    pub ir_sha256: String,
    pub lkir_bytes: usize,
    pub decls_exported: usize,
    pub modules_loaded: usize,
    pub lean_version: String,
    pub outcome: CheckOutcome,
    pub used_axioms: Vec<String>,
    pub first_error_decl: Option<String>,
    pub mmap_export_ns: u128,
    pub kernel_check_ns: u128,
}

fn display_name(view: &ir::IrView<'_>, mut i: u32) -> String {
    let mut segments = Vec::new();
    while i != 0 {
        match view.name(i) {
            Some(ir::NameRef::Str { parent, seg }) => {
                segments.push(seg.to_owned());
                i = parent;
            }
            Some(ir::NameRef::Num { parent, num }) => {
                segments.push(num.to_string());
                i = parent;
            }
            _ => break,
        }
    }
    segments.reverse();
    segments.join(".")
}

fn primary_name(view: &ir::IrView<'_>, i: u32) -> Option<String> {
    use ir::DeclRef::*;
    let name = match view.decl(i)? {
        Axiom { name, .. } | Def { name, .. } | Thm { name, .. } | Opaque { name, .. } => name,
        Quot => return Some("Quot".into()),
        Induct { ind_type_start, .. } => view.ind_type(ind_type_start)?.name,
        MutualDef { mut_def_start, .. } => view.mut_def(mut_def_start)?.name,
    };
    Some(display_name(view, name))
}

fn validated(doc: IrDoc) -> Result<ir::IrView<'static>, OleanError> {
    ir::IrView::new(Cow::Owned(doc))
        .ok_or_else(|| OleanError::Format("invalid canonical IR graph".into()))
}

#[cfg(test)]
fn validated_export(doc: &IrDoc) -> Result<ir::IrView<'static>, OleanError> {
    let mut scratch = fast_res::CanonScratch::new();
    validated(scratch.project(doc, &doc.decls))
        .map_err(|invalid| ir_codec::canonicalize_doc(doc).err().unwrap_or(invalid))
}

fn validated_export_raw(
    raw_pool: &index::NamePool,
    levels: &[lamb_olean_adapter::LevelNode],
    exprs: &[lamb_olean_adapter::ExprNode],
    decls: &[lamb_olean_adapter::DeclNode],
) -> Result<ir::IrView<'static>, OleanError> {
    let mut scratch = fast_res::CanonScratch::new();
    validated(scratch.project_from_pool(raw_pool, levels, exprs, decls)).map_err(|invalid| {
        let doc = IrDoc {
            names: raw_pool.materialize_names(),
            levels: levels.to_vec(),
            exprs: exprs.to_vec(),
            decls: decls.to_vec(),
        };
        ir_codec::canonicalize_doc(&doc).err().unwrap_or(invalid)
    })
}

fn checked(
    view: &ir::IrView<'_>,
    arena: &mut [u32],
    config: CheckConfig,
    axioms: &mut [u32],
    extended: bool,
) -> CheckOutcome {
    // Match the v1 admission order, including the validation scratch budget.
    let budget = arena.len() as u32;
    if config.memo_pow2 > MAX_MEMO_POW2 {
        return CheckOutcome::error(
            ErrorKind::InvalidMemoPow2,
            None,
            budget,
            0,
            config.memo_pow2,
        );
    }
    if view.n_exprs() > budget {
        return CheckOutcome::error(ErrorKind::ArenaOom, None, budget, 0, config.memo_pow2);
    }
    if !prelude::valid_prelude(view) && !valid_extension(view, extended) {
        return CheckOutcome::error(
            ErrorKind::InvalidInduct,
            None,
            budget,
            view.n_exprs(),
            config.memo_pow2,
        );
    }
    let mut result = decls::check_ir_view(view, arena, config, axioms);
    result.arena_words_peak = result.arena_words_peak.max(view.n_exprs());
    result
}

fn valid_extension(view: &ir::IrView<'_>, enabled: bool) -> bool {
    #[cfg(feature = "daemon-compat-435")]
    {
        enabled && prelude435::valid_prelude(view)
    }
    #[cfg(not(feature = "daemon-compat-435"))]
    {
        let _ = (view, enabled);
        false
    }
}

fn load_and_check_with_jobs(
    module: &str,
    paths: &[&Path],
    mode: ExportMode,
    budget: u32,
    config: CheckConfig,
    official_worker_git: Option<&str>,
    jobs: Option<usize>,
    emit_ir_sha256: bool,
) -> Result<(ModuleCheck, ir::IrView<'static>, bool), OleanError> {
    let start = Instant::now();
    let Loaded {
        raw_pool,
        levels,
        exprs,
        decls,
        modules_loaded,
        lean_version,
        official_435,
        loaded_files: _,
    } = par_loader::export_module_parallel(module, paths, mode, jobs.unwrap_or(1))?;
    if let Some(git) = official_worker_git {
        if git != LEAN_435_GIT || !official_435 || !cfg!(feature = "daemon-compat-435") {
            return Err(OleanError::Format(
                "4.35.0 compatibility requires the pinned worker and every imported artifact"
                    .into(),
            ));
        }
    }
    let view = validated_export_raw(&raw_pool, &levels, &exprs, &decls)?;
    drop((raw_pool, levels, exprs, decls));
    let (ir_sha256, lkir_bytes) = if emit_ir_sha256 {
        digest::canonical(&view).map_err(|e| {
            ir_codec::pack_to_bin(&view.doc)
                .err()
                .unwrap_or_else(|| OleanError::Format(e.to_string()))
        })?
    } else {
        (String::new(), 0)
    };
    let mmap_export_ns = start.elapsed().as_nanos();
    let decls_exported = view.decls.len();
    let mut axioms = vec![0; decls_exported.max(1)];
    let start = Instant::now();
    let extended = official_worker_git.is_some() && !prelude::valid_prelude(&view);
    let outcome = jobs.and_then(|width| {
        lamb_kernel_fast::check_typed(&view, budget, config, &mut axioms, width)
    }).unwrap_or_else(|| checked(&view, &mut vec![0;budget as usize], config, &mut axioms, extended));
    let kernel_check_ns = start.elapsed().as_nanos();
    let first_error_decl = outcome
        .first_error_name_idx
        .filter(|&n| n != 0)
        .map(|n| display_name(&view, n))
        .or_else(|| {
            outcome
                .first_error_decl_idx
                .and_then(|i| primary_name(&view, i))
        });
    let used_axioms = axioms
        .into_iter()
        .take(outcome.used_axioms_count as usize)
        .filter(|&n| n != 0)
        .map(|n| display_name(&view, n))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    Ok((
        ModuleCheck {
            ir_sha256,
            lkir_bytes,
            decls_exported,
            modules_loaded,
            lean_version,
            outcome,
            used_axioms,
            first_error_decl,
            mmap_export_ns,
            kernel_check_ns,
        },
        view,
        extended,
    ))
}

// A resident complement uses the original scalar tables and preserves
// their whole-module counters in the seed report.
fn load_and_check(
    module: &str,
    paths: &[&Path],
    mode: ExportMode,
    budget: u32,
    config: CheckConfig,
    official_worker_git: Option<&str>,
) -> Result<(ModuleCheck, ir::IrView<'static>, bool), OleanError> {
    load_and_check_with_jobs(module,paths,mode,budget,config,official_worker_git,None,true)
}

/// Direct shared checking with the strict default prelude. Declines
/// replay the original scalar judgment on the same validated tables.
pub fn check_module_parallel(
    module: &str,
    paths: &[&Path],
    mode: ExportMode,
    budget: u32,
    config: CheckConfig,
    jobs: usize,
) -> Result<ModuleCheck, OleanError> {
    load_and_check_with_jobs(module,paths,mode,budget,config,None,Some(jobs),true).map(|(r,_,_)|r)
}

/// Direct shared checking with optional canonical IR SHA-256 skipping (`--no-hash`).
pub fn check_module_parallel_opts(
    module: &str,
    paths: &[&Path],
    mode: ExportMode,
    budget: u32,
    config: CheckConfig,
    jobs: usize,
    emit_ir_sha256: bool,
) -> Result<ModuleCheck, OleanError> {
    load_and_check_with_jobs(module,paths,mode,budget,config,None,Some(jobs),emit_ir_sha256).map(|(r,_,_)|r)
}

pub fn check_module(
    module: &str,
    paths: &[&Path],
    mode: ExportMode,
    budget: u32,
    config: CheckConfig,
) -> Result<ModuleCheck, OleanError> {
    load_and_check(module, paths, mode, budget, config, None).map(|(report, _, _)| report)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod fast_res_tests {
    use super::*;
    use lamb_olean_adapter::{DeclNode, ExprNode, LevelNode, NameNode};

    #[test]
    fn fast_project_matches_canon_project() {
        let doc = IrDoc {
            names: vec![
                NameNode::Anon,
                NameNode::Str { p: 0, s: "Nat".into() },
                NameNode::Str { p: 1, s: "add".into() },
                NameNode::Str { p: 0, s: "Nat".into() }, // duplicate!
                NameNode::Num { p: 3, n: 7 },
                NameNode::Str { p: 0, s: "u".into() },
            ],
            levels: vec![
                LevelNode::Zero,
                LevelNode::Param(5),
                LevelNode::Succ(0),
                LevelNode::Max(1, 2),
                LevelNode::IMax(2, 1),
                LevelNode::Succ(0), // duplicate!
            ],
            exprs: vec![
                ExprNode::Sort(3),
                ExprNode::BVar(0),
                ExprNode::Const { name: 2, ls: vec![5, 4] },
                ExprNode::Lam { name: 5, bi: ir::BinderInfo::Default, ty: 0, body: 1 },
                ExprNode::Lam { name: 1, bi: ir::BinderInfo::Default, ty: 0, body: 1 }, // alpha-eq!
                ExprNode::Forall { name: 2, bi: ir::BinderInfo::Implicit, ty: 0, body: 3 },
                ExprNode::Let { name: 5, non_dep: true, ty: 0, val: 2, body: 4 },
                ExprNode::App { fn_idx: 6, arg_idx: 5 },
                ExprNode::Proj { sname: 4, idx: 1, s: 7 },
                ExprNode::LitNat("42".into()),
                ExprNode::LitStr("hi".into()),
                ExprNode::App { fn_idx: 8, arg_idx: 9 },
                ExprNode::App { fn_idx: 11, arg_idx: 10 },
            ],
            decls: vec![
                DeclNode::Def {
                    name: 4,
                    lparams: vec![5],
                    ty: 0,
                    val: 12,
                    hints: ir::RedHints::Regular(3),
                    safety: ir::DeclSafety::Safe,
                },
            ],
        };
        let mut scratch = fast_res::CanonScratch::new();
        assert_eq!(
            scratch.project(&doc, &doc.decls),
            canon::project(&doc, &doc.decls)
        );
    }
}
