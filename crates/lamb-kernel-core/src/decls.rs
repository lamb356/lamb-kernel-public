//! Top-level Lean 4 declaration checker (`axiom`, `def`, `thm`, `opaque`, `quot`,
//! `induct` with strict positivity / universe / large-elim / nested & mutual recursors,
//! and `mutual_def`), 100% iterative, `#![no_std]`, zero-`alloc`, zero-recursion.

use crate::expr_ops;
use crate::ir::{BinderInfo, DeclRef, DeclSafety, ExprRef, IrView, LevelRef, NameRef};
use crate::level;
use crate::primitives::{
    CtorData, ExprView, InductData, RecData, CONST_INDUCT, QUOT_KIND_IND,
    QUOT_KIND_LIFT, QUOT_KIND_MK, QUOT_KIND_TYPE, SENTINEL,
};
use crate::vm::{format_prefixed_u64, KernelState};
use crate::{CheckConfig, CheckOutcome, ErrorKind, MAX_MEMO_POW2};

const MAX_AUX_NESTED: u32 = 64;
const MAX_MENTIONS_DEPTH: u32 = 512;

/// Entry point called by `check_ir_view_in_arena`.
pub fn check_ir_view(
    view: &IrView<'_>,
    arena_buf: &mut [u32],
    config: CheckConfig,
    out_used_axiom_name_ids: &mut [u32],
) -> CheckOutcome {
    let budget = if arena_buf.len() > (u32::MAX as usize) {
        u32::MAX
    } else {
        arena_buf.len() as u32
    };
    if config.memo_pow2 > MAX_MEMO_POW2 {
        return CheckOutcome::error(ErrorKind::InvalidMemoPow2, None, budget, 0, config.memo_pow2);
    }

    let mut ks = match KernelState::new(
        arena_buf,
        config,
        view.n_names(),
        view.n_levels(),
        view.n_exprs(),
        view.n_decls(),
    ) {
        Ok(k) => k,
        Err(e) => {
            return CheckOutcome::error(e, None, budget, 0, config.memo_pow2);
        }
    };

    if let Err(e) = ks.load_ir_view(view) {
        return ks.make_outcome(false, 0, Some(e), None, None, budget);
    }
    ks.perm_floor = ks.arena.pos();
    ks.exprs.freeze_perm(ks.perm_floor);

    let mut decls_checked = 0u32;
    let mut di = 0u32;
    while di < view.n_decls() {
        let Some(decl) = view.decl(di) else {
            return ks.make_outcome(
                false,
                decls_checked,
                Some(ErrorKind::MalformedIr),
                Some(di),
                None,
                budget,
            );
        };
        let err_name_idx = decl_ir_name_idx(view, &decl);
        match ks.add_decl(view, &decl, out_used_axiom_name_ids) {
            Ok(()) => {
                decls_checked += 1;
            }
            Err(e) => {
                return ks.make_outcome(
                    false,
                    decls_checked,
                    Some(e),
                    Some(di),
                    err_name_idx,
                    budget,
                );
            }
        }
        di += 1;
    }

    ks.make_outcome(true, decls_checked, None, None, None, budget)
}

fn decl_ir_name_idx(view: &IrView<'_>, decl: &DeclRef) -> Option<u32> {
    match *decl {
        DeclRef::Axiom { name, .. }
        | DeclRef::Def { name, .. }
        | DeclRef::Thm { name, .. }
        | DeclRef::Opaque { name, .. } => Some(name),
        DeclRef::Quot => None,
        DeclRef::Induct { ind_type_start, .. } => view.ind_type(ind_type_start).map(|it| it.name),
        DeclRef::MutualDef { mut_def_start, .. } => view.mut_def(mut_def_start).map(|md| md.name),
    }
}

impl<'a> KernelState<'a> {
    fn make_outcome(
        &self,
        accepted: bool,
        decls_checked: u32,
        error_kind: Option<ErrorKind>,
        first_error_decl_idx: Option<u32>,
        first_error_name_idx: Option<u32>,
        budget: u32,
    ) -> CheckOutcome {
        CheckOutcome {
            accepted,
            arena_words_budget: budget,
            arena_words_peak: self.arena.peak(),
            decls_checked,
            exprs_visited: self.exprs_visited,
            error_kind,
            ir_error: None,
            first_error_decl_idx,
            first_error_name_idx,
            has_sorry_ax: self.has_sorry_ax,
            memo_pow2: self.requested_memo_pow2,
            memo_hits: self.defeq_memo.hits,
            memo_misses: self.defeq_memo.misses,
            memo_evictions: self.defeq_memo.evictions,
            whnf_hits: self.whnf_memo.hits,
            whnf_misses: self.whnf_memo.misses,
            whnf_evictions: self.whnf_memo.evictions,
            infer_hits: self.infer_memo.hits,
            infer_misses: self.infer_memo.misses,
            infer_evictions: self.infer_memo.evictions,
            used_axioms_count: self.used_axioms_count,
        }
    }

    // -----------------------------------------------------------------------
    // Load validated IrView names & levels eagerly; resolve exprs lazily on demand
    // -----------------------------------------------------------------------

    #[cold]
    #[inline(never)]
    fn load_ir_view(&mut self, view: &IrView<'_>) -> Result<(), ErrorKind> {
        let n_names = view.n_names();
        let n_levels = view.n_levels();
        let n_exprs = view.n_exprs();

        let nmap_off = self.arena.alloc_scratch(n_names)?;
        let lmap_off = self.arena.alloc_scratch(n_levels)?;
        let emap_off = self.arena.alloc_scratch_filled(n_exprs, SENTINEL)?;

        // Names
        let mut i = 0u32;
        while i < n_names {
            let nr = view.name(i).ok_or(ErrorKind::MalformedIr)?;
            let nid = match nr {
                NameRef::Anon => self.pool.anon_id(),
                NameRef::Str { parent, seg } => {
                    let p_id = self.arena.get(nmap_off + parent)?;
                    self.pool.intern_name_str(&mut self.arena, p_id, seg)?
                }
                NameRef::Num { parent, num } => {
                    let p_id = self.arena.get(nmap_off + parent)?;
                    self.pool.intern_name_num(&mut self.arena, p_id, num)?
                }
            };
            self.arena.set(nmap_off + i, nid)?;
            i += 1;
        }

        // Levels
        let mut li = 0u32;
        while li < n_levels {
            let lr = view.level(li).ok_or(ErrorKind::MalformedIr)?;
            let lid = match lr {
                LevelRef::Zero => self.levels.lvl_zero(),
                LevelRef::Succ(a) => {
                    let a_id = self.arena.get(lmap_off + a)?;
                    self.levels.mk_succ(&mut self.arena, a_id)?
                }
                LevelRef::Max(a, b) => {
                    let a_id = self.arena.get(lmap_off + a)?;
                    let b_id = self.arena.get(lmap_off + b)?;
                    self.levels.mk_max_raw(&mut self.arena, a_id, b_id, false)?
                }
                LevelRef::IMax(a, b) => {
                    let a_id = self.arena.get(lmap_off + a)?;
                    let b_id = self.arena.get(lmap_off + b)?;
                    self.levels.mk_imax_raw(&mut self.arena, a_id, b_id, false)?
                }
                LevelRef::Param(n) => {
                    let n_id = self.arena.get(nmap_off + n)?;
                    self.levels.mk_param(&mut self.arena, n_id)?
                }
            };
            self.arena.set(lmap_off + li, lid)?;
            li += 1;
        }

        self.nmap_off = nmap_off;
        self.lmap_off = lmap_off;
        self.emap_off = emap_off;
        self.emap_len = n_exprs;

        // Pre-intern ONLY the permanent declaration surface (all `ty`, plus `Def`/`MutualDef`
        // unfoldable bodies and `Induct` ctor types). `Thm` and `Opaque` proof bodies (~85-90%
        // of large proof files!) remain lazy and live STRICTLY above `perm_floor`, so ephemeral
        // reclaim sweeps them in bulk without ever pinning proof garbage!
        let mut di = 0u32;
        while di < view.n_decls() {
            let Some(decl) = view.decl(di) else {
                return Err(ErrorKind::MalformedIr);
            };
            match decl {
                DeclRef::Axiom { ty, .. }
                | DeclRef::Thm { ty, .. }
                | DeclRef::Opaque { ty, .. } => {
                    let _ = self.resolve_ir_expr(view, ty)?;
                }
                DeclRef::Def { ty, val, .. } => {
                    let _ = self.resolve_ir_expr(view, ty)?;
                    let _ = self.resolve_ir_expr(view, val)?;
                }
                DeclRef::Quot => {}
                DeclRef::Induct {
                    ind_type_start,
                    ind_type_len,
                    ..
                } => {
                    let mut ii = 0u32;
                    while ii < ind_type_len {
                        let it = view
                            .ind_type(ind_type_start + ii)
                            .ok_or(ErrorKind::MalformedIr)?;
                        let _ = self.resolve_ir_expr(view, it.ty)?;
                        let mut ci = 0u32;
                        while ci < it.ctor_len {
                            let c = view
                                .ind_ctor(it.ctor_start + ci)
                                .ok_or(ErrorKind::MalformedIr)?;
                            let _ = self.resolve_ir_expr(view, c.ty)?;
                            ci += 1;
                        }
                        ii += 1;
                    }
                }
                DeclRef::MutualDef {
                    mut_def_start,
                    mut_def_len,
                } => {
                    let mut mi = 0u32;
                    while mi < mut_def_len {
                        let md = view
                            .mut_def(mut_def_start + mi)
                            .ok_or(ErrorKind::MalformedIr)?;
                        let _ = self.resolve_ir_expr(view, md.ty)?;
                        let _ = self.resolve_ir_expr(view, md.val)?;
                        mi += 1;
                    }
                }
            }
            di += 1;
        }
        Ok(())
    }

    /// Iteratively intern IR expr `ir_idx` (and any unresolved descendants) into `HashConsExpr`,
    /// memoized in `emap_off[0..emap_len]`. Zero Rust recursion!
    fn resolve_ir_expr(&mut self, view: &IrView<'_>, ir_idx: u32) -> Result<u32, ErrorKind> {
        if ir_idx >= self.emap_len || ir_idx >= (1u32 << 31) {
            return Err(ErrorKind::MalformedIr);
        }
        let emap_off = self.emap_off;
        let cached = self.arena.get(emap_off + ir_idx)?;
        if cached != SENTINEL {
            return Ok(cached);
        }
        let nmap_off = self.nmap_off;
        let lmap_off = self.lmap_off;
        let base_sp = self.stack.len();
        let res = (|| -> Result<u32, ErrorKind> {
            self.stack.push(&mut self.arena, ir_idx << 1)?;
            while self.stack.len() > base_sp {
                let w = self.stack.pop(&self.arena)?;
                let ei = w >> 1;
                let done = (w & 1) != 0;
                if self.arena.get(emap_off + ei)? != SENTINEL {
                    continue;
                }
                let er = view.expr(ei).ok_or(ErrorKind::MalformedIr)?;
                let eid = match er {
                    ExprRef::BVar(idx) => self.exprs.mk_bvar(&mut self.arena, idx)?,
                    ExprRef::Sort(l) => {
                        let lid = self.arena.get(lmap_off + l)?;
                        self.exprs.mk_sort(&mut self.arena, &self.levels, lid)?
                    }
                    ExprRef::Const {
                        name,
                        levels_start,
                        levels_len,
                    } => {
                        let nid = self.arena.get(nmap_off + name)?;
                        if levels_len == 0 {
                            self.exprs
                                .mk_const(&mut self.arena, &self.levels, nid, &[])?
                        } else {
                            let m2 = self.arena.mark();
                            let ce = (|| -> Result<u32, ErrorKind> {
                                let ls_tmp = self.arena.alloc_scratch(levels_len)?;
                                let mut k = 0u32;
                                for l_ir in view.level_list_iter(levels_start, levels_len) {
                                    let lid = self.arena.get(lmap_off + l_ir)?;
                                    self.arena.set(ls_tmp + k, lid)?;
                                    k += 1;
                                }
                                self.exprs.mk_const_from_arena_slice(
                                    &mut self.arena,
                                    &self.levels,
                                    nid,
                                    ls_tmp,
                                    levels_len,
                                )
                            })();
                            self.arena.reset(m2);
                            ce?
                        }
                    }
                    ExprRef::LitNat(s) => {
                        let sid = self.pool.intern_str(&mut self.arena, s)?;
                        self.exprs.mk_lit_nat_sid(&mut self.arena, sid)?
                    }
                    ExprRef::LitStr(s) => {
                        let sid = self.pool.intern_str(&mut self.arena, s)?;
                        self.exprs.mk_lit_str_sid(&mut self.arena, sid)?
                    }
                    ExprRef::App { fn_expr, arg_expr } => {
                        let f = self.arena.get(emap_off + fn_expr)?;
                        let a = self.arena.get(emap_off + arg_expr)?;
                        if !done && (f == SENTINEL || a == SENTINEL) {
                            self.stack.push(&mut self.arena, (ei << 1) | 1)?;
                            if a == SENTINEL {
                                self.stack.push(&mut self.arena, arg_expr << 1)?;
                            }
                            if f == SENTINEL {
                                self.stack.push(&mut self.arena, fn_expr << 1)?;
                            }
                            continue;
                        }
                        self.exprs.mk_app(&mut self.arena, f, a)?
                    }
                    ExprRef::Lam { name, bi, ty, body } => {
                        let t = self.arena.get(emap_off + ty)?;
                        let b = self.arena.get(emap_off + body)?;
                        if !done && (t == SENTINEL || b == SENTINEL) {
                            self.stack.push(&mut self.arena, (ei << 1) | 1)?;
                            if b == SENTINEL {
                                self.stack.push(&mut self.arena, body << 1)?;
                            }
                            if t == SENTINEL {
                                self.stack.push(&mut self.arena, ty << 1)?;
                            }
                            continue;
                        }
                        let n = self.arena.get(nmap_off + name)?;
                        self.exprs.mk_lam(&mut self.arena, n, bi.as_u32(), t, b)?
                    }
                    ExprRef::Forall { name, bi, ty, body } => {
                        let t = self.arena.get(emap_off + ty)?;
                        let b = self.arena.get(emap_off + body)?;
                        if !done && (t == SENTINEL || b == SENTINEL) {
                            self.stack.push(&mut self.arena, (ei << 1) | 1)?;
                            if b == SENTINEL {
                                self.stack.push(&mut self.arena, body << 1)?;
                            }
                            if t == SENTINEL {
                                self.stack.push(&mut self.arena, ty << 1)?;
                            }
                            continue;
                        }
                        let n = self.arena.get(nmap_off + name)?;
                        self.exprs.mk_forall(&mut self.arena, n, bi.as_u32(), t, b)?
                    }
                    ExprRef::Let {
                        name,
                        non_dep,
                        ty,
                        val,
                        body,
                    } => {
                        let t = self.arena.get(emap_off + ty)?;
                        let v = self.arena.get(emap_off + val)?;
                        let b = self.arena.get(emap_off + body)?;
                        if !done && (t == SENTINEL || v == SENTINEL || b == SENTINEL) {
                            self.stack.push(&mut self.arena, (ei << 1) | 1)?;
                            if b == SENTINEL {
                                self.stack.push(&mut self.arena, body << 1)?;
                            }
                            if v == SENTINEL {
                                self.stack.push(&mut self.arena, val << 1)?;
                            }
                            if t == SENTINEL {
                                self.stack.push(&mut self.arena, ty << 1)?;
                            }
                            continue;
                        }
                        let n = self.arena.get(nmap_off + name)?;
                        self.exprs.mk_let(&mut self.arena, n, non_dep, t, v, b)?
                    }
                    ExprRef::Proj {
                        type_name,
                        field_idx,
                        struct_expr,
                    } => {
                        let s = self.arena.get(emap_off + struct_expr)?;
                        if !done && s == SENTINEL {
                            self.stack.push(&mut self.arena, (ei << 1) | 1)?;
                            self.stack.push(&mut self.arena, struct_expr << 1)?;
                            continue;
                        }
                        let sn = self.arena.get(nmap_off + type_name)?;
                        self.exprs.mk_proj(&mut self.arena, sn, field_idx, s)?
                    }
                };
                self.arena.set(emap_off + ei, eid)?;
            }
            self.arena.get(emap_off + ir_idx)
        })();
        self.stack.truncate(base_sp);
        res
    }

    // -----------------------------------------------------------------------
    // Shared validation helpers
    // -----------------------------------------------------------------------

    fn check_safety_fast(
        &mut self,
        root: u32,
        forbid_partial: bool,
        allow_self_off: u32,
        allow_self_len: u32,
    ) -> Result<(), ErrorKind> {
        if !self.any_unsafe_declared && (!forbid_partial || !self.any_partial_declared) {
            return Ok(());
        }
        expr_ops::check_safety_refs(
            &mut self.arena,
            &self.exprs,
            &self.env,
            &mut self.stack,
                &mut self.dag_scratch,
            root,
            forbid_partial,
            allow_self_off,
            allow_self_len,
        )
    }

    fn check_not_declared(&self, name: u32) -> Result<(), ErrorKind> {
        if self.env.contains(&self.arena, name)? {
            return Err(ErrorKind::AlreadyDeclared);
        }
        Ok(())
    }

    fn alloc_and_check_lparams_perm(
        &mut self,
        view: &IrView<'_>,
        start: u32,
        len: u32,
        nmap_off: u32,
    ) -> Result<u32, ErrorKind> {
        if len == 0 {
            return Ok(0);
        }
        let off = self.env.alloc_meta(&mut self.arena, len)?;
        let mut i = 0u32;
        for ni in view.name_list_iter(start, len) {
            let nm = self.arena.get(nmap_off + ni)?;
            let mut j = 0u32;
            while j < i {
                if self.arena.get(off + j)? == nm {
                    return Err(ErrorKind::DuplicateLevelParam);
                }
                j += 1;
            }
            self.arena.set(off + i, nm)?;
            i += 1;
        }
        Ok(off)
    }

    fn slice_contains(&self, off: u32, len: u32, needle: u32) -> Result<bool, ErrorKind> {
        let mut i = 0u32;
        while i < len {
            if self.arena.get(off + i)? == needle {
                return Ok(true);
            }
            i += 1;
        }
        Ok(false)
    }

    pub(crate) fn level_slices_eq(
        &mut self,
        off1: u32,
        len1: u32,
        off2: u32,
        len2: u32,
    ) -> Result<bool, ErrorKind> {
        if len1 != len2 {
            return Ok(false);
        }
        let mut i = 0u32;
        while i < len1 {
            let a = self.arena.get(off1 + i)?;
            let b = self.arena.get(off2 + i)?;
            if !level::level_eq(&mut self.arena, &mut self.levels, &mut self.stack, a, b)? {
                return Ok(false);
            }
            i += 1;
        }
        Ok(true)
    }

    // -----------------------------------------------------------------------
    // Top-level declaration dispatcher
    // -----------------------------------------------------------------------

    fn add_decl(
        &mut self,
        view: &IrView<'_>,
        decl: &DeclRef,
        out_used_axiom_name_ids: &mut [u32],
    ) -> Result<(), ErrorKind> {
        let nmap_off = self.nmap_off;
        match *decl {
            DeclRef::Axiom {
                name,
                lparams_start,
                lparams_len,
                ty,
                is_unsafe,
            } => {
                let nm = self.arena.get(nmap_off + name)?;
                self.check_not_declared(nm)?;
                let ty_e = self.resolve_ir_expr(view, ty)?;
                let lp_off =
                    self.alloc_and_check_lparams_perm(view, lparams_start, lparams_len, nmap_off)?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    ty_e,
                    lp_off,
                    lparams_len,
                )?;
                if !is_unsafe {
                    self.check_safety_fast(ty_e, true, 0, 0)?;
                }
                let _ = self.ensure_sort(ty_e)?;
                self.env
                    .insert_axiom(&mut self.arena, nm, lp_off, lparams_len, ty_e, is_unsafe)?;
                self.maybe_reclaim_ephemeral(false)?;
                if is_unsafe {
                    self.any_unsafe_declared = true;
                }
                if self.pool.is_sorry_ax(&self.arena, nm)? {
                    self.has_sorry_ax = true;
                }
                if let Some(slot) = out_used_axiom_name_ids.get_mut(self.used_axioms_count as usize) {
                    *slot = name;
                }
                self.used_axioms_count = self.used_axioms_count.saturating_add(1);
                Ok(())
            }

            DeclRef::Def {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
                hints,
                safety,
            } => {
                let nm = self.arena.get(nmap_off + name)?;
                self.check_not_declared(nm)?;
                let ty_e = self.resolve_ir_expr(view, ty)?;
                let val_e = self.resolve_ir_expr(view, val)?;
                let lp_off =
                    self.alloc_and_check_lparams_perm(view, lparams_start, lparams_len, nmap_off)?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    ty_e,
                    lp_off,
                    lparams_len,
                )?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    val_e,
                    lp_off,
                    lparams_len,
                )?;
                if safety != DeclSafety::Unsafe {
                    self.check_safety_fast(ty_e, true, 0, 0)?;
                    self.check_safety_fast(val_e, true, 0, 0)?;
                }
                let _ = self.ensure_sort(ty_e)?;

                if safety == DeclSafety::Unsafe {
                    self.env.insert_placeholder_axiom(
                        &mut self.arena,
                        nm,
                        lp_off,
                        lparams_len,
                        ty_e,
                        true,
                    )?;
                    self.enter_placeholder_epoch()?;
                }

                let check_res = (|| -> Result<(), ErrorKind> {
                    let val_ty = self.infer_type(val_e)?;
                    if !self.is_def_eq(val_ty, ty_e)? {
                        return Err(ErrorKind::DeclTypeMismatch);
                    }
                    Ok(())
                })();
                if safety == DeclSafety::Unsafe {
                    self.exit_placeholder_epoch();
                }
                check_res?;

                self.env.insert_def(
                    &mut self.arena,
                    nm,
                    lp_off,
                    lparams_len,
                    ty_e,
                    val_e,
                    hints,
                    safety,
                )?;
                self.maybe_reclaim_ephemeral(false)?;
                if safety == DeclSafety::Unsafe {
                    self.any_unsafe_declared = true;
                } else if safety == DeclSafety::Partial {
                    self.any_partial_declared = true;
                }
                Ok(())
            }

            DeclRef::Thm {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let nm = self.arena.get(nmap_off + name)?;
                self.check_not_declared(nm)?;
                // `ty_e` is already pinned below `perm_floor`; `val_e` (proof body) is lazily
                // resolved above `perm_floor` and cleanly reclaimed in bulk!
                let ty_e = self.resolve_ir_expr(view, ty)?;
                let val_e = self.resolve_ir_expr(view, val)?;
                let lp_off =
                    self.alloc_and_check_lparams_perm(view, lparams_start, lparams_len, nmap_off)?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    ty_e,
                    lp_off,
                    lparams_len,
                )?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    val_e,
                    lp_off,
                    lparams_len,
                )?;
                self.check_safety_fast(ty_e, true, 0, 0)?;
                self.check_safety_fast(val_e, true, 0, 0)?;
                let ty_sort = self.ensure_sort(ty_e)?;
                if !self.levels.is_zero(&self.arena, ty_sort)? {
                    return Err(ErrorKind::ThmTypeIsNotProp);
                }
                let val_ty = self.infer_type(val_e)?;
                if !self.is_def_eq(val_ty, ty_e)? {
                    return Err(ErrorKind::DeclTypeMismatch);
                }
                self.env
                    .insert_thm(&mut self.arena, nm, lp_off, lparams_len, ty_e, 0)?;
                self.maybe_reclaim_ephemeral(false)?;
                Ok(())
            }

            DeclRef::Opaque {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
                is_unsafe,
            } => {
                let nm = self.arena.get(nmap_off + name)?;
                self.check_not_declared(nm)?;
                let ty_e = self.resolve_ir_expr(view, ty)?;
                let val_e = self.resolve_ir_expr(view, val)?;
                let lp_off =
                    self.alloc_and_check_lparams_perm(view, lparams_start, lparams_len, nmap_off)?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    ty_e,
                    lp_off,
                    lparams_len,
                )?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    val_e,
                    lp_off,
                    lparams_len,
                )?;
                if !is_unsafe {
                    self.check_safety_fast(ty_e, true, 0, 0)?;
                    self.check_safety_fast(val_e, true, 0, 0)?;
                }
                let _ = self.ensure_sort(ty_e)?;
                let val_ty = self.infer_type(val_e)?;
                if !self.is_def_eq(val_ty, ty_e)? {
                    return Err(ErrorKind::DeclTypeMismatch);
                }
                self.env.insert_opaque(
                    &mut self.arena,
                    nm,
                    lp_off,
                    lparams_len,
                    ty_e,
                    0,
                    is_unsafe,
                )?;
                self.maybe_reclaim_ephemeral(false)?;
                if is_unsafe {
                    self.any_unsafe_declared = true;
                }
                Ok(())
            }

            DeclRef::Quot => {
                self.maybe_reclaim_ephemeral(true)?;
                self.add_quot()?;
                self.perm_floor = self.perm_floor.max(self.arena.pos());
                Ok(())
            }

            DeclRef::Induct {
                lparams_start,
                lparams_len,
                num_params,
                ind_type_start,
                ind_type_len,
                is_unsafe,
            } => {
                self.maybe_reclaim_ephemeral(true)?;
                let lp_off =
                    self.alloc_and_check_lparams_perm(view, lparams_start, lparams_len, nmap_off)?;
                self.add_induct(
                    view,
                    lp_off,
                    lparams_len,
                    num_params,
                    ind_type_start,
                    ind_type_len,
                    is_unsafe,
                    nmap_off,
                )?;
                self.perm_floor = self.perm_floor.max(self.arena.pos());
                Ok(())
            }

            DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            } => self.add_mutual_def(view, mut_def_start, mut_def_len, nmap_off),
        }
    }

    // -----------------------------------------------------------------------
    // Quot declaration
    // -----------------------------------------------------------------------

    #[cold]
    #[inline(never)]
    fn add_quot(&mut self) -> Result<(), ErrorKind> {
        if self.quot_initialized {
            return Ok(());
        }
        let Some(eq_entry) = self.env.lookup(&self.arena, self.nm_eq)? else {
            return Err(ErrorKind::UnknownConstant);
        };
        let eq_hdr = self.env.read_header(&self.arena, eq_entry)?;
        if eq_hdr.lparams_len != 1 {
            return Err(ErrorKind::InvalidQuot);
        }
        let u_p = self.arena.get(eq_hdr.lparams_off)?;
        let lu = self.levels.mk_param(&mut self.arena, u_p)?;
        let sort_u = self.exprs.mk_sort(&mut self.arena, &self.levels, lu)?;
        let z = self.levels.lvl_zero();
        let prop = self.exprs.mk_sort(&mut self.arena, &self.levels, z)?;
        let b0 = self.exprs.mk_bvar(&mut self.arena, 0)?;
        let b1 = self.exprs.mk_bvar(&mut self.arena, 1)?;
        let anon = self.pool.anon_id();
        let f1 = self.exprs.mk_forall(&mut self.arena, anon, 0, b1, prop)?;
        let f2 = self.exprs.mk_forall(&mut self.arena, anon, 0, b0, f1)?;
        let expected_eq_ty = self
            .exprs
            .mk_forall(&mut self.arena, anon, BinderInfo::Implicit.as_u32(), sort_u, f2)?;
        if !self.is_def_eq(eq_hdr.ty, expected_eq_ty)? {
            return Err(ErrorKind::InvalidQuot);
        }

        self.check_not_declared(self.nm_quot)?;
        self.check_not_declared(self.nm_quot_mk)?;
        self.check_not_declared(self.nm_quot_lift)?;
        self.check_not_declared(self.nm_quot_ind)?;

        let u_name = self.pool.intern_path(&mut self.arena, &["u"])?;
        let v_name = self.pool.intern_path(&mut self.arena, &["v"])?;
        let lu = self.levels.mk_param(&mut self.arena, u_name)?;
        let lv = self.levels.mk_param(&mut self.arena, v_name)?;
        let sort_u = self.exprs.mk_sort(&mut self.arena, &self.levels, lu)?;
        let sort_v = self.exprs.mk_sort(&mut self.arena, &self.levels, lv)?;

        let (f_a, e_a) = self.fresh_fvar()?;
        let r_ty1 = self.exprs.mk_forall(&mut self.arena, anon, 0, e_a, prop)?;
        let r_ty = self.exprs.mk_forall(&mut self.arena, anon, 0, e_a, r_ty1)?;
        let (f_r, e_r) = self.fresh_fvar()?;

        // Quot.{u} : {α : Sort u} -> (α -> α -> Prop) -> Sort u
        let quot_ty = {
            let b = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                sort_u,
                f_r,
            )?;
            let t = self.exprs.mk_forall(&mut self.arena, anon, 0, r_ty, b)?;
            let b2 = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                t,
                f_a,
            )?;
            self.exprs.mk_forall(&mut self.arena, anon, 1, sort_u, b2)?
        };

        let quot_c = self
            .exprs
            .mk_const(&mut self.arena, &self.levels, self.nm_quot, &[lu])?;
        let quot_a_r = self
            .exprs
            .mk_apps_slice(&mut self.arena, quot_c, &[e_a, e_r])?;

        // Quot.mk.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> α -> Quot.{u} α r
        let quot_mk_ty = {
            let t1 = self.exprs.mk_forall(&mut self.arena, anon, 0, e_a, quot_a_r)?;
            let b1 = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                t1,
                f_r,
            )?;
            let t2 = self.exprs.mk_forall(&mut self.arena, anon, 0, r_ty, b1)?;
            let b2 = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                t2,
                f_a,
            )?;
            self.exprs.mk_forall(&mut self.arena, anon, 1, sort_u, b2)?
        };

        // Quot.lift.{u, v}
        let quot_lift_ty = {
            let (f_b, e_b) = self.fresh_fvar()?;
            let f_ty = self.exprs.mk_forall(&mut self.arena, anon, 0, e_a, e_b)?;
            let (f_f, e_f) = self.fresh_fvar()?;
            let (f_x, e_x) = self.fresh_fvar()?;
            let (f_y, e_y) = self.fresh_fvar()?;
            let r_xy = self
                .exprs
                .mk_apps_slice(&mut self.arena, e_r, &[e_x, e_y])?;
            let fx = self.exprs.mk_app(&mut self.arena, e_f, e_x)?;
            let fy = self.exprs.mk_app(&mut self.arena, e_f, e_y)?;
            let eq_c = self
                .exprs
                .mk_const(&mut self.arena, &self.levels, self.nm_eq, &[lv])?;
            let eq_fx_fy = self
                .exprs
                .mk_apps_slice(&mut self.arena, eq_c, &[e_b, fx, fy])?;
            let h_body = self.exprs.mk_forall(&mut self.arena, anon, 0, r_xy, eq_fx_fy)?;
            let h_body = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                h_body,
                f_y,
            )?;
            let h_body = self.exprs.mk_forall(&mut self.arena, anon, 0, e_a, h_body)?;
            let h_body = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                h_body,
                f_x,
            )?;
            let h_ty = self.exprs.mk_forall(&mut self.arena, anon, 0, e_a, h_body)?;

            let tail = self.exprs.mk_forall(&mut self.arena, anon, 0, quot_a_r, e_b)?;
            let tail = self.exprs.mk_forall(&mut self.arena, anon, 0, h_ty, tail)?;
            let tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                tail,
                f_f,
            )?;
            let tail = self.exprs.mk_forall(&mut self.arena, anon, 0, f_ty, tail)?;
            let tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                tail,
                f_b,
            )?;
            let tail = self.exprs.mk_forall(&mut self.arena, anon, 1, sort_v, tail)?;
            let tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                tail,
                f_r,
            )?;
            let tail = self.exprs.mk_forall(&mut self.arena, anon, 1, r_ty, tail)?;
            let tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                tail,
                f_a,
            )?;
            self.exprs.mk_forall(&mut self.arena, anon, 1, sort_u, tail)?
        };

        // Quot.ind.{u}
        let quot_ind_ty = {
            let beta_ty = self.exprs.mk_forall(&mut self.arena, anon, 0, quot_a_r, prop)?;
            let (f_beta, e_beta) = self.fresh_fvar()?;
            let (f_x, e_x) = self.fresh_fvar()?;
            let qmk = self
                .exprs
                .mk_const(&mut self.arena, &self.levels, self.nm_quot_mk, &[lu])?;
            let qmk_x = self
                .exprs
                .mk_apps_slice(&mut self.arena, qmk, &[e_a, e_r, e_x])?;
            let bx = self.exprs.mk_app(&mut self.arena, e_beta, qmk_x)?;
            let h_ty = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                bx,
                f_x,
            )?;
            let h_ty = self.exprs.mk_forall(&mut self.arena, anon, 0, e_a, h_ty)?;

            let (f_q, e_q) = self.fresh_fvar()?;
            let bq = self.exprs.mk_app(&mut self.arena, e_beta, e_q)?;
            let q_tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                bq,
                f_q,
            )?;
            let q_tail = self
                .exprs
                .mk_forall(&mut self.arena, anon, 0, quot_a_r, q_tail)?;
            let tail = self.exprs.mk_forall(&mut self.arena, anon, 0, h_ty, q_tail)?;
            let tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                tail,
                f_beta,
            )?;
            let tail = self.exprs.mk_forall(&mut self.arena, anon, 1, beta_ty, tail)?;
            let tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                tail,
                f_r,
            )?;
            let tail = self.exprs.mk_forall(&mut self.arena, anon, 1, r_ty, tail)?;
            let tail = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                tail,
                f_a,
            )?;
            self.exprs.mk_forall(&mut self.arena, anon, 1, sort_u, tail)?
        };

        let lp_u = self.arena.alloc_perm_slice(&[u_name])?;
        let lp_uv = self.arena.alloc_perm_slice(&[u_name, v_name])?;
        self.env
            .insert_quot(&mut self.arena, self.nm_quot, lp_u, 1, quot_ty, QUOT_KIND_TYPE)?;
        self.env.insert_quot(
            &mut self.arena,
            self.nm_quot_mk,
            lp_u,
            1,
            quot_mk_ty,
            QUOT_KIND_MK,
        )?;
        self.env.insert_quot(
            &mut self.arena,
            self.nm_quot_lift,
            lp_uv,
            2,
            quot_lift_ty,
            QUOT_KIND_LIFT,
        )?;
        self.env.insert_quot(
            &mut self.arena,
            self.nm_quot_ind,
            lp_u,
            1,
            quot_ind_ty,
            QUOT_KIND_IND,
        )?;
        self.quot_initialized = true;
        Ok(())
    }

    // -----------------------------------------------------------------------
    // MutualDef declaration
    // -----------------------------------------------------------------------

    #[cold]
    #[inline(never)]
    fn add_mutual_def(
        &mut self,
        view: &IrView<'_>,
        start: u32,
        len: u32,
        nmap_off: u32,
    ) -> Result<(), ErrorKind> {
        let mark = self.arena.mark();
        let res = (|| -> Result<(), ErrorKind> {
            // 8 words per item: [nm, lp_off, lp_len, ty_e, val_e, hint_kind, hint_height, safety]
            let items_words = len.checked_mul(8).ok_or(ErrorKind::ArenaOom)?;
            let items_off = self.arena.alloc_scratch(items_words)?;
            let names_off = self.arena.alloc_scratch(len)?;
            let mut block_safety: Option<DeclSafety> = None;

            // Pass 1: validate names, safety homogeneity, lparams
            let mut i = 0u32;
            while i < len {
                let md = view.mut_def(start + i).ok_or(ErrorKind::MalformedIr)?;
                let nm = self.arena.get(nmap_off + md.name)?;
                if md.safety == DeclSafety::Safe {
                    return Err(ErrorKind::Other);
                }
                if let Some(bs) = block_safety {
                    if bs != md.safety {
                        return Err(ErrorKind::Other);
                    }
                } else {
                    block_safety = Some(md.safety);
                }
                if self.slice_contains(names_off, i, nm)? {
                    return Err(ErrorKind::AlreadyDeclared);
                }
                self.check_not_declared(nm)?;
                self.arena.set(names_off + i, nm)?;

                let lp_off = self.alloc_and_check_lparams_perm(
                    view,
                    md.lparams_start,
                    md.lparams_len,
                    nmap_off,
                )?;
                let ty_e = self.resolve_ir_expr(view, md.ty)?;
                let val_e = self.resolve_ir_expr(view, md.val)?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    ty_e,
                    lp_off,
                    md.lparams_len,
                )?;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    val_e,
                    lp_off,
                    md.lparams_len,
                )?;

                let base = items_off + i * 8;
                self.arena.write_arr(
                    base,
                    &[
                        nm,
                        lp_off,
                        md.lparams_len,
                        ty_e,
                        val_e,
                        md.hints.kind_u32(),
                        md.hints.height_u32(),
                        md.safety.as_u32(),
                    ],
                )?;
                i += 1;
            }

            // Pass 2: safety refs (for partial blocks) and ensure_sort(ty_e) BEFORE placeholders
            let is_partial = block_safety == Some(DeclSafety::Partial);
            i = 0;
            while i < len {
                let base = items_off + i * 8;
                let ty_e = self.arena.get(base + 3)?;
                let val_e = self.arena.get(base + 4)?;
                if is_partial {
                    self.check_safety_fast(ty_e, false, names_off, len)?;
                    self.check_safety_fast(val_e, false, names_off, len)?;
                }
                let _ = self.ensure_sort(ty_e)?;
                i += 1;
            }
            self.maybe_reclaim_ephemeral(false)?;

            // Pass 3: insert Axiom placeholders + enter isolated placeholder epoch
            i = 0;
            while i < len {
                let base = items_off + i * 8;
                let nm = self.arena.get(base)?;
                let lp_off = self.arena.get(base + 1)?;
                let lp_len = self.arena.get(base + 2)?;
                let ty_e = self.arena.get(base + 3)?;
                let safety = self.arena.get(base + 7)?;
                self.env.insert_placeholder_axiom(
                    &mut self.arena,
                    nm,
                    lp_off,
                    lp_len,
                    ty_e,
                    safety == DeclSafety::Unsafe.as_u32(),
                )?;
                i += 1;
            }
            self.enter_placeholder_epoch()?;

            // Pass 4: check all bodies against declared types
            let bodies_res = (|| -> Result<(), ErrorKind> {
                let mut bi = 0u32;
                while bi < len {
                    let base = items_off + bi * 8;
                    let ty_e = self.arena.get(base + 3)?;
                    let val_e = self.arena.get(base + 4)?;
                    let vty = self.infer_type(val_e)?;
                    if !self.is_def_eq(vty, ty_e)? {
                        return Err(ErrorKind::DeclTypeMismatch);
                    }
                    self.maybe_reclaim_ephemeral(false)?;
                    bi += 1;
                }
                Ok(())
            })();
            self.exit_placeholder_epoch();
            bodies_res?;
            self.maybe_reclaim_ephemeral(false)?;

            // Pass 5: commit real Def entries (monotonic epoch 0 preserved!)
            i = 0;
            while i < len {
                let base = items_off + i * 8;
                let nm = self.arena.get(base)?;
                let lp_off = self.arena.get(base + 1)?;
                let lp_len = self.arena.get(base + 2)?;
                let ty_e = self.arena.get(base + 3)?;
                let val_e = self.arena.get(base + 4)?;
                let hk = self.arena.get(base + 5)?;
                let hh = self.arena.get(base + 6)?;
                let sf = self.arena.get(base + 7)?;
                let hints = crate::ir::RedHints::from_parts(hk, hh).ok_or(ErrorKind::MalformedIr)?;
                let safety = DeclSafety::from_u32(sf).ok_or(ErrorKind::MalformedIr)?;
                self.env
                    .insert_def(&mut self.arena, nm, lp_off, lp_len, ty_e, val_e, hints, safety)?;
                if safety == DeclSafety::Unsafe {
                    self.any_unsafe_declared = true;
                } else if safety == DeclSafety::Partial {
                    self.any_partial_declared = true;
                }
                i += 1;
            }
            Ok(())
        })();
        self.arena.reset(mark);
        res
    }

    // -----------------------------------------------------------------------
    // Iterative `expr_mentions_any_const` (WHNF-unfolding positivity helper)
    // -----------------------------------------------------------------------

    #[cold]
    #[inline(never)]
    fn expr_mentions_any_const(
        &mut self,
        root: u32,
        targets_off: u32,
        targets_len: u32,
    ) -> Result<bool, ErrorKind> {
        if !expr_ops::syntactically_contains_any_const(
            &mut self.arena,
            &self.exprs,
            &mut self.stack,
                &mut self.dag_scratch,
            root,
            targets_off,
            targets_len,
        )? {
            return Ok(false);
        }

        const M_VISIT: u32 = 1;
        const M_BINDER_BODY: u32 = 2;
        const M_POP_LCTX: u32 = 3;

        let base_sp = self.stack.len();
        let res = (|| -> Result<bool, ErrorKind> {
            self.stack.push_arr(&mut self.arena, &[root, 0, M_VISIT])?;
            while self.stack.len() > base_sp {
                let tag = self.stack.pop(&self.arena)?;
                match tag {
                    M_POP_LCTX => {
                        let saved = self.stack.pop(&self.arena)?;
                        self.lctx.pop_to(&mut self.arena, saved)?;
                    }
                    M_BINDER_BODY => {
                        let f = self.stack.pop_arr::<3>(&self.arena)?;
                        let [ty, body, depth] = f;
                        let saved = self.lctx.len();
                        let (fid, fexpr) = self.fresh_fvar()?;
                        self.lctx.push(&mut self.arena, fid, ty, SENTINEL)?;
                        let b = expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                &mut self.dag_scratch,
                            body,
                            fexpr,
                        )?;
                        self.stack.push_arr(&mut self.arena, &[saved, M_POP_LCTX])?;
                        self.stack.push_arr(&mut self.arena, &[b, depth, M_VISIT])?;
                    }
                    M_VISIT => {
                        let f = self.stack.pop_arr::<2>(&self.arena)?;
                        let [cur, depth] = f;
                        if !expr_ops::syntactically_contains_any_const(
                            &mut self.arena,
                            &self.exprs,
                            &mut self.stack,
                &mut self.dag_scratch,
                            cur,
                            targets_off,
                            targets_len,
                        )? {
                            continue;
                        }
                        if depth > MAX_MENTIONS_DEPTH {
                            return Err(ErrorKind::StackOverflow);
                        }
                        let w = self.whnf(cur)?;
                        if !expr_ops::syntactically_contains_any_const(
                            &mut self.arena,
                            &self.exprs,
                            &mut self.stack,
                &mut self.dag_scratch,
                            w,
                            targets_off,
                            targets_len,
                        )? {
                            continue;
                        }
                        match self.exprs.view(&self.arena, w)? {
                            ExprView::Const { name, .. } => {
                                if self.slice_contains(targets_off, targets_len, name)? {
                                    return Ok(true);
                                }
                            }
                            ExprView::App { fn_id, arg_id } => {
                                self.stack
                                    .push_arr(&mut self.arena, &[arg_id, depth + 1, M_VISIT])?;
                                self.stack
                                    .push_arr(&mut self.arena, &[fn_id, depth + 1, M_VISIT])?;
                            }
                            ExprView::Lam { ty, body, .. } | ExprView::Forall { ty, body, .. } => {
                                self.stack.push_arr(
                                    &mut self.arena,
                                    &[ty, body, depth + 1, M_BINDER_BODY],
                                )?;
                                self.stack
                                    .push_arr(&mut self.arena, &[ty, depth + 1, M_VISIT])?;
                            }
                            ExprView::Let { ty, val, body, .. } => {
                                let b = expr_ops::instantiate1(
                                    &mut self.arena,
                                    &mut self.exprs,
                                    &mut self.stack,
                &mut self.dag_scratch,
                                    body,
                                    val,
                                )?;
                                self.stack
                                    .push_arr(&mut self.arena, &[b, depth + 1, M_VISIT])?;
                                self.stack
                                    .push_arr(&mut self.arena, &[val, depth + 1, M_VISIT])?;
                                self.stack
                                    .push_arr(&mut self.arena, &[ty, depth + 1, M_VISIT])?;
                            }
                            ExprView::Proj { s, .. } => {
                                self.stack
                                    .push_arr(&mut self.arena, &[s, depth + 1, M_VISIT])?;
                            }
                            _ => {}
                        }
                    }
                    _ => return Err(ErrorKind::StackOverflow),
                }
            }
            Ok(false)
        })();

        // Unwind any remaining M_POP_LCTX frames cleanly
        while self.stack.len() > base_sp {
            let tag = self.stack.pop(&self.arena)?;
            match tag {
                M_POP_LCTX => {
                    let saved = self.stack.pop(&self.arena)?;
                    let _ = self.lctx.pop_to(&mut self.arena, saved);
                }
                M_BINDER_BODY => {
                    let _ = self.stack.pop_arr::<3>(&self.arena);
                }
                M_VISIT => {
                    let _ = self.stack.pop_arr::<2>(&self.arena);
                }
                _ => {
                    self.stack.truncate(base_sp);
                    break;
                }
            }
        }
        res
    }

    // -----------------------------------------------------------------------
    // Helper: linked-list-on-scratch -> contiguous 5-word binder array
    // -----------------------------------------------------------------------

    /// Materialize a reverse-linked list of 6-word binder nodes `[name, bi, ty, fid, fexpr, prev]`
    /// into a contiguous `count * 5` scratch slice `[name, bi, ty, fid, fexpr]`.
    fn materialize_binders(
        &mut self,
        head: u32,
        count: u32,
    ) -> Result<u32, ErrorKind> {
        if count == 0 {
            return Ok(0);
        }
        let words = count.checked_mul(5).ok_or(ErrorKind::ArenaOom)?;
        let out_off = self.arena.alloc_scratch(words)?;
        let mut cur = head;
        let mut idx = count;
        while idx > 0 {
            idx -= 1;
            let dst = out_off + idx * 5;
            self.arena.set(dst, self.arena.get(cur)?)?;
            self.arena.set(dst + 1, self.arena.get(cur + 1)?)?;
            self.arena.set(dst + 2, self.arena.get(cur + 2)?)?;
            self.arena.set(dst + 3, self.arena.get(cur + 3)?)?;
            self.arena.set(dst + 4, self.arena.get(cur + 4)?)?;
            cur = self.arena.get(cur + 5)?;
        }
        Ok(out_off)
    }

    /// Materialize a reverse-linked list of 7-word RecField nodes
    /// `[field_idx, binders_off, binders_len, target_ind_idx, target_indices_off, target_indices_len, prev]`
    /// into a contiguous `count * 6` scratch slice.
    fn materialize_rec_fields(&mut self, head: u32, count: u32) -> Result<u32, ErrorKind> {
        if count == 0 {
            return Ok(0);
        }
        let words = count.checked_mul(6).ok_or(ErrorKind::ArenaOom)?;
        let out_off = self.arena.alloc_scratch(words)?;
        let mut cur = head;
        let mut idx = count;
        while idx > 0 {
            idx -= 1;
            let dst = out_off + idx * 6;
            let mut k = 0u32;
            while k < 6 {
                self.arena.set(dst + k, self.arena.get(cur + k)?)?;
                k += 1;
            }
            cur = self.arena.get(cur + 6)?;
        }
        Ok(out_off)
    }

    // -----------------------------------------------------------------------
    // Inductive declaration, strict positivity, universe check, large elim, recursor
    // -----------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn add_induct(
        &mut self,
        view: &IrView<'_>,
        lparams_off: u32,
        lparams_len: u32,
        num_params: u32,
        ind_type_start: u32,
        ind_type_len: u32,
        is_unsafe: bool,
        nmap_off: u32,
    ) -> Result<(), ErrorKind> {
        let outer_mark = self.arena.mark();
        let outer_lctx = self.lctx.len();
        let res = self.add_induct_inner(
            view,
            lparams_off,
            lparams_len,
            num_params,
            ind_type_start,
            ind_type_len,
            is_unsafe,
            nmap_off,
        );
        self.exit_placeholder_epoch();
        let _ = self.lctx.pop_to(&mut self.arena, outer_lctx);
        self.arena.reset(outer_mark);
        res
    }

    #[allow(clippy::too_many_arguments)]
    #[cold]
    #[inline(never)]
    fn add_induct_inner(
        &mut self,
        view: &IrView<'_>,
        lparams_off: u32,
        lparams_len: u32,
        num_params: u32,
        ind_type_start: u32,
        ind_type_len: u32,
        is_unsafe: bool,
        nmap_off: u32,
    ) -> Result<(), ErrorKind> {
        // Count total raw constructors to size block_names cleanly
        let mut total_raw_ctors = 0u32;
        let mut i = 0u32;
        while i < ind_type_len {
            let it = view
                .ind_type(ind_type_start + i)
                .ok_or(ErrorKind::MalformedIr)?;
            total_raw_ctors = total_raw_ctors
                .checked_add(it.ctor_len)
                .ok_or(ErrorKind::ArenaOom)?;
            i += 1;
        }
        let max_block_names = ind_type_len
            .checked_mul(2)
            .and_then(|v| v.checked_add(total_raw_ctors))
            .ok_or(ErrorKind::ArenaOom)?;
        let block_names_off = self.arena.alloc_scratch(max_block_names)?;
        let mut block_names_len = 0u32;

        // all_names permanent slice (shared by all InductInfo entries in this block)
        let all_names_perm = self.arena.alloc_perm(ind_type_len)?;

        // raw_inds: [name, ty, ctor_start, ctor_len] (4 words each)
        let raw_inds_off = self
            .arena
            .alloc_scratch(ind_type_len.checked_mul(4).ok_or(ErrorKind::ArenaOom)?)?;

        i = 0;
        while i < ind_type_len {
            let it = view
                .ind_type(ind_type_start + i)
                .ok_or(ErrorKind::MalformedIr)?;
            let iname = self.arena.get(nmap_off + it.name)?;
            let ity = self.resolve_ir_expr(view, it.ty)?;
            self.check_not_declared(iname)?;
            if self.slice_contains(block_names_off, block_names_len, iname)? {
                return Err(ErrorKind::AlreadyDeclared);
            }
            self.arena.set(block_names_off + block_names_len, iname)?;
            block_names_len += 1;
            self.arena.set(all_names_perm + i, iname)?;

            expr_ops::check_expr_level_params(
                &mut self.arena,
                &self.levels,
                &self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                ity,
                lparams_off,
                lparams_len,
            )?;
            if !is_unsafe {
                self.check_safety_fast(ity, true, 0, 0)?;
            }

            let rec_name = self.pool.intern_name_str(&mut self.arena, iname, "rec")?;
            self.check_not_declared(rec_name)?;
            if self.slice_contains(block_names_off, block_names_len, rec_name)? {
                return Err(ErrorKind::AlreadyDeclared);
            }
            self.arena.set(block_names_off + block_names_len, rec_name)?;
            block_names_len += 1;

            let mut ci = 0u32;
            while ci < it.ctor_len {
                let c = view
                    .ind_ctor(it.ctor_start + ci)
                    .ok_or(ErrorKind::MalformedIr)?;
                let cname = self.arena.get(nmap_off + c.name)?;
                let cty = self.resolve_ir_expr(view, c.ty)?;
                self.check_not_declared(cname)?;
                if self.slice_contains(block_names_off, block_names_len, cname)? {
                    return Err(ErrorKind::AlreadyDeclared);
                }
                self.arena.set(block_names_off + block_names_len, cname)?;
                block_names_len += 1;
                expr_ops::check_expr_level_params(
                    &mut self.arena,
                    &self.levels,
                    &self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    cty,
                    lparams_off,
                    lparams_len,
                )?;
                if !is_unsafe {
                    self.check_safety_fast(cty, true, 0, 0)?;
                }
                ci += 1;
            }

            let base = raw_inds_off + i * 4;
            self.arena.set(base, iname)?;
            self.arena.set(base + 1, ity)?;
            self.arena.set(base + 2, it.ctor_start)?;
            self.arena.set(base + 3, it.ctor_len)?;
            i += 1;
        }

        // Step 1: Validate every I_k.ty, peel num_params & indices, check universe agreement
        // param_binders: num_params * 5 words: [name, bi, ty, fid, fexpr]
        let param_binders_off = if num_params == 0 {
            0
        } else {
            self.arena
                .alloc_scratch(num_params.checked_mul(5).ok_or(ErrorKind::ArenaOom)?)?
        };
        let param_fexprs_off = if num_params == 0 {
            0
        } else {
            self.arena.alloc_scratch(num_params)?
        };
        // parsed_inds: ind_type_len * 6 words: [name, ty, idx_off, idx_len, sort_level, is_prop]
        let parsed_inds_off = self
            .arena
            .alloc_scratch(ind_type_len.checked_mul(6).ok_or(ErrorKind::ArenaOom)?)?;

        let mut shared_u: Option<u32> = None;
        let mut k_idx = 0u32;
        while k_idx < ind_type_len {
            let iname = self.arena.get(raw_inds_off + k_idx * 4)?;
            let ity = self.arena.get(raw_inds_off + k_idx * 4 + 1)?;
            let _ = self.ensure_sort(ity)?;

            let saved_lctx = self.lctx.len();
            let mut cur = ity;
            let mut p_idx = 0u32;
            while p_idx < num_params {
                cur = self.whnf(cur)?;
                let ExprView::Forall { name, bi, ty, body } = self.exprs.view(&self.arena, cur)?
                else {
                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                    return Err(ErrorKind::InvalidInduct);
                };
                if k_idx == 0 {
                    let (fid, fexpr) = self.fresh_fvar()?;
                    self.lctx.push(&mut self.arena, fid, ty, SENTINEL)?;
                    let pb = param_binders_off + p_idx * 5;
                    self.arena.set(pb, name)?;
                    self.arena.set(pb + 1, bi)?;
                    self.arena.set(pb + 2, ty)?;
                    self.arena.set(pb + 3, fid)?;
                    self.arena.set(pb + 4, fexpr)?;
                    self.arena.set(param_fexprs_off + p_idx, fexpr)?;
                    cur = expr_ops::instantiate1(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        body,
                        fexpr,
                    )?;
                } else {
                    let pb = param_binders_off + p_idx * 5;
                    let expected_dom = self.arena.get(pb + 2)?;
                    let fid = self.arena.get(pb + 3)?;
                    let fexpr = self.arena.get(pb + 4)?;
                    if !self.is_def_eq(ty, expected_dom)? {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                    self.lctx.push(&mut self.arena, fid, expected_dom, SENTINEL)?;
                    cur = expr_ops::instantiate1(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        body,
                        fexpr,
                    )?;
                }
                p_idx += 1;
            }

            // Peel indices until Sort
            let mut idx_list_head = SENTINEL;
            let mut idx_count = 0u32;
            let sort_level = loop {
                cur = self.whnf(cur)?;
                match self.exprs.view(&self.arena, cur)? {
                    ExprView::Forall { name, bi, ty, body } => {
                        let (fid, fexpr) = self.fresh_fvar()?;
                        self.lctx.push(&mut self.arena, fid, ty, SENTINEL)?;
                        let node = self.arena.alloc_scratch(6)?;
                        self.arena.set(node, name)?;
                        self.arena.set(node + 1, bi)?;
                        self.arena.set(node + 2, ty)?;
                        self.arena.set(node + 3, fid)?;
                        self.arena.set(node + 4, fexpr)?;
                        self.arena.set(node + 5, idx_list_head)?;
                        idx_list_head = node;
                        idx_count += 1;
                        cur = expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                &mut self.dag_scratch,
                            body,
                            fexpr,
                        )?;
                    }
                    ExprView::Sort(l) => {
                        break level::normalize(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            l,
                        )?;
                    }
                    _ => {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                }
            };
            self.lctx.pop_to(&mut self.arena, saved_lctx)?;

            if let Some(u0) = shared_u {
                if !level::level_eq(
                    &mut self.arena,
                    &mut self.levels,
                    &mut self.stack,
                    sort_level,
                    u0,
                )? {
                    return Err(ErrorKind::InvalidInduct);
                }
            } else {
                shared_u = Some(sort_level);
            }

            let idx_off = self.materialize_binders(idx_list_head, idx_count)?;
            let is_prop = u32::from(self.levels.is_zero(&self.arena, sort_level)?);
            let pb = parsed_inds_off + k_idx * 6;
            self.arena.set(pb, iname)?;
            self.arena.set(pb + 1, ity)?;
            self.arena.set(pb + 2, idx_off)?;
            self.arena.set(pb + 3, idx_count)?;
            self.arena.set(pb + 4, sort_level)?;
            self.arena.set(pb + 5, is_prop)?;
            k_idx += 1;
        }

        let ind_u = shared_u.ok_or(ErrorKind::InvalidInduct)?;
        let ind_is_prop = self.levels.is_zero(&self.arena, ind_u)?;

        // Build lparam_levels scratch slice: Level::Param(p) for p in lparams
        let lparam_levels_off = if lparams_len == 0 {
            0
        } else {
            let off = self.arena.alloc_scratch(lparams_len)?;
            let mut j = 0u32;
            while j < lparams_len {
                let p = self.arena.get(lparams_off + j)?;
                let lp = self.levels.mk_param(&mut self.arena, p)?;
                self.arena.set(off + j, lp)?;
                j += 1;
            }
            off
        };

        // Step 2: Insert temporary Axiom placeholders for I_k + bump env_epoch
        let mut j = 0u32;
        while j < ind_type_len {
            let iname = self.arena.get(parsed_inds_off + j * 6)?;
            let ity = self.arena.get(parsed_inds_off + j * 6 + 1)?;
            self.env.insert_placeholder_axiom(
                &mut self.arena,
                iname,
                lparams_off,
                lparams_len,
                ity,
                is_unsafe,
            )?;
            j += 1;
        }
        self.enter_placeholder_epoch()?;

        // Step 3: Check constructors, strict positivity, universe bounds, and collect nested aux types
        // aux_nested table on scratch: MAX_AUX_NESTED * 7 words:
        // [outer_ind_name, ls_off, ls_len, outer_params_off, outer_params_len, idx_binders_off, idx_binders_len]
        let aux_off = self.arena.alloc_scratch(MAX_AUX_NESTED * 7)?;
        let mut aux_len = 0u32;

        // Linked list of ParsedCtor nodes (11 words each):
        // [ind_idx_and_flags, name, ty, fields_off, fields_len, rec_off, rec_len, ret_idx_off, ret_idx_len, local_ctor_idx, prev]
        const CTOR_FLAG_NON_PROP_NON_IDX: u32 = 1 << 31;
        let mut ctors_head = SENTINEL;
        let mut ctors_count = 0u32;
        let mut any_recursive = false;

        let mut ind_idx = 0u32;
        while ind_idx < ind_type_len {
            let expected_ind_name = self.arena.get(parsed_inds_off + ind_idx * 6)?;
            let expected_num_indices = self.arena.get(parsed_inds_off + ind_idx * 6 + 3)?;
            let ctor_start = self.arena.get(raw_inds_off + ind_idx * 4 + 2)?;
            let ctor_len = self.arena.get(raw_inds_off + ind_idx * 4 + 3)?;

            let mut ci = 0u32;
            while ci < ctor_len {
                let c_ref = view
                    .ind_ctor(ctor_start + ci)
                    .ok_or(ErrorKind::MalformedIr)?;
                let cname = self.arena.get(nmap_off + c_ref.name)?;
                let cty = self.resolve_ir_expr(view, c_ref.ty)?;
                let _ = self.ensure_sort(cty)?;

                let saved_lctx = self.lctx.len();
                let mut cur = cty;
                // Peel num_params
                let mut p_idx = 0u32;
                while p_idx < num_params {
                    cur = self.whnf(cur)?;
                    let ExprView::Forall { ty: dom, body, .. } =
                        self.exprs.view(&self.arena, cur)?
                    else {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    };
                    let pb = param_binders_off + p_idx * 5;
                    let expected_dom = self.arena.get(pb + 2)?;
                    let fid = self.arena.get(pb + 3)?;
                    let fexpr = self.arena.get(pb + 4)?;
                    if !self.is_def_eq(dom, expected_dom)? {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                    self.lctx.push(&mut self.arena, fid, expected_dom, SENTINEL)?;
                    cur = expr_ops::instantiate1(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        body,
                        fexpr,
                    )?;
                    p_idx += 1;
                }

                // Peel constructor fields
                let mut fields_head = SENTINEL;
                let mut fields_count = 0u32;
                let mut rec_head = SENTINEL;
                let mut rec_count = 0u32;
                let ret_type = loop {
                    cur = self.whnf(cur)?;
                    match self.exprs.view(&self.arena, cur)? {
                        ExprView::Forall { name, bi, ty, body } => {
                            // Universe check for non-Prop inductives
                            if !ind_is_prop {
                                let field_sort = self.ensure_sort(ty)?;
                                if !level::level_leq(
                                    &mut self.arena,
                                    &mut self.levels,
                                    &mut self.stack,
                                    field_sort,
                                    ind_u,
                                )? {
                                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                                    return Err(ErrorKind::InvalidInduct);
                                }
                            }

                            // Strict positivity & recursion check
                            let maybe_rec = self.check_field_positivity(
                                ty,
                                all_names_perm,
                                ind_type_len,
                                lparam_levels_off,
                                lparams_len,
                                param_fexprs_off,
                                num_params,
                                ind_u,
                                is_unsafe,
                                aux_off,
                                &mut aux_len,
                            )?;
                            if let Some((b_off, b_len, target_idx, tidx_off, tidx_len)) = maybe_rec
                            {
                                any_recursive = true;
                                let rnode = self.arena.alloc_scratch(7)?;
                                self.arena.set(rnode, fields_count)?;
                                self.arena.set(rnode + 1, b_off)?;
                                self.arena.set(rnode + 2, b_len)?;
                                self.arena.set(rnode + 3, target_idx)?;
                                self.arena.set(rnode + 4, tidx_off)?;
                                self.arena.set(rnode + 5, tidx_len)?;
                                self.arena.set(rnode + 6, rec_head)?;
                                rec_head = rnode;
                                rec_count += 1;
                            }

                            let (fid, fexpr) = self.fresh_fvar()?;
                            self.lctx.push(&mut self.arena, fid, ty, SENTINEL)?;
                            let fnode = self.arena.alloc_scratch(6)?;
                            self.arena.set(fnode, name)?;
                            self.arena.set(fnode + 1, bi)?;
                            self.arena.set(fnode + 2, ty)?;
                            self.arena.set(fnode + 3, fid)?;
                            self.arena.set(fnode + 4, fexpr)?;
                            self.arena.set(fnode + 5, fields_head)?;
                            fields_head = fnode;
                            fields_count += 1;
                            cur = expr_ops::instantiate1(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                &mut self.dag_scratch,
                                body,
                                fexpr,
                            )?;
                        }
                        _ => break cur,
                    }
                };

                // Verify return type is `I_k.{lparams} param_fexprs... ret_indices...`
                let (rhead, rargs_off, rargs_len) =
                    expr_ops::collect_app_spine(&mut self.arena, &self.exprs, ret_type)?;
                let ret_ok = match self.exprs.view(&self.arena, rhead)? {
                    ExprView::Const {
                        name,
                        ls_off,
                        ls_len,
                    } if name == expected_ind_name => {
                        self.level_slices_eq(ls_off, ls_len, lparam_levels_off, lparams_len)?
                    }
                    _ => false,
                };
                if !ret_ok || rargs_len != num_params + expected_num_indices {
                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                    return Err(ErrorKind::InvalidInduct);
                }
                let mut pi = 0u32;
                while pi < num_params {
                    let ra = self.arena.get(rargs_off + pi)?;
                    let pf = self.arena.get(param_fexprs_off + pi)?;
                    if !self.is_def_eq(ra, pf)? {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                    pi += 1;
                }
                let ret_indices_off = rargs_off + num_params;
                let ret_indices_len = expected_num_indices;
                let mut ri = 0u32;
                while ri < ret_indices_len {
                    let ridx_e = self.arena.get(ret_indices_off + ri)?;
                    if self.expr_mentions_any_const(ridx_e, all_names_perm, ind_type_len)? {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                    ri += 1;
                }

                let fields_off = self.materialize_binders(fields_head, fields_count)?;
                let rec_off = self.materialize_rec_fields(rec_head, rec_count)?;

                // Check large-elim field condition while lctx still has params & fields!
                // Stock Lean 4 requires exact direct FVar equality `rie == fexpr` in return
                // indices (not `contains_fvar`, which would allow `constT b` to spoof Prop->Type elim!).
                let mut non_prop_non_idx = false;
                if ind_is_prop {
                    let mut fi = 0u32;
                    while fi < fields_count {
                        let fty = self.arena.get(fields_off + fi * 5 + 2)?;
                        let fexpr = self.arena.get(fields_off + fi * 5 + 4)?;
                        if !self.is_prop(fty)? {
                            let mut in_ret = false;
                            let mut rj = 0u32;
                            while rj < ret_indices_len {
                                let rie = self.arena.get(ret_indices_off + rj)?;
                                if rie == fexpr {
                                    in_ret = true;
                                    break;
                                }
                                rj += 1;
                            }
                            if !in_ret {
                                non_prop_non_idx = true;
                            }
                        }
                        fi += 1;
                    }
                }

                self.lctx.pop_to(&mut self.arena, saved_lctx)?;

                let cnode = self.arena.alloc_scratch(11)?;
                let idx_flag = ind_idx
                    | if non_prop_non_idx {
                        CTOR_FLAG_NON_PROP_NON_IDX
                    } else {
                        0
                    };
                self.arena.set(cnode, idx_flag)?;
                self.arena.set(cnode + 1, cname)?;
                self.arena.set(cnode + 2, cty)?;
                self.arena.set(cnode + 3, fields_off)?;
                self.arena.set(cnode + 4, fields_count)?;
                self.arena.set(cnode + 5, rec_off)?;
                self.arena.set(cnode + 6, rec_count)?;
                self.arena.set(cnode + 7, ret_indices_off)?;
                self.arena.set(cnode + 8, ret_indices_len)?;
                self.arena.set(cnode + 9, ci)?;
                self.arena.set(cnode + 10, ctors_head)?;
                ctors_head = cnode;
                ctors_count += 1;

                ci += 1;
            }
            ind_idx += 1;
        }

        // Step 4: Expand auxiliary nested inductive types into additional constructors
        let orig_ind_count = ind_type_len;
        let mut aux_i = 0u32;
        while aux_i < aux_len {
            let aux_ind_idx = orig_ind_count + aux_i;
            let ab = aux_off + aux_i * 7;
            let outer_ind_name = self.arena.get(ab)?;
            let aux_ls_off = self.arena.get(ab + 1)?;
            let aux_ls_len = self.arena.get(ab + 2)?;
            let outer_params_off = self.arena.get(ab + 3)?;
            let outer_params_len = self.arena.get(ab + 4)?;

            let Some(outer_entry) = self.env.lookup(&self.arena, outer_ind_name)? else {
                aux_i += 1;
                continue;
            };
            let outer_ind = self.env.read_induct(&self.arena, outer_entry)?;

            let saved_lctx = self.lctx.len();
            let mut pi = 0u32;
            while pi < num_params {
                let pb = param_binders_off + pi * 5;
                let pty = self.arena.get(pb + 2)?;
                let pfid = self.arena.get(pb + 3)?;
                self.lctx.push(&mut self.arena, pfid, pty, SENTINEL)?;
                pi += 1;
            }

            let mut oci = 0u32;
            while oci < outer_ind.ctors_len {
                let outer_cname = self.arena.get(outer_ind.ctors_off + oci)?;
                let Some(oc_entry) = self.env.lookup(&self.arena, outer_cname)? else {
                    oci += 1;
                    continue;
                };
                let outer_ctor = self.env.read_ctor(&self.arena, oc_entry)?;
                let mut cur = expr_ops::subst_expr_levels(
                    &mut self.arena,
                    &mut self.levels,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    outer_ctor.ty,
                    outer_ctor.lparams_off,
                    outer_ctor.lparams_len,
                    aux_ls_off,
                    aux_ls_len,
                )?;
                let mut op_i = 0u32;
                while op_i < outer_params_len {
                    cur = self.whnf(cur)?;
                    if let ExprView::Forall { body, .. } = self.exprs.view(&self.arena, cur)? {
                        let op = self.arena.get(outer_params_off + op_i)?;
                        cur = expr_ops::instantiate1(
                            &mut self.arena,
                            &mut self.exprs,
                            &mut self.stack,
                &mut self.dag_scratch,
                            body,
                            op,
                        )?;
                    }
                    op_i += 1;
                }

                let inner_lctx = self.lctx.len();
                let mut fields_head = SENTINEL;
                let mut fields_count = 0u32;
                let mut rec_head = SENTINEL;
                let mut rec_count = 0u32;
                let ret_ty = loop {
                    cur = self.whnf(cur)?;
                    match self.exprs.view(&self.arena, cur)? {
                        ExprView::Forall { name, bi, ty, body } => {
                            let maybe_rec = self.check_field_positivity(
                                ty,
                                all_names_perm,
                                ind_type_len,
                                lparam_levels_off,
                                lparams_len,
                                param_fexprs_off,
                                num_params,
                                ind_u,
                                is_unsafe,
                                aux_off,
                                &mut aux_len,
                            )?;
                            if let Some((b_off, b_len, target_idx, tidx_off, tidx_len)) = maybe_rec
                            {
                                any_recursive = true;
                                let rnode = self.arena.alloc_scratch(7)?;
                                self.arena.set(rnode, fields_count)?;
                                self.arena.set(rnode + 1, b_off)?;
                                self.arena.set(rnode + 2, b_len)?;
                                self.arena.set(rnode + 3, target_idx)?;
                                self.arena.set(rnode + 4, tidx_off)?;
                                self.arena.set(rnode + 5, tidx_len)?;
                                self.arena.set(rnode + 6, rec_head)?;
                                rec_head = rnode;
                                rec_count += 1;
                            }
                            let (fid, fexpr) = self.fresh_fvar()?;
                            self.lctx.push(&mut self.arena, fid, ty, SENTINEL)?;
                            let fnode = self.arena.alloc_scratch(6)?;
                            self.arena.set(fnode, name)?;
                            self.arena.set(fnode + 1, bi)?;
                            self.arena.set(fnode + 2, ty)?;
                            self.arena.set(fnode + 3, fid)?;
                            self.arena.set(fnode + 4, fexpr)?;
                            self.arena.set(fnode + 5, fields_head)?;
                            fields_head = fnode;
                            fields_count += 1;
                            cur = expr_ops::instantiate1(
                                &mut self.arena,
                                &mut self.exprs,
                                &mut self.stack,
                &mut self.dag_scratch,
                                body,
                                fexpr,
                            )?;
                        }
                        _ => break cur,
                    }
                };
                self.lctx.pop_to(&mut self.arena, inner_lctx)?;

                let (_, rargs_off, rargs_len) =
                    expr_ops::collect_app_spine(&mut self.arena, &self.exprs, ret_ty)?;
                let (ret_indices_off, ret_indices_len) = if rargs_len >= outer_params_len {
                    (rargs_off + outer_params_len, rargs_len - outer_params_len)
                } else {
                    (0, 0)
                };
                let fields_off = self.materialize_binders(fields_head, fields_count)?;
                let rec_off = self.materialize_rec_fields(rec_head, rec_count)?;

                let cnode = self.arena.alloc_scratch(11)?;
                self.arena
                    .set(cnode, aux_ind_idx | CTOR_FLAG_NON_PROP_NON_IDX)?;
                self.arena.set(cnode + 1, outer_cname)?;
                self.arena.set(cnode + 2, outer_ctor.ty)?;
                self.arena.set(cnode + 3, fields_off)?;
                self.arena.set(cnode + 4, fields_count)?;
                self.arena.set(cnode + 5, rec_off)?;
                self.arena.set(cnode + 6, rec_count)?;
                self.arena.set(cnode + 7, ret_indices_off)?;
                self.arena.set(cnode + 8, ret_indices_len)?;
                self.arena.set(cnode + 9, oci)?;
                self.arena.set(cnode + 10, ctors_head)?;
                ctors_head = cnode;
                ctors_count += 1;

                oci += 1;
            }

            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
            aux_i += 1;
        }

        // Materialize all_ctors into contiguous scratch array (10 words each)
        let all_ctors_off = if ctors_count == 0 {
            0
        } else {
            let off = self
                .arena
                .alloc_scratch(ctors_count.checked_mul(10).ok_or(ErrorKind::ArenaOom)?)?;
            let mut cur = ctors_head;
            let mut idx = ctors_count;
            while idx > 0 {
                idx -= 1;
                let dst = off + idx * 10;
                let mut k = 0u32;
                while k < 10 {
                    self.arena.set(dst + k, self.arena.get(cur + k)?)?;
                    k += 1;
                }
                cur = self.arena.get(cur + 10)?;
            }
            off
        };

        let total_motives = orig_ind_count + aux_len;
        let total_minors = ctors_count;

        // Large elimination & K-target classification
        let elim_to_any_sort = if !ind_is_prop {
            true
        } else if total_motives == 1 {
            if total_minors == 0 {
                true
            } else if total_minors == 1 {
                (self.arena.get(all_ctors_off)? & CTOR_FLAG_NON_PROP_NON_IDX) == 0
            } else {
                false
            }
        } else {
            false
        };

        let is_k_target = ind_is_prop
            && total_motives == 1
            && total_minors == 1
            && self.arena.get(all_ctors_off + 4)? == 0;

        // Recursor universe params & motive sort
        let (rec_lparams_perm, rec_lparams_len, motive_sort_lvl) = if elim_to_any_sort {
            let mut u_motive_nm = self.pool.intern_path(&mut self.arena, &["u_1"])?;
            let mut suffix = 1u64;
            let mut buf = [0u8; 32];
            while self.slice_contains(lparams_off, lparams_len, u_motive_nm)? {
                suffix += 1;
                let n = format_prefixed_u64(b"u_", suffix, &mut buf);
                let seg = buf.get(..n).ok_or(ErrorKind::Other)?;
                let anon = self.pool.anon_id();
                u_motive_nm = self.pool.intern_name_bytes(&mut self.arena, anon, seg)?;
            }
            let rlen = lparams_len.checked_add(1).ok_or(ErrorKind::ArenaOom)?;
            let rperm = self.arena.alloc_perm(rlen)?;
            self.arena.set(rperm, u_motive_nm)?;
            if lparams_len > 0 {
                self.arena
                    .copy_within_words(lparams_off, rperm + 1, lparams_len)?;
            }
            let ml = self.levels.mk_param(&mut self.arena, u_motive_nm)?;
            (rperm, rlen, ml)
        } else {
            (lparams_off, lparams_len, self.levels.lvl_zero())
        };
        let motive_sort = self
            .exprs
            .mk_sort(&mut self.arena, &self.levels, motive_sort_lvl)?;
        let rec_lparam_levels_off = if rec_lparams_len == 0 {
            0
        } else {
            let off = self.arena.alloc_scratch(rec_lparams_len)?;
            let mut ri = 0u32;
            while ri < rec_lparams_len {
                let p = self.arena.get(rec_lparams_perm + ri)?;
                let lp = self.levels.mk_param(&mut self.arena, p)?;
                self.arena.set(off + ri, lp)?;
                ri += 1;
            }
            off
        };

        let anon = self.pool.anon_id();

        // Build motive types & FVars: total_motives * 3 words [mty, mfid, mfexpr]
        let motives_off = self
            .arena
            .alloc_scratch(total_motives.checked_mul(3).ok_or(ErrorKind::ArenaOom)?)?;
        let mut mj = 0u32;
        while mj < total_motives {
            let (idx_off, idx_len) = if mj < orig_ind_count {
                (
                    self.arena.get(parsed_inds_off + mj * 6 + 2)?,
                    self.arena.get(parsed_inds_off + mj * 6 + 3)?,
                )
            } else {
                let ab = aux_off + (mj - orig_ind_count) * 7;
                (self.arena.get(ab + 5)?, self.arena.get(ab + 6)?)
            };
            let major_ty = self.build_target_type_app(
                mj,
                orig_ind_count,
                parsed_inds_off,
                aux_off,
                lparam_levels_off,
                lparams_len,
                param_fexprs_off,
                num_params,
                idx_off,
                idx_len,
                true,
            )?;
            let mut mty = self
                .exprs
                .mk_forall(&mut self.arena, anon, 0, major_ty, motive_sort)?;
            let mut bi = idx_len;
            while bi > 0 {
                bi -= 1;
                let b_base = idx_off + bi * 5;
                let bname = self.arena.get(b_base)?;
                let bbi = self.arena.get(b_base + 1)?;
                let bty = self.arena.get(b_base + 2)?;
                let bfid = self.arena.get(b_base + 3)?;
                let body = expr_ops::abstract_fvar1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    mty,
                    bfid,
                )?;
                mty = self.exprs.mk_forall(&mut self.arena, bname, bbi, bty, body)?;
            }
            let (mfid, mfexpr) = self.fresh_fvar()?;
            self.arena.set(motives_off + mj * 3, mty)?;
            self.arena.set(motives_off + mj * 3 + 1, mfid)?;
            self.arena.set(motives_off + mj * 3 + 2, mfexpr)?;
            mj += 1;
        }

        // Build minor premise types & FVars: total_minors * 3 words [mty, min_fid, min_fexpr]
        let minors_off = if total_minors == 0 {
            0
        } else {
            self.arena
                .alloc_scratch(total_minors.checked_mul(3).ok_or(ErrorKind::ArenaOom)?)?
        };
        let mut mi = 0u32;
        while mi < total_minors {
            let cb = all_ctors_off + mi * 10;
            let c_ind_idx = self.arena.get(cb)? & !CTOR_FLAG_NON_PROP_NON_IDX;
            let cname = self.arena.get(cb + 1)?;
            let fields_off = self.arena.get(cb + 3)?;
            let fields_len = self.arena.get(cb + 4)?;
            let rec_off = self.arena.get(cb + 5)?;
            let rec_len = self.arena.get(cb + 6)?;
            let ret_idx_off = self.arena.get(cb + 7)?;
            let ret_idx_len = self.arena.get(cb + 8)?;

            let ctor_c = if c_ind_idx < orig_ind_count {
                let c = self.exprs.mk_const_from_arena_slice(
                    &mut self.arena,
                    &self.levels,
                    cname,
                    lparam_levels_off,
                    lparams_len,
                )?;
                self.exprs
                    .mk_apps_arena(&mut self.arena, c, param_fexprs_off, num_params)?
            } else {
                let ab = aux_off + (c_ind_idx - orig_ind_count) * 7;
                let als_off = self.arena.get(ab + 1)?;
                let als_len = self.arena.get(ab + 2)?;
                let op_off = self.arena.get(ab + 3)?;
                let op_len = self.arena.get(ab + 4)?;
                let c = self.exprs.mk_const_from_arena_slice(
                    &mut self.arena,
                    &self.levels,
                    cname,
                    als_off,
                    als_len,
                )?;
                self.exprs.mk_apps_arena(&mut self.arena, c, op_off, op_len)?
            };
            let mut ctor_val = ctor_c;
            let mut fi = 0u32;
            while fi < fields_len {
                let fexpr = self.arena.get(fields_off + fi * 5 + 4)?;
                ctor_val = self.exprs.mk_app(&mut self.arena, ctor_val, fexpr)?;
                fi += 1;
            }
            let mot_fexpr = self.arena.get(motives_off + c_ind_idx * 3 + 2)?;
            let mut ret = self.exprs.mk_apps_arena(
                &mut self.arena,
                mot_fexpr,
                ret_idx_off,
                ret_idx_len,
            )?;
            ret = self.exprs.mk_app(&mut self.arena, ret, ctor_val)?;

            // Wrap IH binders in reverse
            let mut rfi = rec_len;
            while rfi > 0 {
                rfi -= 1;
                let rfb = rec_off + rfi * 6;
                let rf_field_idx = self.arena.get(rfb)?;
                let rf_b_off = self.arena.get(rfb + 1)?;
                let rf_b_len = self.arena.get(rfb + 2)?;
                let rf_target = self.arena.get(rfb + 3)?;
                let rf_tidx_off = self.arena.get(rfb + 4)?;
                let rf_tidx_len = self.arena.get(rfb + 5)?;

                let mut f_applied = self.arena.get(fields_off + rf_field_idx * 5 + 4)?;
                let mut bi = 0u32;
                while bi < rf_b_len {
                    let bfe = self.arena.get(rf_b_off + bi * 5 + 4)?;
                    f_applied = self.exprs.mk_app(&mut self.arena, f_applied, bfe)?;
                    bi += 1;
                }
                let tgt_mot = self.arena.get(motives_off + rf_target * 3 + 2)?;
                let mut ih_ty = self.exprs.mk_apps_arena(
                    &mut self.arena,
                    tgt_mot,
                    rf_tidx_off,
                    rf_tidx_len,
                )?;
                ih_ty = self.exprs.mk_app(&mut self.arena, ih_ty, f_applied)?;

                let mut bi2 = rf_b_len;
                while bi2 > 0 {
                    bi2 -= 1;
                    let bb = rf_b_off + bi2 * 5;
                    let bn = self.arena.get(bb)?;
                    let bbi = self.arena.get(bb + 1)?;
                    let bty = self.arena.get(bb + 2)?;
                    let bfid = self.arena.get(bb + 3)?;
                    let body = expr_ops::abstract_fvar1(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        ih_ty,
                        bfid,
                    )?;
                    ih_ty = self.exprs.mk_forall(&mut self.arena, bn, bbi, bty, body)?;
                }
                ret = self.exprs.mk_forall(&mut self.arena, anon, 0, ih_ty, ret)?;
            }

            // Wrap field binders in reverse
            let mut fi2 = fields_len;
            while fi2 > 0 {
                fi2 -= 1;
                let fb = fields_off + fi2 * 5;
                let fnm = self.arena.get(fb)?;
                let fbi = self.arena.get(fb + 1)?;
                let fty = self.arena.get(fb + 2)?;
                let ffid = self.arena.get(fb + 3)?;
                let body = expr_ops::abstract_fvar1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    ret,
                    ffid,
                )?;
                ret = self.exprs.mk_forall(&mut self.arena, fnm, fbi, fty, body)?;
            }

            let (min_fid, min_fexpr) = self.fresh_fvar()?;
            self.arena.set(minors_off + mi * 3, ret)?;
            self.arena.set(minors_off + mi * 3 + 1, min_fid)?;
            self.arena.set(minors_off + mi * 3 + 2, min_fexpr)?;
            mi += 1;
        }

        // Pre-intern recursor names
        let rec_names_off = self.arena.alloc_scratch(total_motives)?;
        let mut rnj = 0u32;
        while rnj < orig_ind_count {
            let iname = self.arena.get(parsed_inds_off + rnj * 6)?;
            let rnm = self.pool.intern_name_str(&mut self.arena, iname, "rec")?;
            self.arena.set(rec_names_off + rnj, rnm)?;
            rnj += 1;
        }
        let base_ind_name = self.arena.get(parsed_inds_off)?;
        let mut aux_off_i = 0u32;
        let mut rbuf = [0u8; 32];
        while aux_off_i < aux_len {
            let n = format_prefixed_u64(b"rec_", (aux_off_i + 1) as u64, &mut rbuf);
            let seg = rbuf.get(..n).ok_or(ErrorKind::Other)?;
            let rnm = self
                .pool
                .intern_name_bytes(&mut self.arena, base_ind_name, seg)?;
            // Reject any collision of synthesized aux recursor `I.rec_k` with existing env,
            // inductive names (already in env as placeholders), ctors, or earlier recursors!
            self.check_not_declared(rnm)?;
            let mut ci_chk = 0u32;
            while ci_chk < total_minors {
                let cb = all_ctors_off + ci_chk * 10;
                let c_ind = self.arena.get(cb)? & !CTOR_FLAG_NON_PROP_NON_IDX;
                if c_ind < orig_ind_count && self.arena.get(cb + 1)? == rnm {
                    return Err(ErrorKind::AlreadyDeclared);
                }
                ci_chk += 1;
            }
            let mut prev_r = 0u32;
            while prev_r < orig_ind_count + aux_off_i {
                if self.arena.get(rec_names_off + prev_r)? == rnm {
                    return Err(ErrorKind::AlreadyDeclared);
                }
                prev_r += 1;
            }
            self.arena
                .set(rec_names_off + orig_ind_count + aux_off_i, rnm)?;
            aux_off_i += 1;
        }

        // Prefix fexprs: params + motives + minors
        let prefix_len = num_params
            .checked_add(total_motives)
            .and_then(|v| v.checked_add(total_minors))
            .ok_or(ErrorKind::ArenaOom)?;
        let prefix_fexprs_off = if prefix_len == 0 {
            0
        } else {
            let off = self.arena.alloc_scratch(prefix_len)?;
            let mut pos = 0u32;
            let mut k = 0u32;
            while k < num_params {
                self.arena
                    .set(off + pos, self.arena.get(param_fexprs_off + k)?)?;
                pos += 1;
                k += 1;
            }
            k = 0;
            while k < total_motives {
                self.arena
                    .set(off + pos, self.arena.get(motives_off + k * 3 + 2)?)?;
                pos += 1;
                k += 1;
            }
            k = 0;
            while k < total_minors {
                self.arena
                    .set(off + pos, self.arena.get(minors_off + k * 3 + 2)?)?;
                pos += 1;
                k += 1;
            }
            off
        };

        // Build permanent RecRule table: total_minors * 3 words [ctor_name, num_fields, rhs]
        let rules_perm_off = if total_minors == 0 {
            0
        } else {
            self.arena
                .alloc_perm(total_minors.checked_mul(3).ok_or(ErrorKind::ArenaOom)?)?
        };
        let mut m_idx = 0u32;
        while m_idx < total_minors {
            let cb = all_ctors_off + m_idx * 10;
            let cname = self.arena.get(cb + 1)?;
            let fields_off = self.arena.get(cb + 3)?;
            let fields_len = self.arena.get(cb + 4)?;
            let rec_off = self.arena.get(cb + 5)?;
            let rec_len = self.arena.get(cb + 6)?;

            let mut body = self.arena.get(minors_off + m_idx * 3 + 2)?;
            let mut fi = 0u32;
            while fi < fields_len {
                let fe = self.arena.get(fields_off + fi * 5 + 4)?;
                body = self.exprs.mk_app(&mut self.arena, body, fe)?;
                fi += 1;
            }
            let mut rfi = 0u32;
            while rfi < rec_len {
                let rfb = rec_off + rfi * 6;
                let rf_field_idx = self.arena.get(rfb)?;
                let rf_b_off = self.arena.get(rfb + 1)?;
                let rf_b_len = self.arena.get(rfb + 2)?;
                let rf_target = self.arena.get(rfb + 3)?;
                let rf_tidx_off = self.arena.get(rfb + 4)?;
                let rf_tidx_len = self.arena.get(rfb + 5)?;

                let mut f_applied = self.arena.get(fields_off + rf_field_idx * 5 + 4)?;
                let mut bi = 0u32;
                while bi < rf_b_len {
                    let bfe = self.arena.get(rf_b_off + bi * 5 + 4)?;
                    f_applied = self.exprs.mk_app(&mut self.arena, f_applied, bfe)?;
                    bi += 1;
                }
                let tgt_rec_nm = self.arena.get(rec_names_off + rf_target)?;
                let rec_c = self.exprs.mk_const_from_arena_slice(
                    &mut self.arena,
                    &self.levels,
                    tgt_rec_nm,
                    rec_lparam_levels_off,
                    rec_lparams_len,
                )?;
                let mut ih_val = self.exprs.mk_apps_arena(
                    &mut self.arena,
                    rec_c,
                    prefix_fexprs_off,
                    prefix_len,
                )?;
                ih_val = self.exprs.mk_apps_arena(
                    &mut self.arena,
                    ih_val,
                    rf_tidx_off,
                    rf_tidx_len,
                )?;
                ih_val = self.exprs.mk_app(&mut self.arena, ih_val, f_applied)?;

                let mut bi2 = rf_b_len;
                while bi2 > 0 {
                    bi2 -= 1;
                    let bb = rf_b_off + bi2 * 5;
                    let bn = self.arena.get(bb)?;
                    let bbi = self.arena.get(bb + 1)?;
                    let bty = self.arena.get(bb + 2)?;
                    let bfid = self.arena.get(bb + 3)?;
                    let abs = expr_ops::abstract_fvar1(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        ih_val,
                        bfid,
                    )?;
                    ih_val = self.exprs.mk_lam(&mut self.arena, bn, bbi, bty, abs)?;
                }
                body = self.exprs.mk_app(&mut self.arena, body, ih_val)?;
                rfi += 1;
            }

            // Abstract [params, motives, minors, fields] in ONE pass (using `prop` as dummy outer
            // binder domain: `rule.rhs` is internal to iota/K/struct-eta reduction which always
            // strips all `prefix_len + fields_len` outer lambdas via `beta_reduce_spine`!).
            let total_lams = num_params
                .checked_add(total_motives)
                .and_then(|v| v.checked_add(total_minors))
                .and_then(|v| v.checked_add(fields_len))
                .ok_or(ErrorKind::ArenaOom)?;
            let m_rhs = self.arena.mark();
            let fids_all_off = self.arena.alloc_scratch(total_lams)?;
            let mut pos = 0u32;
            let mut k = 0u32;
            while k < num_params {
                let pfid = self.arena.get(param_binders_off + k * 5 + 3)?;
                self.arena.set(fids_all_off + pos, pfid)?;
                pos += 1;
                k += 1;
            }
            k = 0;
            while k < total_motives {
                let mfid = self.arena.get(motives_off + k * 3 + 1)?;
                self.arena.set(fids_all_off + pos, mfid)?;
                pos += 1;
                k += 1;
            }
            k = 0;
            while k < total_minors {
                let mfid = self.arena.get(minors_off + k * 3 + 1)?;
                self.arena.set(fids_all_off + pos, mfid)?;
                pos += 1;
                k += 1;
            }
            k = 0;
            while k < fields_len {
                let ffid = self.arena.get(fields_off + k * 5 + 3)?;
                self.arena.set(fids_all_off + pos, ffid)?;
                pos += 1;
                k += 1;
            }
            body = expr_ops::abstract_fvars_arena(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                body,
                fids_all_off,
                total_lams,
            )?;
            self.arena.reset(m_rhs);
            let z0 = self.levels.lvl_zero();
            let dummy_prop = self.exprs.mk_sort(&mut self.arena, &self.levels, z0)?;
            let mut lw = 0u32;
            while lw < total_lams {
                body = self
                    .exprs
                    .mk_lam(&mut self.arena, anon, 0, dummy_prop, body)?;
                lw += 1;
            }

            let rb = rules_perm_off + m_idx * 3;
            self.arena.set(rb, cname)?;
            self.arena.set(rb + 1, fields_len)?;
            self.arena.set(rb + 2, body)?;
            m_idx += 1;
        }

        // K-target expected ctor return type template
        let k_ctor_ret_ty = if is_k_target {
            let r_off = self.arena.get(all_ctors_off + 7)?;
            let r_len = self.arena.get(all_ctors_off + 8)?;
            let mut rty = self.build_target_type_app(
                0,
                orig_ind_count,
                parsed_inds_off,
                aux_off,
                lparam_levels_off,
                lparams_len,
                param_fexprs_off,
                num_params,
                r_off,
                r_len,
                false,
            )?;
            let mut k = num_params;
            while k > 0 {
                k -= 1;
                let pb = param_binders_off + k * 5;
                let pnm = self.arena.get(pb)?;
                let pbi = self.arena.get(pb + 1)?;
                let pty = self.arena.get(pb + 2)?;
                let pfid = self.arena.get(pb + 3)?;
                let abs = expr_ops::abstract_fvar1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    rty,
                    pfid,
                )?;
                rty = self.exprs.mk_lam(&mut self.arena, pnm, pbi, pty, abs)?;
            }
            rty
        } else {
            SENTINEL
        };

        // Step 5: Register InductInfo and CtorInfo in EnvTable
        let mut j = 0u32;
        while j < orig_ind_count {
            let pb = parsed_inds_off + j * 6;
            let iname = self.arena.get(pb)?;
            let ity = self.arena.get(pb + 1)?;
            let num_indices = self.arena.get(pb + 3)?;
            let sort_level = self.arena.get(pb + 4)?;
            let is_prop = self.arena.get(pb + 5)? != 0;

            // Count ctors belonging to j and allocate permanent ctors list
            let mut c_count = 0u32;
            let mut ci = 0u32;
            while ci < total_minors {
                let c_ind = self.arena.get(all_ctors_off + ci * 10)? & !CTOR_FLAG_NON_PROP_NON_IDX;
                if c_ind == j {
                    c_count += 1;
                }
                ci += 1;
            }
            let ctors_perm = if c_count == 0 {
                0
            } else {
                self.arena.alloc_perm(c_count)?
            };
            let mut w_pos = 0u32;
            ci = 0;
            while ci < total_minors {
                let cb = all_ctors_off + ci * 10;
                let c_ind = self.arena.get(cb)? & !CTOR_FLAG_NON_PROP_NON_IDX;
                if c_ind == j {
                    let cname = self.arena.get(cb + 1)?;
                    let cty = self.arena.get(cb + 2)?;
                    let c_fields = self.arena.get(cb + 4)?;
                    let c_local = self.arena.get(cb + 9)?;
                    self.arena.set(ctors_perm + w_pos, cname)?;
                    w_pos += 1;
                    self.env.insert_ctor(
                        &mut self.arena,
                        CtorData {
                            name: cname,
                            ind_name: iname,
                            ctor_idx: c_local,
                            ty: cty,
                            lparams_off,
                            lparams_len,
                            num_params,
                            num_fields: c_fields,
                            is_unsafe,
                        },
                    )?;
                }
                ci += 1;
            }
            self.env.insert_induct(
                &mut self.arena,
                InductData {
                    name: iname,
                    ty: ity,
                    lparams_off,
                    lparams_len,
                    sort_level,
                    num_params,
                    num_indices,
                    all_names_off: all_names_perm,
                    all_names_len: ind_type_len,
                    ctors_off: ctors_perm,
                    ctors_len: c_count,
                    is_unsafe,
                    is_rec: any_recursive,
                    is_prop,
                    elim_to_any_sort,
                    is_k_target,
                },
            )?;
            j += 1;
        }

        // Step 6: Build and register RecInfo for all orig + aux targets
        let mut rj = 0u32;
        while rj < total_motives {
            let (idx_off, idx_len, target_ind_name) = if rj < orig_ind_count {
                let pb = parsed_inds_off + rj * 6;
                (
                    self.arena.get(pb + 2)?,
                    self.arena.get(pb + 3)?,
                    self.arena.get(pb)?,
                )
            } else {
                let ab = aux_off + (rj - orig_ind_count) * 7;
                (
                    self.arena.get(ab + 5)?,
                    self.arena.get(ab + 6)?,
                    self.arena.get(ab)?,
                )
            };
            let major_ty = self.build_target_type_app(
                rj,
                orig_ind_count,
                parsed_inds_off,
                aux_off,
                lparam_levels_off,
                lparams_len,
                param_fexprs_off,
                num_params,
                idx_off,
                idx_len,
                true,
            )?;
            let (maj_fid, maj_fexpr) = self.fresh_fvar()?;
            let mut rec_ty = self.arena.get(motives_off + rj * 3 + 2)?;
            let mut bi = 0u32;
            while bi < idx_len {
                let bfe = self.arena.get(idx_off + bi * 5 + 4)?;
                rec_ty = self.exprs.mk_app(&mut self.arena, rec_ty, bfe)?;
                bi += 1;
            }
            rec_ty = self.exprs.mk_app(&mut self.arena, rec_ty, maj_fexpr)?;
            let body = expr_ops::abstract_fvar1(
                &mut self.arena,
                &mut self.exprs,
                &mut self.stack,
                &mut self.dag_scratch,
                rec_ty,
                maj_fid,
            )?;
            rec_ty = self
                .exprs
                .mk_forall(&mut self.arena, anon, 0, major_ty, body)?;

            let mut bi2 = idx_len;
            while bi2 > 0 {
                bi2 -= 1;
                let bb = idx_off + bi2 * 5;
                let bn = self.arena.get(bb)?;
                let bbi = self.arena.get(bb + 1)?;
                let bty = self.arena.get(bb + 2)?;
                let bfid = self.arena.get(bb + 3)?;
                let abs = expr_ops::abstract_fvar1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    rec_ty,
                    bfid,
                )?;
                rec_ty = self.exprs.mk_forall(&mut self.arena, bn, bbi, bty, abs)?;
            }
            // Minors are non-dependent (`rec_ty` has `lbr == 0` and contains no minor FVars!)
            let mut k = total_minors;
            while k > 0 {
                k -= 1;
                let mty = self.arena.get(minors_off + k * 3)?;
                rec_ty = self.exprs.mk_forall(&mut self.arena, anon, 0, mty, rec_ty)?;
            }
            // Motives do not depend on each other (`mty` only references params): batch-abstract once!
            if total_motives > 0 {
                let m_mot = self.arena.mark();
                let mfids_off = self.arena.alloc_scratch(total_motives)?;
                let mut mi = 0u32;
                while mi < total_motives {
                    let mfid = self.arena.get(motives_off + mi * 3 + 1)?;
                    self.arena.set(mfids_off + mi, mfid)?;
                    mi += 1;
                }
                rec_ty = expr_ops::abstract_fvars_arena(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    rec_ty,
                    mfids_off,
                    total_motives,
                )?;
                self.arena.reset(m_mot);
                k = total_motives;
                while k > 0 {
                    k -= 1;
                    let mty = self.arena.get(motives_off + k * 3)?;
                    rec_ty = self.exprs.mk_forall(&mut self.arena, anon, 1, mty, rec_ty)?;
                }
            }
            k = num_params;
            while k > 0 {
                k -= 1;
                let pb = param_binders_off + k * 5;
                let pnm = self.arena.get(pb)?;
                let pbi = self.arena.get(pb + 1)?;
                let pty = self.arena.get(pb + 2)?;
                let pfid = self.arena.get(pb + 3)?;
                let abs = expr_ops::abstract_fvar1(
                    &mut self.arena,
                    &mut self.exprs,
                    &mut self.stack,
                &mut self.dag_scratch,
                    rec_ty,
                    pfid,
                )?;
                rec_ty = self.exprs.mk_forall(&mut self.arena, pnm, pbi, pty, abs)?;
            }

            // Compute contiguous RecRule slice belonging exclusively to target `rj`.
            // Constructors in `all_ctors_off` (and rules in `rules_perm_off`) are grouped
            // strictly by `c_ind_idx = 0..total_motives`, so distinct nested aux targets
            // sharing outer constructor names (e.g. `List.nil`/`List.cons`) never collide!
            let mut r_start = 0u32;
            let mut r_count = 0u32;
            let mut ci = 0u32;
            while ci < total_minors {
                let c_ind = self.arena.get(all_ctors_off + ci * 10)? & !CTOR_FLAG_NON_PROP_NON_IDX;
                if c_ind == rj {
                    if r_count == 0 {
                        r_start = ci;
                    }
                    r_count += 1;
                }
                ci += 1;
            }
            let rj_rules_off = if r_count == 0 {
                0
            } else {
                rules_perm_off + r_start * 3
            };

            let rname = self.arena.get(rec_names_off + rj)?;
            self.env.insert_rec(
                &mut self.arena,
                RecData {
                    name: rname,
                    ind_name: target_ind_name,
                    ty: rec_ty,
                    lparams_off: rec_lparams_perm,
                    lparams_len: rec_lparams_len,
                    num_params,
                    num_motives: total_motives,
                    num_minors: total_minors,
                    num_indices: idx_len,
                    rules_off: rj_rules_off,
                    rules_len: r_count,
                    k_ctor_ret_ty: if rj == 0 { k_ctor_ret_ty } else { SENTINEL },
                    is_k_target: rj == 0 && is_k_target,
                    elim_to_any_sort,
                    is_unsafe,
                },
            )?;
            rj += 1;
        }

        if is_unsafe {
            self.any_unsafe_declared = true;
        }
        // Exit isolated placeholder epoch (restores monotonic epoch 0!)
        self.exit_placeholder_epoch();
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn build_target_type_app(
        &mut self,
        j: u32,
        orig_ind_count: u32,
        parsed_inds_off: u32,
        aux_off: u32,
        lparam_levels_off: u32,
        lparams_len: u32,
        param_fexprs_off: u32,
        num_params: u32,
        idxs_off: u32,
        idxs_len: u32,
        idxs_are_binders: bool,
    ) -> Result<u32, ErrorKind> {
        let mut e = if j < orig_ind_count {
            let iname = self.arena.get(parsed_inds_off + j * 6)?;
            let c = self.exprs.mk_const_from_arena_slice(
                &mut self.arena,
                &self.levels,
                iname,
                lparam_levels_off,
                lparams_len,
            )?;
            self.exprs
                .mk_apps_arena(&mut self.arena, c, param_fexprs_off, num_params)?
        } else {
            let ab = aux_off + (j - orig_ind_count) * 7;
            let outer_nm = self.arena.get(ab)?;
            let ls_off = self.arena.get(ab + 1)?;
            let ls_len = self.arena.get(ab + 2)?;
            let op_off = self.arena.get(ab + 3)?;
            let op_len = self.arena.get(ab + 4)?;
            let c = self.exprs.mk_const_from_arena_slice(
                &mut self.arena,
                &self.levels,
                outer_nm,
                ls_off,
                ls_len,
            )?;
            self.exprs
                .mk_apps_arena(&mut self.arena, c, op_off, op_len)?
        };
        let mut i = 0u32;
        while i < idxs_len {
            let arg = if idxs_are_binders {
                self.arena.get(idxs_off + i * 5 + 4)?
            } else {
                self.arena.get(idxs_off + i)?
            };
            e = self.exprs.mk_app(&mut self.arena, e, arg)?;
            i += 1;
        }
        Ok(e)
    }

    #[allow(clippy::too_many_arguments)]
    #[cold]
    #[inline(never)]
    fn check_field_positivity(
        &mut self,
        field_ty: u32,
        all_names_off: u32,
        all_names_len: u32,
        lparam_levels_off: u32,
        lparams_len: u32,
        param_fexprs_off: u32,
        num_params: u32,
        ind_u: u32,
        is_unsafe: bool,
        aux_off: u32,
        aux_len: &mut u32,
    ) -> Result<Option<(u32, u32, u32, u32, u32)>, ErrorKind> {
        let saved_lctx = self.lctx.len();
        let mut cur = field_ty;
        let mut binders_head = SENTINEL;
        let mut binders_count = 0u32;

        let tail = loop {
            cur = self.whnf(cur)?;
            match self.exprs.view(&self.arena, cur)? {
                ExprView::Forall { name, bi, ty, body } => {
                    if self.expr_mentions_any_const(ty, all_names_off, all_names_len)? {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                    let (fid, fexpr) = self.fresh_fvar()?;
                    self.lctx.push(&mut self.arena, fid, ty, SENTINEL)?;
                    let node = self.arena.alloc_scratch(6)?;
                    self.arena.set(node, name)?;
                    self.arena.set(node + 1, bi)?;
                    self.arena.set(node + 2, ty)?;
                    self.arena.set(node + 3, fid)?;
                    self.arena.set(node + 4, fexpr)?;
                    self.arena.set(node + 5, binders_head)?;
                    binders_head = node;
                    binders_count += 1;
                    cur = expr_ops::instantiate1(
                        &mut self.arena,
                        &mut self.exprs,
                        &mut self.stack,
                &mut self.dag_scratch,
                        body,
                        fexpr,
                    )?;
                }
                _ => break cur,
            }
        };

        if !self.expr_mentions_any_const(tail, all_names_off, all_names_len)? {
            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
            return Ok(None);
        }

        let (head, args_off, args_len) =
            expr_ops::collect_app_spine(&mut self.arena, &self.exprs, tail)?;
        if let ExprView::Const {
            name,
            ls_off,
            ls_len,
        } = self.exprs.view(&self.arena, head)?
        {
            // Direct recursive occurrence
            let mut target_idx = SENTINEL;
            let mut ti = 0u32;
            while ti < all_names_len {
                if self.arena.get(all_names_off + ti)? == name {
                    target_idx = ti;
                    break;
                }
                ti += 1;
            }
            if target_idx != SENTINEL {
                let ok_l = self.level_slices_eq(ls_off, ls_len, lparam_levels_off, lparams_len)?;
                if !ok_l || args_len < num_params {
                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                    return Err(ErrorKind::InvalidInduct);
                }
                let mut pi = 0u32;
                while pi < num_params {
                    let a = self.arena.get(args_off + pi)?;
                    let p = self.arena.get(param_fexprs_off + pi)?;
                    if !self.is_def_eq(a, p)? {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                    pi += 1;
                }
                let idxs_off = args_off + num_params;
                let idxs_len = args_len - num_params;
                let mut ii = 0u32;
                while ii < idxs_len {
                    let ia = self.arena.get(idxs_off + ii)?;
                    if self.expr_mentions_any_const(ia, all_names_off, all_names_len)? {
                        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                        return Err(ErrorKind::InvalidInduct);
                    }
                    ii += 1;
                }
                self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                let b_off = self.materialize_binders(binders_head, binders_count)?;
                return Ok(Some((b_off, binders_count, target_idx, idxs_off, idxs_len)));
            }

            // Nested inductive check
            if let Some(outer_entry) = self.env.lookup(&self.arena, name)? {
                if self.env.read_header(&self.arena, outer_entry)?.kind == CONST_INDUCT {
                    let outer_ind = self.env.read_induct(&self.arena, outer_entry)?;
                    if outer_ind.all_names_len == 1
                        && (!outer_ind.is_unsafe || is_unsafe)
                        && args_len == outer_ind.num_params + outer_ind.num_indices
                    {
                        let outer_u = level::subst_level_arena(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            outer_ind.sort_level,
                            outer_ind.lparams_off,
                            outer_ind.lparams_len,
                            ls_off,
                            ls_len,
                        )?;
                        let same_u = level::level_eq(
                            &mut self.arena,
                            &mut self.levels,
                            &mut self.stack,
                            outer_u,
                            ind_u,
                        )?;
                        let outer_params_off = args_off;
                        let outer_params_len = outer_ind.num_params;
                        let outer_indices_off = args_off + outer_ind.num_params;
                        let outer_indices_len = outer_ind.num_indices;
                        let mut idx_bad = false;
                        // Reject any local binder FVars leaking into outer_params
                        let mut b_cur = binders_head;
                        while b_cur != SENTINEL && !idx_bad {
                            let bfid = self.arena.get(b_cur + 3)?;
                            let mut pi = 0u32;
                            while pi < outer_params_len {
                                let op = self.arena.get(outer_params_off + pi)?;
                                if expr_ops::contains_fvar(
                                    &mut self.arena,
                                    &self.exprs,
                                    &mut self.stack,
                &mut self.dag_scratch,
                                    op,
                                    bfid,
                                )? {
                                    idx_bad = true;
                                    break;
                                }
                                pi += 1;
                            }
                            b_cur = self.arena.get(b_cur + 5)?;
                        }
                        let mut oi = 0u32;
                        while oi < outer_indices_len && !idx_bad {
                            let oie = self.arena.get(outer_indices_off + oi)?;
                            if self.expr_mentions_any_const(oie, all_names_off, all_names_len)? {
                                idx_bad = true;
                                break;
                            }
                            oi += 1;
                        }
                        if same_u && !idx_bad {
                            // Peel outer_ind's index binders instantiated with outer_params
                            let mut oty = expr_ops::subst_expr_levels(
                                &mut self.arena,
                                &mut self.levels,
                                &mut self.exprs,
                                &mut self.stack,
                &mut self.dag_scratch,
                                outer_ind.ty,
                                outer_ind.lparams_off,
                                outer_ind.lparams_len,
                                ls_off,
                                ls_len,
                            )?;
                            let mut op_i = 0u32;
                            while op_i < outer_params_len {
                                oty = self.whnf(oty)?;
                                if let ExprView::Forall { body, .. } =
                                    self.exprs.view(&self.arena, oty)?
                                {
                                    let op = self.arena.get(outer_params_off + op_i)?;
                                    oty = expr_ops::instantiate1(
                                        &mut self.arena,
                                        &mut self.exprs,
                                        &mut self.stack,
                &mut self.dag_scratch,
                                        body,
                                        op,
                                    )?;
                                }
                                op_i += 1;
                            }
                            let inner_lctx = self.lctx.len();
                            let mut ob_head = SENTINEL;
                            let mut ob_count = 0u32;
                            loop {
                                oty = self.whnf(oty)?;
                                match self.exprs.view(&self.arena, oty)? {
                                    ExprView::Forall {
                                        name: bn,
                                        bi,
                                        ty: bt,
                                        body,
                                    } => {
                                        let (bfid, bfexpr) = self.fresh_fvar()?;
                                        self.lctx.push(&mut self.arena, bfid, bt, SENTINEL)?;
                                        let onode = self.arena.alloc_scratch(6)?;
                                        self.arena.set(onode, bn)?;
                                        self.arena.set(onode + 1, bi)?;
                                        self.arena.set(onode + 2, bt)?;
                                        self.arena.set(onode + 3, bfid)?;
                                        self.arena.set(onode + 4, bfexpr)?;
                                        self.arena.set(onode + 5, ob_head)?;
                                        ob_head = onode;
                                        ob_count += 1;
                                        oty = expr_ops::instantiate1(
                                            &mut self.arena,
                                            &mut self.exprs,
                                            &mut self.stack,
                &mut self.dag_scratch,
                                            body,
                                            bfexpr,
                                        )?;
                                    }
                                    _ => break,
                                }
                            }
                            self.lctx.pop_to(&mut self.arena, inner_lctx)?;

                            // Deduplicate or append aux_nested
                            let mut found_aux = SENTINEL;
                            let mut ai = 0u32;
                            while ai < *aux_len {
                                let ab = aux_off + ai * 7;
                                if self.arena.get(ab)? == name
                                    && self.arena.get(ab + 2)? == ls_len
                                    && self.arena.get(ab + 4)? == outer_params_len
                                {
                                    let els = self.arena.get(ab + 1)?;
                                    let eop = self.arena.get(ab + 3)?;
                                    let mut eq = true;
                                    let mut k = 0u32;
                                    while k < ls_len {
                                        if self.arena.get(els + k)? != self.arena.get(ls_off + k)? {
                                            eq = false;
                                            break;
                                        }
                                        k += 1;
                                    }
                                    if eq {
                                        let mut p = 0u32;
                                        while p < outer_params_len {
                                            let lhs_p = self.arena.get(eop + p)?;
                                            let rhs_p = self.arena.get(outer_params_off + p)?;
                                            if lhs_p != rhs_p && !self.is_def_eq(lhs_p, rhs_p)? {
                                                eq = false;
                                                break;
                                            }
                                            p += 1;
                                        }
                                    }
                                    if eq {
                                        found_aux = ai;
                                        break;
                                    }
                                }
                                ai += 1;
                            }
                            let aux_slot = if found_aux != SENTINEL {
                                found_aux
                            } else {
                                if *aux_len >= MAX_AUX_NESTED {
                                    self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                                    return Err(ErrorKind::InvalidInduct);
                                }
                                let ob_off = self.materialize_binders(ob_head, ob_count)?;
                                let ab = aux_off + (*aux_len) * 7;
                                self.arena.set(ab, name)?;
                                self.arena.set(ab + 1, ls_off)?;
                                self.arena.set(ab + 2, ls_len)?;
                                self.arena.set(ab + 3, outer_params_off)?;
                                self.arena.set(ab + 4, outer_params_len)?;
                                self.arena.set(ab + 5, ob_off)?;
                                self.arena.set(ab + 6, ob_count)?;
                                let idx = *aux_len;
                                *aux_len += 1;
                                idx
                            };
                            self.lctx.pop_to(&mut self.arena, saved_lctx)?;
                            let b_off = self.materialize_binders(binders_head, binders_count)?;
                            return Ok(Some((
                                b_off,
                                binders_count,
                                all_names_len + aux_slot,
                                outer_indices_off,
                                outer_indices_len,
                            )));
                        }
                    }
                }
            }
        }

        self.lctx.pop_to(&mut self.arena, saved_lctx)?;
        Err(ErrorKind::InvalidInduct)
    }
}
