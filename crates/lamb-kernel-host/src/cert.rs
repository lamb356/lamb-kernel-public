//! Proof-carrying `lamb_cert_v1`, `lamb_cert_v2` (CIQ), and `lamb_cert_v3`
//! (CIQ + Literals + Mutual/Nested Inductives + Proj Congruence) certificate
//! emitter over validated `.lkir` IR.
//!
//! `emit_cert` emits frozen `LAMBCERT1` (pure CIC, `n_prim == 0` without CIQ).
//! `emit_cert_v2` emits `LAMBCERT2` adding `D IN`, `D QT`, `ST PJ`, `EQ IO`,
//! `EQ QR`, and `EQ PRJ` so safe non-nested inductives, quotients, and structure
//! projections are certified inside CIQ (`n_prim == 0` on `Init.Classical`).
//! `emit_cert_v3` emits `LAMBCERT3` adding `ST LN`, `ST LS`, `EQ CPJ`, `EQ LN`,
//! `EQ LO`, `EQ LS`, and `D MI` (mutual & nested inductives).
//! Anything outside the certified fragment (`unsafe`, `partial`, `mutual_def`,
//! `sorryAx`, non-UTF-8 string lits, or budget exhaustion) is tagged
//! `ST PR` / `EQ PR` / `D PR` fail-closed.

use lamb_kernel_core::ir::{DeclRef, DeclSafety, ExprRef, IrView, LevelRef, NameRef, MAX_NAT_LIT_DIGITS};
use std::collections::HashMap;
use std::fmt::Write as _;

const MAX_CERT_DEPTH: usize = 256;
const MAX_CERT_STEPS_PER_DECL: usize = 65_536;
const MAX_CERT_STEPS_PER_DECL_V3: usize = 262_144;
const MAX_LEVEL_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum CName {
    Anon,
    Str(u32, Vec<u8>),
    Num(u32, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum CLevel {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum CExpr {
    BVar(u32),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32),
    Forall(u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    LitNat(Vec<u8>),
    LitStr(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum CStep {
    BVar(u32, u32),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32, u32),
    Lam(u32, u32, u32),
    Pi(u32, u32, u32),
    Let(u32, u32, u32, u32, u32, u32),
    Conv(u32, u32),
    Proj {
        ind_nm: u32,
        fld: u32,
        struct_s: u32,
        struct_ty_eq: u32,
        field_sort_s: u32,
    },
    LitNat(u32, u32),
    LitStr(u32, u32),
    Prim(&'static str, u32, u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum CEq {
    Refl(u32),
    Symm(u32),
    Trans(u32, u32),
    SortLvl(u32, u32),
    ConstLvl(u32, Vec<u32>, Vec<u32>),
    Beta(u32, u32, u32),
    Zeta(u32, u32, u32),
    DeltaLocal(u32),
    DeltaConst(u32, Vec<u32>),
    EtaLeft(u32, u32, u32),
    EtaRight(u32, u32, u32, u32),
    CongApp(u32, u32),
    CongLam(u32, u32),
    CongPi(u32, u32),
    CongLet(u32, u32, u32),
    ProofIrrel(u32, u32, u32, u32),
    Iota {
        rec_nm: u32,
        ls: Vec<u32>,
        args: Vec<u32>,
    },
    QuotRed {
        quot_lift_nm: u32,
        l_u: u32,
        l_v: u32,
        alpha: u32,
        rel: u32,
        beta: u32,
        f: u32,
        h: u32,
        a_val: u32,
    },
    ProjRed {
        ind_nm: u32,
        fld: u32,
        ctor_nm: u32,
        ls: Vec<u32>,
        args: Vec<u32>,
    },
    CongProj {
        ind_nm: u32,
        fld: u32,
        seq: u32,
    },
    LitNatStep(u32),
    LitNatOp {
        op: &'static str,
        op_nm: u32,
        a_ex: u32,
        b_ex: u32,
        res_ex: u32,
    },
    LitStrStep(u32, u32),
    Prim(&'static str, u32, u32),
}

#[derive(Clone, Debug)]
struct IndCtorEmit {
    name: u32,
    ty: u32,
    ty_s: u32,
    num_fields: u32,
}

#[derive(Clone, Debug)]
struct MutIndTypeEmit {
    ind_nm: u32,
    ty: u32,
    ty_s: u32,
    num_indices: u32,
    ctors: Vec<IndCtorEmit>,
    rec_nm: u32,
    rec_ty: u32,
    elim_lv_count: u8,
    elim_lv_nm: u32,
}

#[derive(Clone, Debug)]
struct MutIndAuxEmit {
    ind_nm: u32,
    num_params: u32,
    num_indices: u32,
    ctors: Vec<u32>,
}

#[derive(Clone, Debug)]
enum CDecl {
    Axiom {
        name: u32,
        ty: u32,
        ty_s: u32,
        lparams: Vec<u32>,
    },
    Def {
        name: u32,
        ty: u32,
        val: u32,
        ty_s: u32,
        val_s: u32,
        val_eq: u32,
        safe: bool,
        lparams: Vec<u32>,
    },
    Thm {
        name: u32,
        ty: u32,
        val: u32,
        ty_s: u32,
        val_s: u32,
        val_eq: u32,
        lparams: Vec<u32>,
    },
    Opaque {
        name: u32,
        ty: u32,
        val: u32,
        ty_s: u32,
        val_s: u32,
        val_eq: u32,
        lparams: Vec<u32>,
    },
    Induct {
        ind_nm: u32,
        ty: u32,
        ty_s: u32,
        num_params: u32,
        num_indices: u32,
        is_unsafe: bool,
        lparams: Vec<u32>,
        ctors: Vec<IndCtorEmit>,
        rec_nm: u32,
        rec_ty: u32,
        elim_lv_count: u8,
        elim_lv_nm: u32,
    },
    Quot {
        quot_nm: u32,
        mk_nm: u32,
        lift_nm: u32,
        ind_nm: u32,
        eq_nm: u32,
    },
    MutNestInduct {
        num_params: u32,
        is_unsafe: bool,
        lparams: Vec<u32>,
        types: Vec<MutIndTypeEmit>,
        aux: Vec<MutIndAuxEmit>,
    },
    Prim {
        kind: &'static str,
        name: u32,
        ty: u32,
        lparams: Vec<u32>,
    },
}

#[derive(Clone)]
struct EnvEntry {
    lparams: Vec<u32>,
    ty: u32,
    val: Option<u32>,
    reducible: bool,
}

#[derive(Clone)]
struct IndCtorMeta {
    name: u32,
    ty: u32,
    num_fields: u32,
    fields: Vec<u32>,
    idx_args: Vec<u32>,
    field_sorts: Vec<u32>,
}

#[derive(Clone)]
struct IndMeta {
    ind_nm: u32,
    lparams: Vec<u32>,
    num_params: u32,
    num_indices: u32,
    ind_level: u32,
    index_tys: Vec<u32>,
    aux_ready: bool,
    ctors: Vec<(u32, u32, u32)>, // (ctor_nm, ctor_ty, num_fields)
    ctor_metas: Vec<IndCtorMeta>,
}

#[derive(Clone)]
struct RecRuleMeta {
    ctor_nm: u32,
    ctor_num_params: u32,
    rhs: u32, // abstracted over [params..., motives..., minors..., fields...]
    total_lams: u32,
}

#[derive(Clone)]
struct RecMeta {
    lparams: Vec<u32>,
    num_params: u32,
    num_motives: u32,
    num_minors: u32,
    num_indices: u32,
    rules: Vec<RecRuleMeta>,
}

#[derive(Clone, Copy)]
struct QuotMeta {
    mk_nm: u32,
    lift_nm: u32,
}

#[derive(Clone, Copy)]
struct LocalEntry {
    ty: u32,
    val: Option<u32>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct CertStats {
    pub names: usize,
    pub levels: usize,
    pub exprs: usize,
    pub decls: usize,
    pub steps: usize,
    pub eqs: usize,
    pub prim: usize,
    pub ciq: usize,
    pub lit: usize,
    pub mn_ind: usize,
    pub has_prim_expr: bool,
    pub lines: usize,
}

const FVAR_BASE: u32 = 0x8000_0000;

struct Emitter {
    v2: bool,
    v3: bool,
    names: Vec<CName>,
    levels: Vec<CLevel>,
    level_intern: HashMap<CLevel, u32>,
    exprs: Vec<CExpr>,
    expr_loose_cache: Vec<Option<u32>>,
    expr_intern: HashMap<CExpr, u32>,
    steps: Vec<CStep>,
    step_intern: HashMap<CStep, u32>,
    eqs: Vec<CEq>,
    eq_intern: HashMap<CEq, u32>,
    whnf_memo: HashMap<u32, (u32, u32)>,
    whnf_memo_log: Vec<(u32, usize)>,
    decls: Vec<CDecl>,
    n_prim: usize,
    has_prim_expr: bool,
    env: HashMap<u32, EnvEntry>,
    name_canon: HashMap<u32, Vec<u8>>,
    env_by_path: HashMap<Vec<u8>, u32>,
    name_by_path: HashMap<Vec<u8>, u32>,
    ind_env: HashMap<Vec<u8>, IndMeta>,
    rec_env: HashMap<Vec<u8>, RecMeta>,
    quot_meta: Option<QuotMeta>,
    next_fvar: u32,
    budget_left: usize,
    compat_lean4: bool,
    prop_expr: u32,
    zero_lvl: u32,
}

impl Emitter {
    fn from_view(view: &IrView<'_>, compat_lean4: bool, v2: bool) -> Self {
        Self::from_view_ver(view, compat_lean4, v2, false)
    }

    fn from_view_ver(view: &IrView<'_>, compat_lean4: bool, v2: bool, v3: bool) -> Self {
        let v2 = v2 || v3;
        let mut names = Vec::with_capacity(view.n_names() as usize + 8);
        let mut name_canon = HashMap::with_capacity(view.n_names() as usize + 8);
        let mut name_by_path = HashMap::with_capacity(view.n_names() as usize + 8);
        for i in 0..view.n_names() {
            let cn = match view.name(i).unwrap() {
                NameRef::Anon => CName::Anon,
                NameRef::Str { parent, seg } => CName::Str(parent, seg.as_bytes().to_vec()),
                NameRef::Num { parent, num } => CName::Num(parent, num),
            };
            let mut key = match &cn {
                CName::Anon => vec![0],
                CName::Str(p, s) => {
                    let mut v: Vec<u8> = name_canon.get(p).cloned().unwrap_or_default();
                    v.push(b'S');
                    v.extend_from_slice(&(s.len() as u32).to_le_bytes());
                    v.extend_from_slice(s);
                    v
                }
                CName::Num(p, n) => {
                    let mut v: Vec<u8> = name_canon.get(p).cloned().unwrap_or_default();
                    v.push(b'N');
                    v.extend_from_slice(&n.to_le_bytes());
                    v
                }
            };
            key.shrink_to_fit();
            name_by_path.entry(key.clone()).or_insert(i);
            name_canon.insert(i, key);
            names.push(cn);
        }

        let mut levels = Vec::with_capacity(view.n_levels() as usize + 2);
        let mut level_intern = HashMap::with_capacity(view.n_levels() as usize + 4);
        for i in 0..view.n_levels() {
            let cl = match view.level(i).unwrap() {
                LevelRef::Zero => CLevel::Zero,
                LevelRef::Succ(a) => CLevel::Succ(a),
                LevelRef::Max(a, b) => CLevel::Max(a, b),
                LevelRef::IMax(a, b) => CLevel::IMax(a, b),
                LevelRef::Param(p) => CLevel::Param(p),
            };
            level_intern.entry(cl).or_insert(i);
            levels.push(cl);
        }

        let mut has_prim_expr = false;
        let mut exprs = Vec::with_capacity(view.n_exprs() as usize + 16);
        let mut expr_loose_cache: Vec<Option<u32>> = Vec::with_capacity(view.n_exprs() as usize + 16);
        let mut expr_intern = HashMap::with_capacity(view.n_exprs() as usize + 16);
        for i in 0..view.n_exprs() {
            let ce = match view.expr(i).unwrap() {
                ExprRef::BVar(b) => CExpr::BVar(b),
                ExprRef::Sort(l) => CExpr::Sort(l),
                ExprRef::Const {
                    name,
                    levels_start,
                    levels_len,
                } => {
                    let ls = view
                        .level_list_iter(levels_start, levels_len)
                        .collect::<Vec<_>>();
                    CExpr::Const(name, ls)
                }
                ExprRef::App { fn_expr, arg_expr } => CExpr::App(fn_expr, arg_expr),
                ExprRef::Lam { ty, body, .. } => CExpr::Lam(ty, body),
                ExprRef::Forall { ty, body, .. } => CExpr::Forall(ty, body),
                ExprRef::Let { ty, val, body, .. } => CExpr::Let(ty, val, body),
                ExprRef::Proj {
                    type_name,
                    field_idx,
                    struct_expr,
                } => {
                    if !v2 {
                        has_prim_expr = true;
                    }
                    CExpr::Proj(type_name, field_idx, struct_expr)
                }
                ExprRef::LitNat(s) => {
                    if !v3 {
                        has_prim_expr = true;
                    }
                    CExpr::LitNat(s.as_bytes().to_vec())
                }
                ExprRef::LitStr(s) => {
                    if !v3 {
                        has_prim_expr = true;
                    }
                    CExpr::LitStr(s.as_bytes().to_vec())
                }
            };
            let lo = Self::compute_expr_loose(&ce, &expr_loose_cache);
            expr_intern.entry(ce.clone()).or_insert(i);
            exprs.push(ce);
            expr_loose_cache.push(lo);
        }

        let mut this = Self {
            v2,
            v3,
            names,
            levels,
            level_intern,
            exprs,
            expr_loose_cache,
            expr_intern,
            steps: Vec::new(),
            step_intern: HashMap::new(),
            eqs: Vec::new(),
            eq_intern: HashMap::new(),
            whnf_memo: HashMap::new(),
            whnf_memo_log: Vec::new(),
            decls: Vec::new(),
            n_prim: 0,
            has_prim_expr,
            env: HashMap::new(),
            name_canon,
            env_by_path: HashMap::new(),
            name_by_path,
            ind_env: HashMap::new(),
            rec_env: HashMap::new(),
            quot_meta: None,
            next_fvar: 0,
            budget_left: MAX_CERT_STEPS_PER_DECL,
            compat_lean4,
            prop_expr: 0,
            zero_lvl: 0,
        };
        let z = this.mk_level(CLevel::Zero);
        this.zero_lvl = z;
        this.prop_expr = this.mk_expr(CExpr::Sort(z));
        this
    }

    fn intern_name_str(&mut self, parent: u32, seg: &[u8]) -> u32 {
        let mut key: Vec<u8> = self.name_canon.get(&parent).cloned().unwrap_or_default();
        key.push(b'S');
        key.extend_from_slice(&(seg.len() as u32).to_le_bytes());
        key.extend_from_slice(seg);
        if let Some(&id) = self.name_by_path.get(&key) {
            return id;
        }
        let id = self.names.len() as u32;
        self.names.push(CName::Str(parent, seg.to_vec()));
        key.shrink_to_fit();
        self.name_by_path.insert(key.clone(), id);
        self.name_canon.insert(id, key);
        id
    }

    fn lookup_name_path(&self, segs: &[&[u8]]) -> Option<u32> {
        let mut key = vec![0u8];
        for s in segs {
            key.push(b'S');
            key.extend_from_slice(&(s.len() as u32).to_le_bytes());
            key.extend_from_slice(s);
        }
        self.name_by_path.get(&key).copied()
    }

    fn fresh_fvar(&mut self) -> (u32, u32) {
        let fid = FVAR_BASE + self.next_fvar;
        self.next_fvar += 1;
        let e = self.mk_expr(CExpr::BVar(fid));
        (fid, e)
    }

    fn mk_apps(&mut self, mut f: u32, args: &[u32]) -> u32 {
        for &a in args {
            f = self.mk_expr(CExpr::App(f, a));
        }
        f
    }

    fn collect_app_spine(&self, mut e: u32) -> (u32, Vec<u32>) {
        let mut args = Vec::new();
        while let CExpr::App(f, a) = self.exprs[e as usize] {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }

    fn abstract_fvar(&mut self, e: u32, fid: u32) -> u32 {
        let mut memo = HashMap::new();
        self.abstract_fvar_rec(e, fid, 0, &mut memo)
    }

    fn abstract_fvar_rec(
        &mut self,
        e: u32,
        fid: u32,
        depth: u32,
        memo: &mut HashMap<(u32, u32), u32>,
    ) -> u32 {
        if let Some(&r) = memo.get(&(e, depth)) {
            return r;
        }
        let node = self.exprs[e as usize].clone();
        let r = match node {
            CExpr::BVar(i) => {
                if i == fid {
                    self.mk_expr(CExpr::BVar(depth))
                } else if i < FVAR_BASE && i >= depth {
                    self.mk_expr(CExpr::BVar(i + 1))
                } else {
                    e
                }
            }
            CExpr::Sort(_) | CExpr::Const(..) | CExpr::LitNat(_) | CExpr::LitStr(_) => e,
            CExpr::App(f, a) => {
                let nf = self.abstract_fvar_rec(f, fid, depth, memo);
                let na = self.abstract_fvar_rec(a, fid, depth, memo);
                self.mk_expr(CExpr::App(nf, na))
            }
            CExpr::Lam(ty, body) => {
                let nt = self.abstract_fvar_rec(ty, fid, depth, memo);
                let nb = self.abstract_fvar_rec(body, fid, depth + 1, memo);
                self.mk_expr(CExpr::Lam(nt, nb))
            }
            CExpr::Forall(ty, body) => {
                let nt = self.abstract_fvar_rec(ty, fid, depth, memo);
                let nb = self.abstract_fvar_rec(body, fid, depth + 1, memo);
                self.mk_expr(CExpr::Forall(nt, nb))
            }
            CExpr::Let(ty, val, body) => {
                let nt = self.abstract_fvar_rec(ty, fid, depth, memo);
                let nv = self.abstract_fvar_rec(val, fid, depth, memo);
                let nb = self.abstract_fvar_rec(body, fid, depth + 1, memo);
                self.mk_expr(CExpr::Let(nt, nv, nb))
            }
            CExpr::Proj(ind, fidx, s) => {
                let ns = self.abstract_fvar_rec(s, fid, depth, memo);
                self.mk_expr(CExpr::Proj(ind, fidx, ns))
            }
        };
        memo.insert((e, depth), r);
        r
    }

    fn contains_const_path(&self, root: u32, target_path: &[u8]) -> bool {
        let mut stack = vec![root];
        let mut seen = std::collections::HashSet::new();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match &self.exprs[e as usize] {
                CExpr::Const(nm, _) => {
                    if self.name_canon.get(nm).map(Vec::as_slice) == Some(target_path) {
                        return true;
                    }
                }
                CExpr::App(f, a) => {
                    stack.push(*f);
                    stack.push(*a);
                }
                CExpr::Lam(t, b) | CExpr::Forall(t, b) => {
                    stack.push(*t);
                    stack.push(*b);
                }
                CExpr::Let(t, v, b) => {
                    stack.push(*t);
                    stack.push(*v);
                    stack.push(*b);
                }
                CExpr::Proj(_, _, s) => stack.push(*s),
                _ => {}
            }
        }
        false
    }

    fn mk_level(&mut self, l: CLevel) -> u32 {
        if let Some(&id) = self.level_intern.get(&l) {
            return id;
        }
        let id = self.levels.len() as u32;
        self.levels.push(l);
        self.level_intern.insert(l, id);
        id
    }

    #[inline]
    fn compute_expr_loose(e: &CExpr, cache: &[Option<u32>]) -> Option<u32> {
        match *e {
            CExpr::BVar(i) => (i < FVAR_BASE).then_some(i + 1),
            CExpr::App(f, a) => Some(cache[f as usize]?.max(cache[a as usize]?)),
            CExpr::Lam(t, b) | CExpr::Forall(t, b) => {
                Some(cache[t as usize]?.max(cache[b as usize]?.saturating_sub(1)))
            }
            CExpr::Let(t, v, b) => Some(
                cache[t as usize]?
                    .max(cache[v as usize]?)
                    .max(cache[b as usize]?.saturating_sub(1)),
            ),
            CExpr::Proj(_, _, s) => cache[s as usize],
            _ => Some(0),
        }
    }

    fn mk_expr(&mut self, e: CExpr) -> u32 {
        if let Some(&id) = self.expr_intern.get(&e) {
            return id;
        }
        let id = self.exprs.len() as u32;
        let lo = Self::compute_expr_loose(&e, &self.expr_loose_cache);
        self.exprs.push(e.clone());
        self.expr_loose_cache.push(lo);
        self.expr_intern.insert(e, id);
        id
    }

    fn push_step(&mut self, s: CStep) -> u32 {
        if matches!(s, CStep::Prim(..)) {
            self.n_prim += 1;
            let id = self.steps.len() as u32;
            self.steps.push(s);
            return id;
        }
        if let Some(&id) = self.step_intern.get(&s) {
            return id;
        }
        let id = self.steps.len() as u32;
        self.step_intern.insert(s.clone(), id);
        self.steps.push(s);
        id
    }

    fn push_eq(&mut self, q: CEq) -> u32 {
        if matches!(q, CEq::Prim(..)) {
            self.n_prim += 1;
            let id = self.eqs.len() as u32;
            self.eqs.push(q);
            return id;
        }
        if let Some(&id) = self.eq_intern.get(&q) {
            return id;
        }
        let id = self.eqs.len() as u32;
        self.eq_intern.insert(q.clone(), id);
        self.eqs.push(q);
        id
    }

    fn rollback_eq_steps(&mut self, saved_eqs: usize, saved_steps: usize) {
        if self.eqs.len() > saved_eqs {
            for q in &self.eqs[saved_eqs..] {
                if !matches!(q, CEq::Prim(..)) {
                    self.eq_intern.remove(q);
                }
            }
            self.eqs.truncate(saved_eqs);
        }
        if self.steps.len() > saved_steps {
            for s in &self.steps[saved_steps..] {
                if !matches!(s, CStep::Prim(..)) {
                    self.step_intern.remove(s);
                }
            }
            self.steps.truncate(saved_steps);
        }
        while let Some(&(_, eq_len)) = self.whnf_memo_log.last() {
            if eq_len > saved_eqs {
                let (key, _) = self.whnf_memo_log.pop().unwrap();
                self.whnf_memo.remove(&key);
            } else {
                break;
            }
        }
    }

    fn eq_trans(&mut self, a: u32, b: u32, ea: u32, eb: u32, ec: u32) -> u32 {
        if ea == eb {
            b
        } else if eb == ec {
            a
        } else {
            self.push_eq(CEq::Trans(a, b))
        }
    }

    fn level_is_zero(&self, l: u32, depth: usize) -> bool {
        if depth > MAX_LEVEL_DEPTH {
            return false;
        }
        match self.levels[l as usize] {
            CLevel::Zero => true,
            CLevel::Succ(_) | CLevel::Param(_) => false,
            CLevel::Max(a, b) => {
                self.level_is_zero(a, depth + 1) && self.level_is_zero(b, depth + 1)
            }
            CLevel::IMax(_, b) => self.level_is_zero(b, depth + 1),
        }
    }

    fn level_is_nonzero(&self, l: u32, depth: usize) -> bool {
        if depth > MAX_LEVEL_DEPTH {
            return false;
        }
        match self.levels[l as usize] {
            CLevel::Zero | CLevel::Param(_) => false,
            CLevel::Succ(_) => true,
            CLevel::Max(a, b) => {
                self.level_is_nonzero(a, depth + 1) || self.level_is_nonzero(b, depth + 1)
            }
            CLevel::IMax(_, b) => self.level_is_nonzero(b, depth + 1),
        }
    }

    fn level_norm(&mut self, l: u32, depth: usize) -> u32 {
        if depth > MAX_LEVEL_DEPTH {
            return l;
        }
        match self.levels[l as usize] {
            CLevel::Zero | CLevel::Param(_) => l,
            CLevel::Succ(a) => {
                let na = self.level_norm(a, depth + 1);
                self.mk_level(CLevel::Succ(na))
            }
            CLevel::Max(a, b) => {
                let na = self.level_norm(a, depth + 1);
                let nb = self.level_norm(b, depth + 1);
                if na == nb {
                    return na;
                }
                if self.level_is_zero(na, 0) {
                    return nb;
                }
                if self.level_is_zero(nb, 0) {
                    return na;
                }
                if let (CLevel::Succ(a1), CLevel::Succ(b1)) =
                    (self.levels[na as usize], self.levels[nb as usize])
                {
                    let inner = self.mk_level(CLevel::Max(a1, b1));
                    let ni = self.level_norm(inner, depth + 1);
                    return self.mk_level(CLevel::Succ(ni));
                }
                self.mk_level(CLevel::Max(na, nb))
            }
            CLevel::IMax(a, b) => {
                let na = self.level_norm(a, depth + 1);
                let nb = self.level_norm(b, depth + 1);
                if self.level_is_zero(nb, 0) {
                    return self.zero_lvl;
                }
                if self.level_is_nonzero(nb, 0) {
                    let m = self.mk_level(CLevel::Max(na, nb));
                    return self.level_norm(m, depth + 1);
                }
                if na == nb || self.level_is_zero(na, 0) {
                    return nb;
                }
                if let CLevel::Succ(inner) = self.levels[na as usize] {
                    if self.level_is_zero(inner, 0) {
                        return nb;
                    }
                }
                self.mk_level(CLevel::IMax(na, nb))
            }
        }
    }

    fn level_offset(&self, l: u32, depth: usize) -> (u32, u32) {
        if depth > MAX_LEVEL_DEPTH {
            return (l, 0);
        }
        match self.levels[l as usize] {
            CLevel::Succ(a) => {
                let (base, k) = self.level_offset(a, depth + 1);
                (base, k + 1)
            }
            _ => (l, 0),
        }
    }

    fn level_geq(&mut self, a: u32, b: u32, depth: usize) -> bool {
        if depth > MAX_LEVEL_DEPTH {
            return false;
        }
        if a == b {
            return true;
        }
        let na = self.level_norm(a, 0);
        let nb = self.level_norm(b, 0);
        if na == nb || self.level_is_zero(nb, 0) {
            return true;
        }
        let (base_a, ka) = self.level_offset(na, 0);
        let (base_b, kb) = self.level_offset(nb, 0);
        if base_a == base_b && ka >= kb {
            return true;
        }
        if self.levels[base_b as usize] == CLevel::Zero && ka >= kb {
            return true;
        }
        match self.levels[nb as usize] {
            CLevel::Max(b1, b2) => {
                self.level_geq(na, b1, depth + 1) && self.level_geq(na, b2, depth + 1)
            }
            CLevel::IMax(b1, b2) => {
                if self.level_is_zero(b1, 0)
                    || matches!(self.levels[b1 as usize], CLevel::Succ(x) if self.level_is_zero(x, 0))
                {
                    self.level_geq(na, b2, depth + 1)
                } else {
                    self.level_geq(na, b1, depth + 1) && self.level_geq(na, b2, depth + 1)
                }
            }
            _ => match self.levels[na as usize] {
                CLevel::Max(a1, a2) => {
                    self.level_geq(a1, nb, depth + 1) || self.level_geq(a2, nb, depth + 1)
                }
                CLevel::IMax(a1, a2) => {
                    if self.level_is_nonzero(a2, 0) {
                        self.level_geq(a1, nb, depth + 1) || self.level_geq(a2, nb, depth + 1)
                    } else {
                        false
                    }
                }
                _ => {
                    if ka > 0 && kb > 0 {
                        self.level_geq(base_a, base_b, depth + 1) && ka >= kb
                    } else {
                        false
                    }
                }
            },
        }
    }

    fn level_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        self.level_geq(a, b, 0) && self.level_geq(b, a, 0)
    }

    fn subst_level(&mut self, l: u32, lparams: &[u32], ls: &[u32], memo: &mut HashMap<u32, u32>) -> u32 {
        if lparams.is_empty() {
            return l;
        }
        if let Some(&r) = memo.get(&l) {
            return r;
        }
        let r = match self.levels[l as usize] {
            CLevel::Zero => l,
            CLevel::Succ(a) => {
                let sa = self.subst_level(a, lparams, ls, memo);
                self.mk_level(CLevel::Succ(sa))
            }
            CLevel::Max(a, b) => {
                let sa = self.subst_level(a, lparams, ls, memo);
                let sb = self.subst_level(b, lparams, ls, memo);
                self.mk_level(CLevel::Max(sa, sb))
            }
            CLevel::IMax(a, b) => {
                let sa = self.subst_level(a, lparams, ls, memo);
                let sb = self.subst_level(b, lparams, ls, memo);
                self.mk_level(CLevel::IMax(sa, sb))
            }
            CLevel::Param(p) => {
                let pk = &self.name_canon[&p];
                let mut found = l;
                for (&lp, &lv) in lparams.iter().zip(ls.iter()) {
                    if &self.name_canon[&lp] == pk {
                        found = lv;
                        break;
                    }
                }
                found
            }
        };
        memo.insert(l, r);
        r
    }

    fn subst_expr_levels(&mut self, e: u32, lparams: &[u32], ls: &[u32]) -> u32 {
        if lparams.is_empty() {
            return e;
        }
        let mut lmemo = HashMap::new();
        let mut ememo = HashMap::new();
        self.subst_expr_levels_rec(e, lparams, ls, &mut lmemo, &mut ememo)
    }

    fn subst_expr_levels_rec(
        &mut self,
        e: u32,
        lparams: &[u32],
        ls: &[u32],
        lmemo: &mut HashMap<u32, u32>,
        ememo: &mut HashMap<u32, u32>,
    ) -> u32 {
        if let Some(&r) = ememo.get(&e) {
            return r;
        }
        let node = self.exprs[e as usize].clone();
        let r = match node {
            CExpr::BVar(_) | CExpr::LitNat(_) | CExpr::LitStr(_) => e,
            CExpr::Sort(l) => {
                let sl = self.subst_level(l, lparams, ls, lmemo);
                self.mk_expr(CExpr::Sort(sl))
            }
            CExpr::Const(nm, cls) => {
                let nls = cls
                    .into_iter()
                    .map(|l| self.subst_level(l, lparams, ls, lmemo))
                    .collect();
                self.mk_expr(CExpr::Const(nm, nls))
            }
            CExpr::App(f, a) => {
                let sf = self.subst_expr_levels_rec(f, lparams, ls, lmemo, ememo);
                let sa = self.subst_expr_levels_rec(a, lparams, ls, lmemo, ememo);
                self.mk_expr(CExpr::App(sf, sa))
            }
            CExpr::Lam(ty, body) => {
                let st = self.subst_expr_levels_rec(ty, lparams, ls, lmemo, ememo);
                let sb = self.subst_expr_levels_rec(body, lparams, ls, lmemo, ememo);
                self.mk_expr(CExpr::Lam(st, sb))
            }
            CExpr::Forall(ty, body) => {
                let st = self.subst_expr_levels_rec(ty, lparams, ls, lmemo, ememo);
                let sb = self.subst_expr_levels_rec(body, lparams, ls, lmemo, ememo);
                self.mk_expr(CExpr::Forall(st, sb))
            }
            CExpr::Let(ty, val, body) => {
                let st = self.subst_expr_levels_rec(ty, lparams, ls, lmemo, ememo);
                let sv = self.subst_expr_levels_rec(val, lparams, ls, lmemo, ememo);
                let sb = self.subst_expr_levels_rec(body, lparams, ls, lmemo, ememo);
                self.mk_expr(CExpr::Let(st, sv, sb))
            }
            CExpr::Proj(ind, fidx, s) => {
                let ss = self.subst_expr_levels_rec(s, lparams, ls, lmemo, ememo);
                self.mk_expr(CExpr::Proj(ind, fidx, ss))
            }
        };
        ememo.insert(e, r);
        r
    }

    fn lift(&mut self, e: u32, amount: u32, cutoff: u32) -> u32 {
        if amount == 0 {
            return e;
        }
        let mut memo = HashMap::new();
        self.lift_rec(e, amount, cutoff, &mut memo)
    }

    fn lift_rec(&mut self, e: u32, amount: u32, cutoff: u32, memo: &mut HashMap<(u32, u32), u32>) -> u32 {
        if let Some(&r) = memo.get(&(e, cutoff)) {
            return r;
        }
        let node = self.exprs[e as usize].clone();
        let r = match node {
            CExpr::BVar(i) => {
                if i < FVAR_BASE && i >= cutoff {
                    self.mk_expr(CExpr::BVar(i + amount))
                } else {
                    e
                }
            }
            CExpr::Sort(_) | CExpr::Const(..) | CExpr::LitNat(_) | CExpr::LitStr(_) => e,
            CExpr::App(f, a) => {
                let lf = self.lift_rec(f, amount, cutoff, memo);
                let la = self.lift_rec(a, amount, cutoff, memo);
                self.mk_expr(CExpr::App(lf, la))
            }
            CExpr::Lam(ty, body) => {
                let lt = self.lift_rec(ty, amount, cutoff, memo);
                let lb = self.lift_rec(body, amount, cutoff + 1, memo);
                self.mk_expr(CExpr::Lam(lt, lb))
            }
            CExpr::Forall(ty, body) => {
                let lt = self.lift_rec(ty, amount, cutoff, memo);
                let lb = self.lift_rec(body, amount, cutoff + 1, memo);
                self.mk_expr(CExpr::Forall(lt, lb))
            }
            CExpr::Let(ty, val, body) => {
                let lt = self.lift_rec(ty, amount, cutoff, memo);
                let lv = self.lift_rec(val, amount, cutoff, memo);
                let lb = self.lift_rec(body, amount, cutoff + 1, memo);
                self.mk_expr(CExpr::Let(lt, lv, lb))
            }
            CExpr::Proj(ind, fidx, s) => {
                let ls = self.lift_rec(s, amount, cutoff, memo);
                self.mk_expr(CExpr::Proj(ind, fidx, ls))
            }
        };
        memo.insert((e, cutoff), r);
        r
    }

    fn inst(&mut self, body: u32, arg: u32) -> u32 {
        let mut memo = HashMap::new();
        self.inst_rec(body, arg, 0, &mut memo)
    }

    fn inst_rec(&mut self, e: u32, arg: u32, depth: u32, memo: &mut HashMap<(u32, u32), u32>) -> u32 {
        if let Some(&r) = memo.get(&(e, depth)) {
            return r;
        }
        let node = self.exprs[e as usize].clone();
        let r = match node {
            CExpr::BVar(i) => {
                if i == depth {
                    self.lift(arg, depth, 0)
                } else if i < FVAR_BASE && i > depth {
                    self.mk_expr(CExpr::BVar(i - 1))
                } else {
                    e
                }
            }
            CExpr::Sort(_) | CExpr::Const(..) | CExpr::LitNat(_) | CExpr::LitStr(_) => e,
            CExpr::App(f, a) => {
                let nf = self.inst_rec(f, arg, depth, memo);
                let na = self.inst_rec(a, arg, depth, memo);
                self.mk_expr(CExpr::App(nf, na))
            }
            CExpr::Lam(ty, b) => {
                let nt = self.inst_rec(ty, arg, depth, memo);
                let nb = self.inst_rec(b, arg, depth + 1, memo);
                self.mk_expr(CExpr::Lam(nt, nb))
            }
            CExpr::Forall(ty, b) => {
                let nt = self.inst_rec(ty, arg, depth, memo);
                let nb = self.inst_rec(b, arg, depth + 1, memo);
                self.mk_expr(CExpr::Forall(nt, nb))
            }
            CExpr::Let(ty, val, b) => {
                let nt = self.inst_rec(ty, arg, depth, memo);
                let nv = self.inst_rec(val, arg, depth, memo);
                let nb = self.inst_rec(b, arg, depth + 1, memo);
                self.mk_expr(CExpr::Let(nt, nv, nb))
            }
            CExpr::Proj(ind, fidx, s) => {
                let ns = self.inst_rec(s, arg, depth, memo);
                self.mk_expr(CExpr::Proj(ind, fidx, ns))
            }
        };
        memo.insert((e, depth), r);
        r
    }

    fn lookup_env(&self, name: u32) -> Option<&EnvEntry> {
        if let Some(e) = self.env.get(&name) {
            return Some(e);
        }
        let path = self.name_canon.get(&name)?;
        let &canon_id = self.env_by_path.get(path)?;
        self.env.get(&canon_id)
    }

    fn spend(&mut self) -> bool {
        if self.budget_left == 0 {
            return false;
        }
        self.budget_left -= 1;
        true
    }

    /// Proof-producing WHNF: returns `(whnf_expr, eq_id)` where `eq_id : e ≡ whnf_expr`.
    fn whnf(&mut self, ctx: &[LocalEntry], e: u32, depth: usize) -> (u32, u32) {
        if let Some(&hit) = self.whnf_memo.get(&e) {
            return hit;
        }
        if depth > MAX_CERT_DEPTH || !self.spend() {
            let eq = self.push_eq(CEq::Prim("budget", e, e));
            return (e, eq);
        }
        let saved_prim = self.n_prim;
        let is_closed = self.expr_loose(e) == Some(0);
        let mut cur = e;
        let mut acc_eq = self.push_eq(CEq::Refl(e));
        let mut steps = 0usize;
        while steps < 512 {
            steps += 1;
            if steps > 1 && !self.spend() {
                break;
            }
            let node = self.exprs[cur as usize].clone();
            match node {
                CExpr::BVar(idx) => {
                    let pos = ctx.len().checked_sub(1 + idx as usize);
                    if let Some(val) = pos.and_then(|p| ctx[p].val) {
                        let lifted = self.lift(val, idx + 1, 0);
                        let q = self.push_eq(CEq::DeltaLocal(idx));
                        acc_eq = self.eq_trans(acc_eq, q, e, cur, lifted);
                        cur = lifted;
                        continue;
                    }
                    break;
                }
                CExpr::Const(nm, ref ls) => {
                    if let Some(entry) = self.lookup_env(nm).cloned() {
                        if entry.reducible {
                            if let Some(val) = entry.val {
                                let unfolded = self.subst_expr_levels(val, &entry.lparams, ls);
                                let q = self.push_eq(CEq::DeltaConst(nm, ls.clone()));
                                acc_eq = self.eq_trans(acc_eq, q, e, cur, unfolded);
                                cur = unfolded;
                                continue;
                            }
                        }
                    }
                    break;
                }
                CExpr::Let(ty, val, body) => {
                    let next = self.inst(body, val);
                    let q = self.push_eq(CEq::Zeta(ty, val, body));
                    acc_eq = self.eq_trans(acc_eq, q, e, cur, next);
                    cur = next;
                }
                CExpr::Proj(ind_nm, fld, s) if self.v2 => {
                    let Some(ind_path) = self.name_canon.get(&ind_nm).cloned() else {
                        break;
                    };
                    let Some(meta) = self.ind_env.get(&ind_path).cloned() else {
                        break;
                    };
                    if meta.num_indices != 0 || meta.ctors.len() != 1 || fld >= meta.ctors[0].2 {
                        break;
                    }
                    let (ctor_nm, _, num_fields) = meta.ctors[0];
                    let ctor_path = self.name_canon.get(&ctor_nm).cloned();
                    let (sh, sargs) = self.collect_app_spine(s);
                    if let CExpr::Const(snm, sls) = self.exprs[sh as usize].clone() {
                        if self.name_canon.get(&snm) == ctor_path.as_ref()
                            && sargs.len() == (meta.num_params + num_fields) as usize
                        {
                            let next = sargs[(meta.num_params + fld) as usize];
                            let q = self.push_eq(CEq::ProjRed {
                                ind_nm,
                                fld,
                                ctor_nm: snm,
                                ls: sls,
                                args: sargs,
                            });
                            acc_eq = self.eq_trans(acc_eq, q, e, cur, next);
                            cur = next;
                            continue;
                        }
                    }
                    if self.v3 {
                        let saved_prim = self.n_prim;
                        let (ws, q_s) = self.whnf(ctx, s, depth + 1);
                        if self.n_prim == saved_prim && ws != s {
                            let (wsh, wsargs) = self.collect_app_spine(ws);
                            if let CExpr::Const(wsnm, wsls) = self.exprs[wsh as usize].clone() {
                                if self.name_canon.get(&wsnm) == ctor_path.as_ref()
                                    && wsargs.len() == (meta.num_params + num_fields) as usize
                                {
                                    let mid = self.mk_expr(CExpr::Proj(ind_nm, fld, ws));
                                    let cpj = self.push_eq(CEq::CongProj {
                                        ind_nm,
                                        fld,
                                        seq: q_s,
                                    });
                                    let next = wsargs[(meta.num_params + fld) as usize];
                                    let prj = self.push_eq(CEq::ProjRed {
                                        ind_nm,
                                        fld,
                                        ctor_nm: wsnm,
                                        ls: wsls,
                                        args: wsargs,
                                    });
                                    let q_step = self.eq_trans(cpj, prj, cur, mid, next);
                                    acc_eq = self.eq_trans(acc_eq, q_step, e, cur, next);
                                    cur = next;
                                    continue;
                                }
                            }
                        }
                    }
                    break;
                }
                CExpr::App(f, a) => {
                    // Check v2 iota / Quot.lift reduction BEFORE walking into head (since rec/lift are opaque).
                    if self.v2 {
                        let (head, mut spine) = self.collect_app_spine(cur);
                        if let CExpr::Const(hnm, hls) = self.exprs[head as usize].clone() {
                            if let Some(hpath) = self.name_canon.get(&hnm).cloned() {
                                // Case 1: Quot.lift.{u,v} α r β f h q [extra...]
                                if let Some(qm) = self.quot_meta {
                                    let lift_path = self.name_canon.get(&qm.lift_nm).cloned();
                                    let mk_path = self.name_canon.get(&qm.mk_nm).cloned();
                                    if lift_path.as_ref() == Some(&hpath) && hls.len() == 2 && spine.len() >= 6 {
                                        let q_arg = spine[5];
                                        let saved_prim = self.n_prim;
                                        let (wq, q_eq) = self.whnf(ctx, q_arg, depth + 1);
                                        if self.n_prim == saved_prim {
                                            let (qh, qargs) = self.collect_app_spine(wq);
                                            if let CExpr::Const(qnm, _) = self.exprs[qh as usize].clone() {
                                                if self.name_canon.get(&qnm) == mk_path.as_ref() && qargs.len() == 3 {
                                                    let alpha = spine[0];
                                                    let rel = spine[1];
                                                    let beta = spine[2];
                                                    let func = spine[3];
                                                    let hproof = spine[4];
                                                    let a_val = qargs[2];
                                                    let prefix5 = self.mk_apps(head, &spine[..5]);
                                                    let lift_red = self.mk_expr(CExpr::App(prefix5, wq));
                                                    let mut step_eq = if wq == q_arg {
                                                        self.push_eq(CEq::QuotRed {
                                                            quot_lift_nm: hnm,
                                                            l_u: hls[0],
                                                            l_v: hls[1],
                                                            alpha,
                                                            rel,
                                                            beta,
                                                            f: func,
                                                            h: hproof,
                                                            a_val,
                                                        })
                                                    } else {
                                                        let r_pre = self.push_eq(CEq::Refl(prefix5));
                                                        let cong_q = self.push_eq(CEq::CongApp(r_pre, q_eq));
                                                        let qr = self.push_eq(CEq::QuotRed {
                                                            quot_lift_nm: hnm,
                                                            l_u: hls[0],
                                                            l_v: hls[1],
                                                            alpha,
                                                            rel,
                                                            beta,
                                                            f: func,
                                                            h: hproof,
                                                            a_val,
                                                        });
                                                        let lhs_full = lift_red;
                                                        let rhs_qr = self.mk_expr(CExpr::App(func, a_val));
                                                        self.eq_trans(cong_q, qr, cur, lhs_full, rhs_qr)
                                                    };
                                                    let mut lhs_cur = self.mk_expr(CExpr::App(prefix5, q_arg));
                                                    let mut rhs_cur = self.mk_expr(CExpr::App(func, a_val));
                                                    for &extra in &spine[6..] {
                                                        let re = self.push_eq(CEq::Refl(extra));
                                                        step_eq = self.push_eq(CEq::CongApp(step_eq, re));
                                                        lhs_cur = self.mk_expr(CExpr::App(lhs_cur, extra));
                                                        rhs_cur = self.mk_expr(CExpr::App(rhs_cur, extra));
                                                    }
                                                    acc_eq = self.eq_trans(acc_eq, step_eq, e, cur, rhs_cur);
                                                    cur = rhs_cur;
                                                    continue;
                                                }
                                            }
                                        }
                                    }
                                }
                                // Case 1.5 (v3): Nat literal arithmetic/comparison `Nat.<op> a b [extra...]`
                                if self.v3 && hls.is_empty() && spine.len() >= 2 {
                                    if let Some(op) = self.nat_op_tag(hnm) {
                                        let saved_prim = self.n_prim;
                                        let saved_st = self.steps.len();
                                        let saved_eq = self.eqs.len();
                                        if let (Some((da, a_lit, qa)), Some((db, b_lit, qb))) = (
                                            self.whnf_to_nat_lit(ctx, spine[0], depth + 1),
                                            self.whnf_to_nat_lit(ctx, spine[1], depth + 1),
                                        ) {
                                            if self.n_prim == saved_prim {
                                                if let Some(res_ex) = self.eval_nat_op(op, &da, &db) {
                                                    let r_op = self.push_eq(CEq::Refl(head));
                                                    let app1_eq = self.push_eq(CEq::CongApp(r_op, qa));
                                                    let mut pre_eq = self.push_eq(CEq::CongApp(app1_eq, qb));
                                                    let op_a_lit = self.mk_expr(CExpr::App(head, a_lit));
                                                    let op_ab_lit = self.mk_expr(CExpr::App(op_a_lit, b_lit));
                                                    let lo = self.push_eq(CEq::LitNatOp {
                                                        op,
                                                        op_nm: hnm,
                                                        a_ex: a_lit,
                                                        b_ex: b_lit,
                                                        res_ex,
                                                    });
                                                    let op_ab = self.mk_apps(head, &spine[..2]);
                                                    let mut step_eq = self.eq_trans(pre_eq, lo, op_ab, op_ab_lit, res_ex);
                                                    let mut rhs_cur = res_ex;
                                                    for &extra in &spine[2..] {
                                                        let re = self.push_eq(CEq::Refl(extra));
                                                        step_eq = self.push_eq(CEq::CongApp(step_eq, re));
                                                        rhs_cur = self.mk_expr(CExpr::App(rhs_cur, extra));
                                                    }
                                                    let _ = &mut pre_eq;
                                                    acc_eq = self.eq_trans(acc_eq, step_eq, e, cur, rhs_cur);
                                                    cur = rhs_cur;
                                                    continue;
                                                }
                                            }
                                        }
                                        self.rollback_eq_steps(saved_eq, saved_st);
                                        self.n_prim = saved_prim;
                                    }
                                }
                                // Case 2: Recursor iota reduction `I.rec.{ls} params motives minors indices major [extra...]`
                                if let Some(rmeta) = self.rec_env.get(&hpath).cloned() {
                                    let prefix_len = (rmeta.num_params + rmeta.num_motives + rmeta.num_minors) as usize;
                                    let major_pos = prefix_len + rmeta.num_indices as usize;
                                    if hls.len() == rmeta.lparams.len() && spine.len() > major_pos {
                                        let major_arg = spine[major_pos];
                                        let saved_prim = self.n_prim;
                                        let (mut wmajor, mut maj_eq) = self.whnf(ctx, major_arg, depth + 1);
                                        if self.v3 && self.n_prim == saved_prim {
                                            if let CExpr::LitNat(ref digits) = self.exprs[wmajor as usize].clone() {
                                                if let Some(unfolded) = self.expand_nat_lit_expr(digits) {
                                                    let ln = self.push_eq(CEq::LitNatStep(wmajor));
                                                    maj_eq = self.eq_trans(maj_eq, ln, major_arg, wmajor, unfolded);
                                                    wmajor = unfolded;
                                                }
                                            } else if let CExpr::LitStr(ref bytes) = self.exprs[wmajor as usize].clone() {
                                                if let Some((of_list_nm, unfolded)) = self.expand_str_lit_expr(bytes) {
                                                    let ls_eq = self.push_eq(CEq::LitStrStep(wmajor, of_list_nm));
                                                    maj_eq = self.eq_trans(maj_eq, ls_eq, major_arg, wmajor, unfolded);
                                                    wmajor = unfolded;
                                                }
                                            }
                                        }
                                        if self.n_prim == saved_prim {
                                            let (mh, margs) = self.collect_app_spine(wmajor);
                                            if let CExpr::Const(mnm, _) = self.exprs[mh as usize].clone() {
                                                let mpath = self.name_canon.get(&mnm);
                                                if let Some(rule) = rmeta.rules.iter().find(|r| {
                                                    self.name_canon.get(&r.ctor_nm) == mpath
                                                }) {
                                                    let expected_fields = (rule.total_lams as usize) - prefix_len;
                                                    let ctor_np = rule.ctor_num_params as usize;
                                                    let expected_margs = ctor_np + expected_fields;
                                                    if margs.len() == expected_margs {
                                                        // Build reduced RHS by instantiating rule.rhs levels & beta-reducing outer lambdas.
                                                        let mut rhs_cur = self.subst_expr_levels(rule.rhs, &rmeta.lparams, &hls);
                                                        let mut iota_args: Vec<u32> = Vec::with_capacity(prefix_len + expected_fields);
                                                        iota_args.extend_from_slice(&spine[..prefix_len]);
                                                        iota_args.extend_from_slice(&margs[ctor_np..]);
                                                        for &ia in &iota_args {
                                                            if let CExpr::Lam(_, body) = self.exprs[rhs_cur as usize] {
                                                                rhs_cur = self.inst(body, ia);
                                                            }
                                                        }
                                                        let head_to_idx = self.mk_apps(head, &spine[..major_pos]);
                                                        let mut step_eq = if wmajor == major_arg {
                                                            self.push_eq(CEq::Iota {
                                                                rec_nm: hnm,
                                                                ls: hls.clone(),
                                                                args: spine[..=major_pos].to_vec(),
                                                            })
                                                        } else {
                                                            let r_pre = self.push_eq(CEq::Refl(head_to_idx));
                                                            let cong_m = self.push_eq(CEq::CongApp(r_pre, maj_eq));
                                                            let mid_e = self.mk_expr(CExpr::App(head_to_idx, wmajor));
                                                            spine[major_pos] = wmajor;
                                                            let io = self.push_eq(CEq::Iota {
                                                                rec_nm: hnm,
                                                                ls: hls.clone(),
                                                                args: spine[..=major_pos].to_vec(),
                                                            });
                                                            self.eq_trans(cong_m, io, cur, mid_e, rhs_cur)
                                                        };
                                                        for &extra in &spine[major_pos + 1..] {
                                                            let re = self.push_eq(CEq::Refl(extra));
                                                            step_eq = self.push_eq(CEq::CongApp(step_eq, re));
                                                            rhs_cur = self.mk_expr(CExpr::App(rhs_cur, extra));
                                                        }
                                                        acc_eq = self.eq_trans(acc_eq, step_eq, e, cur, rhs_cur);
                                                        cur = rhs_cur;
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let (wf, wf_eq) = self.whnf(ctx, f, depth + 1);
                    let mid = if wf == f {
                        cur
                    } else {
                        let m = self.mk_expr(CExpr::App(wf, a));
                        let ra = self.push_eq(CEq::Refl(a));
                        let cong = self.push_eq(CEq::CongApp(wf_eq, ra));
                        acc_eq = self.eq_trans(acc_eq, cong, e, cur, m);
                        m
                    };
                    if let CExpr::Lam(dom, body) = self.exprs[wf as usize] {
                        let next = self.inst(body, a);
                        let bt = self.push_eq(CEq::Beta(dom, body, a));
                        acc_eq = self.eq_trans(acc_eq, bt, e, mid, next);
                        cur = next;
                        continue;
                    }
                    cur = mid;
                    break;
                }
                _ => break,
            }
        }
        if is_closed && steps < 512 && self.n_prim == saved_prim && self.budget_left > 0 {
            self.whnf_memo.insert(e, (cur, acc_eq));
            self.whnf_memo_log.push((e, self.eqs.len()));
        }
        (cur, acc_eq)
    }

    /// Infer type of `e` returning `(ty_expr, step_id)`.
    fn infer(&mut self, ctx: &mut Vec<LocalEntry>, e: u32, depth: usize) -> (u32, u32) {
        if depth > MAX_CERT_DEPTH || !self.spend() {
            let s = self.push_step(CStep::Prim("budget", e, self.prop_expr));
            return (self.prop_expr, s);
        }
        let node = self.exprs[e as usize].clone();
        match node {
            CExpr::BVar(idx) => {
                let ty = ctx
                    .len()
                    .checked_sub(1 + idx as usize)
                    .map(|p| self.lift(ctx[p].ty, idx + 1, 0))
                    .unwrap_or(self.prop_expr);
                let s = self.push_step(CStep::BVar(idx, ty));
                (ty, s)
            }
            CExpr::Sort(l) => {
                let sl = self.mk_level(CLevel::Succ(l));
                let ty = self.mk_expr(CExpr::Sort(sl));
                let s = self.push_step(CStep::Sort(l));
                (ty, s)
            }
            CExpr::Const(nm, ls) => {
                if let Some(entry) = self.lookup_env(nm).cloned() {
                    let ty = self.subst_expr_levels(entry.ty, &entry.lparams, &ls);
                    let s = self.push_step(CStep::Const(nm, ls));
                    (ty, s)
                } else {
                    let s = self.push_step(CStep::Prim("const_ext", e, self.prop_expr));
                    (self.prop_expr, s)
                }
            }
            CExpr::App(f, a) => {
                let (fty, f_s) = self.infer(ctx, f, depth + 1);
                let (wfty, wf_eq) = self.whnf(ctx, fty, depth + 1);
                let fn_s = if wfty == fty {
                    f_s
                } else {
                    self.push_step(CStep::Conv(f_s, wf_eq))
                };
                if let CExpr::Forall(dom, cod) = self.exprs[wfty as usize] {
                    let (aty, a_s) = self.infer(ctx, a, depth + 1);
                    let arg_eq = self.prove_def_eq(ctx, aty, dom, depth + 1);
                    let res_ty = self.inst(cod, a);
                    let s = self.push_step(CStep::App(fn_s, a_s, arg_eq));
                    (res_ty, s)
                } else {
                    let s = self.push_step(CStep::Prim("app_nonpi", e, self.prop_expr));
                    (self.prop_expr, s)
                }
            }
            CExpr::Lam(dom, body) => {
                let (_dom_sort, dom_s) = self.ensure_sort(ctx, dom, depth + 1);
                ctx.push(LocalEntry { ty: dom, val: None });
                let (cod, body_s) = self.infer(ctx, body, depth + 1);
                ctx.pop();
                let ty = self.mk_expr(CExpr::Forall(dom, cod));
                let s = self.push_step(CStep::Lam(dom, dom_s, body_s));
                (ty, s)
            }
            CExpr::Forall(dom, cod) => {
                let (l1, dom_s) = self.ensure_sort(ctx, dom, depth + 1);
                ctx.push(LocalEntry { ty: dom, val: None });
                let (l2, cod_s) = self.ensure_sort(ctx, cod, depth + 1);
                ctx.pop();
                let res_l = self.mk_level(CLevel::IMax(l1, l2));
                let ty = self.mk_expr(CExpr::Sort(res_l));
                let s = self.push_step(CStep::Pi(dom, dom_s, cod_s));
                (ty, s)
            }
            CExpr::Let(ty, val, body) => {
                let (_sort, ty_s) = self.ensure_sort(ctx, ty, depth + 1);
                let (vty, val_s) = self.infer(ctx, val, depth + 1);
                let val_eq = self.prove_def_eq(ctx, vty, ty, depth + 1);
                ctx.push(LocalEntry { ty, val: Some(val) });
                let (bty, body_s) = self.infer(ctx, body, depth + 1);
                ctx.pop();
                let res_ty = self.inst(bty, val);
                let s = self.push_step(CStep::Let(ty, val, ty_s, val_s, val_eq, body_s));
                (res_ty, s)
            }
            CExpr::Proj(ind_nm, fld, s) => {
                if self.v2 {
                    if let Some((res_ty, step)) = self.try_infer_proj_v2(ctx, ind_nm, fld, s, depth) {
                        return (res_ty, step);
                    }
                }
                let s = self.push_step(CStep::Prim("proj", e, self.prop_expr));
                (self.prop_expr, s)
            }
            CExpr::LitNat(_) => {
                if self.v3 {
                    if let Some(nat_nm) = self.lookup_name_path(&[b"Nat"]) {
                        let s = self.push_step(CStep::LitNat(e, nat_nm));
                        let ty = self.mk_expr(CExpr::Const(nat_nm, Vec::new()));
                        return (ty, s);
                    }
                }
                let s = self.push_step(CStep::Prim("litnat", e, self.prop_expr));
                (self.prop_expr, s)
            }
            CExpr::LitStr(ref bytes) => {
                if self.v3 && core::str::from_utf8(bytes).is_ok() {
                    if let Some(str_nm) = self.lookup_name_path(&[b"String"]) {
                        let s = self.push_step(CStep::LitStr(e, str_nm));
                        let ty = self.mk_expr(CExpr::Const(str_nm, Vec::new()));
                        return (ty, s);
                    }
                }
                let s = self.push_step(CStep::Prim("litstr", e, self.prop_expr));
                (self.prop_expr, s)
            }
        }
    }

    fn ensure_sort(&mut self, ctx: &mut Vec<LocalEntry>, e: u32, depth: usize) -> (u32, u32) {
        let (ty, s) = self.infer(ctx, e, depth + 1);
        let (wty, eq) = self.whnf(ctx, ty, depth + 1);
        let cs = if wty == ty {
            s
        } else {
            self.push_step(CStep::Conv(s, eq))
        };
        if let CExpr::Sort(l) = self.exprs[wty as usize] {
            (l, cs)
        } else {
            let ps = self.push_step(CStep::Prim("sort_expected", e, self.prop_expr));
            (self.zero_lvl, ps)
        }
    }

    /// Try genuine definitional equality proof; falls back to `EQ PR` only on
    /// primitive/unsupported/budget-exceeded cases.
    fn prove_def_eq(&mut self, ctx: &mut Vec<LocalEntry>, a: u32, b: u32, depth: usize) -> u32 {
        match self.try_def_eq(ctx, a, b, depth) {
            Some(q) => q,
            None => self.push_eq(CEq::Prim("conv", a, b)),
        }
    }

    fn try_def_eq(&mut self, ctx: &mut Vec<LocalEntry>, a: u32, b: u32, depth: usize) -> Option<u32> {
        if a == b {
            return Some(self.push_eq(CEq::Refl(a)));
        }
        if depth > MAX_CERT_DEPTH || !self.spend() {
            return None;
        }
        // Structural fast paths before WHNF (avoids unfolding defs like `Classical.choose`
        // whose body uses `proj` without a `LAMBCERT2` congruence opcode).
        match (self.exprs[a as usize].clone(), self.exprs[b as usize].clone()) {
            (CExpr::Sort(l1), CExpr::Sort(l2)) if self.level_eq(l1, l2) => {
                return Some(self.push_eq(CEq::SortLvl(l1, l2)));
            }
            (CExpr::Const(n1, ls1), CExpr::Const(n2, ls2))
                if n1 == n2
                    && ls1.len() == ls2.len()
                    && ls1
                        .iter()
                        .zip(&ls2)
                        .all(|(&x, &y)| self.level_eq(x, y)) =>
            {
                return Some(self.push_eq(CEq::ConstLvl(n1, ls1, ls2)));
            }
            (CExpr::App(f1, a1), CExpr::App(f2, a2)) if self.v2 => {
                let s_eq = self.eqs.len();
                let s_st = self.steps.len();
                let s_pr = self.n_prim;
                if let Some(fe) = self.try_def_eq(ctx, f1, f2, depth + 1) {
                    if let Some(ae) = self.try_def_eq(ctx, a1, a2, depth + 1) {
                        return Some(self.push_eq(CEq::CongApp(fe, ae)));
                    }
                }
                self.rollback_eq_steps(s_eq, s_st);
                self.n_prim = s_pr;
            }
            (CExpr::Proj(n1, f1, s1), CExpr::Proj(n2, f2, s2))
                if self.v3 && n1 == n2 && f1 == f2 =>
            {
                let s_eq = self.eqs.len();
                let s_st = self.steps.len();
                let s_pr = self.n_prim;
                if let Some(seq) = self.try_def_eq(ctx, s1, s2, depth + 1) {
                    return Some(self.push_eq(CEq::CongProj {
                        ind_nm: n1,
                        fld: f1,
                        seq,
                    }));
                }
                self.rollback_eq_steps(s_eq, s_st);
                self.n_prim = s_pr;
            }
            (CExpr::Forall(d1, c1), CExpr::Forall(d2, c2)) if self.v2 => {
                let s_eq = self.eqs.len();
                let s_st = self.steps.len();
                let s_pr = self.n_prim;
                if let Some(de) = self.try_def_eq(ctx, d1, d2, depth + 1) {
                    ctx.push(LocalEntry { ty: d1, val: None });
                    let ce = self.try_def_eq(ctx, c1, c2, depth + 1);
                    ctx.pop();
                    if let Some(ce) = ce {
                        return Some(self.push_eq(CEq::CongPi(de, ce)));
                    }
                }
                self.rollback_eq_steps(s_eq, s_st);
                self.n_prim = s_pr;
            }
            _ => {}
        }

        // WHNF both sides (only commit to proof if neither side hit EQ PR)
        let saved_eqs_w = self.eqs.len();
        let saved_steps_w = self.steps.len();
        let saved_prim = self.n_prim;
        let (wa, qa) = self.whnf(ctx, a, depth + 1);
        let (wb, qb) = self.whnf(ctx, b, depth + 1);
        if self.n_prim != saved_prim {
            self.rollback_eq_steps(saved_eqs_w, saved_steps_w);
            self.n_prim = saved_prim;
            return None;
        }

        let core = if wa == wb {
            Some(self.push_eq(CEq::Refl(wa)))
        } else {
            let na = self.exprs[wa as usize].clone();
            let nb = self.exprs[wb as usize].clone();
            match (na, nb) {
                (CExpr::Sort(l1), CExpr::Sort(l2)) if self.level_eq(l1, l2) => {
                    Some(self.push_eq(CEq::SortLvl(l1, l2)))
                }
                (CExpr::Const(n1, ls1), CExpr::Const(n2, ls2))
                    if n1 == n2
                        && ls1.len() == ls2.len()
                        && ls1
                            .iter()
                            .zip(&ls2)
                            .all(|(&x, &y)| self.level_eq(x, y)) =>
                {
                    Some(self.push_eq(CEq::ConstLvl(n1, ls1, ls2)))
                }
                (CExpr::App(f1, a1), CExpr::App(f2, a2)) => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    if let Some(fe) = self.try_def_eq(ctx, f1, f2, depth + 1) {
                        if let Some(ae) = self.try_def_eq(ctx, a1, a2, depth + 1) {
                            Some(self.push_eq(CEq::CongApp(fe, ae)))
                        } else {
                            self.rollback_eq_steps(s_eq, s_st);
                            self.n_prim = s_pr;
                            None
                        }
                    } else {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                        None
                    }
                }
                (CExpr::Lam(d1, b1), CExpr::Lam(d2, b2)) => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    let de = self.try_def_eq(ctx, d1, d2, depth + 1);
                    let be = if de.is_some() {
                        ctx.push(LocalEntry { ty: d1, val: None });
                        let r = self.try_def_eq(ctx, b1, b2, depth + 1);
                        ctx.pop();
                        r
                    } else {
                        None
                    };
                    if let (Some(de), Some(be)) = (de, be) {
                        Some(self.push_eq(CEq::CongLam(de, be)))
                    } else {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                        None
                    }
                }
                (CExpr::Forall(d1, c1), CExpr::Forall(d2, c2)) => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    let de = self.try_def_eq(ctx, d1, d2, depth + 1);
                    let ce = if de.is_some() {
                        ctx.push(LocalEntry { ty: d1, val: None });
                        let r = self.try_def_eq(ctx, c1, c2, depth + 1);
                        ctx.pop();
                        r
                    } else {
                        None
                    };
                    if let (Some(de), Some(ce)) = (de, ce) {
                        Some(self.push_eq(CEq::CongPi(de, ce)))
                    } else {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                        None
                    }
                }
                (CExpr::Let(t1, v1, b1), CExpr::Let(t2, v2, b2)) => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    let te = self.try_def_eq(ctx, t1, t2, depth + 1);
                    let ve = if te.is_some() {
                        self.try_def_eq(ctx, v1, v2, depth + 1)
                    } else {
                        None
                    };
                    let be = if ve.is_some() {
                        ctx.push(LocalEntry {
                            ty: t1,
                            val: Some(v1),
                        });
                        let r = self.try_def_eq(ctx, b1, b2, depth + 1);
                        ctx.pop();
                        r
                    } else {
                        None
                    };
                    if let (Some(te), Some(ve), Some(be)) = (te, ve, be) {
                        Some(self.push_eq(CEq::CongLet(te, ve, be)))
                    } else {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                        None
                    }
                }
                (CExpr::Proj(n1, f1, s1), CExpr::Proj(n2, f2, s2))
                    if self.v3 && n1 == n2 && f1 == f2 =>
                {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    if let Some(seq) = self.try_def_eq(ctx, s1, s2, depth + 1) {
                        Some(self.push_eq(CEq::CongProj {
                            ind_nm: n1,
                            fld: f1,
                            seq,
                        }))
                    } else {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                        None
                    }
                }
                (CExpr::LitNat(d1), CExpr::LitNat(d2)) if self.v3 && d1 == d2 => {
                    Some(self.push_eq(CEq::Refl(wa)))
                }
                (CExpr::LitNat(d), _) if self.v3 => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    let res = self.expand_nat_lit_expr(&d).and_then(|exp| {
                        let ln = self.push_eq(CEq::LitNatStep(wa));
                        let rest = self.try_def_eq(ctx, exp, wb, depth + 1)?;
                        Some(self.eq_trans(ln, rest, wa, exp, wb))
                    });
                    if res.is_none() {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                    }
                    res
                }
                (_, CExpr::LitNat(d)) if self.v3 => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    let res = self.expand_nat_lit_expr(&d).and_then(|exp| {
                        let ln = self.push_eq(CEq::LitNatStep(wb));
                        let rest = self.try_def_eq(ctx, wa, exp, depth + 1)?;
                        let sym = self.push_eq(CEq::Symm(ln));
                        Some(self.eq_trans(rest, sym, wa, exp, wb))
                    });
                    if res.is_none() {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                    }
                    res
                }
                (CExpr::LitStr(bs), _) if self.v3 => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    let res = self.expand_str_lit_expr(&bs).and_then(|(of_list_nm, exp)| {
                        let lsq = self.push_eq(CEq::LitStrStep(wa, of_list_nm));
                        let rest = self.try_def_eq(ctx, exp, wb, depth + 1)?;
                        Some(self.eq_trans(lsq, rest, wa, exp, wb))
                    });
                    if res.is_none() {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                    }
                    res
                }
                (_, CExpr::LitStr(bs)) if self.v3 => {
                    let s_eq = self.eqs.len();
                    let s_st = self.steps.len();
                    let s_pr = self.n_prim;
                    let res = self.expand_str_lit_expr(&bs).and_then(|(of_list_nm, exp)| {
                        let lsq = self.push_eq(CEq::LitStrStep(wb, of_list_nm));
                        let rest = self.try_def_eq(ctx, wa, exp, depth + 1)?;
                        let sym = self.push_eq(CEq::Symm(lsq));
                        Some(self.eq_trans(rest, sym, wa, exp, wb))
                    });
                    if res.is_none() {
                        self.rollback_eq_steps(s_eq, s_st);
                        self.n_prim = s_pr;
                    }
                    res
                }
                // Eta: (fun x : d => body) ≡ f  (CertKernel.lean `EQ ER <dom> <body> <fn> <beq>`)
                (CExpr::Lam(d, body), _) => {
                    let lf = self.lift(wb, 1, 0);
                    let z = self.mk_expr(CExpr::BVar(0));
                    let app = self.mk_expr(CExpr::App(lf, z));
                    ctx.push(LocalEntry { ty: d, val: None });
                    let beq = self.try_def_eq(ctx, body, app, depth + 1);
                    ctx.pop();
                    beq.map(|q| self.push_eq(CEq::EtaRight(d, body, wb, q)))
                }
                // Eta: f ≡ (fun x : d => body)  (CertKernel.lean `EQ EL <fn> <dom> <beq>`)
                (_, CExpr::Lam(d, body)) => {
                    let lf = self.lift(wa, 1, 0);
                    let z = self.mk_expr(CExpr::BVar(0));
                    let app = self.mk_expr(CExpr::App(lf, z));
                    ctx.push(LocalEntry { ty: d, val: None });
                    let beq = self.try_def_eq(ctx, app, body, depth + 1);
                    ctx.pop();
                    beq.map(|q| self.push_eq(CEq::EtaLeft(wa, d, q)))
                }
                _ => None,
            }
        };

        let mid = match core {
            Some(q) => q,
            None => {
                // Proof irrelevance fallback: both types equal and inhabit Sort 0
                let saved_eq_p = self.eqs.len();
                let saved_st_p = self.steps.len();
                let saved = self.n_prim;
                let (t1, s1) = self.infer(ctx, wa, depth + 1);
                let (t2, s2) = self.infer(ctx, wb, depth + 1);
                if self.n_prim != saved {
                    self.rollback_eq_steps(saved_eq_p, saved_st_p);
                    self.n_prim = saved;
                    return None;
                }
                let (s_lvl, sort_step) = self.ensure_sort(ctx, t1, depth + 1);
                if self.n_prim != saved || !self.level_is_zero(s_lvl, 0) {
                    self.rollback_eq_steps(saved_eq_p, saved_st_p);
                    self.n_prim = saved;
                    return None;
                }
                let Some(ty_eq) = self.try_def_eq(ctx, t1, t2, depth + 1) else {
                    self.rollback_eq_steps(saved_eq_p, saved_st_p);
                    self.n_prim = saved;
                    return None;
                };
                self.push_eq(CEq::ProofIrrel(s1, s2, ty_eq, sort_step))
            }
        };

        let q1 = self.eq_trans(qa, mid, a, wa, wb);
        let qbr = self.push_eq(CEq::Symm(qb));
        Some(self.eq_trans(q1, qbr, a, wb, b))
    }

    fn insert_env(&mut self, name: u32, entry: EnvEntry) {
        if let Some(p) = self.name_canon.get(&name).cloned() {
            self.env_by_path.insert(p, name);
        }
        self.env.insert(name, entry);
    }

    fn try_infer_proj_v2(
        &mut self,
        ctx: &mut Vec<LocalEntry>,
        ind_nm: u32,
        fld: u32,
        s: u32,
        depth: usize,
    ) -> Option<(u32, u32)> {
        let ind_path = self.name_canon.get(&ind_nm)?.clone();
        let meta = self.ind_env.get(&ind_path)?.clone();
        if meta.num_indices != 0 || meta.ctors.len() != 1 || fld >= meta.ctors[0].2 {
            return None;
        }
        let saved_prim = self.n_prim;
        let saved_steps = self.steps.len();
        let saved_eqs = self.eqs.len();
        let (s_ty, struct_s) = self.infer(ctx, s, depth + 1);
        let (ws_ty, struct_ty_eq) = self.whnf(ctx, s_ty, depth + 1);
        if self.n_prim != saved_prim {
            self.rollback_eq_steps(saved_eqs, saved_steps);
            self.n_prim = saved_prim;
            return None;
        }
        let (wh, wargs) = self.collect_app_spine(ws_ty);
        let CExpr::Const(_, wls) = self.exprs[wh as usize].clone() else {
            return None;
        };
        let CExpr::Const(wnm, _) = self.exprs[wh as usize] else {
            unreachable!();
        };
        if self.name_canon.get(&wnm) != Some(&ind_path)
            || wls.len() != meta.lparams.len()
            || wargs.len() != meta.num_params as usize
        {
            return None;
        }
        let mut cur = self.subst_expr_levels(meta.ctors[0].1, &meta.lparams, &wls);
        for &pa in &wargs {
            let (wcur, _) = self.whnf(ctx, cur, depth + 1);
            let CExpr::Forall(_, body) = self.exprs[wcur as usize] else {
                self.rollback_eq_steps(saved_eqs, saved_steps);
                self.n_prim = saved_prim;
                return None;
            };
            cur = self.inst(body, pa);
        }
        for j in 0..fld {
            let (wcur, _) = self.whnf(ctx, cur, depth + 1);
            let CExpr::Forall(_, body) = self.exprs[wcur as usize] else {
                self.rollback_eq_steps(saved_eqs, saved_steps);
                self.n_prim = saved_prim;
                return None;
            };
            let pj = self.mk_expr(CExpr::Proj(ind_nm, j, s));
            cur = self.inst(body, pj);
        }
        let (wcur, _) = self.whnf(ctx, cur, depth + 1);
        let CExpr::Forall(field_ty, _) = self.exprs[wcur as usize] else {
            self.rollback_eq_steps(saved_eqs, saved_steps);
            self.n_prim = saved_prim;
            return None;
        };
        if self.n_prim != saved_prim {
            self.rollback_eq_steps(saved_eqs, saved_steps);
            self.n_prim = saved_prim;
            return None;
        }
        let (_fs_lvl, field_sort_s) = self.ensure_sort(ctx, field_ty, depth + 1);
        if self.n_prim != saved_prim {
            self.rollback_eq_steps(saved_eqs, saved_steps);
            self.n_prim = saved_prim;
            return None;
        }
        let st = self.push_step(CStep::Proj {
            ind_nm,
            fld,
            struct_s,
            struct_ty_eq,
            field_sort_s,
        });
        Some((field_ty, st))
    }

    fn emit_quot_v2(&mut self) -> bool {
        let Some(eq_nm) = self.lookup_name_path(&[b"Eq"]) else {
            return false;
        };
        let quot_nm = self.intern_name_str(0, b"Quot");
        let mk_nm = self.intern_name_str(quot_nm, b"mk");
        let lift_nm = self.intern_name_str(quot_nm, b"lift");
        let ind_nm = self.intern_name_str(quot_nm, b"ind");
        let u_nm = self.intern_name_str(0, b"u");
        let v_nm = self.intern_name_str(0, b"v");
        let lu = self.mk_level(CLevel::Param(u_nm));
        let lv = self.mk_level(CLevel::Param(v_nm));
        let sort_u = self.mk_expr(CExpr::Sort(lu));
        let sort_v = self.mk_expr(CExpr::Sort(lv));
        let prop = self.prop_expr;

        let (fa, ea) = self.fresh_fvar();
        let r_ty1 = self.mk_expr(CExpr::Forall(ea, prop));
        let r_ty = self.mk_expr(CExpr::Forall(ea, r_ty1));
        let (fr, er) = self.fresh_fvar();

        let q_c = self.mk_expr(CExpr::Const(quot_nm, vec![lu]));
        let q_ar = self.mk_apps(q_c, &[ea, er]);
        let qmk_c = self.mk_expr(CExpr::Const(mk_nm, vec![lu]));

        // Quot.{u} : {α : Sort u} -> (α -> α -> Prop) -> Sort u
        let qt_body = self.abstract_fvar(sort_u, fr);
        let qt_r = self.mk_expr(CExpr::Forall(r_ty, qt_body));
        let qt_a = self.abstract_fvar(qt_r, fa);
        let quot_ty = self.mk_expr(CExpr::Forall(sort_u, qt_a));

        // Quot.mk.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> α -> Quot.{u} α r
        let qmk_t1 = self.mk_expr(CExpr::Forall(ea, q_ar));
        let qmk_b1 = self.abstract_fvar(qmk_t1, fr);
        let qmk_t2 = self.mk_expr(CExpr::Forall(r_ty, qmk_b1));
        let qmk_b2 = self.abstract_fvar(qmk_t2, fa);
        let quot_mk_ty = self.mk_expr(CExpr::Forall(sort_u, qmk_b2));

        // Quot.lift.{u, v}
        let (fb, eb) = self.fresh_fvar();
        let f_ty = self.mk_expr(CExpr::Forall(ea, eb));
        let (ff, ef) = self.fresh_fvar();
        let (fx, ex) = self.fresh_fvar();
        let (fy, ey) = self.fresh_fvar();
        let r_xy = self.mk_apps(er, &[ex, ey]);
        let fx_app = self.mk_expr(CExpr::App(ef, ex));
        let fy_app = self.mk_expr(CExpr::App(ef, ey));
        let eq_c = self.mk_expr(CExpr::Const(eq_nm, vec![lv]));
        let eq_fx_fy = self.mk_apps(eq_c, &[eb, fx_app, fy_app]);
        let h_body = self.mk_expr(CExpr::Forall(r_xy, eq_fx_fy));
        let h_body = self.abstract_fvar(h_body, fy);
        let h_body = self.mk_expr(CExpr::Forall(ea, h_body));
        let h_body = self.abstract_fvar(h_body, fx);
        let h_ty = self.mk_expr(CExpr::Forall(ea, h_body));

        let tail = self.mk_expr(CExpr::Forall(q_ar, eb));
        let tail = self.mk_expr(CExpr::Forall(h_ty, tail));
        let tail = self.abstract_fvar(tail, ff);
        let tail = self.mk_expr(CExpr::Forall(f_ty, tail));
        let tail = self.abstract_fvar(tail, fb);
        let tail = self.mk_expr(CExpr::Forall(sort_v, tail));
        let tail = self.abstract_fvar(tail, fr);
        let tail = self.mk_expr(CExpr::Forall(r_ty, tail));
        let tail = self.abstract_fvar(tail, fa);
        let quot_lift_ty = self.mk_expr(CExpr::Forall(sort_u, tail));

        // Quot.ind.{u}
        let beta_ty = self.mk_expr(CExpr::Forall(q_ar, prop));
        let (fbeta, ebeta) = self.fresh_fvar();
        let (fx2, ex2) = self.fresh_fvar();
        let qmk_x = self.mk_apps(qmk_c, &[ea, er, ex2]);
        let bx = self.mk_expr(CExpr::App(ebeta, qmk_x));
        let ih_body = self.abstract_fvar(bx, fx2);
        let ih_ty = self.mk_expr(CExpr::Forall(ea, ih_body));
        let (fq, eq_v) = self.fresh_fvar();
        let bq = self.mk_expr(CExpr::App(ebeta, eq_v));
        let q_tail = self.abstract_fvar(bq, fq);
        let q_tail = self.mk_expr(CExpr::Forall(q_ar, q_tail));
        let qtail = self.mk_expr(CExpr::Forall(ih_ty, q_tail));
        let qtail = self.abstract_fvar(qtail, fbeta);
        let qtail = self.mk_expr(CExpr::Forall(beta_ty, qtail));
        let qtail = self.abstract_fvar(qtail, fr);
        let qtail = self.mk_expr(CExpr::Forall(r_ty, qtail));
        let qtail = self.abstract_fvar(qtail, fa);
        let quot_ind_ty = self.mk_expr(CExpr::Forall(sort_u, qtail));

        self.insert_env(quot_nm, EnvEntry { lparams: vec![u_nm], ty: quot_ty, val: None, reducible: false });
        self.insert_env(mk_nm, EnvEntry { lparams: vec![u_nm], ty: quot_mk_ty, val: None, reducible: false });
        self.insert_env(lift_nm, EnvEntry { lparams: vec![u_nm, v_nm], ty: quot_lift_ty, val: None, reducible: false });
        self.insert_env(ind_nm, EnvEntry { lparams: vec![u_nm], ty: quot_ind_ty, val: None, reducible: false });
        self.quot_meta = Some(QuotMeta { mk_nm, lift_nm });
        self.decls.push(CDecl::Quot {
            quot_nm,
            mk_nm,
            lift_nm,
            ind_nm,
            eq_nm,
        });
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn try_emit_induct_v2(
        &mut self,
        ind_nm: u32,
        ity: u32,
        lparams: &[u32],
        num_params: u32,
        ctors_raw: &[(u32, u32)],
    ) -> bool {
        let saved_steps = self.steps.len();
        let saved_eqs = self.eqs.len();
        let saved_prim = self.n_prim;
        let saved_fvar = self.next_fvar;
        let ind_path = self.name_canon[&ind_nm].clone();

        let rollback = |this: &mut Self| {
            this.rollback_eq_steps(saved_eqs, saved_steps);
            this.n_prim = saved_prim;
            this.next_fvar = saved_fvar;
            this.env.remove(&ind_nm);
            this.env_by_path.remove(&ind_path);
        };

        // 1. Check `[] ⊢ ity : Sort _`.
        let mut ctx = Vec::new();
        let (_top_l, ty_s) = self.ensure_sort(&mut ctx, ity, 0);
        if self.n_prim != saved_prim {
            rollback(self);
            return false;
        }

        // 2. Peel `num_params` and indices from `ity`.
        let mut param_fvars: Vec<(u32, u32, u32)> = Vec::new(); // (ty, fid, fexpr)
        let mut cur = ity;
        for _ in 0..num_params {
            let (wc, _) = self.whnf(&ctx, cur, 0);
            let CExpr::Forall(dom, body) = self.exprs[wc as usize] else {
                rollback(self);
                return false;
            };
            let (fid, fe) = self.fresh_fvar();
            ctx.push(LocalEntry { ty: dom, val: None });
            param_fvars.push((dom, fid, fe));
            cur = self.inst(body, fe);
        }
        let mut idx_fvars: Vec<(u32, u32, u32)> = Vec::new();
        let sort_lvl = loop {
            let (wc, _) = self.whnf(&ctx, cur, 0);
            match self.exprs[wc as usize] {
                CExpr::Forall(dom, body) => {
                    let (fid, fe) = self.fresh_fvar();
                    ctx.push(LocalEntry { ty: dom, val: None });
                    idx_fvars.push((dom, fid, fe));
                    cur = self.inst(body, fe);
                }
                CExpr::Sort(l) => break self.level_norm(l, 0),
                _ => {
                    rollback(self);
                    return false;
                }
            }
        };
        let ind_is_prop = self.level_is_zero(sort_lvl, 0);
        let num_indices = idx_fvars.len() as u32;
        ctx.clear();

        // Insert ind_nm temporarily so ctor_ty type-checking can reference it.
        self.insert_env(
            ind_nm,
            EnvEntry {
                lparams: lparams.to_vec(),
                ty: ity,
                val: None,
                reducible: false,
            },
        );

        let lp_levels: Vec<u32> = lparams
            .iter()
            .map(|&p| self.mk_level(CLevel::Param(p)))
            .collect();

        // 3. Validate constructors, reject nested inductives, extract fields & recursive fields.
        struct ParsedCtor {
            name: u32,
            ty: u32,
            ty_s: u32,
            fields: Vec<(u32, u32, u32)>,               // (ty, fid, fexpr)
            rec_fields: Vec<(usize, Vec<(u32, u32, u32)>, Vec<u32>)>, // (field_idx, binders, ret_indices)
            ret_indices: Vec<u32>,
            non_prop_non_idx: bool,
        }
        let ind_syn = self.strip_ind_ty_syn(ity, num_params);
        let mut parsed_ctors: Vec<ParsedCtor> = Vec::with_capacity(ctors_raw.len());
        let mut aux_ctor_metas: Vec<IndCtorMeta> = Vec::with_capacity(ctors_raw.len());
        let mut aux_ready = ind_syn.is_some();
        for &(cnm, cty) in ctors_raw {
            let (all_doms_syn, ret_syn) = self.strip_all_pis(cty);
            let take_pis = if aux_ready && all_doms_syn.len() >= num_params as usize {
                all_doms_syn.len()
            } else {
                0
            };
            let mut empty = Vec::new();
            let mut all_sorts_syn = Vec::new();
            let (_cl, cty_s) =
                self.ensure_sort_collect_pi_sorts(&mut empty, cty, take_pis, &mut all_sorts_syn, 0);
            if self.n_prim != saved_prim {
                rollback(self);
                return false;
            }
            if aux_ready {
                let (_, ret_args_syn) = self.collect_app_spine(ret_syn);
                if let Some((_, ref idx_tys_syn, _)) = ind_syn {
                    if all_doms_syn.len() >= num_params as usize
                        && all_sorts_syn.len() == all_doms_syn.len()
                        && ret_args_syn.len() == num_params as usize + idx_tys_syn.len()
                    {
                        let np = num_params as usize;
                        aux_ctor_metas.push(IndCtorMeta {
                            name: cnm,
                            ty: cty,
                            num_fields: (all_doms_syn.len() - np) as u32,
                            fields: all_doms_syn[np..].to_vec(),
                            idx_args: ret_args_syn[np..].to_vec(),
                            field_sorts: all_sorts_syn[np..].to_vec(),
                        });
                    } else {
                        aux_ready = false;
                    }
                } else {
                    aux_ready = false;
                }
            }
            let mut ccur = cty;
            for &(_, _, pf) in &param_fvars {
                let (wc, _) = self.whnf(&[], ccur, 0);
                let CExpr::Forall(_, body) = self.exprs[wc as usize] else {
                    rollback(self);
                    return false;
                };
                ccur = self.inst(body, pf);
            }
            let mut fields: Vec<(u32, u32, u32)> = Vec::new();
            let mut rec_fields: Vec<(usize, Vec<(u32, u32, u32)>, Vec<u32>)> = Vec::new();
            let ret_ty = loop {
                let (wc, _) = self.whnf(&[], ccur, 0);
                match self.exprs[wc as usize] {
                    CExpr::Forall(fty, body) => {
                        if self.contains_const_path(fty, &ind_path) {
                            // Allow strictly positive direct recursion: `∀ bs, I.{lparams} params... ret_idx...`
                            let mut fcur = fty;
                            let mut b_fvars: Vec<(u32, u32, u32)> = Vec::new();
                            let f_ret = loop {
                                let (fwc, _) = self.whnf(&[], fcur, 0);
                                match self.exprs[fwc as usize] {
                                    CExpr::Forall(bty, bbody) => {
                                        if self.contains_const_path(bty, &ind_path) {
                                            rollback(self);
                                            return false;
                                        }
                                        let (bfid, bfe) = self.fresh_fvar();
                                        b_fvars.push((bty, bfid, bfe));
                                        fcur = self.inst(bbody, bfe);
                                    }
                                    _ => break fwc,
                                }
                            };
                            let (fh, fargs) = self.collect_app_spine(f_ret);
                            let head_ok = matches!(
                                self.exprs[fh as usize],
                                CExpr::Const(nm, _) if self.name_canon.get(&nm) == Some(&ind_path)
                            );
                            if !head_ok
                                || fargs.len() != (num_params + num_indices) as usize
                                || fargs.iter().any(|&a| self.contains_const_path(a, &ind_path))
                            {
                                // Nested inductive or non-direct occurrence -> emit D PR.
                                rollback(self);
                                return false;
                            }
                            rec_fields.push((
                                fields.len(),
                                b_fvars,
                                fargs[num_params as usize..].to_vec(),
                            ));
                        }
                        let (ffid, ffe) = self.fresh_fvar();
                        fields.push((fty, ffid, ffe));
                        ccur = self.inst(body, ffe);
                    }
                    _ => break wc,
                }
            };
            let (rh, rargs) = self.collect_app_spine(ret_ty);
            if !matches!(
                self.exprs[rh as usize],
                CExpr::Const(nm, _) if self.name_canon.get(&nm) == Some(&ind_path)
            ) || rargs.len() != (num_params + num_indices) as usize
            {
                rollback(self);
                return false;
            }
            let ret_indices = rargs[num_params as usize..].to_vec();
            let mut non_prop_non_idx = false;
            if ind_is_prop {
                for &(fty, _, ffe) in &fields {
                    if !self.field_type_is_prop(fty, &param_fvars, &fields)
                        && !ret_indices.contains(&ffe)
                    {
                        non_prop_non_idx = true;
                    }
                }
            }
            parsed_ctors.push(ParsedCtor {
                name: cnm,
                ty: cty,
                ty_s: cty_s,
                fields,
                rec_fields,
                ret_indices,
                non_prop_non_idx,
            });
        }
        let final_ty_s = ty_s;
        let final_ctor_ty_s: Vec<u32> = parsed_ctors.iter().map(|c| c.ty_s).collect();

        // 4. Determine large elimination & recursor universe params.
        let elim_to_any_sort = if !ind_is_prop {
            true
        } else if parsed_ctors.is_empty() {
            true
        } else if parsed_ctors.len() == 1 {
            !parsed_ctors[0].non_prop_non_idx
        } else {
            false
        };
        let (elim_lv_count, elim_lv_nm, rec_lparams, motive_sort_lvl) = if elim_to_any_sort {
            let mut suffix = 1u64;
            let mut u_nm = self.intern_name_str(0, b"u_1");
            while lparams.iter().any(|&p| self.name_canon[&p] == self.name_canon[&u_nm]) {
                suffix += 1;
                let s = format!("u_{suffix}");
                u_nm = self.intern_name_str(0, s.as_bytes());
            }
            let mut rlp = Vec::with_capacity(1 + lparams.len());
            rlp.push(u_nm);
            rlp.extend_from_slice(lparams);
            let ml = self.mk_level(CLevel::Param(u_nm));
            (1u8, u_nm, rlp, ml)
        } else {
            (0u8, 0u32, lparams.to_vec(), self.zero_lvl)
        };
        let motive_sort = self.mk_expr(CExpr::Sort(motive_sort_lvl));
        let rec_lp_levels: Vec<u32> = rec_lparams
            .iter()
            .map(|&p| self.mk_level(CLevel::Param(p)))
            .collect();
        let rec_nm = self.intern_name_str(ind_nm, b"rec");

        // 5. Build motive type, minor premise types, rec_ty, and iota RecRuleMeta.
        let ind_c = self.mk_expr(CExpr::Const(ind_nm, lp_levels.clone()));
        let mut major_ty_for_motive = ind_c;
        for &(_, _, pf) in &param_fvars {
            major_ty_for_motive = self.mk_expr(CExpr::App(major_ty_for_motive, pf));
        }
        for &(_, _, ix) in &idx_fvars {
            major_ty_for_motive = self.mk_expr(CExpr::App(major_ty_for_motive, ix));
        }
        let mut motive_ty = self.mk_expr(CExpr::Forall(major_ty_for_motive, motive_sort));
        for &(ix_ty, ix_fid, _) in idx_fvars.iter().rev() {
            let b = self.abstract_fvar(motive_ty, ix_fid);
            motive_ty = self.mk_expr(CExpr::Forall(ix_ty, b));
        }
        let (mot_fid, mot_fe) = self.fresh_fvar();

        let mut minor_vars: Vec<(u32, u32, u32)> = Vec::with_capacity(parsed_ctors.len());
        for pc in &parsed_ctors {
            let ctor_c = self.mk_expr(CExpr::Const(pc.name, lp_levels.clone()));
            let mut ctor_val = ctor_c;
            for &(_, _, pf) in &param_fvars {
                ctor_val = self.mk_expr(CExpr::App(ctor_val, pf));
            }
            for &(_, _, ff) in &pc.fields {
                ctor_val = self.mk_expr(CExpr::App(ctor_val, ff));
            }
            let mut ret = self.mk_apps(mot_fe, &pc.ret_indices);
            ret = self.mk_expr(CExpr::App(ret, ctor_val));
            for &(rf_idx, ref rf_binders, ref rf_tidx) in pc.rec_fields.iter().rev() {
                let mut f_app = pc.fields[rf_idx].2;
                for &(_, _, bf) in rf_binders {
                    f_app = self.mk_expr(CExpr::App(f_app, bf));
                }
                let mut ih_ty = self.mk_apps(mot_fe, rf_tidx);
                ih_ty = self.mk_expr(CExpr::App(ih_ty, f_app));
                for &(bty, bfid, _) in rf_binders.iter().rev() {
                    let b = self.abstract_fvar(ih_ty, bfid);
                    ih_ty = self.mk_expr(CExpr::Forall(bty, b));
                }
                ret = self.mk_expr(CExpr::Forall(ih_ty, ret));
            }
            for &(fty, ffid, _) in pc.fields.iter().rev() {
                let b = self.abstract_fvar(ret, ffid);
                ret = self.mk_expr(CExpr::Forall(fty, b));
            }
            let (min_fid, min_fe) = self.fresh_fvar();
            minor_vars.push((ret, min_fid, min_fe));
        }

        // Build `rec_ty = ∀ params, ∀ motive, ∀ minors, ∀ indices, ∀ major, motive indices major`
        let (maj_fid, maj_fe) = self.fresh_fvar();
        let mut rec_ty = self.mk_apps(mot_fe, &idx_fvars.iter().map(|x| x.2).collect::<Vec<_>>());
        rec_ty = self.mk_expr(CExpr::App(rec_ty, maj_fe));
        rec_ty = self.abstract_fvar(rec_ty, maj_fid);
        rec_ty = self.mk_expr(CExpr::Forall(major_ty_for_motive, rec_ty));
        for &(ix_ty, ix_fid, _) in idx_fvars.iter().rev() {
            let b = self.abstract_fvar(rec_ty, ix_fid);
            rec_ty = self.mk_expr(CExpr::Forall(ix_ty, b));
        }
        for &(min_ty, min_fid, _) in minor_vars.iter().rev() {
            let b = self.abstract_fvar(rec_ty, min_fid);
            rec_ty = self.mk_expr(CExpr::Forall(min_ty, b));
        }
        let b_mot = self.abstract_fvar(rec_ty, mot_fid);
        rec_ty = self.mk_expr(CExpr::Forall(motive_ty, b_mot));
        for &(pty, pfid, _) in param_fvars.iter().rev() {
            let b = self.abstract_fvar(rec_ty, pfid);
            rec_ty = self.mk_expr(CExpr::Forall(pty, b));
        }

        // Build iota rules
        let rec_c = self.mk_expr(CExpr::Const(rec_nm, rec_lp_levels));
        let mut prefix_fexprs: Vec<u32> = Vec::with_capacity(param_fvars.len() + 1 + minor_vars.len());
        let mut prefix_fids: Vec<u32> = Vec::with_capacity(param_fvars.len() + 1 + minor_vars.len());
        for &(_, pfid, pf) in &param_fvars {
            prefix_fids.push(pfid);
            prefix_fexprs.push(pf);
        }
        prefix_fids.push(mot_fid);
        prefix_fexprs.push(mot_fe);
        for &(_, mfid, mf) in &minor_vars {
            prefix_fids.push(mfid);
            prefix_fexprs.push(mf);
        }

        let mut rules = Vec::with_capacity(parsed_ctors.len());
        for (mi, pc) in parsed_ctors.iter().enumerate() {
            let mut body = minor_vars[mi].2;
            for &(_, _, ff) in &pc.fields {
                body = self.mk_expr(CExpr::App(body, ff));
            }
            for &(rf_idx, ref rf_binders, ref rf_tidx) in &pc.rec_fields {
                let mut f_app = pc.fields[rf_idx].2;
                for &(_, _, bf) in rf_binders {
                    f_app = self.mk_expr(CExpr::App(f_app, bf));
                }
                let mut ih_val = self.mk_apps(rec_c, &prefix_fexprs);
                ih_val = self.mk_apps(ih_val, rf_tidx);
                ih_val = self.mk_expr(CExpr::App(ih_val, f_app));
                for &(bty, bfid, _) in rf_binders.iter().rev() {
                    let b = self.abstract_fvar(ih_val, bfid);
                    ih_val = self.mk_expr(CExpr::Lam(bty, b));
                }
                body = self.mk_expr(CExpr::App(body, ih_val));
            }
            let total_lams = (prefix_fids.len() + pc.fields.len()) as u32;
            for &(_, ffid, _) in pc.fields.iter().rev() {
                let b = self.abstract_fvar(body, ffid);
                body = self.mk_expr(CExpr::Lam(self.prop_expr, b));
            }
            for &pfid in prefix_fids.iter().rev() {
                let b = self.abstract_fvar(body, pfid);
                body = self.mk_expr(CExpr::Lam(self.prop_expr, b));
            }
            rules.push(RecRuleMeta {
                ctor_nm: pc.name,
                ctor_num_params: num_params,
                rhs: body,
                total_lams,
            });
        }

        // Register constructors, recursor, IndMeta, RecMeta, and emit `D IN`.
        let mut ctor_emits = Vec::with_capacity(parsed_ctors.len());
        let mut ind_ctors_meta = Vec::with_capacity(parsed_ctors.len());
        for (i, pc) in parsed_ctors.iter().enumerate() {
            let nf = pc.fields.len() as u32;
            self.insert_env(
                pc.name,
                EnvEntry {
                    lparams: lparams.to_vec(),
                    ty: pc.ty,
                    val: None,
                    reducible: false,
                },
            );
            ctor_emits.push(IndCtorEmit {
                name: pc.name,
                ty: pc.ty,
                ty_s: final_ctor_ty_s[i],
                num_fields: nf,
            });
            ind_ctors_meta.push((pc.name, pc.ty, nf));
        }
        let rec_path = self.name_canon[&rec_nm].clone();
        self.insert_env(
            rec_nm,
            EnvEntry {
                lparams: rec_lparams.clone(),
                ty: rec_ty,
                val: None,
                reducible: false,
            },
        );
        let (ind_level_meta, index_tys_meta) = if let Some((_, idx_tys_syn, lv_syn)) = ind_syn {
            if aux_ready && aux_ctor_metas.len() == parsed_ctors.len() && idx_tys_syn.len() == num_indices as usize {
                (lv_syn, idx_tys_syn)
            } else {
                aux_ready = false;
                (sort_lvl, Vec::new())
            }
        } else {
            aux_ready = false;
            (sort_lvl, Vec::new())
        };
        self.ind_env.insert(
            ind_path,
            IndMeta {
                ind_nm,
                lparams: lparams.to_vec(),
                num_params,
                num_indices,
                ind_level: ind_level_meta,
                index_tys: index_tys_meta,
                aux_ready,
                ctors: ind_ctors_meta,
                ctor_metas: if aux_ready { aux_ctor_metas } else { Vec::new() },
            },
        );
        self.rec_env.insert(
            rec_path,
            RecMeta {
                lparams: rec_lparams,
                num_params,
                num_motives: 1,
                num_minors: parsed_ctors.len() as u32,
                num_indices,
                rules,
            },
        );
        self.decls.push(CDecl::Induct {
            ind_nm,
            ty: ity,
            ty_s: final_ty_s,
            num_params,
            num_indices,
            is_unsafe: false,
            lparams: lparams.to_vec(),
            ctors: ctor_emits,
            rec_nm,
            rec_ty,
            elim_lv_count,
            elim_lv_nm,
        });
        true
    }

    fn field_type_is_prop(
        &self,
        fty: u32,
        param_fvars: &[(u32, u32, u32)],
        fields: &[(u32, u32, u32)],
    ) -> bool {
        // Lightweight syntactic Prop check for constructor fields whose type is a parameter/field variable `P : Prop` or `∀ _, Prop` or `Prop`-headed inductive (`Eq`, `And`, `Or`, `Exists`, `True`, `False`, `Iff`, `HEq`, `Nonempty`).
        let mut cur = fty;
        while let CExpr::Forall(_, body) = self.exprs[cur as usize] {
            cur = body;
        }
        let (h, _) = self.collect_app_spine(cur);
        match self.exprs[h as usize] {
            CExpr::Sort(l) => self.level_is_zero(l, 0),
            CExpr::BVar(fid) => {
                let dom_opt = param_fvars
                    .iter()
                    .chain(fields.iter())
                    .find(|&&(_, id, _)| id == fid)
                    .map(|&(t, _, _)| t);
                if let Some(t) = dom_opt {
                    let mut c2 = t;
                    while let CExpr::Forall(_, b) = self.exprs[c2 as usize] {
                        c2 = b;
                    }
                    matches!(self.exprs[c2 as usize], CExpr::Sort(l) if self.level_is_zero(l, 0))
                } else {
                    false
                }
            }
            CExpr::Const(nm, _) => {
                if let Some(entry) = self.lookup_env(nm) {
                    let mut c2 = entry.ty;
                    while let CExpr::Forall(_, b) = self.exprs[c2 as usize] {
                        c2 = b;
                    }
                    matches!(self.exprs[c2 as usize], CExpr::Sort(l) if self.level_is_zero(l, 0))
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn emit_decl(&mut self, view: &IrView<'_>, idx: u32) {
        self.whnf_memo.clear();
        self.whnf_memo_log.clear();
        self.budget_left = if self.v3 {
            MAX_CERT_STEPS_PER_DECL_V3
        } else {
            MAX_CERT_STEPS_PER_DECL
        };
        let mut ctx = Vec::new();
        match view.decl(idx).unwrap() {
            DeclRef::Axiom {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
            } => {
                // In v2, `<ind_nm>.rec` is implicitly introduced by `D IN`; do not duplicate as `D AX`.
                if self.v2 {
                    if let Some(path) = self.name_canon.get(&name) {
                        if self.rec_env.contains_key(path) {
                            return;
                        }
                    }
                }
                let lparams: Vec<u32> = view.name_list_iter(lparams_start, lparams_len).collect();
                if is_unsafe {
                    self.n_prim += 1;
                    self.decls.push(CDecl::Prim {
                        kind: "unsafe",
                        name,
                        ty,
                        lparams: lparams.clone(),
                    });
                } else {
                    let (_l, ty_s) = self.ensure_sort(&mut ctx, ty, 0);
                    self.decls.push(CDecl::Axiom {
                        name,
                        ty,
                        ty_s,
                        lparams: lparams.clone(),
                    });
                }
                self.insert_env(
                    name,
                    EnvEntry {
                        lparams,
                        ty,
                        val: None,
                        reducible: false,
                    },
                );
            }
            DeclRef::Def {
                safety,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
                ..
            } => {
                let lparams: Vec<u32> = view.name_list_iter(lparams_start, lparams_len).collect();
                if safety != DeclSafety::Safe {
                    self.n_prim += 1;
                    self.decls.push(CDecl::Prim {
                        kind: match safety {
                            DeclSafety::Unsafe => "unsafe",
                            DeclSafety::Partial => "partial",
                            DeclSafety::Safe => unreachable!(),
                        },
                        name,
                        ty,
                        lparams: lparams.clone(),
                    });
                } else {
                    let (_l, ty_s) = self.ensure_sort(&mut ctx, ty, 0);
                    let (vty, val_s) = self.infer(&mut ctx, val, 0);
                    let val_eq = self.prove_def_eq(&mut ctx, vty, ty, 0);
                    self.decls.push(CDecl::Def {
                        name,
                        ty,
                        val,
                        ty_s,
                        val_s,
                        val_eq,
                        safe: true,
                        lparams: lparams.clone(),
                    });
                }
                self.insert_env(
                    name,
                    EnvEntry {
                        lparams,
                        ty,
                        val: (safety == DeclSafety::Safe).then_some(val),
                        reducible: safety == DeclSafety::Safe,
                    },
                );
            }
            DeclRef::Thm {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let lparams: Vec<u32> = view.name_list_iter(lparams_start, lparams_len).collect();
                let (l, ty_s) = self.ensure_sort(&mut ctx, ty, 0);
                let _is_prop = self.level_is_zero(l, 0);
                let (vty, val_s) = self.infer(&mut ctx, val, 0);
                let val_eq = self.prove_def_eq(&mut ctx, vty, ty, 0);
                self.decls.push(CDecl::Thm {
                    name,
                    ty,
                    val,
                    ty_s,
                    val_s,
                    val_eq,
                    lparams: lparams.clone(),
                });
                self.insert_env(
                    name,
                    EnvEntry {
                        lparams,
                        ty,
                        val: None,
                        reducible: false,
                    },
                );
            }
            DeclRef::Opaque {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => {
                let lparams: Vec<u32> = view.name_list_iter(lparams_start, lparams_len).collect();
                if is_unsafe {
                    self.n_prim += 1;
                    self.decls.push(CDecl::Prim {
                        kind: "unsafe",
                        name,
                        ty,
                        lparams: lparams.clone(),
                    });
                } else {
                    let (_l, ty_s) = self.ensure_sort(&mut ctx, ty, 0);
                    let (vty, val_s) = self.infer(&mut ctx, val, 0);
                    let val_eq = self.prove_def_eq(&mut ctx, vty, ty, 0);
                    self.decls.push(CDecl::Opaque {
                        name,
                        ty,
                        val,
                        ty_s,
                        val_s,
                        val_eq,
                        lparams: lparams.clone(),
                    });
                }
                self.insert_env(
                    name,
                    EnvEntry {
                        lparams,
                        ty,
                        val: None,
                        reducible: false,
                    },
                );
            }
            DeclRef::Quot => {
                if self.v2 && self.emit_quot_v2() {
                    return;
                }
                self.n_prim += 1;
                self.decls.push(CDecl::Prim {
                    kind: "quot",
                    name: 0,
                    ty: 0,
                    lparams: Vec::new(),
                });
            }
            DeclRef::Induct {
                is_unsafe,
                num_params,
                lparams_start,
                lparams_len,
                ind_type_start,
                ind_type_len,
            } => {
                let lparams: Vec<u32> = view.name_list_iter(lparams_start, lparams_len).collect();
                if self.v2 && !is_unsafe && ind_type_len == 1 {
                    if let Some(it) = view.ind_type(ind_type_start) {
                        let ctors_raw: Vec<(u32, u32)> = (0..it.ctor_len)
                            .filter_map(|c| view.ind_ctor(it.ctor_start + c).map(|cn| (cn.name, cn.ty)))
                            .collect();
                        if ctors_raw.len() == it.ctor_len as usize
                            && self.try_emit_induct_v2(it.name, it.ty, &lparams, num_params, &ctors_raw)
                        {
                            return;
                        }
                    }
                }
                if self.v3 && !is_unsafe && ind_type_len >= 1 {
                    let mut types_raw = Vec::with_capacity(ind_type_len as usize);
                    let mut ok = true;
                    for t in 0..ind_type_len {
                        let Some(it) = view.ind_type(ind_type_start + t) else {
                            ok = false;
                            break;
                        };
                        let ctors_raw: Vec<(u32, u32)> = (0..it.ctor_len)
                            .filter_map(|c| view.ind_ctor(it.ctor_start + c).map(|cn| (cn.name, cn.ty)))
                            .collect();
                        if ctors_raw.len() != it.ctor_len as usize {
                            ok = false;
                            break;
                        }
                        types_raw.push((it.name, it.ty, ctors_raw));
                    }
                    if ok && self.try_emit_mut_nest_induct_v3(&lparams, num_params, &types_raw) {
                        return;
                    }
                }
                for t in 0..ind_type_len {
                    if let Some(it) = view.ind_type(ind_type_start + t) {
                        self.n_prim += 1;
                        self.decls.push(CDecl::Prim {
                            kind: "ind",
                            name: it.name,
                            ty: it.ty,
                            lparams: lparams.clone(),
                        });
                        self.insert_env(
                            it.name,
                            EnvEntry {
                                lparams: lparams.clone(),
                                ty: it.ty,
                                val: None,
                                reducible: false,
                            },
                        );
                        for c in 0..it.ctor_len {
                            if let Some(ctor) = view.ind_ctor(it.ctor_start + c) {
                                self.n_prim += 1;
                                self.decls.push(CDecl::Prim {
                                    kind: "ctor",
                                    name: ctor.name,
                                    ty: ctor.ty,
                                    lparams: lparams.clone(),
                                });
                                self.insert_env(
                                    ctor.name,
                                    EnvEntry {
                                        lparams: lparams.clone(),
                                        ty: ctor.ty,
                                        val: None,
                                        reducible: false,
                                    },
                                );
                            }
                        }
                    }
                }
            }
            DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            } => {
                for m in 0..mut_def_len {
                    if let Some(md) = view.mut_def(mut_def_start + m) {
                        let mlp: Vec<u32> = view
                            .name_list_iter(md.lparams_start, md.lparams_len)
                            .collect();
                        self.n_prim += 1;
                        self.decls.push(CDecl::Prim {
                            kind: "mutdef",
                            name: md.name,
                            ty: md.ty,
                            lparams: mlp.clone(),
                        });
                        self.insert_env(
                            md.name,
                            EnvEntry {
                                lparams: mlp,
                                ty: md.ty,
                                val: None,
                                reducible: false,
                            },
                        );
                    }
                }
            }
        }
    }

    fn nat_op_tag(&self, nm: u32) -> Option<&'static str> {
        let path = self.name_canon.get(&nm)?;
        for (seg, op) in [
            (&b"add"[..], "add"),
            (&b"sub"[..], "sub"),
            (&b"mul"[..], "mul"),
            (&b"div"[..], "div"),
            (&b"mod"[..], "mod"),
            (&b"pow"[..], "pow"),
            (&b"beq"[..], "beq"),
            (&b"ble"[..], "ble"),
        ] {
            let mut key = Vec::with_capacity(1 + 5 + 3 + 5 + seg.len());
            key.push(0);
            key.push(b'S');
            key.extend_from_slice(&3u32.to_le_bytes());
            key.extend_from_slice(b"Nat");
            key.push(b'S');
            key.extend_from_slice(&(seg.len() as u32).to_le_bytes());
            key.extend_from_slice(seg);
            if path == &key {
                return Some(op);
            }
        }
        None
    }

    fn expand_nat_lit_expr(&mut self, digits: &[u8]) -> Option<u32> {
        if digits == b"0" {
            let zero_nm = self.lookup_name_path(&[b"Nat", b"zero"])?;
            return Some(self.mk_expr(CExpr::Const(zero_nm, Vec::new())));
        }
        let pred = dec_sub_one(digits)?;
        let succ_nm = self.lookup_name_path(&[b"Nat", b"succ"])?;
        let succ_c = self.mk_expr(CExpr::Const(succ_nm, Vec::new()));
        let pred_e = self.mk_expr(CExpr::LitNat(pred));
        Some(self.mk_expr(CExpr::App(succ_c, pred_e)))
    }

    fn whnf_to_nat_lit(
        &mut self,
        ctx: &[LocalEntry],
        e: u32,
        depth: usize,
    ) -> Option<(Vec<u8>, u32, u32)> {
        let (w, q) = self.whnf(ctx, e, depth);
        match self.exprs[w as usize].clone() {
            CExpr::LitNat(d) => Some((d, w, q)),
            CExpr::Const(nm, ls) if ls.is_empty() => {
                let z = self.lookup_name_path(&[b"Nat", b"zero"])?;
                if self.name_canon.get(&nm) == self.name_canon.get(&z) {
                    let lit0 = self.mk_expr(CExpr::LitNat(b"0".to_vec()));
                    let ln = self.push_eq(CEq::LitNatStep(lit0));
                    let sym = self.push_eq(CEq::Symm(ln));
                    let total = self.eq_trans(q, sym, e, w, lit0);
                    Some((b"0".to_vec(), lit0, total))
                } else {
                    None
                }
            }
            CExpr::App(f, a) => {
                let succ_nm = self.lookup_name_path(&[b"Nat", b"succ"])?;
                let CExpr::Const(fnm, fls) = self.exprs[f as usize].clone() else {
                    return None;
                };
                if !fls.is_empty() || self.name_canon.get(&fnm) != self.name_canon.get(&succ_nm) {
                    return None;
                }
                let (da, alit, qa) = self.whnf_to_nat_lit(ctx, a, depth + 1)?;
                let succ_d = dec_add_one(&da)?;
                if succ_d.len() > MAX_NAT_LIT_DIGITS {
                    return None;
                }
                let lit_s = self.mk_expr(CExpr::LitNat(succ_d.clone()));
                let rf = self.push_eq(CEq::Refl(f));
                let cong = self.push_eq(CEq::CongApp(rf, qa));
                let w_mid = self.mk_expr(CExpr::App(f, alit));
                let ln = self.push_eq(CEq::LitNatStep(lit_s));
                let sym = self.push_eq(CEq::Symm(ln));
                let q1 = self.eq_trans(q, cong, e, w, w_mid);
                let total = self.eq_trans(q1, sym, e, w_mid, lit_s);
                Some((succ_d, lit_s, total))
            }
            _ => None,
        }
    }

    fn eval_nat_op(&mut self, op: &str, a: &[u8], b: &[u8]) -> Option<u32> {
        let mk_bool = |this: &mut Self, v: bool| -> Option<u32> {
            let nm = if v {
                this.lookup_name_path(&[b"Bool", b"true"])?
            } else {
                this.lookup_name_path(&[b"Bool", b"false"])?
            };
            Some(this.mk_expr(CExpr::Const(nm, Vec::new())))
        };
        let al = dec_to_limbs(a)?;
        let bl = dec_to_limbs(b)?;
        match op {
            "beq" => mk_bool(self, al == bl),
            "ble" => mk_bool(self, limbs_cmp(&al, &bl) != std::cmp::Ordering::Greater),
            "add" => {
                let d = limbs_to_dec(&limbs_add(&al, &bl));
                (d.len() <= MAX_NAT_LIT_DIGITS).then(|| self.mk_expr(CExpr::LitNat(d)))
            }
            "sub" => {
                let d = limbs_to_dec(&limbs_sub(&al, &bl));
                (d.len() <= MAX_NAT_LIT_DIGITS).then(|| self.mk_expr(CExpr::LitNat(d)))
            }
            "mul" => {
                let d = limbs_to_dec(&limbs_mul(&al, &bl)?);
                (d.len() <= MAX_NAT_LIT_DIGITS).then(|| self.mk_expr(CExpr::LitNat(d)))
            }
            "div" => {
                let (q, _) = limbs_div_mod(&al, &bl);
                let d = limbs_to_dec(&q);
                (d.len() <= MAX_NAT_LIT_DIGITS).then(|| self.mk_expr(CExpr::LitNat(d)))
            }
            "mod" => {
                let (_, r) = limbs_div_mod(&al, &bl);
                let d = limbs_to_dec(&r);
                (d.len() <= MAX_NAT_LIT_DIGITS).then(|| self.mk_expr(CExpr::LitNat(d)))
            }
            "pow" => {
                let res = limbs_pow(&al, &bl)?;
                let d = limbs_to_dec(&res);
                (d.len() <= MAX_NAT_LIT_DIGITS).then(|| self.mk_expr(CExpr::LitNat(d)))
            }
            _ => None,
        }
    }

    fn expand_str_lit_expr(&mut self, bytes: &[u8]) -> Option<(u32, u32)> {
        let s = core::str::from_utf8(bytes).ok()?;
        let of_list_nm = self.lookup_name_path(&[b"String", b"ofList"])?;
        let list_nil_nm = self.lookup_name_path(&[b"List", b"nil"])?;
        let list_cons_nm = self.lookup_name_path(&[b"List", b"cons"])?;
        let char_nm = self.lookup_name_path(&[b"Char"])?;
        let char_of_nat_nm = self.lookup_name_path(&[b"Char", b"ofNat"])?;

        let z = self.zero_lvl;
        let char_e = self.mk_expr(CExpr::Const(char_nm, Vec::new()));
        let nil_c = self.mk_expr(CExpr::Const(list_nil_nm, vec![z]));
        let cons_c = self.mk_expr(CExpr::Const(list_cons_nm, vec![z]));
        let con_c = self.mk_expr(CExpr::Const(char_of_nat_nm, Vec::new()));
        let mut list_e = self.mk_expr(CExpr::App(nil_c, char_e));
        for ch in s.chars().rev() {
            let code = (ch as u32).to_string().into_bytes();
            let code_e = self.mk_expr(CExpr::LitNat(code));
            let ch_e = self.mk_expr(CExpr::App(con_c, code_e));
            let step1 = self.mk_expr(CExpr::App(cons_c, char_e));
            let step2 = self.mk_expr(CExpr::App(step1, ch_e));
            list_e = self.mk_expr(CExpr::App(step2, list_e));
        }
        let of_list_c = self.mk_expr(CExpr::Const(of_list_nm, Vec::new()));
        Some((of_list_nm, self.mk_expr(CExpr::App(of_list_c, list_e))))
    }

    fn level_is_pos_closed(&self, l: u32, depth: usize) -> bool {
        if depth > MAX_LEVEL_DEPTH {
            return false;
        }
        match self.levels[l as usize] {
            CLevel::Zero | CLevel::Param(_) => false,
            CLevel::Succ(_) => true,
            CLevel::Max(a, b) => {
                self.level_is_pos_closed(a, depth + 1) || self.level_is_pos_closed(b, depth + 1)
            }
            CLevel::IMax(_, b) => self.level_is_pos_closed(b, depth + 1),
        }
    }

    fn level_eq_structural(&self, a: u32, b: u32, depth: usize) -> bool {
        if a == b {
            return true;
        }
        if depth > MAX_LEVEL_DEPTH {
            return false;
        }
        match (self.levels[a as usize], self.levels[b as usize]) {
            (CLevel::Zero, CLevel::Zero) => true,
            (CLevel::Param(pa), CLevel::Param(pb)) => pa == pb,
            (CLevel::Succ(xa), CLevel::Succ(xb)) => self.level_eq_structural(xa, xb, depth + 1),
            (CLevel::Max(a1, a2), CLevel::Max(b1, b2))
            | (CLevel::IMax(a1, a2), CLevel::IMax(b1, b2)) => {
                self.level_eq_structural(a1, b1, depth + 1)
                    && self.level_eq_structural(a2, b2, depth + 1)
            }
            _ => false,
        }
    }

    fn expr_eq_structural(&self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let mut stack = vec![(a, b)];
        let mut seen = std::collections::HashSet::new();
        while let Some((x, y)) = stack.pop() {
            if x == y || !seen.insert((x, y)) {
                continue;
            }
            match (&self.exprs[x as usize], &self.exprs[y as usize]) {
                (CExpr::BVar(i), CExpr::BVar(j)) => {
                    if i != j {
                        return false;
                    }
                }
                (CExpr::Sort(l1), CExpr::Sort(l2)) => {
                    if !self.level_eq_structural(*l1, *l2, 0) {
                        return false;
                    }
                }
                (CExpr::Const(n1, ls1), CExpr::Const(n2, ls2)) => {
                    if n1 != n2
                        || ls1.len() != ls2.len()
                        || !ls1
                            .iter()
                            .zip(ls2)
                            .all(|(&l1, &l2)| self.level_eq_structural(l1, l2, 0))
                    {
                        return false;
                    }
                }
                (CExpr::App(f1, a1), CExpr::App(f2, a2)) => {
                    stack.push((*f1, *f2));
                    stack.push((*a1, *a2));
                }
                (CExpr::Lam(t1, b1), CExpr::Lam(t2, b2))
                | (CExpr::Forall(t1, b1), CExpr::Forall(t2, b2)) => {
                    stack.push((*t1, *t2));
                    stack.push((*b1, *b2));
                }
                (CExpr::Let(t1, v1, b1), CExpr::Let(t2, v2, b2)) => {
                    stack.push((*t1, *t2));
                    stack.push((*v1, *v2));
                    stack.push((*b1, *b2));
                }
                (CExpr::Proj(i1, f1, s1), CExpr::Proj(i2, f2, s2)) => {
                    if i1 != i2 || f1 != f2 {
                        return false;
                    }
                    stack.push((*s1, *s2));
                }
                (CExpr::LitNat(d1), CExpr::LitNat(d2)) => {
                    if d1 != d2 {
                        return false;
                    }
                }
                (CExpr::LitStr(s1), CExpr::LitStr(s2)) => {
                    if s1 != s2 {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn expr_has_any_const_id(&self, root: u32, nms: &[u32]) -> bool {
        if nms.is_empty() {
            return false;
        }
        let mut stack = vec![root];
        let mut seen = std::collections::HashSet::new();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match &self.exprs[e as usize] {
                CExpr::Const(nm, _) => {
                    if nms.contains(nm) {
                        return true;
                    }
                }
                CExpr::App(f, a) => {
                    stack.push(*f);
                    stack.push(*a);
                }
                CExpr::Lam(t, b) | CExpr::Forall(t, b) => {
                    stack.push(*t);
                    stack.push(*b);
                }
                CExpr::Let(t, v, b) => {
                    stack.push(*t);
                    stack.push(*v);
                    stack.push(*b);
                }
                CExpr::Proj(_, _, s) => stack.push(*s),
                _ => {}
            }
        }
        false
    }

    fn level_all_params_in(&self, l: u32, lps: &[u32], depth: usize) -> bool {
        if depth > MAX_LEVEL_DEPTH {
            return false;
        }
        match self.levels[l as usize] {
            CLevel::Zero => true,
            CLevel::Param(p) => lps.contains(&p),
            CLevel::Succ(a) => self.level_all_params_in(a, lps, depth + 1),
            CLevel::Max(a, b) | CLevel::IMax(a, b) => {
                self.level_all_params_in(a, lps, depth + 1)
                    && self.level_all_params_in(b, lps, depth + 1)
            }
        }
    }

    fn expr_all_params_in(&self, root: u32, lps: &[u32]) -> bool {
        let mut stack = vec![root];
        let mut seen = std::collections::HashSet::new();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match &self.exprs[e as usize] {
                CExpr::Sort(l) => {
                    if !self.level_all_params_in(*l, lps, 0) {
                        return false;
                    }
                }
                CExpr::Const(_, ls) => {
                    if !ls.iter().all(|&l| self.level_all_params_in(l, lps, 0)) {
                        return false;
                    }
                }
                CExpr::App(f, a) => {
                    stack.push(*f);
                    stack.push(*a);
                }
                CExpr::Lam(t, b) | CExpr::Forall(t, b) => {
                    stack.push(*t);
                    stack.push(*b);
                }
                CExpr::Let(t, v, b) => {
                    stack.push(*t);
                    stack.push(*v);
                    stack.push(*b);
                }
                CExpr::Proj(_, _, s) => stack.push(*s),
                _ => {}
            }
        }
        true
    }

    #[inline]
    fn expr_loose(&self, root: u32) -> Option<u32> {
        self.expr_loose_cache[root as usize]
    }

    fn strip_pis_n(&self, mut e: u32, n: u32) -> Option<(Vec<u32>, u32)> {
        let mut doms = Vec::with_capacity(n as usize);
        for _ in 0..n {
            match self.exprs[e as usize] {
                CExpr::Forall(d, b) => {
                    doms.push(d);
                    e = b;
                }
                _ => return None,
            }
        }
        Some((doms, e))
    }

    fn strip_all_pis(&self, mut e: u32) -> (Vec<u32>, u32) {
        let mut doms = Vec::new();
        while let CExpr::Forall(d, b) = self.exprs[e as usize] {
            doms.push(d);
            e = b;
        }
        (doms, e)
    }

    fn strip_ind_ty_syn(&self, ty: u32, num_params: u32) -> Option<(Vec<u32>, Vec<u32>, u32)> {
        let (param_tys, rest) = self.strip_pis_n(ty, num_params)?;
        let (index_tys, tail) = self.strip_all_pis(rest);
        let CExpr::Sort(ind_lv) = self.exprs[tail as usize] else {
            return None;
        };
        Some((param_tys, index_tys, ind_lv))
    }

    fn ensure_sort_collect_pi_sorts(
        &mut self,
        ctx: &mut Vec<LocalEntry>,
        e: u32,
        take_pis: usize,
        sorts_out: &mut Vec<u32>,
        depth: usize,
    ) -> (u32, u32) {
        if take_pis == 0 {
            return self.ensure_sort(ctx, e, depth);
        }
        if depth > MAX_CERT_DEPTH || !self.spend() {
            let ps = self.push_step(CStep::Prim("budget", e, self.prop_expr));
            return (self.zero_lvl, ps);
        }
        if let CExpr::Forall(dom, cod) = self.exprs[e as usize] {
            let (l1, dom_s) = self.ensure_sort(ctx, dom, depth + 1);
            sorts_out.push(l1);
            ctx.push(LocalEntry { ty: dom, val: None });
            let (l2, cod_s) =
                self.ensure_sort_collect_pi_sorts(ctx, cod, take_pis - 1, sorts_out, depth + 1);
            ctx.pop();
            let res_l = self.mk_level(CLevel::IMax(l1, l2));
            let s = self.push_step(CStep::Pi(dom, dom_s, cod_s));
            (res_l, s)
        } else {
            self.ensure_sort(ctx, e, depth)
        }
    }

    fn mk_pis(&mut self, doms: &[u32], mut ret: u32) -> u32 {
        for &d in doms.iter().rev() {
            ret = self.mk_expr(CExpr::Forall(d, ret));
        }
        ret
    }

    fn mk_lams(&mut self, doms: &[u32], mut body: u32) -> u32 {
        for &d in doms.iter().rev() {
            body = self.mk_expr(CExpr::Lam(d, body));
        }
        body
    }

    fn param_vars_at(&mut self, n: u32, offset: u32) -> Vec<u32> {
        let mut out = Vec::with_capacity(n as usize);
        for k in 0..n {
            out.push(self.mk_expr(CExpr::BVar(offset + (n - 1 - k))));
        }
        out
    }

    fn subst_at(&mut self, e: u32, k: u32, arg: u32) -> u32 {
        let mut memo = HashMap::new();
        self.inst_rec(e, arg, k, &mut memo)
    }

    fn subst_list_from(&mut self, mut e: u32, offset: u32, vals: &[u32]) -> u32 {
        for (i, &v) in vals.iter().enumerate() {
            let rem = (vals.len() - 1 - i) as u32;
            e = self.subst_at(e, offset + rem, v);
        }
        e
    }

    fn unshift_at(&mut self, e: u32, d: u32, k: u32) -> Option<u32> {
        let mut memo = HashMap::new();
        self.unshift_at_rec(e, d, k, &mut memo)
    }

    fn unshift_at_rec(
        &mut self,
        e: u32,
        d: u32,
        k: u32,
        memo: &mut HashMap<(u32, u32), Option<u32>>,
    ) -> Option<u32> {
        if let Some(&r) = memo.get(&(e, k)) {
            return r;
        }
        let node = self.exprs[e as usize].clone();
        let r = match node {
            CExpr::BVar(i) => {
                if i < k {
                    Some(e)
                } else if i < FVAR_BASE && i >= k + d {
                    Some(self.mk_expr(CExpr::BVar(i - d)))
                } else {
                    None
                }
            }
            CExpr::Sort(_) | CExpr::Const(..) | CExpr::LitNat(_) | CExpr::LitStr(_) => Some(e),
            CExpr::App(f, a) => {
                let f1 = self.unshift_at_rec(f, d, k, memo)?;
                let a1 = self.unshift_at_rec(a, d, k, memo)?;
                Some(self.mk_expr(CExpr::App(f1, a1)))
            }
            CExpr::Lam(t, b) => {
                let t1 = self.unshift_at_rec(t, d, k, memo)?;
                let b1 = self.unshift_at_rec(b, d, k + 1, memo)?;
                Some(self.mk_expr(CExpr::Lam(t1, b1)))
            }
            CExpr::Forall(t, b) => {
                let t1 = self.unshift_at_rec(t, d, k, memo)?;
                let b1 = self.unshift_at_rec(b, d, k + 1, memo)?;
                Some(self.mk_expr(CExpr::Forall(t1, b1)))
            }
            CExpr::Let(t, v, b) => {
                let t1 = self.unshift_at_rec(t, d, k, memo)?;
                let v1 = self.unshift_at_rec(v, d, k, memo)?;
                let b1 = self.unshift_at_rec(b, d, k + 1, memo)?;
                Some(self.mk_expr(CExpr::Let(t1, v1, b1)))
            }
            CExpr::Proj(ind, fld, s) => {
                let s1 = self.unshift_at_rec(s, d, k, memo)?;
                Some(self.mk_expr(CExpr::Proj(ind, fld, s1)))
            }
        };
        memo.insert((e, k), r);
        r
    }

    fn no_dup_u32(xs: &[u32]) -> bool {
        let mut seen = std::collections::HashSet::with_capacity(xs.len());
        xs.iter().all(|&x| seen.insert(x))
    }

    /// Emit `D MI` for mutual inductives (`n_types >= 2`, `n_aux == 0`) and
    /// nested inductives (`n_aux >= 1`, e.g. `Lean.Syntax` nesting inside `Array`/`List`).
    /// Strictly matches `CertCIQ2.lean`'s `checkDecl3 .mi`, `discoverNestedTargets`,
    /// `checkAuxSpecsMatch`, `expectedMutualRecType`, and `expectedMutualIotaRhs`.
    fn try_emit_mut_nest_induct_v3(
        &mut self,
        lparams: &[u32],
        num_params: u32,
        types_raw: &[(u32, u32, Vec<(u32, u32)>)],
    ) -> bool {
        if types_raw.is_empty() || !Self::no_dup_u32(lparams) {
            return false;
        }
        let saved_steps = self.steps.len();
        let saved_eqs = self.eqs.len();
        let saved_prim = self.n_prim;
        let saved_fvar = self.next_fvar;
        let ind_paths: Vec<Vec<u8>> = types_raw
            .iter()
            .map(|(nm, _, _)| self.name_canon[nm].clone())
            .collect();
        let primary_nms: Vec<u32> = types_raw.iter().map(|(nm, _, _)| *nm).collect();
        let primary_rec_nms: Vec<u32> = primary_nms
            .iter()
            .map(|&ind_nm| self.intern_name_str(ind_nm, b"rec"))
            .collect();

        let rollback = |this: &mut Self| {
            this.rollback_eq_steps(saved_eqs, saved_steps);
            this.n_prim = saved_prim;
            this.next_fvar = saved_fvar;
            for ((nm, _, _), path) in types_raw.iter().zip(&ind_paths) {
                this.env.remove(nm);
                this.env_by_path.remove(path);
            }
        };

        // Pre-validate all primary, recursor, and constructor names are distinct and fresh.
        let mut all_names: Vec<u32> = Vec::new();
        all_names.extend_from_slice(&primary_nms);
        all_names.extend_from_slice(&primary_rec_nms);
        for (_, _, ctors_raw) in types_raw {
            for &(cnm, _) in ctors_raw {
                all_names.push(cnm);
            }
        }
        if !Self::no_dup_u32(&all_names)
            || all_names.iter().any(|&nm| self.lookup_env(nm).is_some())
        {
            return false;
        }
        let all_paths: Vec<Vec<u8>> = all_names
            .iter()
            .map(|nm| self.name_canon[nm].clone())
            .collect();
        let mut path_seen = std::collections::HashSet::with_capacity(all_paths.len());
        if !all_paths.iter().all(|p| path_seen.insert(p.as_slice())) {
            return false;
        }

        // 1. Type-check all inductive type headers syntactically matching `checkMiMemberTys`.
        let mut param_tys_0: Vec<u32> = Vec::new();
        let mut ind_lv_0: u32 = 0;
        let mut parsed_types: Vec<(u32, u32, u32, Vec<u32>)> = Vec::with_capacity(types_raw.len());
        for (ti, &(ind_nm, ity, _)) in types_raw.iter().enumerate() {
            let mut ctx = Vec::new();
            let (_top_l, ty_s) = self.ensure_sort(&mut ctx, ity, 0);
            if self.n_prim != saved_prim {
                rollback(self);
                return false;
            }
            if self.expr_loose(ity) != Some(0)
                || !self.expr_all_params_in(ity, lparams)
                || self.expr_has_any_const_id(ity, &primary_nms)
            {
                rollback(self);
                return false;
            }
            let Some((p_tys, idx_tys, ind_lv)) = self.strip_ind_ty_syn(ity, num_params) else {
                rollback(self);
                return false;
            };
            if ti == 0 {
                param_tys_0 = p_tys;
                ind_lv_0 = ind_lv;
            } else {
                let params_match = p_tys.len() == param_tys_0.len()
                    && p_tys
                        .iter()
                        .zip(&param_tys_0)
                        .all(|(&a, &b)| self.expr_eq_structural(a, b));
                if !params_match || !self.level_eq_structural(ind_lv, ind_lv_0, 0) {
                    rollback(self);
                    return false;
                }
            }
            parsed_types.push((ind_nm, ity, ty_s, idx_tys));
        }
        let ind_is_prop = self.level_is_zero(ind_lv_0, 0);

        // Insert temporary placeholders for all primary mutual types before checking constructors.
        for &(ind_nm, ity, _, _) in &parsed_types {
            self.insert_env(
                ind_nm,
                EnvEntry {
                    lparams: lparams.to_vec(),
                    ty: ity,
                    val: None,
                    reducible: false,
                },
            );
        }

        let lp_levels: Vec<u32> = lparams
            .iter()
            .map(|&p| self.mk_level(CLevel::Param(p)))
            .collect();

        // 2. Check all primary member constructors matching `checkMiMemberCtors`.
        #[derive(Clone)]
        struct MutFieldRec {
            target_idx: usize,
            tele: Vec<u32>,
            idx_args: Vec<u32>,
        }
        #[derive(Clone)]
        struct TargetLocal {
            ind_nm: u32,
            ls: Vec<u32>,
            params: Vec<u32>,
            num_params: u32,
            num_indices: u32,
            index_tys: Vec<u32>,
            ctors: Vec<IndCtorMeta>,
            mut_rec_info: Vec<Vec<Option<MutFieldRec>>>,
        }

        let mut ctor_emits_all: Vec<Vec<IndCtorEmit>> = Vec::with_capacity(types_raw.len());
        let mut primary_targets: Vec<TargetLocal> = Vec::with_capacity(types_raw.len());
        for (ti, &(_, _, ref ctors_raw)) in types_raw.iter().enumerate() {
            let ind_nm = parsed_types[ti].0;
            let ni = parsed_types[ti].3.len() as u32;
            let mut c_emits = Vec::with_capacity(ctors_raw.len());
            let mut c_metas = Vec::with_capacity(ctors_raw.len());
            for &(cnm, cty) in ctors_raw {
                let (all_doms, ret_ty) = self.strip_all_pis(cty);
                if all_doms.len() < num_params as usize {
                    rollback(self);
                    return false;
                }
                let mut empty = Vec::new();
                let mut all_sorts = Vec::new();
                let (_cl, cty_s) = self.ensure_sort_collect_pi_sorts(
                    &mut empty,
                    cty,
                    all_doms.len(),
                    &mut all_sorts,
                    0,
                );
                if self.n_prim != saved_prim
                    || all_sorts.len() != all_doms.len()
                    || self.expr_loose(cty) != Some(0)
                    || !self.expr_all_params_in(cty, lparams)
                {
                    rollback(self);
                    return false;
                }
                let np = num_params as usize;
                let nf = (all_doms.len() - np) as u32;
                let params_match = all_doms[..np]
                    .iter()
                    .zip(&param_tys_0)
                    .all(|(&a, &b)| self.expr_eq_structural(a, b));
                if !params_match {
                    rollback(self);
                    return false;
                }
                let (rh, rargs) = self.collect_app_spine(ret_ty);
                let CExpr::Const(ret_fn, ret_ls) = self.exprs[rh as usize].clone() else {
                    rollback(self);
                    return false;
                };
                let expect_params = self.param_vars_at(num_params, nf);
                let ls_match = ret_ls.len() == lp_levels.len()
                    && ret_ls
                        .iter()
                        .zip(&lp_levels)
                        .all(|(&a, &b)| self.level_eq_structural(a, b, 0));
                let ret_params_match = rargs.len() == (num_params + ni) as usize
                    && rargs[..np]
                        .iter()
                        .zip(&expect_params)
                        .all(|(&a, &b)| self.expr_eq_structural(a, b));
                if ret_fn != ind_nm || !ls_match || !ret_params_match {
                    rollback(self);
                    return false;
                }
                let idx_args = rargs[np..].to_vec();
                if idx_args
                    .iter()
                    .any(|&ix| self.expr_has_any_const_id(ix, &primary_nms))
                {
                    rollback(self);
                    return false;
                }
                let field_sorts = all_sorts[np..].to_vec();
                if !ind_is_prop
                    && !field_sorts
                        .iter()
                        .all(|&s| self.level_geq(ind_lv_0, s, 0))
                {
                    rollback(self);
                    return false;
                }
                c_emits.push(IndCtorEmit {
                    name: cnm,
                    ty: cty,
                    ty_s: cty_s,
                    num_fields: nf,
                });
                c_metas.push(IndCtorMeta {
                    name: cnm,
                    ty: cty,
                    num_fields: nf,
                    fields: all_doms[np..].to_vec(),
                    idx_args,
                    field_sorts,
                });
            }
            ctor_emits_all.push(c_emits);
            let pvars = self.param_vars_at(num_params, 0);
            primary_targets.push(TargetLocal {
                ind_nm,
                ls: lp_levels.clone(),
                params: pvars,
                num_params,
                num_indices: ni,
                index_tys: parsed_types[ti].3.clone(),
                ctors: c_metas,
                mut_rec_info: Vec::new(),
            });
        }

        // 3. BFS aux container discovery matching `CertCIQ2.lean:discoverNestedTargets`.
        let n_primary = primary_targets.len();
        let mut targets = primary_targets;
        const HARD_MAX_TARGETS: usize = 256;
        let mut cursor = 0usize;
        while cursor < targets.len() {
            let ctors_cur = targets[cursor].ctors.clone();
            let mut riss: Vec<Vec<Option<MutFieldRec>>> = Vec::with_capacity(ctors_cur.len());
            for c in &ctors_cur {
                let mut ris: Vec<Option<MutFieldRec>> = Vec::with_capacity(c.fields.len());
                for (j, &fty) in c.fields.iter().enumerate() {
                    if !self.expr_has_any_const_id(fty, &primary_nms) {
                        ris.push(None);
                        continue;
                    }
                    let (bs, f_ret) = self.strip_all_pis(fty);
                    if bs
                        .iter()
                        .any(|&b| self.expr_has_any_const_id(b, &primary_nms))
                    {
                        rollback(self);
                        return false;
                    }
                    let r = bs.len() as u32;
                    let depth = j as u32 + r;
                    let (fh, fargs) = self.collect_app_spine(f_ret);
                    let CExpr::Const(hnm, hls) = self.exprs[fh as usize].clone() else {
                        rollback(self);
                        return false;
                    };
                    if let Some(tid) = primary_nms.iter().position(|&p| p == hnm) {
                        let expect_params = self.param_vars_at(num_params, depth);
                        let target_ni = targets[tid].num_indices;
                        let ls_ok = hls.len() == lp_levels.len()
                            && hls
                                .iter()
                                .zip(&lp_levels)
                                .all(|(&a, &b)| self.level_eq_structural(a, b, 0));
                        let args_ok = fargs.len() == (num_params + target_ni) as usize
                            && fargs[..num_params as usize]
                                .iter()
                                .zip(&expect_params)
                                .all(|(&a, &b)| self.expr_eq_structural(a, b));
                        let idxs = if args_ok {
                            fargs[num_params as usize..].to_vec()
                        } else {
                            rollback(self);
                            return false;
                        };
                        if !ls_ok
                            || idxs
                                .iter()
                                .any(|&ix| self.expr_has_any_const_id(ix, &primary_nms))
                        {
                            rollback(self);
                            return false;
                        }
                        ris.push(Some(MutFieldRec {
                            target_idx: tid,
                            tele: bs,
                            idx_args: idxs,
                        }));
                    } else {
                        let Some(hpath) = self.name_canon.get(&hnm).cloned() else {
                            rollback(self);
                            return false;
                        };
                        let Some(aux_meta) = self.ind_env.get(&hpath).cloned() else {
                            rollback(self);
                            return false;
                        };
                        if !aux_meta.aux_ready
                            || aux_meta.ind_nm != hnm
                            || aux_meta.num_params == 0
                            || hls.len() != aux_meta.lparams.len()
                            || fargs.len() != (aux_meta.num_params + aux_meta.num_indices) as usize
                        {
                            rollback(self);
                            return false;
                        }
                        let aux_np = aux_meta.num_params as usize;
                        let raw_params = &fargs[..aux_np];
                        let raw_idxs = &fargs[aux_np..];
                        if raw_idxs
                            .iter()
                            .any(|&ix| self.expr_has_any_const_id(ix, &primary_nms))
                            || !raw_params
                                .iter()
                                .any(|&p| self.expr_has_any_const_id(p, &primary_nms))
                        {
                            rollback(self);
                            return false;
                        }
                        if !ind_is_prop {
                            let inst_aux_lv = self.subst_level(
                                aux_meta.ind_level,
                                &aux_meta.lparams,
                                &hls,
                                &mut HashMap::new(),
                            );
                            if !self.level_geq(ind_lv_0, inst_aux_lv, 0) {
                                rollback(self);
                                return false;
                            }
                            let mut lmemo = HashMap::new();
                            for cm in &aux_meta.ctor_metas {
                                for &fs in &cm.field_sorts {
                                    let inst_fs = self.subst_level(
                                        fs,
                                        &aux_meta.lparams,
                                        &hls,
                                        &mut lmemo,
                                    );
                                    if !self.level_geq(ind_lv_0, inst_fs, 0) {
                                        rollback(self);
                                        return false;
                                    }
                                }
                            }
                        }
                        let mut norm_params = Vec::with_capacity(aux_np);
                        for &rp in raw_params {
                            let Some(np_e) = self.unshift_at(rp, depth, 0) else {
                                rollback(self);
                                return false;
                            };
                            if !matches!(self.expr_loose(np_e), Some(lo) if lo <= num_params)
                                || !self.expr_all_params_in(np_e, lparams)
                            {
                                rollback(self);
                                return false;
                            }
                            norm_params.push(np_e);
                        }
                        let existing_tid = targets.iter().position(|t| {
                            t.ind_nm == hnm
                                && t.ls.len() == hls.len()
                                && t.ls
                                    .iter()
                                    .zip(&hls)
                                    .all(|(&a, &b)| self.level_eq(a, b))
                                && t.params.len() == norm_params.len()
                                && t.params
                                    .iter()
                                    .zip(&norm_params)
                                    .all(|(&a, &b)| self.expr_eq_structural(a, b))
                        });
                        let tid = if let Some(found) = existing_tid {
                            found
                        } else {
                            if targets.len() >= HARD_MAX_TARGETS {
                                rollback(self);
                                return false;
                            }
                            let mut inst_index_tys = Vec::with_capacity(aux_meta.index_tys.len());
                            for (k, &ix_ty) in aux_meta.index_tys.iter().enumerate() {
                                let i1 = self.subst_expr_levels(ix_ty, &aux_meta.lparams, &hls);
                                let i2 = self.subst_list_from(i1, k as u32, &norm_params);
                                if self.expr_has_any_const_id(i2, &primary_nms) {
                                    rollback(self);
                                    return false;
                                }
                                inst_index_tys.push(i2);
                            }
                            let mut inst_ctors = Vec::with_capacity(aux_meta.ctor_metas.len());
                            for cm in &aux_meta.ctor_metas {
                                let c1 = self.subst_expr_levels(cm.ty, &aux_meta.lparams, &hls);
                                let Some((all_d, _)) =
                                    self.strip_pis_n(c1, aux_meta.num_params + cm.num_fields)
                                else {
                                    rollback(self);
                                    return false;
                                };
                                let raw_f = &all_d[aux_np..];
                                let mut inst_fields = Vec::with_capacity(raw_f.len());
                                for (fj, &fa) in raw_f.iter().enumerate() {
                                    inst_fields.push(self.subst_list_from(
                                        fa,
                                        fj as u32,
                                        &norm_params,
                                    ));
                                }
                                let mut inst_idxs = Vec::with_capacity(cm.idx_args.len());
                                for &ix in &cm.idx_args {
                                    let x1 = self.subst_expr_levels(ix, &aux_meta.lparams, &hls);
                                    let x2 = self.subst_list_from(x1, cm.num_fields, &norm_params);
                                    if self.expr_has_any_const_id(x2, &primary_nms) {
                                        rollback(self);
                                        return false;
                                    }
                                    inst_idxs.push(x2);
                                }
                                inst_ctors.push(IndCtorMeta {
                                    name: cm.name,
                                    ty: cm.ty,
                                    num_fields: cm.num_fields,
                                    fields: inst_fields,
                                    idx_args: inst_idxs,
                                    field_sorts: cm.field_sorts.clone(),
                                });
                            }
                            let new_tid = targets.len();
                            targets.push(TargetLocal {
                                ind_nm: hnm,
                                ls: hls,
                                params: norm_params,
                                num_params: aux_meta.num_params,
                                num_indices: aux_meta.num_indices,
                                index_tys: inst_index_tys,
                                ctors: inst_ctors,
                                mut_rec_info: Vec::new(),
                            });
                            new_tid
                        };
                        ris.push(Some(MutFieldRec {
                            target_idx: tid,
                            tele: bs,
                            idx_args: raw_idxs.to_vec(),
                        }));
                    }
                }
                riss.push(ris);
            }
            targets[cursor].mut_rec_info = riss;
            cursor += 1;
        }

        // Reject trivial 1-type non-nested inductives (those go through `D IN`).
        if n_primary == 1 && targets.len() == 1 {
            rollback(self);
            return false;
        }

        // Emit one `MutIndAuxEmit` per unique `ind_nm` in discovery order (matching `checkAuxSpecsMatch`).
        let mut aux_list: Vec<MutIndAuxEmit> = Vec::new();
        let mut aux_seen_ids: Vec<u32> = Vec::new();
        for t in &targets[n_primary..] {
            if !aux_seen_ids.contains(&t.ind_nm) {
                let Some(path) = self.name_canon.get(&t.ind_nm) else {
                    rollback(self);
                    return false;
                };
                let Some(aux_meta) = self.ind_env.get(path) else {
                    rollback(self);
                    return false;
                };
                aux_seen_ids.push(t.ind_nm);
                aux_list.push(MutIndAuxEmit {
                    ind_nm: aux_meta.ind_nm,
                    num_params: aux_meta.num_params,
                    num_indices: aux_meta.num_indices,
                    ctors: aux_meta.ctors.iter().map(|c| c.0).collect(),
                });
            }
        }
        // Respect CertCIQ2's `maxTargets := members.length + auxSpecs.length * 8 + 16`.
        if targets.len() > n_primary + aux_list.len() * 8 + 16 {
            rollback(self);
            return false;
        }

        // 4. Match CertCIQ2.lean's exact large-elim condition for D MI:
        //    since `(n_primary, total_targets) != (1, 1)`, elim_lv_count=1 iff `isPosP [] indLv0`.
        let (elim_lv_count, elim_lv_nm, rec_lparams, elim_level) =
            if self.level_is_pos_closed(ind_lv_0, 0) {
                let mut u_nm = self.intern_name_str(0, b"u_1");
                let mut suffix = 1u64;
                while lparams
                    .iter()
                    .any(|&p| p == u_nm || self.name_canon[&p] == self.name_canon[&u_nm])
                {
                    suffix += 1;
                    let s = format!("u_{suffix}");
                    u_nm = self.intern_name_str(0, s.as_bytes());
                }
                let mut rlp = Vec::with_capacity(1 + lparams.len());
                rlp.push(u_nm);
                rlp.extend_from_slice(lparams);
                let ml = self.mk_level(CLevel::Param(u_nm));
                (1u8, u_nm, rlp, ml)
            } else {
                (0u8, 0u32, lparams.to_vec(), self.zero_lvl)
            };

        // Pre-intern aux recursor names `<base_ind_nm>.rec_1..rec_k` and verify no collisions.
        let aux_count = targets.len() - n_primary;
        let mut all_rec_nms = Vec::with_capacity(targets.len());
        all_rec_nms.extend_from_slice(&primary_rec_nms);
        let base_ind_nm = primary_nms[0];
        for k in 1..=aux_count {
            let seg = format!("rec_{k}");
            let rnm = self.intern_name_str(base_ind_nm, seg.as_bytes());
            if self.lookup_env(rnm).is_some()
                || all_names.contains(&rnm)
                || all_rec_nms.contains(&rnm)
            {
                rollback(self);
                return false;
            }
            all_rec_nms.push(rnm);
        }

        // 5. Build shared motives & minors matching CertCIQ2.lean `expectedMutualRecType` verbatim.
        let total_motives = targets.len() as u32;
        let total_ctors: u32 = targets.iter().map(|t| t.ctors.len() as u32).sum();
        let mut motives = Vec::with_capacity(targets.len());
        for (s, tgt) in targets.iter().enumerate() {
            let s = s as u32;
            let m = tgt.num_indices;
            let mut index_tys_l = Vec::with_capacity(tgt.index_tys.len());
            for (k, &ix_ty) in tgt.index_tys.iter().enumerate() {
                index_tys_l.push(self.lift(ix_ty, s, k as u32));
            }
            let mut param_args = Vec::with_capacity(tgt.params.len());
            for &pa in &tgt.params {
                param_args.push(self.lift(pa, s + m, 0));
            }
            let idx_vars = self.param_vars_at(m, 0);
            let ind_c = self.mk_expr(CExpr::Const(tgt.ind_nm, tgt.ls.clone()));
            let major = self.mk_apps(ind_c, &param_args);
            let major = self.mk_apps(major, &idx_vars);
            let elim_sort = self.mk_expr(CExpr::Sort(elim_level));
            let tail = self.mk_expr(CExpr::Forall(major, elim_sort));
            motives.push(self.mk_pis(&index_tys_l, tail));
        }

        let mut minors = Vec::with_capacity(total_ctors as usize);
        let mut gci = 0u32;
        for (ti, tgt) in targets.iter().enumerate() {
            let ti = ti as u32;
            for (ci, c) in tgt.ctors.iter().enumerate() {
                let ris = &tgt.mut_rec_info[ci];
                let f = c.num_fields;
                let mut fields_l = Vec::with_capacity(c.fields.len());
                for (j, &a) in c.fields.iter().enumerate() {
                    fields_l.push(self.lift(a, total_motives + gci, j as u32));
                }
                let mut ihs = Vec::new();
                let mut ih_cnt = 0u32;
                for (j, ri_opt) in ris.iter().enumerate() {
                    let Some(ri) = ri_opt else {
                        continue;
                    };
                    let j = j as u32;
                    let r = ri.tele.len() as u32;
                    let mut bs_l = Vec::with_capacity(ri.tele.len());
                    for (q, &b) in ri.tele.iter().enumerate() {
                        let q = q as u32;
                        let b1 = self.lift(b, total_motives + gci, q + j);
                        bs_l.push(self.lift(b1, f - j + ih_cnt, q));
                    }
                    let mut ridxs_l = Vec::with_capacity(ri.idx_args.len());
                    for &rx in &ri.idx_args {
                        let rx1 = self.lift(rx, total_motives + gci, r + j);
                        ridxs_l.push(self.lift(rx1, f - j + ih_cnt, r));
                    }
                    let m_var = self.mk_expr(CExpr::BVar(
                        (total_motives - 1 - ri.target_idx as u32) + gci + f + ih_cnt + r,
                    ));
                    let a_var = self.mk_expr(CExpr::BVar(f - 1 - j + ih_cnt + r));
                    let rvars = self.param_vars_at(r, 0);
                    let a_app = self.mk_apps(a_var, &rvars);
                    let ih_ret = self.mk_apps(m_var, &ridxs_l);
                    let ih_ret = self.mk_expr(CExpr::App(ih_ret, a_app));
                    ihs.push(self.mk_pis(&bs_l, ih_ret));
                    ih_cnt += 1;
                }
                let nr = ih_cnt;
                let mut idx_args_l = Vec::with_capacity(c.idx_args.len());
                for &ix in &c.idx_args {
                    let x1 = self.lift(ix, total_motives + gci, f);
                    idx_args_l.push(self.lift(x1, nr, 0));
                }
                let mut param_args = Vec::with_capacity(tgt.params.len());
                for &pa in &tgt.params {
                    param_args.push(self.lift(pa, total_motives + gci + f + nr, 0));
                }
                let ctor_c = self.mk_expr(CExpr::Const(c.name, tgt.ls.clone()));
                let fvars = self.param_vars_at(f, nr);
                let ctor_app = self.mk_apps(ctor_c, &param_args);
                let ctor_app = self.mk_apps(ctor_app, &fvars);
                let mot_var = self.mk_expr(CExpr::BVar((total_motives - 1 - ti) + gci + f + nr));
                let minor_ret = self.mk_apps(mot_var, &idx_args_l);
                let minor_ret = self.mk_expr(CExpr::App(minor_ret, ctor_app));
                let mut all_binders = fields_l;
                all_binders.extend_from_slice(&ihs);
                minors.push(self.mk_pis(&all_binders, minor_ret));
                gci += 1;
            }
        }

        // Build exact `rec_ty` for ALL targets (primary + aux).
        let mut rec_tys = Vec::with_capacity(targets.len());
        for (ti, tgt) in targets.iter().enumerate() {
            let ti = ti as u32;
            let m = tgt.num_indices;
            let mut index_tys_l = Vec::with_capacity(tgt.index_tys.len());
            for (k, &ix_ty) in tgt.index_tys.iter().enumerate() {
                index_tys_l.push(self.lift(ix_ty, total_motives + total_ctors, k as u32));
            }
            let mut param_args = Vec::with_capacity(tgt.params.len());
            for &pa in &tgt.params {
                param_args.push(self.lift(pa, total_motives + total_ctors + m, 0));
            }
            let idx_vars0 = self.param_vars_at(m, 0);
            let ind_c = self.mk_expr(CExpr::Const(tgt.ind_nm, tgt.ls.clone()));
            let major_dom = self.mk_apps(ind_c, &param_args);
            let major_dom = self.mk_apps(major_dom, &idx_vars0);
            let idx_vars1 = self.param_vars_at(m, 1);
            let mot_var =
                self.mk_expr(CExpr::BVar((total_motives - 1 - ti) + total_ctors + m + 1));
            let b0 = self.mk_expr(CExpr::BVar(0));
            let final_ret = self.mk_apps(mot_var, &idx_vars1);
            let final_ret = self.mk_expr(CExpr::App(final_ret, b0));
            let t0 = self.mk_expr(CExpr::Forall(major_dom, final_ret));
            let t1 = self.mk_pis(&index_tys_l, t0);
            let t2 = self.mk_pis(&minors, t1);
            let t3 = self.mk_pis(&motives, t2);
            rec_tys.push(self.mk_pis(&param_tys_0, t3));
        }

        // 6. Build shared iota `RecRuleMeta` table matching `expectedMutualIotaRhs`.
        let rec_lp_levels: Vec<u32> = rec_lparams
            .iter()
            .map(|&p| self.mk_level(CLevel::Param(p)))
            .collect();
        let prefix_len = num_params + total_motives + total_ctors;
        let mut rules = Vec::with_capacity(total_ctors as usize);
        let mut gci_r = 0u32;
        for tgt in &targets {
            for (ci, c) in tgt.ctors.iter().enumerate() {
                let ris = &tgt.mut_rec_info[ci];
                let f = c.num_fields;
                let fvars = self.param_vars_at(f, 0);
                let mut ihs = Vec::new();
                for (j, ri_opt) in ris.iter().enumerate() {
                    let Some(ri) = ri_opt else {
                        continue;
                    };
                    let j = j as u32;
                    let r = ri.tele.len() as u32;
                    let mut bs_l = Vec::with_capacity(ri.tele.len());
                    for (q, &b) in ri.tele.iter().enumerate() {
                        let q = q as u32;
                        let b1 = self.lift(b, total_motives + total_ctors, q + j);
                        bs_l.push(self.lift(b1, f - j, q));
                    }
                    let mut rt_l = Vec::with_capacity(ri.idx_args.len());
                    for &rx in &ri.idx_args {
                        let x1 = self.lift(rx, total_motives + total_ctors, r + j);
                        rt_l.push(self.lift(x1, f - j, r));
                    }
                    let rec_prefix = self.param_vars_at(prefix_len, f + r);
                    let rvars = self.param_vars_at(r, 0);
                    let fld_var = self.mk_expr(CExpr::BVar(f - 1 - j + r));
                    let rec_major = self.mk_apps(fld_var, &rvars);
                    let tgt_rec_c =
                        self.mk_expr(CExpr::Const(all_rec_nms[ri.target_idx], rec_lp_levels.clone()));
                    let rec_call = self.mk_apps(tgt_rec_c, &rec_prefix);
                    let rec_call = self.mk_apps(rec_call, &rt_l);
                    let rec_call = self.mk_expr(CExpr::App(rec_call, rec_major));
                    ihs.push(self.mk_lams(&bs_l, rec_call));
                }
                let minor_var = self.mk_expr(CExpr::BVar((total_ctors - 1 - gci_r) + f));
                let mut body = self.mk_apps(minor_var, &fvars);
                body = self.mk_apps(body, &ihs);
                let total_lams = prefix_len + f;
                for _ in 0..total_lams {
                    body = self.mk_expr(CExpr::Lam(self.prop_expr, body));
                }
                rules.push(RecRuleMeta {
                    ctor_nm: c.name,
                    ctor_num_params: tgt.num_params,
                    rhs: body,
                    total_lams,
                });
                gci_r += 1;
            }
        }

        // 7. Register primary ctors, IndMeta, primary recursors, and aux recursors `rec_1..rec_k`.
        let mut emitted_types = Vec::with_capacity(n_primary);
        for (ti, &(ind_nm, ity, ty_s, ref idx_tys)) in parsed_types.iter().enumerate() {
            let ni = idx_tys.len() as u32;
            let rec_nm = primary_rec_nms[ti];
            let rec_ty = rec_tys[ti];
            let mut ind_ctors_short = Vec::with_capacity(ctor_emits_all[ti].len());
            for ce in &ctor_emits_all[ti] {
                self.insert_env(
                    ce.name,
                    EnvEntry {
                        lparams: lparams.to_vec(),
                        ty: ce.ty,
                        val: None,
                        reducible: false,
                    },
                );
                ind_ctors_short.push((ce.name, ce.ty, ce.num_fields));
            }
            self.insert_env(
                rec_nm,
                EnvEntry {
                    lparams: rec_lparams.clone(),
                    ty: rec_ty,
                    val: None,
                    reducible: false,
                },
            );
            self.ind_env.insert(
                ind_paths[ti].clone(),
                IndMeta {
                    ind_nm,
                    lparams: lparams.to_vec(),
                    num_params,
                    num_indices: ni,
                    ind_level: ind_lv_0,
                    index_tys: idx_tys.clone(),
                    aux_ready: true,
                    ctors: ind_ctors_short,
                    ctor_metas: targets[ti].ctors.clone(),
                },
            );
            let rec_path = self.name_canon[&rec_nm].clone();
            self.rec_env.insert(
                rec_path,
                RecMeta {
                    lparams: rec_lparams.clone(),
                    num_params,
                    num_motives: total_motives,
                    num_minors: total_ctors,
                    num_indices: ni,
                    rules: rules.clone(),
                },
            );
            emitted_types.push(MutIndTypeEmit {
                ind_nm,
                ty: ity,
                ty_s,
                num_indices: ni,
                ctors: ctor_emits_all[ti].clone(),
                rec_nm,
                rec_ty,
                elim_lv_count,
                elim_lv_nm,
            });
        }
        for ti in n_primary..targets.len() {
            let aux_rec_nm = all_rec_nms[ti];
            let aux_rec_ty = rec_tys[ti];
            self.insert_env(
                aux_rec_nm,
                EnvEntry {
                    lparams: rec_lparams.clone(),
                    ty: aux_rec_ty,
                    val: None,
                    reducible: false,
                },
            );
            let aux_rec_path = self.name_canon[&aux_rec_nm].clone();
            self.rec_env.insert(
                aux_rec_path,
                RecMeta {
                    lparams: rec_lparams.clone(),
                    num_params,
                    num_motives: total_motives,
                    num_minors: total_ctors,
                    num_indices: targets[ti].num_indices,
                    rules: rules.clone(),
                },
            );
        }

        self.decls.push(CDecl::MutNestInduct {
            num_params,
            is_unsafe: false,
            lparams: lparams.to_vec(),
            types: emitted_types,
            aux: aux_list,
        });
        true
    }

    fn write_hex(out: &mut String, bytes: &[u8]) {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        for &b in bytes {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0xf) as usize] as char);
        }
    }

    fn write_u32_slice(out: &mut String, xs: &[u32]) {
        let _ = write!(out, " {}", xs.len());
        for &x in xs {
            let _ = write!(out, " {x}");
        }
    }

    /// Drop unreachable `CStep`/`CEq` nodes while preserving ascending DAG index order.
    fn compact_reachable(&mut self) {
        let mut live_s = vec![false; self.steps.len()];
        let mut live_e = vec![false; self.eqs.len()];
        let mut stack_s: Vec<u32> = Vec::new();
        let mut stack_e: Vec<u32> = Vec::new();
        for d in &self.decls {
            match d {
                CDecl::Axiom { ty_s, .. } => stack_s.push(*ty_s),
                CDecl::Def { ty_s, val_s, val_eq, .. }
                | CDecl::Thm { ty_s, val_s, val_eq, .. }
                | CDecl::Opaque { ty_s, val_s, val_eq, .. } => {
                    stack_s.push(*ty_s);
                    stack_s.push(*val_s);
                    stack_e.push(*val_eq);
                }
                CDecl::Induct { ty_s, ctors, .. } => {
                    stack_s.push(*ty_s);
                    for c in ctors {
                        stack_s.push(c.ty_s);
                    }
                }
                CDecl::MutNestInduct { types, .. } => {
                    for t in types {
                        stack_s.push(t.ty_s);
                        for c in &t.ctors {
                            stack_s.push(c.ty_s);
                        }
                    }
                }
                CDecl::Quot { .. } | CDecl::Prim { .. } => {}
            }
        }
        while !stack_s.is_empty() || !stack_e.is_empty() {
            if let Some(si) = stack_s.pop() {
                let idx = si as usize;
                if live_s[idx] {
                    continue;
                }
                live_s[idx] = true;
                match self.steps[idx] {
                    CStep::App(f, a, eq) => {
                        stack_s.push(f);
                        stack_s.push(a);
                        stack_e.push(eq);
                    }
                    CStep::Lam(_, ds, bs) | CStep::Pi(_, ds, bs) => {
                        stack_s.push(ds);
                        stack_s.push(bs);
                    }
                    CStep::Let(_, _, ts, vs, veq, bs) => {
                        stack_s.push(ts);
                        stack_s.push(vs);
                        stack_e.push(veq);
                        stack_s.push(bs);
                    }
                    CStep::Conv(inner, eq) => {
                        stack_s.push(inner);
                        stack_e.push(eq);
                    }
                    CStep::Proj {
                        struct_s,
                        struct_ty_eq,
                        field_sort_s,
                        ..
                    } => {
                        stack_s.push(struct_s);
                        stack_e.push(struct_ty_eq);
                        stack_s.push(field_sort_s);
                    }
                    CStep::BVar(..)
                    | CStep::Sort(..)
                    | CStep::Const(..)
                    | CStep::LitNat(..)
                    | CStep::LitStr(..)
                    | CStep::Prim(..) => {}
                }
            } else if let Some(ei) = stack_e.pop() {
                let idx = ei as usize;
                if live_e[idx] {
                    continue;
                }
                live_e[idx] = true;
                match self.eqs[idx] {
                    CEq::Symm(x) => stack_e.push(x),
                    CEq::Trans(a, b) | CEq::CongApp(a, b) | CEq::CongLam(a, b) | CEq::CongPi(a, b) => {
                        stack_e.push(a);
                        stack_e.push(b);
                    }
                    CEq::CongLet(a, b, c) => {
                        stack_e.push(a);
                        stack_e.push(b);
                        stack_e.push(c);
                    }
                    CEq::EtaLeft(_, _, beq) | CEq::EtaRight(_, _, _, beq) => stack_e.push(beq),
                    CEq::CongProj { seq, .. } => stack_e.push(seq),
                    CEq::ProofIrrel(d1, d2, ty_eq, sort0) => {
                        stack_s.push(d1);
                        stack_s.push(d2);
                        stack_e.push(ty_eq);
                        stack_s.push(sort0);
                    }
                    CEq::Refl(..)
                    | CEq::SortLvl(..)
                    | CEq::ConstLvl(..)
                    | CEq::Beta(..)
                    | CEq::Zeta(..)
                    | CEq::DeltaLocal(..)
                    | CEq::DeltaConst(..)
                    | CEq::Iota { .. }
                    | CEq::QuotRed { .. }
                    | CEq::ProjRed { .. }
                    | CEq::LitNatStep(..)
                    | CEq::LitNatOp { .. }
                    | CEq::LitStrStep(..)
                    | CEq::Prim(..) => {}
                }
            }
        }
        let mut s_map = vec![u32::MAX; self.steps.len()];
        let mut sn = 0u32;
        for (i, &keep) in live_s.iter().enumerate() {
            if keep {
                s_map[i] = sn;
                sn += 1;
            }
        }
        let mut e_map = vec![u32::MAX; self.eqs.len()];
        let mut en = 0u32;
        for (i, &keep) in live_e.iter().enumerate() {
            if keep {
                e_map[i] = en;
                en += 1;
            }
        }
        let mut new_steps = Vec::with_capacity(sn as usize);
        let mut new_eqs = Vec::with_capacity(en as usize);
        let mut prim = self
            .decls
            .iter()
            .filter(|d| matches!(d, CDecl::Prim { .. }))
            .count();
        for (i, mut s) in std::mem::take(&mut self.steps).into_iter().enumerate() {
            if !live_s[i] {
                continue;
            }
            if matches!(s, CStep::Prim(..)) {
                prim += 1;
            }
            match &mut s {
                CStep::App(f, a, eq) => {
                    *f = s_map[*f as usize];
                    *a = s_map[*a as usize];
                    *eq = e_map[*eq as usize];
                }
                CStep::Lam(_, ds, bs) | CStep::Pi(_, ds, bs) => {
                    *ds = s_map[*ds as usize];
                    *bs = s_map[*bs as usize];
                }
                CStep::Let(_, _, ts, vs, veq, bs) => {
                    *ts = s_map[*ts as usize];
                    *vs = s_map[*vs as usize];
                    *veq = e_map[*veq as usize];
                    *bs = s_map[*bs as usize];
                }
                CStep::Conv(inner, eq) => {
                    *inner = s_map[*inner as usize];
                    *eq = e_map[*eq as usize];
                }
                CStep::Proj {
                    struct_s,
                    struct_ty_eq,
                    field_sort_s,
                    ..
                } => {
                    *struct_s = s_map[*struct_s as usize];
                    *struct_ty_eq = e_map[*struct_ty_eq as usize];
                    *field_sort_s = s_map[*field_sort_s as usize];
                }
                _ => {}
            }
            new_steps.push(s);
        }
        for (i, mut q) in std::mem::take(&mut self.eqs).into_iter().enumerate() {
            if !live_e[i] {
                continue;
            }
            if matches!(q, CEq::Prim(..)) {
                prim += 1;
            }
            match &mut q {
                CEq::Symm(x) => *x = e_map[*x as usize],
                CEq::Trans(a, b) | CEq::CongApp(a, b) | CEq::CongLam(a, b) | CEq::CongPi(a, b) => {
                    *a = e_map[*a as usize];
                    *b = e_map[*b as usize];
                }
                CEq::CongLet(a, b, c) => {
                    *a = e_map[*a as usize];
                    *b = e_map[*b as usize];
                    *c = e_map[*c as usize];
                }
                CEq::EtaLeft(_, _, beq) | CEq::EtaRight(_, _, _, beq) => {
                    *beq = e_map[*beq as usize];
                }
                CEq::CongProj { seq, .. } => *seq = e_map[*seq as usize],
                CEq::ProofIrrel(d1, d2, ty_eq, sort0) => {
                    *d1 = s_map[*d1 as usize];
                    *d2 = s_map[*d2 as usize];
                    *ty_eq = e_map[*ty_eq as usize];
                    *sort0 = s_map[*sort0 as usize];
                }
                _ => {}
            }
            new_eqs.push(q);
        }
        for d in &mut self.decls {
            match d {
                CDecl::Axiom { ty_s, .. } => *ty_s = s_map[*ty_s as usize],
                CDecl::Def { ty_s, val_s, val_eq, .. }
                | CDecl::Thm { ty_s, val_s, val_eq, .. }
                | CDecl::Opaque { ty_s, val_s, val_eq, .. } => {
                    *ty_s = s_map[*ty_s as usize];
                    *val_s = s_map[*val_s as usize];
                    *val_eq = e_map[*val_eq as usize];
                }
                CDecl::Induct { ty_s, ctors, .. } => {
                    *ty_s = s_map[*ty_s as usize];
                    for c in ctors {
                        c.ty_s = s_map[c.ty_s as usize];
                    }
                }
                CDecl::MutNestInduct { types, .. } => {
                    for t in types {
                        t.ty_s = s_map[t.ty_s as usize];
                        for c in &mut t.ctors {
                            c.ty_s = s_map[c.ty_s as usize];
                        }
                    }
                }
                CDecl::Quot { .. } | CDecl::Prim { .. } => {}
            }
        }
        self.steps = new_steps;
        self.eqs = new_eqs;

        // Compact unreachable `CExpr` nodes in ascending DAG order.
        let mut live_x = vec![false; self.exprs.len()];
        let mut stack_x: Vec<u32> = Vec::new();
        let mark_x = |id: u32, live: &mut [bool], st: &mut Vec<u32>| {
            let idx = id as usize;
            if idx < live.len() && !live[idx] {
                live[idx] = true;
                st.push(id);
            }
        };
        for d in &self.decls {
            match d {
                CDecl::Axiom { ty, .. } | CDecl::Prim { ty, .. } => {
                    mark_x(*ty, &mut live_x, &mut stack_x);
                }
                CDecl::Def { ty, val, .. }
                | CDecl::Thm { ty, val, .. }
                | CDecl::Opaque { ty, val, .. } => {
                    mark_x(*ty, &mut live_x, &mut stack_x);
                    mark_x(*val, &mut live_x, &mut stack_x);
                }
                CDecl::Induct { ty, ctors, rec_ty, .. } => {
                    mark_x(*ty, &mut live_x, &mut stack_x);
                    for c in ctors {
                        mark_x(c.ty, &mut live_x, &mut stack_x);
                    }
                    mark_x(*rec_ty, &mut live_x, &mut stack_x);
                }
                CDecl::MutNestInduct { types, .. } => {
                    for t in types {
                        mark_x(t.ty, &mut live_x, &mut stack_x);
                        for c in &t.ctors {
                            mark_x(c.ty, &mut live_x, &mut stack_x);
                        }
                        mark_x(t.rec_ty, &mut live_x, &mut stack_x);
                    }
                }
                CDecl::Quot { .. } => {}
            }
        }
        for s in &self.steps {
            match *s {
                CStep::BVar(_, ty) => mark_x(ty, &mut live_x, &mut stack_x),
                CStep::Lam(d, _, _) | CStep::Pi(d, _, _) => mark_x(d, &mut live_x, &mut stack_x),
                CStep::Let(te, ve, _, _, _, _) => {
                    mark_x(te, &mut live_x, &mut stack_x);
                    mark_x(ve, &mut live_x, &mut stack_x);
                }
                CStep::LitNat(ex, _) | CStep::LitStr(ex, _) => {
                    mark_x(ex, &mut live_x, &mut stack_x);
                }
                CStep::Prim(_, ex, ty) => {
                    mark_x(ex, &mut live_x, &mut stack_x);
                    mark_x(ty, &mut live_x, &mut stack_x);
                }
                CStep::Sort(..) | CStep::Const(..) | CStep::App(..) | CStep::Conv(..) | CStep::Proj { .. } => {}
            }
        }
        for q in &self.eqs {
            match q {
                CEq::Refl(e) | CEq::LitNatStep(e) | CEq::LitStrStep(e, _) => {
                    mark_x(*e, &mut live_x, &mut stack_x);
                }
                CEq::Beta(d, b, a) | CEq::Zeta(d, b, a) => {
                    mark_x(*d, &mut live_x, &mut stack_x);
                    mark_x(*b, &mut live_x, &mut stack_x);
                    mark_x(*a, &mut live_x, &mut stack_x);
                }
                CEq::EtaLeft(f, d, _) => {
                    mark_x(*f, &mut live_x, &mut stack_x);
                    mark_x(*d, &mut live_x, &mut stack_x);
                }
                CEq::EtaRight(d, b, f, _) => {
                    mark_x(*d, &mut live_x, &mut stack_x);
                    mark_x(*b, &mut live_x, &mut stack_x);
                    mark_x(*f, &mut live_x, &mut stack_x);
                }
                CEq::Iota { args, .. } | CEq::ProjRed { args, .. } => {
                    for &a in args {
                        mark_x(a, &mut live_x, &mut stack_x);
                    }
                }
                CEq::QuotRed {
                    alpha,
                    rel,
                    beta,
                    f,
                    h,
                    a_val,
                    ..
                } => {
                    for &a in &[*alpha, *rel, *beta, *f, *h, *a_val] {
                        mark_x(a, &mut live_x, &mut stack_x);
                    }
                }
                CEq::LitNatOp { a_ex, b_ex, res_ex, .. } => {
                    mark_x(*a_ex, &mut live_x, &mut stack_x);
                    mark_x(*b_ex, &mut live_x, &mut stack_x);
                    mark_x(*res_ex, &mut live_x, &mut stack_x);
                }
                CEq::Prim(_, l, r) => {
                    mark_x(*l, &mut live_x, &mut stack_x);
                    mark_x(*r, &mut live_x, &mut stack_x);
                }
                _ => {}
            }
        }
        while let Some(xi) = stack_x.pop() {
            match self.exprs[xi as usize] {
                CExpr::App(f, a) | CExpr::Lam(f, a) | CExpr::Forall(f, a) => {
                    mark_x(f, &mut live_x, &mut stack_x);
                    mark_x(a, &mut live_x, &mut stack_x);
                }
                CExpr::Let(t, v, b) => {
                    mark_x(t, &mut live_x, &mut stack_x);
                    mark_x(v, &mut live_x, &mut stack_x);
                    mark_x(b, &mut live_x, &mut stack_x);
                }
                CExpr::Proj(_, _, s) => mark_x(s, &mut live_x, &mut stack_x),
                _ => {}
            }
        }
        let mut x_map = vec![u32::MAX; self.exprs.len()];
        let mut xn = 0u32;
        for (i, &keep) in live_x.iter().enumerate() {
            if keep {
                x_map[i] = xn;
                xn += 1;
            }
        }
        let mut new_exprs = Vec::with_capacity(xn as usize);
        for (i, mut ex) in std::mem::take(&mut self.exprs).into_iter().enumerate() {
            if !live_x[i] {
                continue;
            }
            match &mut ex {
                CExpr::App(f, a) | CExpr::Lam(f, a) | CExpr::Forall(f, a) => {
                    *f = x_map[*f as usize];
                    *a = x_map[*a as usize];
                }
                CExpr::Let(t, v, b) => {
                    *t = x_map[*t as usize];
                    *v = x_map[*v as usize];
                    *b = x_map[*b as usize];
                }
                CExpr::Proj(_, _, s) => *s = x_map[*s as usize],
                _ => {}
            }
            new_exprs.push(ex);
        }
        for s in &mut self.steps {
            match s {
                CStep::BVar(_, ty) => *ty = x_map[*ty as usize],
                CStep::Lam(d, _, _) | CStep::Pi(d, _, _) => *d = x_map[*d as usize],
                CStep::Let(te, ve, _, _, _, _) => {
                    *te = x_map[*te as usize];
                    *ve = x_map[*ve as usize];
                }
                CStep::LitNat(ex, _) | CStep::LitStr(ex, _) => *ex = x_map[*ex as usize],
                CStep::Prim(_, ex, ty) => {
                    *ex = x_map[*ex as usize];
                    *ty = x_map[*ty as usize];
                }
                _ => {}
            }
        }
        for q in &mut self.eqs {
            match q {
                CEq::Refl(e) | CEq::LitNatStep(e) | CEq::LitStrStep(e, _) => {
                    *e = x_map[*e as usize];
                }
                CEq::Beta(d, b, a) | CEq::Zeta(d, b, a) => {
                    *d = x_map[*d as usize];
                    *b = x_map[*b as usize];
                    *a = x_map[*a as usize];
                }
                CEq::EtaLeft(f, d, _) => {
                    *f = x_map[*f as usize];
                    *d = x_map[*d as usize];
                }
                CEq::EtaRight(d, b, f, _) => {
                    *d = x_map[*d as usize];
                    *b = x_map[*b as usize];
                    *f = x_map[*f as usize];
                }
                CEq::Iota { args, .. } | CEq::ProjRed { args, .. } => {
                    for a in args {
                        *a = x_map[*a as usize];
                    }
                }
                CEq::QuotRed {
                    alpha,
                    rel,
                    beta,
                    f,
                    h,
                    a_val,
                    ..
                } => {
                    *alpha = x_map[*alpha as usize];
                    *rel = x_map[*rel as usize];
                    *beta = x_map[*beta as usize];
                    *f = x_map[*f as usize];
                    *h = x_map[*h as usize];
                    *a_val = x_map[*a_val as usize];
                }
                CEq::LitNatOp { a_ex, b_ex, res_ex, .. } => {
                    *a_ex = x_map[*a_ex as usize];
                    *b_ex = x_map[*b_ex as usize];
                    *res_ex = x_map[*res_ex as usize];
                }
                CEq::Prim(_, l, r) => {
                    *l = x_map[*l as usize];
                    *r = x_map[*r as usize];
                }
                _ => {}
            }
        }
        for d in &mut self.decls {
            match d {
                CDecl::Axiom { ty, .. } | CDecl::Prim { ty, .. } => *ty = x_map[*ty as usize],
                CDecl::Def { ty, val, .. }
                | CDecl::Thm { ty, val, .. }
                | CDecl::Opaque { ty, val, .. } => {
                    *ty = x_map[*ty as usize];
                    *val = x_map[*val as usize];
                }
                CDecl::Induct { ty, ctors, rec_ty, .. } => {
                    *ty = x_map[*ty as usize];
                    for c in ctors {
                        c.ty = x_map[c.ty as usize];
                    }
                    *rec_ty = x_map[*rec_ty as usize];
                }
                CDecl::MutNestInduct { types, .. } => {
                    for t in types {
                        t.ty = x_map[t.ty as usize];
                        for c in &mut t.ctors {
                            c.ty = x_map[c.ty as usize];
                        }
                        t.rec_ty = x_map[t.rec_ty as usize];
                    }
                }
                CDecl::Quot { .. } => {}
            }
        }
        self.exprs = new_exprs;
        self.expr_intern.clear();
        self.expr_loose_cache.clear();
        self.step_intern.clear();
        self.eq_intern.clear();
        self.whnf_memo.clear();
        self.whnf_memo_log.clear();
        self.n_prim = prim;
    }

    fn format(&self, ir_sha256: Option<&str>) -> (String, CertStats) {
        let total_lines = 1
            + self.names.len()
            + self.levels.len()
            + self.exprs.len()
            + self.steps.len()
            + self.eqs.len()
            + self.decls.len()
            + 1;
        let mut out = String::with_capacity(total_lines * 24);
        let compat = if self.compat_lean4 { "lean4" } else { "v1" };
        let sha = ir_sha256.unwrap_or("none");
        let n_ciq = self
            .decls
            .iter()
            .filter(|d| matches!(d, CDecl::Induct { .. } | CDecl::Quot { .. }))
            .count()
            + self
                .steps
                .iter()
                .filter(|s| matches!(s, CStep::Proj { .. }))
                .count()
            + self
                .eqs
                .iter()
                .filter(|q| {
                    matches!(
                        q,
                        CEq::Iota { .. }
                            | CEq::QuotRed { .. }
                            | CEq::ProjRed { .. }
                            | CEq::CongProj { .. }
                    )
                })
                .count();
        let n_lit = self
            .steps
            .iter()
            .filter(|s| matches!(s, CStep::LitNat(..) | CStep::LitStr(..)))
            .count()
            + self
                .eqs
                .iter()
                .filter(|q| {
                    matches!(
                        q,
                        CEq::LitNatStep(..) | CEq::LitNatOp { .. } | CEq::LitStrStep(..)
                    )
                })
                .count();
        let n_mn_ind = self
            .decls
            .iter()
            .filter(|d| matches!(d, CDecl::MutNestInduct { .. }))
            .count();
        if self.v3 {
            let _ = writeln!(
                out,
                "LAMBCERT3 {sha} {compat} {} {} {} {} {} {} {} {} {} {}",
                self.names.len(),
                self.levels.len(),
                self.exprs.len(),
                self.decls.len(),
                self.steps.len(),
                self.eqs.len(),
                self.n_prim,
                n_ciq,
                n_lit,
                n_mn_ind
            );
        } else if self.v2 {
            let _ = writeln!(
                out,
                "LAMBCERT2 {sha} {compat} {} {} {} {} {} {} {} {}",
                self.names.len(),
                self.levels.len(),
                self.exprs.len(),
                self.decls.len(),
                self.steps.len(),
                self.eqs.len(),
                self.n_prim,
                n_ciq
            );
        } else {
            let _ = writeln!(
                out,
                "LAMBCERT1 {sha} {compat} {} {} {} {} {} {} {}",
                self.names.len(),
                self.levels.len(),
                self.exprs.len(),
                self.decls.len(),
                self.steps.len(),
                self.eqs.len(),
                self.n_prim
            );
        }
        for n in &self.names {
            match n {
                CName::Anon => out.push_str("NM A\n"),
                CName::Str(p, s) => {
                    let _ = write!(out, "NM S {p} ");
                    Self::write_hex(&mut out, s);
                    out.push('\n');
                }
                CName::Num(p, k) => {
                    let _ = writeln!(out, "NM N {p} {k}");
                }
            }
        }
        for l in &self.levels {
            match *l {
                CLevel::Zero => out.push_str("LV Z\n"),
                CLevel::Succ(a) => {
                    let _ = writeln!(out, "LV S {a}");
                }
                CLevel::Max(a, b) => {
                    let _ = writeln!(out, "LV M {a} {b}");
                }
                CLevel::IMax(a, b) => {
                    let _ = writeln!(out, "LV I {a} {b}");
                }
                CLevel::Param(p) => {
                    let _ = writeln!(out, "LV P {p}");
                }
            }
        }
        for e in &self.exprs {
            match e {
                CExpr::BVar(i) => {
                    let _ = writeln!(out, "EX B {i}");
                }
                CExpr::Sort(l) => {
                    let _ = writeln!(out, "EX T {l}");
                }
                CExpr::Const(nm, ls) => {
                    let _ = write!(out, "EX C {nm}");
                    Self::write_u32_slice(&mut out, ls);
                    out.push('\n');
                }
                CExpr::App(f, a) => {
                    let _ = writeln!(out, "EX A {f} {a}");
                }
                CExpr::Lam(ty, body) => {
                    let _ = writeln!(out, "EX L {ty} {body}");
                }
                CExpr::Forall(ty, body) => {
                    let _ = writeln!(out, "EX F {ty} {body}");
                }
                CExpr::Let(ty, val, body) => {
                    let _ = writeln!(out, "EX E {ty} {val} {body}");
                }
                CExpr::Proj(ind, fidx, s) => {
                    let _ = writeln!(out, "EX J {ind} {fidx} {s}");
                }
                CExpr::LitNat(bytes) => {
                    let _ = writeln!(out, "EX N {}", String::from_utf8_lossy(bytes));
                }
                CExpr::LitStr(bytes) => {
                    out.push_str("EX X ");
                    Self::write_hex(&mut out, bytes);
                    out.push('\n');
                }
            }
        }
        for s in &self.steps {
            match s {
                CStep::BVar(v, ty) => {
                    let _ = writeln!(out, "ST BV {v} {ty}");
                }
                CStep::Sort(l) => {
                    let _ = writeln!(out, "ST SO {l}");
                }
                CStep::Const(nm, ls) => {
                    let _ = write!(out, "ST CN {nm}");
                    Self::write_u32_slice(&mut out, ls);
                    out.push('\n');
                }
                CStep::App(f, a, eq) => {
                    let _ = writeln!(out, "ST AP {f} {a} {eq}");
                }
                CStep::Lam(d, ds, bs) => {
                    let _ = writeln!(out, "ST LM {d} {ds} {bs}");
                }
                CStep::Pi(d, ds, cs) => {
                    let _ = writeln!(out, "ST PI {d} {ds} {cs}");
                }
                CStep::Let(te, ve, ts, vs, veq, bs) => {
                    let _ = writeln!(out, "ST LT {te} {ve} {ts} {vs} {veq} {bs}");
                }
                CStep::Conv(inner, eq) => {
                    let _ = writeln!(out, "ST CV {inner} {eq}");
                }
                CStep::Proj {
                    ind_nm,
                    fld,
                    struct_s,
                    struct_ty_eq,
                    field_sort_s,
                } => {
                    let _ = writeln!(
                        out,
                        "ST PJ {ind_nm} {fld} {struct_s} {struct_ty_eq} {field_sort_s}"
                    );
                }
                CStep::LitNat(n_ex, nat_nm) => {
                    let _ = writeln!(out, "ST LN {n_ex} {nat_nm}");
                }
                CStep::LitStr(s_ex, str_nm) => {
                    let _ = writeln!(out, "ST LS {s_ex} {str_nm}");
                }
                CStep::Prim(kind, expr, ty) => {
                    let _ = writeln!(out, "ST PR {kind} {expr} {ty}");
                }
            }
        }
        for q in &self.eqs {
            match q {
                CEq::Refl(e) => {
                    let _ = writeln!(out, "EQ RF {e}");
                }
                CEq::Symm(x) => {
                    let _ = writeln!(out, "EQ SY {x}");
                }
                CEq::Trans(a, b) => {
                    let _ = writeln!(out, "EQ TR {a} {b}");
                }
                CEq::SortLvl(l1, l2) => {
                    let _ = writeln!(out, "EQ SL {l1} {l2}");
                }
                CEq::ConstLvl(nm, ls1, ls2) => {
                    let _ = write!(out, "EQ CL {nm} {}", ls1.len());
                    for &l in ls1 {
                        let _ = write!(out, " {l}");
                    }
                    for &l in ls2 {
                        let _ = write!(out, " {l}");
                    }
                    out.push('\n');
                }
                CEq::Beta(d, b, a) => {
                    let _ = writeln!(out, "EQ BT {d} {b} {a}");
                }
                CEq::Zeta(t, v, b) => {
                    let _ = writeln!(out, "EQ ZT {t} {v} {b}");
                }
                CEq::DeltaLocal(v) => {
                    let _ = writeln!(out, "EQ DL {v}");
                }
                CEq::DeltaConst(nm, ls) => {
                    let _ = write!(out, "EQ DC {nm}");
                    Self::write_u32_slice(&mut out, ls);
                    out.push('\n');
                }
                CEq::EtaLeft(f, d, beq) => {
                    let _ = writeln!(out, "EQ EL {f} {d} {beq}");
                }
                CEq::EtaRight(d, b, f, beq) => {
                    let _ = writeln!(out, "EQ ER {d} {b} {f} {beq}");
                }
                CEq::CongApp(fe, ae) => {
                    let _ = writeln!(out, "EQ CA {fe} {ae}");
                }
                CEq::CongLam(de, be) => {
                    let _ = writeln!(out, "EQ CLM {de} {be}");
                }
                CEq::CongPi(de, ce) => {
                    let _ = writeln!(out, "EQ CPI {de} {ce}");
                }
                CEq::CongLet(te, ve, be) => {
                    let _ = writeln!(out, "EQ CLT {te} {ve} {be}");
                }
                CEq::ProofIrrel(d1, d2, ty_eq, sort0) => {
                    let _ = writeln!(out, "EQ PF {d1} {d2} {ty_eq} {sort0}");
                }
                CEq::Iota { rec_nm, ls, args } => {
                    let _ = write!(out, "EQ IO {rec_nm}");
                    Self::write_u32_slice(&mut out, ls);
                    Self::write_u32_slice(&mut out, args);
                    out.push('\n');
                }
                CEq::QuotRed {
                    quot_lift_nm,
                    l_u,
                    l_v,
                    alpha,
                    rel,
                    beta,
                    f,
                    h,
                    a_val,
                } => {
                    let _ = writeln!(
                        out,
                        "EQ QR {quot_lift_nm} {l_u} {l_v} {alpha} {rel} {beta} {f} {h} {a_val}"
                    );
                }
                CEq::ProjRed {
                    ind_nm,
                    fld,
                    ctor_nm,
                    ls,
                    args,
                } => {
                    let _ = write!(out, "EQ PRJ {ind_nm} {fld} {ctor_nm}");
                    Self::write_u32_slice(&mut out, ls);
                    Self::write_u32_slice(&mut out, args);
                    out.push('\n');
                }
                CEq::CongProj { ind_nm, fld, seq } => {
                    let _ = writeln!(out, "EQ CPJ {ind_nm} {fld} {seq}");
                }
                CEq::LitNatStep(n_ex) => {
                    let _ = writeln!(out, "EQ LN {n_ex}");
                }
                CEq::LitNatOp {
                    op,
                    op_nm,
                    a_ex,
                    b_ex,
                    res_ex,
                } => {
                    let _ = writeln!(out, "EQ LO {op} {op_nm} {a_ex} {b_ex} {res_ex}");
                }
                CEq::LitStrStep(s_ex, of_list_nm) => {
                    let _ = writeln!(out, "EQ LS {s_ex} {of_list_nm}");
                }
                CEq::Prim(kind, l, r) => {
                    let _ = writeln!(out, "EQ PR {kind} {l} {r}");
                }
            }
        }
        for d in &self.decls {
            match d {
                CDecl::Axiom {
                    name,
                    ty,
                    ty_s,
                    lparams,
                } => {
                    let _ = write!(out, "D AX {name} {ty} {ty_s}");
                    Self::write_u32_slice(&mut out, lparams);
                    out.push('\n');
                }
                CDecl::Def {
                    name,
                    ty,
                    val,
                    ty_s,
                    val_s,
                    val_eq,
                    safe,
                    lparams,
                } => {
                    let _ = write!(
                        out,
                        "D DF {name} {ty} {val} {ty_s} {val_s} {val_eq} {}",
                        u8::from(*safe)
                    );
                    Self::write_u32_slice(&mut out, lparams);
                    out.push('\n');
                }
                CDecl::Thm {
                    name,
                    ty,
                    val,
                    ty_s,
                    val_s,
                    val_eq,
                    lparams,
                } => {
                    let _ = write!(out, "D TH {name} {ty} {val} {ty_s} {val_s} {val_eq}");
                    Self::write_u32_slice(&mut out, lparams);
                    out.push('\n');
                }
                CDecl::Opaque {
                    name,
                    ty,
                    val,
                    ty_s,
                    val_s,
                    val_eq,
                    lparams,
                } => {
                    let _ = write!(out, "D OP {name} {ty} {val} {ty_s} {val_s} {val_eq}");
                    Self::write_u32_slice(&mut out, lparams);
                    out.push('\n');
                }
                CDecl::Induct {
                    ind_nm,
                    ty,
                    ty_s,
                    num_params,
                    num_indices,
                    is_unsafe,
                    lparams,
                    ctors,
                    rec_nm,
                    rec_ty,
                    elim_lv_count,
                    elim_lv_nm,
                } => {
                    let _ = write!(
                        out,
                        "D IN {ind_nm} {ty} {ty_s} {num_params} {num_indices} {}",
                        u8::from(*is_unsafe)
                    );
                    Self::write_u32_slice(&mut out, lparams);
                    let _ = write!(out, " {}", ctors.len());
                    for c in ctors {
                        let _ = write!(out, " {} {} {} {}", c.name, c.ty, c.ty_s, c.num_fields);
                    }
                    let _ = writeln!(out, " {rec_nm} {rec_ty} {elim_lv_count} {elim_lv_nm}");
                }
                CDecl::Quot {
                    quot_nm,
                    mk_nm,
                    lift_nm,
                    ind_nm,
                    eq_nm,
                } => {
                    let _ = writeln!(out, "D QT {quot_nm} {mk_nm} {lift_nm} {ind_nm} {eq_nm}");
                }
                CDecl::MutNestInduct {
                    num_params,
                    is_unsafe,
                    lparams,
                    types,
                    aux,
                } => {
                    let _ = write!(out, "D MI {num_params} {}", u8::from(*is_unsafe));
                    Self::write_u32_slice(&mut out, lparams);
                    let _ = write!(out, " {}", types.len());
                    for t in types {
                        let _ = write!(
                            out,
                            " {} {} {} {} {}",
                            t.ind_nm,
                            t.ty,
                            t.ty_s,
                            t.num_indices,
                            t.ctors.len()
                        );
                        for c in &t.ctors {
                            let _ = write!(out, " {} {} {} {}", c.name, c.ty, c.ty_s, c.num_fields);
                        }
                        let _ = write!(
                            out,
                            " {} {} {} {}",
                            t.rec_nm, t.rec_ty, t.elim_lv_count, t.elim_lv_nm
                        );
                    }
                    let _ = write!(out, " {}", aux.len());
                    for a in aux {
                        let _ = write!(
                            out,
                            " {} {} {} {}",
                            a.ind_nm,
                            a.num_params,
                            a.num_indices,
                            a.ctors.len()
                        );
                        for &cnm in &a.ctors {
                            let _ = write!(out, " {cnm}");
                        }
                    }
                    out.push('\n');
                }
                CDecl::Prim {
                    kind,
                    name,
                    ty,
                    lparams,
                } => {
                    let _ = write!(out, "D PR {kind} {name} {ty}");
                    Self::write_u32_slice(&mut out, lparams);
                    out.push('\n');
                }
            }
        }
        let _ = writeln!(out, "END {total_lines}");
        let stats = CertStats {
            names: self.names.len(),
            levels: self.levels.len(),
            exprs: self.exprs.len(),
            decls: self.decls.len(),
            steps: self.steps.len(),
            eqs: self.eqs.len(),
            prim: self.n_prim,
            ciq: n_ciq,
            lit: n_lit,
            mn_ind: n_mn_ind,
            has_prim_expr: self.has_prim_expr,
            lines: total_lines,
        };
        (out, stats)
    }
}

const DEC_BASE: u64 = 1_000_000_000;

fn dec_to_limbs(digits: &[u8]) -> Option<Vec<u32>> {
    if digits.is_empty() || digits.len() > MAX_NAT_LIT_DIGITS {
        return None;
    }
    let mut limbs = Vec::new();
    let mut end = digits.len();
    while end > 0 {
        let start = end.saturating_sub(9);
        let mut v = 0u32;
        for &b in &digits[start..end] {
            if !b.is_ascii_digit() {
                return None;
            }
            v = v * 10 + u32::from(b - b'0');
        }
        limbs.push(v);
        end = start;
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    Some(limbs)
}

fn limbs_to_dec(limbs: &[u32]) -> Vec<u8> {
    if limbs.is_empty() {
        return b"0".to_vec();
    }
    let mut s = String::with_capacity(limbs.len() * 9);
    let _ = write!(s, "{}", limbs[limbs.len() - 1]);
    for &c in limbs.iter().rev().skip(1) {
        let _ = write!(s, "{c:09}");
    }
    s.into_bytes()
}

fn limbs_cmp(a: &[u32], b: &[u32]) -> std::cmp::Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
        if x != y {
            return x.cmp(&y);
        }
    }
    std::cmp::Ordering::Equal
}

fn limbs_add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut carry = 0u64;
    for i in 0..n {
        let sum = carry + u64::from(*a.get(i).unwrap_or(&0)) + u64::from(*b.get(i).unwrap_or(&0));
        if sum >= DEC_BASE {
            out.push((sum - DEC_BASE) as u32);
            carry = 1;
        } else {
            out.push(sum as u32);
            carry = 0;
        }
    }
    if carry > 0 {
        out.push(carry as u32);
    }
    out
}

fn limbs_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    if limbs_cmp(a, b) != std::cmp::Ordering::Greater {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for i in 0..a.len() {
        let mut diff = i64::from(a[i]) - i64::from(*b.get(i).unwrap_or(&0)) - borrow;
        if diff < 0 {
            diff += DEC_BASE as i64;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(diff as u32);
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

fn limbs_mul(a: &[u32], b: &[u32]) -> Option<Vec<u32>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    if (a.len() + b.len()) > 32 {
        return None;
    }
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &y) in b.iter().enumerate() {
            let cur = out[i + j] + u64::from(x) * u64::from(y) + carry;
            out[i + j] = cur % DEC_BASE;
            carry = cur / DEC_BASE;
        }
        let mut k = i + b.len();
        while carry > 0 {
            let cur = out[k] + carry;
            out[k] = cur % DEC_BASE;
            carry = cur / DEC_BASE;
            k += 1;
        }
    }
    let mut res: Vec<u32> = out.into_iter().map(|v| v as u32).collect();
    while res.last() == Some(&0) {
        res.pop();
    }
    Some(res)
}

fn limbs_mul_small(a: &[u32], m: u32) -> Vec<u32> {
    if a.is_empty() || m == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = 0u64;
    for &x in a {
        let cur = u64::from(x) * u64::from(m) + carry;
        out.push((cur % DEC_BASE) as u32);
        carry = cur / DEC_BASE;
    }
    if carry > 0 {
        out.push(carry as u32);
    }
    out
}

fn limbs_div_mod(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    if b.is_empty() {
        return (Vec::new(), a.to_vec());
    }
    if limbs_cmp(a, b) == std::cmp::Ordering::Less {
        return (Vec::new(), a.to_vec());
    }
    let mut q = vec![0u32; a.len()];
    let mut rem: Vec<u32> = Vec::new();
    for i in (0..a.len()).rev() {
        rem.insert(0, a[i]);
        while rem.last() == Some(&0) {
            rem.pop();
        }
        let mut lo = 0u64;
        let mut hi = DEC_BASE - 1;
        let mut best = 0u32;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            let prod = limbs_mul_small(b, mid as u32);
            if limbs_cmp(&prod, &rem) != std::cmp::Ordering::Greater {
                best = mid as u32;
                lo = mid + 1;
            } else {
                if mid == 0 {
                    break;
                }
                hi = mid - 1;
            }
        }
        if best > 0 {
            let prod = limbs_mul_small(b, best);
            rem = limbs_sub(&rem, &prod);
        }
        q[i] = best;
    }
    while q.last() == Some(&0) {
        q.pop();
    }
    (q, rem)
}

fn limbs_pow(base: &[u32], exp: &[u32]) -> Option<Vec<u32>> {
    if exp.is_empty() {
        return Some(vec![1]);
    }
    if base.is_empty() {
        return Some(Vec::new());
    }
    if base == [1] {
        return Some(vec![1]);
    }
    if exp.len() > 1 || exp[0] > 512 {
        return None;
    }
    let mut e = exp[0];
    let mut acc = vec![1u32];
    let mut cur = base.to_vec();
    while e > 0 {
        if e & 1 == 1 {
            acc = limbs_mul(&acc, &cur)?;
            if acc.len() > 16 {
                return None;
            }
        }
        e >>= 1;
        if e > 0 {
            cur = limbs_mul(&cur, &cur)?;
            if cur.len() > 16 {
                return None;
            }
        }
    }
    Some(acc)
}

fn dec_add_one(digits: &[u8]) -> Option<Vec<u8>> {
    let l = dec_to_limbs(digits)?;
    Some(limbs_to_dec(&limbs_add(&l, &[1])))
}

fn dec_sub_one(digits: &[u8]) -> Option<Vec<u8>> {
    let l = dec_to_limbs(digits)?;
    if l.is_empty() {
        return None;
    }
    Some(limbs_to_dec(&limbs_sub(&l, &[1])))
}

/// Emit a canonical ASCII `lamb_cert_v1` proof certificate for a validated, accepted `IrView`.
pub fn emit_cert(view: &IrView<'_>, ir_sha256: Option<&str>, compat_lean4: bool) -> (String, CertStats) {
    let mut emitter = Emitter::from_view(view, compat_lean4, false);
    for idx in 0..view.n_decls() {
        emitter.emit_decl(view, idx);
    }
    emitter.compact_reachable();
    emitter.format(ir_sha256)
}

/// Emit a canonical ASCII `LAMBCERT2` (CIQ) proof certificate for a validated, accepted `IrView`.
pub fn emit_cert_v2(view: &IrView<'_>, ir_sha256: Option<&str>, compat_lean4: bool) -> (String, CertStats) {
    let mut emitter = Emitter::from_view(view, compat_lean4, true);
    for idx in 0..view.n_decls() {
        emitter.emit_decl(view, idx);
    }
    emitter.compact_reachable();
    emitter.format(ir_sha256)
}

/// Emit a canonical ASCII `LAMBCERT3` (CIQ + Literals + Mutual/Nested Inductives + Proj Congruence) proof certificate.
pub fn emit_cert_v3(view: &IrView<'_>, ir_sha256: Option<&str>, compat_lean4: bool) -> (String, CertStats) {
    let mut emitter = Emitter::from_view_ver(view, compat_lean4, true, true);
    for idx in 0..view.n_decls() {
        emitter.emit_decl(view, idx);
    }
    emitter.compact_reachable();
    emitter.format(ir_sha256)
}

#[cfg(test)]
mod dmi_tests {
    use super::*;
    use crate::{args::Args, jobs::validate, jobs::Worker, json::json_bytes_to_lkir_bin};

    fn parse_d_mi_lines(cert: &str) -> Vec<Vec<&str>> {
        cert.lines()
            .filter(|l| l.starts_with("D MI "))
            .map(|l| l.split_whitespace().collect())
            .collect()
    }

    fn count_pis(e: &Emitter, mut eid: u32) -> usize {
        let mut n = 0;
        while let CExpr::Forall(_, body) = e.exprs[eid as usize] {
            n += 1;
            eid = body;
        }
        n
    }

    #[test]
    fn dmi_even_odd_mutual_type0_exact_rec_ty() {
        // Mutual Even, Odd : Type 0 with zero params/indices and mutual recursion.
        let src = r#"{
            "schema":"lamb_lean_ir_v1",
            "names":[
                {"k":"anon"},
                {"k":"str","p":0,"s":"Even"},
                {"k":"str","p":1,"s":"zero"},
                {"k":"str","p":1,"s":"succ"},
                {"k":"str","p":0,"s":"Odd"},
                {"k":"str","p":4,"s":"succ"}
            ],
            "levels":[{"k":"zero"},{"k":"succ","a":0}],
            "exprs":[
                {"k":"sort","l":1},
                {"k":"const","name":1,"ls":[]},
                {"k":"const","name":4,"ls":[]},
                {"k":"forall","name":0,"bi":"default","ty":2,"body":1},
                {"k":"forall","name":0,"bi":"default","ty":1,"body":2}
            ],
            "decls":[
                {"k":"induct","lparams":[],"num_params":0,"unsafe":false,"types":[
                    {"name":1,"ty":0,"ctors":[
                        {"name":2,"ty":1},
                        {"name":3,"ty":3}
                    ]},
                    {"name":4,"ty":0,"ctors":[
                        {"name":5,"ty":4}
                    ]}
                ]}
            ]
        }"#;
        let bin = json_bytes_to_lkir_bin(src.as_bytes()).unwrap();
        let view = validate(&bin).unwrap();
        let oc = Worker::new(1).check(&view, &Args::default());
        assert!(oc.accepted, "{:?}", oc.error_kind);

        let mut em = Emitter::from_view_ver(&view, false, true, true);
        em.emit_decl(&view, 0);
        let (cert, stats) = em.format(None);
        assert_eq!(stats.prim, 0, "cert:\n{cert}");
        assert_eq!(stats.mn_ind, 1);

        let mi_lines = parse_d_mi_lines(&cert);
        assert_eq!(mi_lines.len(), 1);
        let CDecl::MutNestInduct {
            num_params,
            is_unsafe,
            types,
            aux,
            ..
        } = em.decls[0].clone()
        else {
            panic!("expected D MI");
        };
        assert_eq!(num_params, 0);
        assert!(!is_unsafe);
        assert_eq!(types.len(), 2);
        assert!(aux.is_empty());

        let even = &types[0];
        let odd = &types[1];
        assert_ne!(even.rec_ty, em.prop_expr, "placeholder rec_ty must be replaced");
        assert_ne!(odd.rec_ty, em.prop_expr, "placeholder rec_ty must be replaced");
        assert_eq!(even.elim_lv_count, 1);
        assert_eq!(odd.elim_lv_count, 1);
        assert_eq!(even.elim_lv_nm, odd.elim_lv_nm);

        // Expect 2 motives + 3 minors + 1 major = 6 Pi binders ending in `motive_i #0`.
        assert_eq!(count_pis(&em, even.rec_ty), 6);
        assert_eq!(count_pis(&em, odd.rec_ty), 6);
        let (even_doms, even_ret) = em.strip_all_pis(even.rec_ty);
        let (odd_doms, odd_ret) = em.strip_all_pis(odd.rec_ty);
        let u_lv = em.mk_level(CLevel::Param(even.elim_lv_nm));
        let u_sort = em.mk_expr(CExpr::Sort(u_lv));
        let c_even = em.mk_expr(CExpr::Const(1, vec![]));
        let c_odd = em.mk_expr(CExpr::Const(4, vec![]));
        assert_eq!(em.exprs[even_doms[0] as usize], CExpr::Forall(c_even, u_sort));
        assert_eq!(em.exprs[even_doms[1] as usize], CExpr::Forall(c_odd, u_sort));
        // minor_0 (Even.zero): motive_1 Even.zero = BVar(1) Even.zero
        let b1 = em.mk_expr(CExpr::BVar(1));
        let c_ez = em.mk_expr(CExpr::Const(2, vec![]));
        assert_eq!(em.exprs[even_doms[2] as usize], CExpr::App(b1, c_ez));
        // minor_1 (Even.succ : Odd -> Even): ∀ (a : Odd), motive_2 a -> motive_1 (Even.succ a)
        let (m1_doms, m1_ret) = em.strip_all_pis(even_doms[3]);
        assert_eq!(m1_doms.len(), 2);
        assert_eq!(m1_doms[0], c_odd);
        let b2 = em.mk_expr(CExpr::BVar(2));
        let b0 = em.mk_expr(CExpr::BVar(0));
        assert_eq!(em.exprs[m1_doms[1] as usize], CExpr::App(b2, b0));
        let b4 = em.mk_expr(CExpr::BVar(4));
        let b1_e = em.mk_expr(CExpr::BVar(1));
        let c_es = em.mk_expr(CExpr::Const(3, vec![]));
        let es_a = em.mk_expr(CExpr::App(c_es, b1_e));
        assert_eq!(em.exprs[m1_ret as usize], CExpr::App(b4, es_a));
        // major and return: Even.rec ends in `motive_1 #0`, Odd.rec ends in `motive_2 #0`.
        assert_eq!(even_doms[5], c_even);
        assert_eq!(odd_doms[5], c_odd);
        let b5 = em.mk_expr(CExpr::BVar(5));
        assert_eq!(em.exprs[even_ret as usize], CExpr::App(b5, b0));
        assert_eq!(em.exprs[odd_ret as usize], CExpr::App(b4, b0));

        // Verify recursors are registered in env & rec_env with all 3 iota rules.
        let er_path = em.name_canon[&even.rec_nm].clone();
        let or_path = em.name_canon[&odd.rec_nm].clone();
        assert_eq!(em.lookup_env(even.rec_nm).unwrap().ty, even.rec_ty);
        assert_eq!(em.lookup_env(odd.rec_nm).unwrap().ty, odd.rec_ty);
        assert_eq!(em.rec_env[&er_path].num_motives, 2);
        assert_eq!(em.rec_env[&er_path].num_minors, 3);
        assert_eq!(em.rec_env[&er_path].rules.len(), 3);
        assert_eq!(em.rec_env[&or_path].rules.len(), 3);
    }

    #[test]
    fn dmi_rose_nested_in_list_has_aux_and_both_motives_minors() {
        // List.{u} : Type u -> Type u, followed by Rose : Type 0 with ctor node : List Rose -> Rose.
        let src = r#"{
            "schema":"lamb_lean_ir_v1",
            "names":[
                {"k":"anon"},
                {"k":"str","p":0,"s":"u"},
                {"k":"str","p":0,"s":"List"},
                {"k":"str","p":2,"s":"nil"},
                {"k":"str","p":2,"s":"cons"},
                {"k":"str","p":0,"s":"Rose"},
                {"k":"str","p":5,"s":"node"}
            ],
            "levels":[{"k":"zero"},{"k":"succ","a":0},{"k":"param","name":1},{"k":"succ","a":2}],
            "exprs":[
                {"k":"sort","l":3},
                {"k":"sort","l":1},
                {"k":"bvar","i":0},
                {"k":"bvar","i":1},
                {"k":"bvar","i":2},
                {"k":"const","name":2,"ls":[2]},
                {"k":"const","name":2,"ls":[0]},
                {"k":"const","name":5,"ls":[]},
                {"k":"forall","name":0,"bi":"default","ty":0,"body":0},
                {"k":"app","fn":5,"arg":2},
                {"k":"app","fn":5,"arg":3},
                {"k":"app","fn":5,"arg":4},
                {"k":"forall","name":0,"bi":"default","ty":0,"body":9},
                {"k":"forall","name":0,"bi":"default","ty":10,"body":11},
                {"k":"forall","name":0,"bi":"default","ty":2,"body":13},
                {"k":"forall","name":0,"bi":"default","ty":0,"body":14},
                {"k":"app","fn":6,"arg":7},
                {"k":"forall","name":0,"bi":"default","ty":16,"body":7}
            ],
            "decls":[
                {"k":"induct","lparams":[1],"num_params":1,"unsafe":false,"types":[
                    {"name":2,"ty":8,"ctors":[
                        {"name":3,"ty":12},
                        {"name":4,"ty":15}
                    ]}
                ]},
                {"k":"induct","lparams":[],"num_params":0,"unsafe":false,"types":[
                    {"name":5,"ty":1,"ctors":[
                        {"name":6,"ty":17}
                    ]}
                ]}
            ]
        }"#;
        let bin = json_bytes_to_lkir_bin(src.as_bytes()).unwrap();
        let view = validate(&bin).unwrap();
        let oc = Worker::new(1).check(&view, &Args::default());
        assert!(oc.accepted, "{:?}", oc.error_kind);

        let mut em = Emitter::from_view_ver(&view, false, true, true);
        em.emit_decl(&view, 0);
        em.emit_decl(&view, 1);
        let (cert, stats) = em.format(None);
        assert_eq!(stats.prim, 0, "cert:\n{cert}");
        assert_eq!(stats.mn_ind, 1);

        let CDecl::MutNestInduct { types, aux, .. } = em.decls[1].clone() else {
            panic!("expected D MI for Rose, got {:?}", em.decls[1]);
        };
        assert_eq!(types.len(), 1);
        assert_eq!(aux.len(), 1);
        assert_eq!(aux[0].ind_nm, 2); // List
        assert_eq!(aux[0].num_params, 1);
        assert_eq!(aux[0].ctors, vec![3, 4]);

        let rose = &types[0];
        assert_ne!(rose.rec_ty, em.prop_expr);
        assert_eq!(rose.elim_lv_count, 1);
        // 2 motives (Rose, List Rose) + 3 minors (Rose.node, List.nil, List.cons) + 1 major = 6 Pis
        let (doms, ret) = em.strip_all_pis(rose.rec_ty);
        assert_eq!(doms.len(), 6);
        let u_lv = em.mk_level(CLevel::Param(rose.elim_lv_nm));
        let u_sort = em.mk_expr(CExpr::Sort(u_lv));
        let c_rose = em.mk_expr(CExpr::Const(5, vec![]));
        let c_list0 = em.mk_expr(CExpr::Const(2, vec![0]));
        let list_rose = em.mk_expr(CExpr::App(c_list0, c_rose));
        assert_eq!(em.exprs[doms[0] as usize], CExpr::Forall(c_rose, u_sort));
        assert_eq!(em.exprs[doms[1] as usize], CExpr::Forall(list_rose, u_sort));
        // Rose.node minor references motive_2 (`List Rose`) on its field.
        let (node_doms, _) = em.strip_all_pis(doms[2]);
        assert_eq!(node_doms.len(), 2);
        assert_eq!(node_doms[0], list_rose);
        // List.nil minor applies `List.nil Rose` under `motive_2`.
        let c_nil0 = em.mk_expr(CExpr::Const(3, vec![0]));
        let nil_rose = em.mk_expr(CExpr::App(c_nil0, c_rose));
        let b1 = em.mk_expr(CExpr::BVar(1));
        assert_eq!(em.exprs[doms[3] as usize], CExpr::App(b1, nil_rose));
        // List.cons minor takes head : Rose, tail : List Rose, ih_head : motive_1 head, ih_tail : motive_2 tail.
        let (cons_doms, _) = em.strip_all_pis(doms[4]);
        assert_eq!(cons_doms.len(), 4);
        assert_eq!(cons_doms[0], c_rose);
        assert_eq!(cons_doms[1], list_rose);
        // Major is Rose, return is `motive_1 #0`.
        assert_eq!(doms[5], c_rose);
        let b5 = em.mk_expr(CExpr::BVar(5));
        let b0 = em.mk_expr(CExpr::BVar(0));
        assert_eq!(em.exprs[ret as usize], CExpr::App(b5, b0));

        // Verify Rose.rec AND Rose.rec_1 are registered in env & rec_env with all 3 rules.
        let rec1_nm = em.lookup_name_path(&[b"Rose", b"rec_1"]).expect("Rose.rec_1 registered");
        let rec_path = em.name_canon[&rose.rec_nm].clone();
        let rec1_path = em.name_canon[&rec1_nm].clone();
        assert!(em.lookup_env(rec1_nm).is_some());
        assert_eq!(em.rec_env[&rec_path].num_motives, 2);
        assert_eq!(em.rec_env[&rec_path].num_minors, 3);
        assert_eq!(em.rec_env[&rec_path].rules.len(), 3);
        assert_eq!(em.rec_env[&rec1_path].rules.len(), 3);
    }

    #[test]
    fn dmi_unsafe_mutual_falls_back_to_dpr() {
        let src = r#"{
            "schema":"lamb_lean_ir_v1",
            "names":[
                {"k":"anon"},
                {"k":"str","p":0,"s":"UEven"},
                {"k":"str","p":1,"s":"mk"},
                {"k":"str","p":0,"s":"UOdd"},
                {"k":"str","p":3,"s":"mk"}
            ],
            "levels":[{"k":"zero"},{"k":"succ","a":0}],
            "exprs":[
                {"k":"sort","l":1},
                {"k":"const","name":1,"ls":[]},
                {"k":"const","name":3,"ls":[]},
                {"k":"forall","name":0,"bi":"default","ty":2,"body":1},
                {"k":"forall","name":0,"bi":"default","ty":1,"body":2}
            ],
            "decls":[
                {"k":"induct","lparams":[],"num_params":0,"unsafe":true,"types":[
                    {"name":1,"ty":0,"ctors":[{"name":2,"ty":3}]},
                    {"name":3,"ty":0,"ctors":[{"name":4,"ty":4}]}
                ]}
            ]
        }"#;
        let bin = json_bytes_to_lkir_bin(src.as_bytes()).unwrap();
        let view = validate(&bin).unwrap();
        let (cert, stats) = emit_cert_v3(&view, None, false);
        assert_eq!(stats.mn_ind, 0, "unsafe mutual must NOT emit D MI:\n{cert}");
        assert!(stats.prim >= 4, "expected D PR ind/ctor entries:\n{cert}");
        assert!(!cert.contains("D MI "), "cert:\n{cert}");
        assert!(cert.contains("D PR ind "), "cert:\n{cert}");
        assert!(cert.contains("D PR ctor "), "cert:\n{cert}");
    }
}
