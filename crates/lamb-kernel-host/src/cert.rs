//! Proof-carrying `lamb_cert_v1` certificate emitter over validated `.lkir` IR.
//!
//! Pure non-primitive CIC declarations (`axiom`, `def`, `thm`, `opaque` without
//! `ind`/`ctor`/`rec`/`quot`/`proj`/`nat_lit`/`str_lit`/`unsafe`/`partial`) emit
//! genuine, self-contained proof steps with `n_prim == 0`. Any primitive or
//! budget-bounded rule is explicitly tagged `ST PR` / `EQ PR` / `D PR` and
//! increments `n_prim` fail-closed.

use lamb_kernel_core::ir::{DeclRef, DeclSafety, ExprRef, IrView, LevelRef, NameRef};
use std::collections::HashMap;
use std::fmt::Write as _;

const MAX_CERT_DEPTH: usize = 256;
const MAX_CERT_STEPS_PER_DECL: usize = 65_536;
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

#[derive(Clone, Debug)]
enum CStep {
    BVar(u32, u32),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32, u32),
    Lam(u32, u32, u32),
    Pi(u32, u32, u32),
    Let(u32, u32, u32, u32, u32, u32),
    Conv(u32, u32),
    Prim(&'static str, u32, u32),
}

#[derive(Clone, Debug)]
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
    Prim(&'static str, u32, u32),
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
    pub lines: usize,
}

struct Emitter {
    names: Vec<CName>,
    levels: Vec<CLevel>,
    level_intern: HashMap<CLevel, u32>,
    exprs: Vec<CExpr>,
    expr_intern: HashMap<CExpr, u32>,
    steps: Vec<CStep>,
    eqs: Vec<CEq>,
    decls: Vec<CDecl>,
    n_prim: usize,
    env: HashMap<u32, EnvEntry>,
    name_canon: HashMap<u32, Vec<u8>>,
    env_by_path: HashMap<Vec<u8>, u32>,
    budget_left: usize,
    compat_lean4: bool,
    prop_expr: u32,
    zero_lvl: u32,
}

impl Emitter {
    fn from_view(view: &IrView<'_>, compat_lean4: bool) -> Self {
        let mut names = Vec::with_capacity(view.n_names() as usize);
        let mut name_canon = HashMap::with_capacity(view.n_names() as usize);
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

        let mut exprs = Vec::with_capacity(view.n_exprs() as usize + 16);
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
                } => CExpr::Proj(type_name, field_idx, struct_expr),
                ExprRef::LitNat(s) => CExpr::LitNat(s.as_bytes().to_vec()),
                ExprRef::LitStr(s) => CExpr::LitStr(s.as_bytes().to_vec()),
            };
            expr_intern.entry(ce.clone()).or_insert(i);
            exprs.push(ce);
        }

        let mut this = Self {
            names,
            levels,
            level_intern,
            exprs,
            expr_intern,
            steps: Vec::new(),
            eqs: Vec::new(),
            decls: Vec::new(),
            n_prim: 0,
            env: HashMap::new(),
            name_canon,
            env_by_path: HashMap::new(),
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

    fn mk_level(&mut self, l: CLevel) -> u32 {
        if let Some(&id) = self.level_intern.get(&l) {
            return id;
        }
        let id = self.levels.len() as u32;
        self.levels.push(l);
        self.level_intern.insert(l, id);
        id
    }

    fn mk_expr(&mut self, e: CExpr) -> u32 {
        if let Some(&id) = self.expr_intern.get(&e) {
            return id;
        }
        let id = self.exprs.len() as u32;
        self.exprs.push(e.clone());
        self.expr_intern.insert(e, id);
        id
    }

    fn push_step(&mut self, s: CStep) -> u32 {
        if matches!(s, CStep::Prim(..)) {
            self.n_prim += 1;
        }
        let id = self.steps.len() as u32;
        self.steps.push(s);
        id
    }

    fn push_eq(&mut self, q: CEq) -> u32 {
        if matches!(q, CEq::Prim(..)) {
            self.n_prim += 1;
        }
        let id = self.eqs.len() as u32;
        self.eqs.push(q);
        id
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
                if na == nb {
                    return na;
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
                self.level_geq(na, b1, depth + 1) && self.level_geq(na, b2, depth + 1)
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
                if i >= cutoff {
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
                } else if i > depth {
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
        if depth > MAX_CERT_DEPTH || !self.spend() {
            let eq = self.push_eq(CEq::Prim("budget", e, e));
            return (e, eq);
        }
        let mut cur = e;
        let mut acc_eq = self.push_eq(CEq::Refl(e));
        let mut steps = 0usize;
        while steps < 512 {
            steps += 1;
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
                CExpr::App(f, a) => {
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
            CExpr::Proj(..) => {
                let s = self.push_step(CStep::Prim("proj", e, self.prop_expr));
                (self.prop_expr, s)
            }
            CExpr::LitNat(_) => {
                let s = self.push_step(CStep::Prim("litnat", e, self.prop_expr));
                (self.prop_expr, s)
            }
            CExpr::LitStr(_) => {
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
        // Structural fast paths before WHNF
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
            _ => {}
        }

        // WHNF both sides (only commit to proof if neither side hit EQ PR)
        let saved_prim = self.n_prim;
        let (wa, qa) = self.whnf(ctx, a, depth + 1);
        let (wb, qb) = self.whnf(ctx, b, depth + 1);
        if self.n_prim != saved_prim {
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
                    let fe = self.try_def_eq(ctx, f1, f2, depth + 1)?;
                    let ae = self.try_def_eq(ctx, a1, a2, depth + 1)?;
                    Some(self.push_eq(CEq::CongApp(fe, ae)))
                }
                (CExpr::Lam(d1, b1), CExpr::Lam(d2, b2)) => {
                    let de = self.try_def_eq(ctx, d1, d2, depth + 1)?;
                    ctx.push(LocalEntry { ty: d1, val: None });
                    let be = self.try_def_eq(ctx, b1, b2, depth + 1);
                    ctx.pop();
                    Some(self.push_eq(CEq::CongLam(de, be?)))
                }
                (CExpr::Forall(d1, c1), CExpr::Forall(d2, c2)) => {
                    let de = self.try_def_eq(ctx, d1, d2, depth + 1)?;
                    ctx.push(LocalEntry { ty: d1, val: None });
                    let ce = self.try_def_eq(ctx, c1, c2, depth + 1);
                    ctx.pop();
                    Some(self.push_eq(CEq::CongPi(de, ce?)))
                }
                (CExpr::Let(t1, v1, b1), CExpr::Let(t2, v2, b2)) => {
                    let te = self.try_def_eq(ctx, t1, t2, depth + 1)?;
                    let ve = self.try_def_eq(ctx, v1, v2, depth + 1)?;
                    ctx.push(LocalEntry {
                        ty: t1,
                        val: Some(v1),
                    });
                    let be = self.try_def_eq(ctx, b1, b2, depth + 1);
                    ctx.pop();
                    Some(self.push_eq(CEq::CongLet(te, ve, be?)))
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
                let saved = self.n_prim;
                let (t1, s1) = self.infer(ctx, wa, depth + 1);
                let (t2, s2) = self.infer(ctx, wb, depth + 1);
                if self.n_prim != saved {
                    return None;
                }
                let (s_lvl, sort_step) = self.ensure_sort(ctx, t1, depth + 1);
                if self.n_prim != saved || !self.level_is_zero(s_lvl, 0) {
                    return None;
                }
                let ty_eq = self.try_def_eq(ctx, t1, t2, depth + 1)?;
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

    fn emit_decl(&mut self, view: &IrView<'_>, idx: u32) {
        self.budget_left = MAX_CERT_STEPS_PER_DECL;
        let mut ctx = Vec::new();
        match view.decl(idx).unwrap() {
            DeclRef::Axiom {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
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
                self.n_prim += 1;
                self.decls.push(CDecl::Prim {
                    kind: "quot",
                    name: 0,
                    ty: 0,
                    lparams: Vec::new(),
                });
            }
            DeclRef::Induct {
                lparams_start,
                lparams_len,
                ind_type_start,
                ind_type_len,
                ..
            } => {
                let lparams: Vec<u32> = view.name_list_iter(lparams_start, lparams_len).collect();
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
            lines: total_lines,
        };
        (out, stats)
    }
}

/// Emit a canonical ASCII `lamb_cert_v1` proof certificate for a validated, accepted `IrView`.
pub fn emit_cert(view: &IrView<'_>, ir_sha256: Option<&str>, compat_lean4: bool) -> (String, CertStats) {
    let mut emitter = Emitter::from_view(view, compat_lean4);
    for idx in 0..view.n_decls() {
        emitter.emit_decl(view, idx);
    }
    emitter.format(ir_sha256)
}
