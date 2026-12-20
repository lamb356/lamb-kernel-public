//! Direct table view over the adapter's typed, canonical DAG. Strings,
//! literals and terms stay in their original storage. Only variable-length
//! list offsets and declaration ranges need separate indexing.
use lamb_kernel_core::ir::validate_nat_lit_bytes;
pub use lamb_kernel_core::ir::{
    BinderInfo, DeclRef, DeclSafety, ExprRef, IndCtorRef, IndTypeRef, LevelRef, MutDefRef, NameRef,
    RedHints,
};
use lamb_olean_adapter::{DeclNode, ExprNode, IrDoc, LevelNode, NameNode};
use std::borrow::Cow;

/// A validated document with read-only access to its table indices.
pub struct IrView<'a>(Tables<'a>);

impl<'a> std::ops::Deref for IrView<'a> {
    type Target = Tables<'a>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// Only IrView::new can establish and seal these ranges.
pub struct Tables<'a> {
    pub doc: Cow<'a, IrDoc>,
    pub params: Vec<u32>,
    pub levels: Vec<u32>,
    offsets: Vec<u32>,
    pub ctors: Vec<IndCtorRef>,
    pub types: Vec<IndTypeRef>,
    pub items: Vec<MutDefRef>,
    pub decls: Vec<DeclRef>,
}

fn index(n: usize) -> Option<u32> {
    u32::try_from(n).ok()
}
fn valid(b: bool) -> Option<()> {
    b.then_some(())
}

impl<'a> IrView<'a> {
    // Tag, padding and UTF-8 requirements hold by construction. Perform the
    // remaining graph/range/closure checks before exposing any row to the VM.
    pub fn new(doc: Cow<'a, IrDoc>) -> Option<Self> {
        let nn = index(doc.names.len())?;
        let nl = index(doc.levels.len())?;
        index(doc.exprs.len())?;
        index(doc.decls.len())?;
        let name = |n: u32| valid(n > 0 && n < nn);
        valid(doc.names.first()? == &NameNode::Anon && doc.levels.first()? == &LevelNode::Zero)?;
        for (i, n) in doc.names.iter().enumerate().skip(1) {
            match n {
                NameNode::Str { p, s } => valid((*p as usize) < i && !s.is_empty())?,
                NameNode::Num { p, .. } => valid((*p as usize) < i)?,
                _ => return None,
            }
        }
        for (i, l) in doc.levels.iter().enumerate().skip(1) {
            match *l {
                LevelNode::Succ(a) => valid((a as usize) < i)?,
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => valid((a.max(b) as usize) < i)?,
                LevelNode::Param(n) => name(n)?,
                _ => return None,
            }
        }
        let mut loose = Vec::<u32>::with_capacity(doc.exprs.len());
        let mut levels = Vec::new();
        let mut offsets = Vec::with_capacity(doc.exprs.len());
        for (i, e) in doc.exprs.iter().enumerate() {
            let child = |j: u32| loose.get(j as usize).copied();
            let mut offset = 0;
            let bound = match e {
                ExprNode::BVar(b) => b.checked_add(1)?,
                ExprNode::Sort(l) => {
                    valid(*l < nl)?;
                    0
                }
                ExprNode::Const { name: n, ls } => {
                    name(*n)?;
                    valid(ls.iter().all(|&l| l < nl))?;
                    if !ls.is_empty() {
                        offset = index(levels.len())?;
                    }
                    levels.extend_from_slice(ls);
                    0
                }
                ExprNode::App {
                    fn_idx: f,
                    arg_idx: a,
                } => child(*f)?.max(child(*a)?),
                ExprNode::Lam { name, ty, body, .. } | ExprNode::Forall { name, ty, body, .. } => {
                    valid(*name < nn)?;
                    child(*ty)?.max(child(*body)?.saturating_sub(1))
                }
                ExprNode::Let {
                    name,
                    ty,
                    val,
                    body,
                    ..
                } => {
                    valid(*name < nn)?;
                    child(*ty)?
                        .max(child(*val)?)
                        .max(child(*body)?.saturating_sub(1))
                }
                ExprNode::Proj { sname, s, .. } => {
                    name(*sname)?;
                    child(*s)?
                }
                ExprNode::LitNat(v) => {
                    validate_nat_lit_bytes(v.as_bytes(), i as u32).ok()?;
                    0
                }
                ExprNode::LitStr(_) => 0,
            };
            loose.push(bound);
            offsets.push(offset);
        }
        index(levels.len())?;
        let closed = |j: u32| valid(*loose.get(j as usize)? == 0);
        let mut params = Vec::new();
        let mut list = |xs: &[u32]| {
            let start = if xs.is_empty() {
                0
            } else {
                index(params.len())?
            };
            for &n in xs {
                name(n)?;
                params.push(n);
            }
            index(params.len())?;
            Some((start, index(xs.len())?))
        };
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        let mut items = Vec::new();
        let mut decls = Vec::with_capacity(doc.decls.len());
        for d in &doc.decls {
            let row = match d {
                DeclNode::Axiom {
                    name: n,
                    lparams,
                    ty,
                    is_unsafe,
                } => {
                    name(*n)?;
                    closed(*ty)?;
                    let (lparams_start, lparams_len) = list(lparams)?;
                    DeclRef::Axiom {
                        name: *n,
                        lparams_start,
                        lparams_len,
                        ty: *ty,
                        is_unsafe: *is_unsafe,
                    }
                }
                DeclNode::Def {
                    name: n,
                    lparams,
                    ty,
                    val,
                    hints,
                    safety,
                } => {
                    name(*n)?;
                    closed(*ty)?;
                    closed(*val)?;
                    let (lparams_start, lparams_len) = list(lparams)?;
                    DeclRef::Def {
                        name: *n,
                        lparams_start,
                        lparams_len,
                        ty: *ty,
                        val: *val,
                        hints: *hints,
                        safety: *safety,
                    }
                }
                DeclNode::Thm {
                    name: n,
                    lparams,
                    ty,
                    val,
                } => {
                    name(*n)?;
                    closed(*ty)?;
                    closed(*val)?;
                    let (lparams_start, lparams_len) = list(lparams)?;
                    DeclRef::Thm {
                        name: *n,
                        lparams_start,
                        lparams_len,
                        ty: *ty,
                        val: *val,
                    }
                }
                DeclNode::Opaque {
                    name: n,
                    lparams,
                    ty,
                    val,
                    is_unsafe,
                } => {
                    name(*n)?;
                    closed(*ty)?;
                    closed(*val)?;
                    let (lparams_start, lparams_len) = list(lparams)?;
                    DeclRef::Opaque {
                        name: *n,
                        lparams_start,
                        lparams_len,
                        ty: *ty,
                        val: *val,
                        is_unsafe: *is_unsafe,
                    }
                }
                DeclNode::Quot => DeclRef::Quot,
                DeclNode::Induct {
                    lparams,
                    num_params,
                    is_unsafe,
                    types: ts,
                } => {
                    valid(!ts.is_empty())?;
                    let (lparams_start, lparams_len) = list(lparams)?;
                    let ind_type_start = index(types.len())?;
                    for t in ts {
                        name(t.name)?;
                        closed(t.ty)?;
                        let ctor_start = if t.ctors.is_empty() {
                            0
                        } else {
                            index(ctors.len())?
                        };
                        for c in &t.ctors {
                            name(c.name)?;
                            closed(c.ty)?;
                            ctors.push(IndCtorRef {
                                name: c.name,
                                ty: c.ty,
                            });
                        }
                        types.push(IndTypeRef {
                            name: t.name,
                            ty: t.ty,
                            ctor_start,
                            ctor_len: index(t.ctors.len())?,
                        });
                    }
                    DeclRef::Induct {
                        lparams_start,
                        lparams_len,
                        num_params: *num_params,
                        is_unsafe: *is_unsafe,
                        ind_type_start,
                        ind_type_len: index(ts.len())?,
                    }
                }
                DeclNode::MutualDef { items: xs } => {
                    valid(!xs.is_empty())?;
                    let mut_def_start = index(items.len())?;
                    for x in xs {
                        name(x.name)?;
                        closed(x.ty)?;
                        closed(x.val)?;
                        let (lparams_start, lparams_len) = list(&x.lparams)?;
                        items.push(MutDefRef {
                            name: x.name,
                            lparams_start,
                            lparams_len,
                            ty: x.ty,
                            val: x.val,
                            hints: x.hints,
                            safety: x.safety,
                        });
                    }
                    DeclRef::MutualDef {
                        mut_def_start,
                        mut_def_len: index(xs.len())?,
                    }
                }
            };
            decls.push(row);
        }
        index(items.len())?;
        index(types.len())?;
        index(ctors.len())?;
        Some(Self(Tables {
            doc,
            params,
            levels,
            offsets,
            ctors,
            types,
            items,
            decls,
        }))
    }

    pub fn n_ind_types(&self) -> u32 { self.types.len() as u32 }
    pub fn n_ind_ctors(&self) -> u32 { self.ctors.len() as u32 }
    pub fn n_level_lists(&self) -> u32 { self.levels.len() as u32 }
    pub fn n_name_lists(&self) -> u32 { self.params.len() as u32 }
    pub fn level_list_at(&self, i: u32) -> Option<u32> {
        self.levels.get(i as usize).copied()
    }

    pub fn n_names(&self) -> u32 {
        self.doc.names.len() as u32
    }
    pub fn n_levels(&self) -> u32 {
        self.doc.levels.len() as u32
    }
    pub fn n_exprs(&self) -> u32 {
        self.doc.exprs.len() as u32
    }
    pub fn n_decls(&self) -> u32 {
        self.decls.len() as u32
    }
    pub fn name(&self, i: u32) -> Option<NameRef<'_>> {
        Some(match self.doc.names.get(i as usize)? {
            NameNode::Anon => NameRef::Anon,
            NameNode::Str { p, s } => NameRef::Str { parent: *p, seg: s },
            NameNode::Num { p, n } => NameRef::Num {
                parent: *p,
                num: *n,
            },
        })
    }
    pub fn name_eq(&self, x: u32, y: u32) -> bool {
        x == y
    } // canonical intern table only
    pub fn level(&self, i: u32) -> Option<LevelRef> {
        Some(match *self.doc.levels.get(i as usize)? {
            LevelNode::Zero => LevelRef::Zero,
            LevelNode::Succ(a) => LevelRef::Succ(a),
            LevelNode::Max(a, b) => LevelRef::Max(a, b),
            LevelNode::IMax(a, b) => LevelRef::IMax(a, b),
            LevelNode::Param(n) => LevelRef::Param(n),
        })
    }
    pub fn expr(&self, i: u32) -> Option<ExprRef<'_>> {
        Some(match *self.doc.exprs.get(i as usize)? {
            ExprNode::BVar(k) => ExprRef::BVar(k),
            ExprNode::Sort(l) => ExprRef::Sort(l),
            ExprNode::Const { name, ref ls } => ExprRef::Const {
                name,
                levels_start: self.offsets[i as usize],
                levels_len: ls.len() as u32,
            },
            ExprNode::App { fn_idx, arg_idx } => ExprRef::App {
                fn_expr: fn_idx,
                arg_expr: arg_idx,
            },
            ExprNode::Lam { name, bi, ty, body } => ExprRef::Lam { name, bi, ty, body },
            ExprNode::Forall { name, bi, ty, body } => ExprRef::Forall { name, bi, ty, body },
            ExprNode::Let {
                name,
                non_dep,
                ty,
                val,
                body,
            } => ExprRef::Let {
                name,
                non_dep,
                ty,
                val,
                body,
            },
            ExprNode::Proj { sname, idx, s } => ExprRef::Proj {
                type_name: sname,
                field_idx: idx,
                struct_expr: s,
            },
            ExprNode::LitNat(ref v) => ExprRef::LitNat(v),
            ExprNode::LitStr(ref v) => ExprRef::LitStr(v),
        })
    }
    pub fn decl(&self, i: u32) -> Option<DeclRef> {
        self.decls.get(i as usize).copied()
    }
    pub fn ind_type(&self, i: u32) -> Option<IndTypeRef> {
        self.types.get(i as usize).copied()
    }
    pub fn ind_ctor(&self, i: u32) -> Option<IndCtorRef> {
        self.ctors.get(i as usize).copied()
    }
    pub fn mut_def(&self, i: u32) -> Option<MutDefRef> {
        self.items.get(i as usize).copied()
    }
    pub fn name_list_at(&self, i: u32) -> Option<u32> {
        self.params.get(i as usize).copied()
    }
    pub fn name_list_iter(&self, s: u32, n: u32) -> impl ExactSizeIterator<Item = u32> + '_ {
        self.params[s as usize..(s + n) as usize].iter().copied()
    }
    pub fn level_list_iter(&self, s: u32, n: u32) -> impl ExactSizeIterator<Item = u32> + '_ {
        self.levels[s as usize..(s + n) as usize].iter().copied()
    }
}
