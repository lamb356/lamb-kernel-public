#![forbid(unsafe_code)]

//! Owned `lamb_lean_ir_v1` model, deterministic `.lkir` binary packer,
//! iterative bottom-up postorder canonicalizer (`canon`),
//! and pure-ASCII canonical JSON emitter.

use std::collections::HashMap;
use std::fmt::Write as _;

use lamb_kernel_core::ir::{
    sha256, sha256_hex, BinderInfo, BufWriter, DeclRef, DeclSafety, ExprRef, IrHeader, IrView,
    LevelRef, NameRef, RedHints, IR_VERSION,
};

use crate::OleanError;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum NameNode {
    Anon,
    Str { p: u32, s: String },
    Num { p: u32, n: u64 },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LevelNode {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ExprNode {
    BVar(u32),
    Sort(u32),
    Const { name: u32, ls: Vec<u32> },
    App { fn_idx: u32, arg_idx: u32 },
    Lam { name: u32, bi: BinderInfo, ty: u32, body: u32 },
    Forall { name: u32, bi: BinderInfo, ty: u32, body: u32 },
    Let { name: u32, non_dep: bool, ty: u32, val: u32, body: u32 },
    LitNat(String),
    LitStr(String),
    Proj { sname: u32, idx: u32, s: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndCtorNode {
    pub name: u32,
    pub ty: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndTypeNode {
    pub name: u32,
    pub ty: u32,
    pub ctors: Vec<IndCtorNode>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutDefItemNode {
    pub name: u32,
    pub lparams: Vec<u32>,
    pub ty: u32,
    pub val: u32,
    pub hints: RedHints,
    pub safety: DeclSafety,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeclNode {
    Axiom {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        is_unsafe: bool,
    },
    Def {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        val: u32,
        hints: RedHints,
        safety: DeclSafety,
    },
    Thm {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        val: u32,
    },
    Opaque {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        val: u32,
        is_unsafe: bool,
    },
    Quot,
    Induct {
        lparams: Vec<u32>,
        num_params: u32,
        is_unsafe: bool,
        types: Vec<IndTypeNode>,
    },
    MutualDef {
        items: Vec<MutDefItemNode>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrDoc {
    pub names: Vec<NameNode>,
    pub levels: Vec<LevelNode>,
    pub exprs: Vec<ExprNode>,
    pub decls: Vec<DeclNode>,
}

pub fn sha256_hex_string(bytes: &[u8]) -> String {
    let dig = sha256(bytes);
    let hex = sha256_hex(&dig);
    String::from_utf8(hex.to_vec()).unwrap_or_default()
}

/// Write a pure-ASCII JSON string literal (matching `ensure_ascii=True`).
pub fn write_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c if (c as u32) <= 0x7e => out.push(c),
            c => {
                let cp = c as u32;
                if cp <= 0xffff {
                    let _ = write!(out, "\\u{:04x}", cp);
                } else {
                    let adj = cp - 0x10000;
                    let hi = 0xd800 + (adj >> 10);
                    let lo = 0xdc00 + (adj & 0x3ff);
                    let _ = write!(out, "\\u{:04x}\\u{:04x}", hi, lo);
                }
            }
        }
    }
    out.push('"');
}

/// Deterministically pack an `IrDoc` into validated `lamb_lean_ir_v1` binary `.lkir` bytes.
/// Deterministic binary packing for `lamb_lean_ir_v1`.
pub fn pack_to_bin(doc: &IrDoc) -> Result<Vec<u8>, OleanError> {
    if doc.names.is_empty() {
        return Err(OleanError::Format("names must have at least 1 entry (anon)".into()));
    }
    if doc.levels.is_empty() {
        return Err(OleanError::Format("levels must have at least 1 entry (zero)".into()));
    }

    // 1. Deduplicated UTF-8 strings pool in exact (names, then exprs) order.
    let mut strings_buf: Vec<u8> = Vec::new();
    let mut str_pool: HashMap<&[u8], (u32, u32)> = HashMap::new();
    fn intern_str<'a>(
        s: &'a str,
        strings_buf: &mut Vec<u8>,
        str_pool: &mut HashMap<&'a [u8], (u32, u32)>,
    ) -> Result<(u32, u32), OleanError> {
        let b = s.as_bytes();
        if b.is_empty() {
            return Ok((0, 0));
        }
        if let Some(&loc) = str_pool.get(b) {
            return Ok(loc);
        }
        let off = u32::try_from(strings_buf.len())
            .map_err(|_| OleanError::Format("strings pool overflow".into()))?;
        let len = u32::try_from(b.len())
            .map_err(|_| OleanError::Format("string length overflow".into()))?;
        let _ = off
            .checked_add(len)
            .ok_or_else(|| OleanError::Format("strings pool overflow".into()))?;
        strings_buf.extend_from_slice(b);
        str_pool.insert(b, (off, len));
        Ok((off, len))
    }

    let mut name_str_locs: Vec<(u32, u32)> = Vec::with_capacity(doc.names.len());
    for n in &doc.names {
        match n {
            NameNode::Str { s, .. } => {
                if s.is_empty() {
                    return Err(OleanError::Format("empty Name::str segment".into()));
                }
                name_str_locs.push(intern_str(s, &mut strings_buf, &mut str_pool)?);
            }
            _ => name_str_locs.push((0, 0)),
        }
    }

    let mut expr_str_locs: Vec<(u32, u32)> = Vec::with_capacity(doc.exprs.len());
    for e in &doc.exprs {
        match e {
            ExprNode::LitNat(v) | ExprNode::LitStr(v) => {
                expr_str_locs.push(intern_str(v, &mut strings_buf, &mut str_pool)?);
            }
            _ => expr_str_locs.push((0, 0)),
        }
    }

    // 2. Build level_lists in exprs order.
    let mut level_lists: Vec<u32> = Vec::new();
    let mut expr_lvl_slices: Vec<(u32, u32)> = Vec::with_capacity(doc.exprs.len());
    for e in &doc.exprs {
        match e {
            ExprNode::Const { ls, .. } if !ls.is_empty() => {
                let start = u32::try_from(level_lists.len())
                    .map_err(|_| OleanError::Format("level_lists overflow".into()))?;
                let len = u32::try_from(ls.len())
                    .map_err(|_| OleanError::Format("level_lists len overflow".into()))?;
                level_lists.extend_from_slice(ls);
                expr_lvl_slices.push((start, len));
            }
            _ => expr_lvl_slices.push((0, 0)),
        }
    }

    // 3. Build name_lists, ind_ctors, ind_types, mut_defs in decls order.
    let mut name_lists: Vec<u32> = Vec::new();
    let mut ind_ctors: Vec<(u32, u32)> = Vec::new();
    let mut ind_types: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut mut_defs: Vec<(u32, u32, u32, u32, u32, RedHints, DeclSafety)> = Vec::new();

    enum DeclPacked {
        Axiom { is_unsafe: bool, name: u32, lp_start: u32, lp_len: u32, ty: u32 },
        Def { safety: DeclSafety, hints: RedHints, name: u32, lp_start: u32, lp_len: u32, ty: u32, val: u32 },
        Thm { name: u32, lp_start: u32, lp_len: u32, ty: u32, val: u32 },
        Opaque { is_unsafe: bool, name: u32, lp_start: u32, lp_len: u32, ty: u32, val: u32 },
        Quot,
        Induct { is_unsafe: bool, lp_start: u32, lp_len: u32, num_params: u32, it_start: u32, it_len: u32 },
        MutualDef { md_start: u32, md_len: u32 },
    }

    let push_name_list = |nl: &mut Vec<u32>, lps: &[u32]| -> Result<(u32, u32), OleanError> {
        if lps.is_empty() {
            Ok((0, 0))
        } else {
            let start = u32::try_from(nl.len())
                .map_err(|_| OleanError::Format("name_lists overflow".into()))?;
            let len = u32::try_from(lps.len())
                .map_err(|_| OleanError::Format("name_lists len overflow".into()))?;
            nl.extend_from_slice(lps);
            Ok((start, len))
        }
    };

    let mut decls_packed: Vec<DeclPacked> = Vec::with_capacity(doc.decls.len());
    for d in &doc.decls {
        match d {
            DeclNode::Axiom { name, lparams, ty, is_unsafe } => {
                let (lp_start, lp_len) = push_name_list(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Axiom {
                    is_unsafe: *is_unsafe,
                    name: *name,
                    lp_start,
                    lp_len,
                    ty: *ty,
                });
            }
            DeclNode::Def { name, lparams, ty, val, hints, safety } => {
                let (lp_start, lp_len) = push_name_list(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Def {
                    safety: *safety,
                    hints: *hints,
                    name: *name,
                    lp_start,
                    lp_len,
                    ty: *ty,
                    val: *val,
                });
            }
            DeclNode::Thm { name, lparams, ty, val } => {
                let (lp_start, lp_len) = push_name_list(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Thm {
                    name: *name,
                    lp_start,
                    lp_len,
                    ty: *ty,
                    val: *val,
                });
            }
            DeclNode::Opaque { name, lparams, ty, val, is_unsafe } => {
                let (lp_start, lp_len) = push_name_list(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Opaque {
                    is_unsafe: *is_unsafe,
                    name: *name,
                    lp_start,
                    lp_len,
                    ty: *ty,
                    val: *val,
                });
            }
            DeclNode::Quot => decls_packed.push(DeclPacked::Quot),
            DeclNode::Induct { lparams, num_params, is_unsafe, types } => {
                let (lp_start, lp_len) = push_name_list(&mut name_lists, lparams)?;
                let it_start = u32::try_from(ind_types.len())
                    .map_err(|_| OleanError::Format("ind_types overflow".into()))?;
                let it_len = u32::try_from(types.len())
                    .map_err(|_| OleanError::Format("ind_types len overflow".into()))?;
                for t in types {
                    let (ctor_start, ctor_len) = if t.ctors.is_empty() {
                        (0, 0)
                    } else {
                        let cs = u32::try_from(ind_ctors.len())
                            .map_err(|_| OleanError::Format("ind_ctors overflow".into()))?;
                        let cl = u32::try_from(t.ctors.len())
                            .map_err(|_| OleanError::Format("ind_ctors len overflow".into()))?;
                        for c in &t.ctors {
                            ind_ctors.push((c.name, c.ty));
                        }
                        (cs, cl)
                    };
                    ind_types.push((t.name, t.ty, ctor_start, ctor_len));
                }
                decls_packed.push(DeclPacked::Induct {
                    is_unsafe: *is_unsafe,
                    lp_start,
                    lp_len,
                    num_params: *num_params,
                    it_start,
                    it_len,
                });
            }
            DeclNode::MutualDef { items } => {
                let md_start = u32::try_from(mut_defs.len())
                    .map_err(|_| OleanError::Format("mut_defs overflow".into()))?;
                let md_len = u32::try_from(items.len())
                    .map_err(|_| OleanError::Format("mut_defs len overflow".into()))?;
                for it in items {
                    let (lp_start, lp_len) = push_name_list(&mut name_lists, &it.lparams)?;
                    mut_defs.push((it.name, lp_start, lp_len, it.ty, it.val, it.hints, it.safety));
                }
                decls_packed.push(DeclPacked::MutualDef { md_start, md_len });
            }
        }
    }

    let header = IrHeader {
        version: IR_VERSION,
        flags: 0,
        n_strings_bytes: u32::try_from(strings_buf.len())
            .map_err(|_| OleanError::Format("strings size overflow".into()))?,
        n_names: u32::try_from(doc.names.len())
            .map_err(|_| OleanError::Format("names count overflow".into()))?,
        n_levels: u32::try_from(doc.levels.len())
            .map_err(|_| OleanError::Format("levels count overflow".into()))?,
        n_level_lists: u32::try_from(level_lists.len())
            .map_err(|_| OleanError::Format("level_lists count overflow".into()))?,
        n_name_lists: u32::try_from(name_lists.len())
            .map_err(|_| OleanError::Format("name_lists count overflow".into()))?,
        n_exprs: u32::try_from(doc.exprs.len())
            .map_err(|_| OleanError::Format("exprs count overflow".into()))?,
        n_decls: u32::try_from(decls_packed.len())
            .map_err(|_| OleanError::Format("decls count overflow".into()))?,
        n_ind_types: u32::try_from(ind_types.len())
            .map_err(|_| OleanError::Format("ind_types count overflow".into()))?,
        n_ind_ctors: u32::try_from(ind_ctors.len())
            .map_err(|_| OleanError::Format("ind_ctors count overflow".into()))?,
        n_mut_defs: u32::try_from(mut_defs.len())
            .map_err(|_| OleanError::Format("mut_defs count overflow".into()))?,
    };

    let total = header
        .total_bytes()
        .map_err(|e| OleanError::Format(e.to_string()))?;
    let mut buf = vec![0u8; total];
    {
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&header)
            .map_err(|e| OleanError::Format(e.to_string()))?;
        w.write_bytes(&strings_buf)
            .map_err(|e| OleanError::Format(e.to_string()))?;

        for (i, n) in doc.names.iter().enumerate() {
            match n {
                NameNode::Anon => w.write_name_anon(),
                NameNode::Str { p, .. } => {
                    let (off, len) = name_str_locs[i];
                    w.write_name_str(*p, off, len)
                }
                NameNode::Num { p, n } => w.write_name_num(*p, *n),
            }
            .map_err(|e| OleanError::Format(e.to_string()))?;
        }

        for l in &doc.levels {
            match l {
                LevelNode::Zero => w.write_level_zero(),
                LevelNode::Succ(a) => w.write_level_succ(*a),
                LevelNode::Max(a, b) => w.write_level_max(*a, *b),
                LevelNode::IMax(a, b) => w.write_level_imax(*a, *b),
                LevelNode::Param(name) => w.write_level_param(*name),
            }
            .map_err(|e| OleanError::Format(e.to_string()))?;
        }

        w.write_u32s(&level_lists)
            .map_err(|e| OleanError::Format(e.to_string()))?;
        w.write_u32s(&name_lists)
            .map_err(|e| OleanError::Format(e.to_string()))?;

        for (i, e) in doc.exprs.iter().enumerate() {
            match e {
                ExprNode::BVar(idx) => w.write_expr_bvar(*idx),
                ExprNode::Sort(l) => w.write_expr_sort(*l),
                ExprNode::Const { name, .. } => {
                    let (s, l) = expr_lvl_slices[i];
                    w.write_expr_const(*name, s, l)
                }
                ExprNode::App { fn_idx, arg_idx } => w.write_expr_app(*fn_idx, *arg_idx),
                ExprNode::Lam { name, bi, ty, body } => w.write_expr_lam(*bi, *name, *ty, *body),
                ExprNode::Forall { name, bi, ty, body } => {
                    w.write_expr_forall(*bi, *name, *ty, *body)
                }
                ExprNode::Let { name, non_dep, ty, val, body } => {
                    w.write_expr_let(*non_dep, *name, *ty, *val, *body)
                }
                ExprNode::LitNat(_) => {
                    let (off, len) = expr_str_locs[i];
                    w.write_expr_lit_nat(off, len)
                }
                ExprNode::LitStr(_) => {
                    let (off, len) = expr_str_locs[i];
                    w.write_expr_lit_str(off, len)
                }
                ExprNode::Proj { sname, idx, s } => w.write_expr_proj(*sname, *idx, *s),
            }
            .map_err(|e| OleanError::Format(e.to_string()))?;
        }

        for &(cn, ct) in &ind_ctors {
            w.write_ind_ctor(cn, ct)
                .map_err(|e| OleanError::Format(e.to_string()))?;
        }
        for &(n, ty, cs, cl) in &ind_types {
            w.write_ind_type(n, ty, cs, cl)
                .map_err(|e| OleanError::Format(e.to_string()))?;
        }
        for &(n, lps, lpl, ty, val, hints, safety) in &mut_defs {
            w.write_mut_def(n, lps, lpl, ty, val, hints, safety)
                .map_err(|e| OleanError::Format(e.to_string()))?;
        }
        for d in &decls_packed {
            match *d {
                DeclPacked::Axiom { is_unsafe, name, lp_start, lp_len, ty } => {
                    w.write_decl_axiom(is_unsafe, name, lp_start, lp_len, ty)
                }
                DeclPacked::Def { safety, hints, name, lp_start, lp_len, ty, val } => {
                    w.write_decl_def(safety, hints, name, lp_start, lp_len, ty, val)
                }
                DeclPacked::Thm { name, lp_start, lp_len, ty, val } => {
                    w.write_decl_thm(name, lp_start, lp_len, ty, val)
                }
                DeclPacked::Opaque { is_unsafe, name, lp_start, lp_len, ty, val } => {
                    w.write_decl_opaque(is_unsafe, name, lp_start, lp_len, ty, val)
                }
                DeclPacked::Quot => w.write_decl_quot(),
                DeclPacked::Induct { is_unsafe, lp_start, lp_len, num_params, it_start, it_len } => {
                    w.write_decl_induct(is_unsafe, lp_start, lp_len, num_params, it_start, it_len)
                }
                DeclPacked::MutualDef { md_start, md_len } => {
                    w.write_decl_mutual_def(md_start, md_len)
                }
            }
            .map_err(|e| OleanError::Format(e.to_string()))?;
        }
        if w.len() != total {
            return Err(OleanError::Format("internal .lkir length mismatch".into()));
        }
    }

    // Validate through #![no_std] lamb-kernel-core IrView.
    let mut scratch = vec![0u32; doc.exprs.len()];
    IrView::validate(&buf, &mut scratch).map_err(|e| OleanError::Format(e.to_string()))?;
    Ok(buf)
}

// =========================================================================
// Iterative Bottom-Up Postorder Canonicalization
// =========================================================================

struct DocCanonBuilder<'a> {
    doc: &'a IrDoc,
    new_names: Vec<NameNode>,
    name_intern: HashMap<NameNode, u32>,
    old_name_map: Vec<Option<u32>>,

    new_levels: Vec<LevelNode>,
    level_intern: HashMap<LevelNode, u32>,
    old_level_map: Vec<Option<u32>>,

    new_exprs: Vec<ExprNode>,
    expr_intern: HashMap<ExprNode, u32>,
    old_expr_map: Vec<Option<u32>>,
}

impl<'a> DocCanonBuilder<'a> {
    fn new(doc: &'a IrDoc) -> Self {
        let mut name_intern = HashMap::new();
        name_intern.insert(NameNode::Anon, 0);
        let mut old_name_map = vec![None; doc.names.len()];
        if !old_name_map.is_empty() {
            old_name_map[0] = Some(0);
        }

        let mut level_intern = HashMap::new();
        level_intern.insert(LevelNode::Zero, 0);
        let mut old_level_map = vec![None; doc.levels.len()];
        if !old_level_map.is_empty() {
            old_level_map[0] = Some(0);
        }

        Self {
            doc,
            new_names: vec![NameNode::Anon],
            name_intern,
            old_name_map,
            new_levels: vec![LevelNode::Zero],
            level_intern,
            old_level_map,
            new_exprs: Vec::new(),
            expr_intern: HashMap::new(),
            old_expr_map: vec![None; doc.exprs.len()],
        }
    }

    fn visit_name(&mut self, root: u32) -> u32 {
        if let Some(id) = self.old_name_map[root as usize] {
            return id;
        }
        let mut chain = Vec::new();
        let mut cur = root;
        while self.old_name_map[cur as usize].is_none() {
            chain.push(cur);
            cur = match &self.doc.names[cur as usize] {
                NameNode::Anon => 0,
                NameNode::Str { p, .. } | NameNode::Num { p, .. } => *p,
            };
        }
        for &idx in chain.iter().rev() {
            let key = match &self.doc.names[idx as usize] {
                NameNode::Anon => NameNode::Anon,
                NameNode::Str { p, s } => NameNode::Str {
                    p: self.old_name_map[*p as usize].unwrap(),
                    s: s.clone(),
                },
                NameNode::Num { p, n } => NameNode::Num {
                    p: self.old_name_map[*p as usize].unwrap(),
                    n: *n,
                },
            };
            let new_id = if let Some(&existing) = self.name_intern.get(&key) {
                existing
            } else {
                let id = self.new_names.len() as u32;
                self.new_names.push(key.clone());
                self.name_intern.insert(key, id);
                id
            };
            self.old_name_map[idx as usize] = Some(new_id);
        }
        self.old_name_map[root as usize].unwrap()
    }

    fn visit_level(&mut self, root: u32) -> u32 {
        if let Some(id) = self.old_level_map[root as usize] {
            return id;
        }
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((idx, expanded)) = stack.pop() {
            if self.old_level_map[idx as usize].is_some() {
                continue;
            }
            if !expanded {
                stack.push((idx, true));
                match self.doc.levels[idx as usize] {
                    LevelNode::Zero | LevelNode::Param(_) => {}
                    LevelNode::Succ(a) => {
                        if self.old_level_map[a as usize].is_none() {
                            stack.push((a, false));
                        }
                    }
                    LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                        if self.old_level_map[b as usize].is_none() {
                            stack.push((b, false));
                        }
                        if self.old_level_map[a as usize].is_none() {
                            stack.push((a, false));
                        }
                    }
                }
            } else {
                let key = match self.doc.levels[idx as usize] {
                    LevelNode::Zero => LevelNode::Zero,
                    LevelNode::Succ(a) => {
                        LevelNode::Succ(self.old_level_map[a as usize].unwrap())
                    }
                    LevelNode::Max(a, b) => LevelNode::Max(
                        self.old_level_map[a as usize].unwrap(),
                        self.old_level_map[b as usize].unwrap(),
                    ),
                    LevelNode::IMax(a, b) => LevelNode::IMax(
                        self.old_level_map[a as usize].unwrap(),
                        self.old_level_map[b as usize].unwrap(),
                    ),
                    LevelNode::Param(name) => LevelNode::Param(self.visit_name(name)),
                };
                let new_id = if let Some(&existing) = self.level_intern.get(&key) {
                    existing
                } else {
                    let id = self.new_levels.len() as u32;
                    self.new_levels.push(key.clone());
                    self.level_intern.insert(key, id);
                    id
                };
                self.old_level_map[idx as usize] = Some(new_id);
            }
        }
        self.old_level_map[root as usize].unwrap()
    }

    fn visit_expr(&mut self, root: u32) -> u32 {
        if let Some(id) = self.old_expr_map[root as usize] {
            return id;
        }
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((idx, expanded)) = stack.pop() {
            if self.old_expr_map[idx as usize].is_some() {
                continue;
            }
            if !expanded {
                stack.push((idx, true));
                match &self.doc.exprs[idx as usize] {
                    ExprNode::BVar(_)
                    | ExprNode::Sort(_)
                    | ExprNode::Const { .. }
                    | ExprNode::LitNat(_)
                    | ExprNode::LitStr(_) => {}
                    ExprNode::App { fn_idx, arg_idx } => {
                        if self.old_expr_map[*arg_idx as usize].is_none() {
                            stack.push((*arg_idx, false));
                        }
                        if self.old_expr_map[*fn_idx as usize].is_none() {
                            stack.push((*fn_idx, false));
                        }
                    }
                    ExprNode::Lam { ty, body, .. } | ExprNode::Forall { ty, body, .. } => {
                        if self.old_expr_map[*body as usize].is_none() {
                            stack.push((*body, false));
                        }
                        if self.old_expr_map[*ty as usize].is_none() {
                            stack.push((*ty, false));
                        }
                    }
                    ExprNode::Let { ty, val, body, .. } => {
                        if self.old_expr_map[*body as usize].is_none() {
                            stack.push((*body, false));
                        }
                        if self.old_expr_map[*val as usize].is_none() {
                            stack.push((*val, false));
                        }
                        if self.old_expr_map[*ty as usize].is_none() {
                            stack.push((*ty, false));
                        }
                    }
                    ExprNode::Proj { s, .. } => {
                        if self.old_expr_map[*s as usize].is_none() {
                            stack.push((*s, false));
                        }
                    }
                }
            } else {
                let key = match &self.doc.exprs[idx as usize] {
                    ExprNode::BVar(v) => ExprNode::BVar(*v),
                    ExprNode::Sort(l) => ExprNode::Sort(self.visit_level(*l)),
                    ExprNode::Const { name, ls } => {
                        let nn = self.visit_name(*name);
                        let mut nls = Vec::with_capacity(ls.len());
                        for &l in ls {
                            nls.push(self.visit_level(l));
                        }
                        ExprNode::Const { name: nn, ls: nls }
                    }
                    ExprNode::App { fn_idx, arg_idx } => ExprNode::App {
                        fn_idx: self.old_expr_map[*fn_idx as usize].unwrap(),
                        arg_idx: self.old_expr_map[*arg_idx as usize].unwrap(),
                    },
                    // Alpha-normalize binder names to 0 (anon) during canon!
                    ExprNode::Lam { bi, ty, body, .. } => ExprNode::Lam {
                        name: 0,
                        bi: *bi,
                        ty: self.old_expr_map[*ty as usize].unwrap(),
                        body: self.old_expr_map[*body as usize].unwrap(),
                    },
                    ExprNode::Forall { bi, ty, body, .. } => ExprNode::Forall {
                        name: 0,
                        bi: *bi,
                        ty: self.old_expr_map[*ty as usize].unwrap(),
                        body: self.old_expr_map[*body as usize].unwrap(),
                    },
                    ExprNode::Let { non_dep, ty, val, body, .. } => ExprNode::Let {
                        name: 0,
                        non_dep: *non_dep,
                        ty: self.old_expr_map[*ty as usize].unwrap(),
                        val: self.old_expr_map[*val as usize].unwrap(),
                        body: self.old_expr_map[*body as usize].unwrap(),
                    },
                    ExprNode::LitNat(v) => ExprNode::LitNat(v.clone()),
                    ExprNode::LitStr(v) => ExprNode::LitStr(v.clone()),
                    ExprNode::Proj { sname, idx, s } => {
                        let ns = self.old_expr_map[*s as usize].unwrap();
                        let nsn = self.visit_name(*sname);
                        ExprNode::Proj {
                            sname: nsn,
                            idx: *idx,
                            s: ns,
                        }
                    }
                };
                let new_id = if let Some(&existing) = self.expr_intern.get(&key) {
                    existing
                } else {
                    let id = self.new_exprs.len() as u32;
                    self.new_exprs.push(key.clone());
                    self.expr_intern.insert(key, id);
                    id
                };
                self.old_expr_map[idx as usize] = Some(new_id);
            }
        }
        self.old_expr_map[root as usize].unwrap()
    }

    fn visit_name_list(&mut self, lps: &[u32]) -> Vec<u32> {
        lps.iter().map(|&n| self.visit_name(n)).collect()
    }
}

/// Canonicalize an `IrDoc` in exact bottom-up postorder and pack to `.lkir` bytes.
pub fn canonicalize_doc(doc: &IrDoc) -> Result<(IrDoc, Vec<u8>), OleanError> {
    let mut b = DocCanonBuilder::new(doc);
    let mut new_decls = Vec::with_capacity(doc.decls.len());

    for d in &doc.decls {
        let nd = match d {
            DeclNode::Axiom { name, lparams, ty, is_unsafe } => {
                let nn = b.visit_name(*name);
                let lps = b.visit_name_list(lparams);
                let nty = b.visit_expr(*ty);
                DeclNode::Axiom {
                    name: nn,
                    lparams: lps,
                    ty: nty,
                    is_unsafe: *is_unsafe,
                }
            }
            DeclNode::Def { name, lparams, ty, val, hints, safety } => {
                let nn = b.visit_name(*name);
                let lps = b.visit_name_list(lparams);
                let nty = b.visit_expr(*ty);
                let nval = b.visit_expr(*val);
                DeclNode::Def {
                    name: nn,
                    lparams: lps,
                    ty: nty,
                    val: nval,
                    hints: *hints,
                    safety: *safety,
                }
            }
            DeclNode::Thm { name, lparams, ty, val } => {
                let nn = b.visit_name(*name);
                let lps = b.visit_name_list(lparams);
                let nty = b.visit_expr(*ty);
                let nval = b.visit_expr(*val);
                DeclNode::Thm {
                    name: nn,
                    lparams: lps,
                    ty: nty,
                    val: nval,
                }
            }
            DeclNode::Opaque { name, lparams, ty, val, is_unsafe } => {
                let nn = b.visit_name(*name);
                let lps = b.visit_name_list(lparams);
                let nty = b.visit_expr(*ty);
                let nval = b.visit_expr(*val);
                DeclNode::Opaque {
                    name: nn,
                    lparams: lps,
                    ty: nty,
                    val: nval,
                    is_unsafe: *is_unsafe,
                }
            }
            DeclNode::Quot => DeclNode::Quot,
            DeclNode::Induct { lparams, num_params, is_unsafe, types } => {
                let lps = b.visit_name_list(lparams);
                let mut ntypes = Vec::with_capacity(types.len());
                for t in types {
                    let tn = b.visit_name(t.name);
                    let tty = b.visit_expr(t.ty);
                    let mut nctors = Vec::with_capacity(t.ctors.len());
                    for c in &t.ctors {
                        let cn = b.visit_name(c.name);
                        let cty = b.visit_expr(c.ty);
                        nctors.push(IndCtorNode { name: cn, ty: cty });
                    }
                    ntypes.push(IndTypeNode {
                        name: tn,
                        ty: tty,
                        ctors: nctors,
                    });
                }
                DeclNode::Induct {
                    lparams: lps,
                    num_params: *num_params,
                    is_unsafe: *is_unsafe,
                    types: ntypes,
                }
            }
            DeclNode::MutualDef { items } => {
                let mut nitems = Vec::with_capacity(items.len());
                for it in items {
                    let mn = b.visit_name(it.name);
                    let lps = b.visit_name_list(&it.lparams);
                    let mty = b.visit_expr(it.ty);
                    let mval = b.visit_expr(it.val);
                    nitems.push(MutDefItemNode {
                        name: mn,
                        lparams: lps,
                        ty: mty,
                        val: mval,
                        hints: it.hints,
                        safety: it.safety,
                    });
                }
                DeclNode::MutualDef { items: nitems }
            }
        };
        new_decls.push(nd);
    }

    let canon_doc = IrDoc {
        names: b.new_names,
        levels: b.new_levels,
        exprs: b.new_exprs,
        decls: new_decls,
    };
    let bin = pack_to_bin(&canon_doc)?;
    Ok((canon_doc, bin))
}

/// Unpack a validated `IrView` into an owned `IrDoc`.
pub fn unpack_from_view(view: &IrView<'_>) -> IrDoc {
    let mut names = Vec::with_capacity(view.n_names() as usize);
    for i in 0..view.n_names() {
        let n = match view.name(i).unwrap() {
            NameRef::Anon => NameNode::Anon,
            NameRef::Str { parent, seg } => NameNode::Str {
                p: parent,
                s: seg.to_string(),
            },
            NameRef::Num { parent, num } => NameNode::Num { p: parent, n: num },
        };
        names.push(n);
    }

    let mut levels = Vec::with_capacity(view.n_levels() as usize);
    for i in 0..view.n_levels() {
        let l = match view.level(i).unwrap() {
            LevelRef::Zero => LevelNode::Zero,
            LevelRef::Succ(a) => LevelNode::Succ(a),
            LevelRef::Max(a, b) => LevelNode::Max(a, b),
            LevelRef::IMax(a, b) => LevelNode::IMax(a, b),
            LevelRef::Param(name) => LevelNode::Param(name),
        };
        levels.push(l);
    }

    let mut exprs = Vec::with_capacity(view.n_exprs() as usize);
    for i in 0..view.n_exprs() {
        let e = match view.expr(i).unwrap() {
            ExprRef::BVar(v) => ExprNode::BVar(v),
            ExprRef::Sort(l) => ExprNode::Sort(l),
            ExprRef::Const {
                name,
                levels_start,
                levels_len,
            } => ExprNode::Const {
                name,
                ls: view.level_list_iter(levels_start, levels_len).collect(),
            },
            ExprRef::App { fn_expr, arg_expr } => ExprNode::App {
                fn_idx: fn_expr,
                arg_idx: arg_expr,
            },
            ExprRef::Lam { name, bi, ty, body } => ExprNode::Lam { name, bi, ty, body },
            ExprRef::Forall { name, bi, ty, body } => ExprNode::Forall { name, bi, ty, body },
            ExprRef::Let {
                name,
                non_dep,
                ty,
                val,
                body,
            } => ExprNode::Let {
                name,
                non_dep,
                ty,
                val,
                body,
            },
            ExprRef::LitNat(v) => ExprNode::LitNat(v.to_string()),
            ExprRef::LitStr(v) => ExprNode::LitStr(v.to_string()),
            ExprRef::Proj {
                type_name,
                field_idx,
                struct_expr,
            } => ExprNode::Proj {
                sname: type_name,
                idx: field_idx,
                s: struct_expr,
            },
        };
        exprs.push(e);
    }

    let mut decls = Vec::with_capacity(view.n_decls() as usize);
    for i in 0..view.n_decls() {
        let d = match view.decl(i).unwrap() {
            DeclRef::Axiom {
                name,
                lparams_start,
                lparams_len,
                ty,
                is_unsafe,
            } => DeclNode::Axiom {
                name,
                lparams: view.name_list_iter(lparams_start, lparams_len).collect(),
                ty,
                is_unsafe,
            },
            DeclRef::Def {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
                hints,
                safety,
            } => DeclNode::Def {
                name,
                lparams: view.name_list_iter(lparams_start, lparams_len).collect(),
                ty,
                val,
                hints,
                safety,
            },
            DeclRef::Thm {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => DeclNode::Thm {
                name,
                lparams: view.name_list_iter(lparams_start, lparams_len).collect(),
                ty,
                val,
            },
            DeclRef::Opaque {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
                is_unsafe,
            } => DeclNode::Opaque {
                name,
                lparams: view.name_list_iter(lparams_start, lparams_len).collect(),
                ty,
                val,
                is_unsafe,
            },
            DeclRef::Quot => DeclNode::Quot,
            DeclRef::Induct {
                lparams_start,
                lparams_len,
                num_params,
                ind_type_start,
                ind_type_len,
                is_unsafe,
            } => {
                let mut types = Vec::with_capacity(ind_type_len as usize);
                for ti in ind_type_start..(ind_type_start + ind_type_len) {
                    let it = view.ind_type(ti).unwrap();
                    let mut ctors = Vec::with_capacity(it.ctor_len as usize);
                    for ci in it.ctor_start..(it.ctor_start + it.ctor_len) {
                        let ic = view.ind_ctor(ci).unwrap();
                        ctors.push(IndCtorNode {
                            name: ic.name,
                            ty: ic.ty,
                        });
                    }
                    types.push(IndTypeNode {
                        name: it.name,
                        ty: it.ty,
                        ctors,
                    });
                }
                DeclNode::Induct {
                    lparams: view.name_list_iter(lparams_start, lparams_len).collect(),
                    num_params,
                    is_unsafe,
                    types,
                }
            }
            DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            } => {
                let mut items = Vec::with_capacity(mut_def_len as usize);
                for mi in mut_def_start..(mut_def_start + mut_def_len) {
                    let md = view.mut_def(mi).unwrap();
                    items.push(MutDefItemNode {
                        name: md.name,
                        lparams: view
                            .name_list_iter(md.lparams_start, md.lparams_len)
                            .collect(),
                        ty: md.ty,
                        val: md.val,
                        hints: md.hints,
                        safety: md.safety,
                    });
                }
                DeclNode::MutualDef { items }
            }
        };
        decls.push(d);
    }

    IrDoc {
        names,
        levels,
        exprs,
        decls,
    }
}

fn push_u32_list(out: &mut String, xs: &[u32]) {
    out.push('[');
    for (i, &x) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{}", x);
    }
    out.push(']');
}

fn push_ind_types(out: &mut String, types: &[IndTypeNode]) {
    out.push('[');
    for (ti, t) in types.iter().enumerate() {
        if ti > 0 {
            out.push(',');
        }
        out.push_str("{\"ctors\":[");
        for (ci, c) in t.ctors.iter().enumerate() {
            if ci > 0 {
                out.push(',');
            }
            let _ = write!(out, "{{\"name\":{},\"ty\":{}}}", c.name, c.ty);
        }
        let _ = write!(out, "],\"name\":{},\"ty\":{}}}", t.name, t.ty);
    }
    out.push(']');
}

fn push_mut_def_items(out: &mut String, items: &[MutDefItemNode]) {
    out.push('[');
    for (ii, it) in items.iter().enumerate() {
        if ii > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"hint_height\":{},\"hints\":\"{}\",\"lparams\":",
            it.hints.height_u32(),
            it.hints.kind_str()
        );
        push_u32_list(out, &it.lparams);
        let _ = write!(
            out,
            ",\"name\":{},\"safety\":\"{}\",\"ty\":{},\"val\":{}}}",
            it.name,
            it.safety.as_str(),
            it.ty,
            it.val
        );
    }
    out.push(']');
}

/// Emit canonical pure-ASCII, sorted-key, compact LF-terminated `lamb_lean_ir_v1` JSON.
pub fn emit_canonical_json(doc: &IrDoc) -> String {
    let mut out = String::new();
    out.push_str("{\"decls\":[");
    for (i, d) in doc.decls.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        match d {
            DeclNode::Axiom { name, lparams, ty, is_unsafe } => {
                out.push_str("{\"k\":\"axiom\",\"lparams\":");
                push_u32_list(&mut out, lparams);
                let _ = write!(out, ",\"name\":{},\"ty\":{},\"unsafe\":{}}}", name, ty, is_unsafe);
            }
            DeclNode::Def { name, lparams, ty, val, hints, safety } => {
                let _ = write!(
                    out,
                    "{{\"hint_height\":{},\"hints\":\"{}\",\"k\":\"def\",\"lparams\":",
                    hints.height_u32(),
                    hints.kind_str()
                );
                push_u32_list(&mut out, lparams);
                let _ = write!(
                    out,
                    ",\"name\":{},\"safety\":\"{}\",\"ty\":{},\"val\":{}}}",
                    name,
                    safety.as_str(),
                    ty,
                    val
                );
            }
            DeclNode::Thm { name, lparams, ty, val } => {
                out.push_str("{\"k\":\"thm\",\"lparams\":");
                push_u32_list(&mut out, lparams);
                let _ = write!(out, ",\"name\":{},\"ty\":{},\"val\":{}}}", name, ty, val);
            }
            DeclNode::Opaque { name, lparams, ty, val, is_unsafe } => {
                out.push_str("{\"k\":\"opaque\",\"lparams\":");
                push_u32_list(&mut out, lparams);
                let _ = write!(
                    out,
                    ",\"name\":{},\"ty\":{},\"unsafe\":{},\"val\":{}}}",
                    name, ty, is_unsafe, val
                );
            }
            DeclNode::Quot => out.push_str("{\"k\":\"quot\"}"),
            DeclNode::Induct { lparams, num_params, is_unsafe, types } => {
                out.push_str("{\"k\":\"induct\",\"lparams\":");
                push_u32_list(&mut out, lparams);
                let _ = write!(out, ",\"num_params\":{},\"types\":", num_params);
                push_ind_types(&mut out, types);
                let _ = write!(out, ",\"unsafe\":{}}}", is_unsafe);
            }
            DeclNode::MutualDef { items } => {
                out.push_str("{\"items\":");
                push_mut_def_items(&mut out, items);
                out.push_str(",\"k\":\"mutual_def\"}");
            }
        }
    }

    out.push_str("],\"exprs\":[");
    for (i, e) in doc.exprs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        match e {
            ExprNode::BVar(v) => {
                let _ = write!(out, "{{\"i\":{},\"k\":\"bvar\"}}", v);
            }
            ExprNode::Sort(l) => {
                let _ = write!(out, "{{\"k\":\"sort\",\"l\":{}}}", l);
            }
            ExprNode::Const { name, ls } => {
                out.push_str("{\"k\":\"const\",\"ls\":");
                push_u32_list(&mut out, ls);
                let _ = write!(out, ",\"name\":{}}}", name);
            }
            ExprNode::App { fn_idx, arg_idx } => {
                let _ = write!(out, "{{\"arg\":{},\"fn\":{},\"k\":\"app\"}}", arg_idx, fn_idx);
            }
            ExprNode::Lam { name, bi, ty, body } => {
                let _ = write!(
                    out,
                    "{{\"bi\":\"{}\",\"body\":{},\"k\":\"lam\",\"name\":{},\"ty\":{}}}",
                    bi.as_str(),
                    body,
                    name,
                    ty
                );
            }
            ExprNode::Forall { name, bi, ty, body } => {
                let _ = write!(
                    out,
                    "{{\"bi\":\"{}\",\"body\":{},\"k\":\"forall\",\"name\":{},\"ty\":{}}}",
                    bi.as_str(),
                    body,
                    name,
                    ty
                );
            }
            ExprNode::Let { name, non_dep, ty, val, body } => {
                let _ = write!(
                    out,
                    "{{\"body\":{},\"k\":\"let\",\"name\":{},\"non_dep\":{},\"ty\":{},\"val\":{}}}",
                    body, name, non_dep, ty, val
                );
            }
            ExprNode::LitNat(v) => {
                out.push_str("{\"k\":\"lit_nat\",\"v\":");
                write_json_string(&mut out, v);
                out.push('}');
            }
            ExprNode::LitStr(v) => {
                out.push_str("{\"k\":\"lit_str\",\"v\":");
                write_json_string(&mut out, v);
                out.push('}');
            }
            ExprNode::Proj { sname, idx, s } => {
                let _ = write!(
                    out,
                    "{{\"idx\":{},\"k\":\"proj\",\"s\":{},\"sname\":{}}}",
                    idx, s, sname
                );
            }
        }
    }

    out.push_str("],\"levels\":[");
    for (i, l) in doc.levels.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        match l {
            LevelNode::Zero => out.push_str("{\"k\":\"zero\"}"),
            LevelNode::Succ(a) => {
                let _ = write!(out, "{{\"a\":{},\"k\":\"succ\"}}", a);
            }
            LevelNode::Max(a, b) => {
                let _ = write!(out, "{{\"a\":{},\"b\":{},\"k\":\"max\"}}", a, b);
            }
            LevelNode::IMax(a, b) => {
                let _ = write!(out, "{{\"a\":{},\"b\":{},\"k\":\"imax\"}}", a, b);
            }
            LevelNode::Param(name) => {
                let _ = write!(out, "{{\"k\":\"param\",\"name\":{}}}", name);
            }
        }
    }

    out.push_str("],\"names\":[");
    for (i, n) in doc.names.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        match n {
            NameNode::Anon => out.push_str("{\"k\":\"anon\"}"),
            NameNode::Str { p, s } => {
                let _ = write!(out, "{{\"k\":\"str\",\"p\":{},\"s\":", p);
                write_json_string(&mut out, s);
                out.push('}');
            }
            NameNode::Num { p, n } => {
                let _ = write!(out, "{{\"k\":\"num\",\"n\":{},\"p\":{}}}", n, p);
            }
        }
    }

    out.push_str("],\"schema\":\"lamb_lean_ir_v1\"}\n");
    out
}
