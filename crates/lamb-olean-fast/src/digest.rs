//! SHA-256 of the canonical v1 encoding, with bounded buffering.
use crate::ir::{BinderInfo, DeclRef, DeclSafety, ExprRef, IrView, LevelRef, NameRef, RedHints};
use lamb_kernel_core::ir::{sha256_hex, IrError, IrHeader, IR_MAGIC, IR_VERSION};
use lamb_olean_adapter::{ExprNode, NameNode};
use ring::digest::{Context, SHA256};

#[inline]
fn hash_str(s: &str) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64 ^ (s.len() as u64);
    let chunks = s.as_bytes().chunks_exact(8);
    let rem = chunks.remainder();
    for c in chunks {
        h = (h ^ u64::from_le_bytes(c.try_into().unwrap())).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    if !rem.is_empty() {
        let mut tail = [0u8; 8];
        tail[..rem.len()].copy_from_slice(rem);
        h = (h ^ u64::from_le_bytes(tail)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    h ^ (h >> 32)
}

/// Flat open-addressed string pool (zero SipHash, zero key copies).
struct StrPool<'a> {
    buckets: Vec<u32>,
    entries: Vec<(&'a str, u32)>,
}

impl<'a> StrPool<'a> {
    fn new(est: usize) -> Self {
        let cap = est.saturating_mul(2).next_power_of_two().max(64);
        let mut pool = Self {
            buckets: vec![u32::MAX; cap],
            entries: Vec::with_capacity(est.max(8)),
        };
        pool.entries.push(("", 0));
        let slot = (hash_str("") as usize) & (cap - 1);
        pool.buckets[slot] = 0;
        pool
    }

    #[inline]
    fn rehash(&mut self) {
        let cap = self.buckets.len() * 2;
        let mask = cap - 1;
        self.buckets.clear();
        self.buckets.resize(cap, u32::MAX);
        for (idx, (s, _)) in self.entries.iter().enumerate() {
            let mut slot = (hash_str(s) as usize) & mask;
            while self.buckets[slot] != u32::MAX {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = idx as u32;
        }
    }

    #[inline]
    fn intern(&mut self, s: &'a str, bytes: &mut u32) -> Result<bool, IrError> {
        if self.entries.len() * 4 >= self.buckets.len() * 3 {
            self.rehash();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash_str(s) as usize) & mask;
        loop {
            let cur = self.buckets[slot];
            if cur == u32::MAX {
                let len = u32::try_from(s.len()).map_err(|_| IrError::SizeOverflow)?;
                let off = *bytes;
                *bytes = bytes.checked_add(len).ok_or(IrError::SizeOverflow)?;
                let id = self.entries.len() as u32;
                self.entries.push((s, off));
                self.buckets[slot] = id;
                return Ok(true);
            }
            if self.entries[cur as usize].0 == s {
                return Ok(false);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn lookup(&self, s: &str) -> (u32, u32) {
        let mask = self.buckets.len() - 1;
        let mut slot = (hash_str(s) as usize) & mask;
        loop {
            let cur = self.buckets[slot] as usize;
            let (entry, off) = self.entries[cur];
            if entry == s {
                return (off, entry.len() as u32);
            }
            slot = (slot + 1) & mask;
        }
    }
}

struct DigestWriter {
    context: Context,
    buffer: [u8; 32768],
    cursor: usize,
    size: usize,
}

impl DigestWriter {
    fn flush(&mut self) {
        self.context.update(&self.buffer[..self.cursor]);
        self.cursor = 0;
    }

    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), IrError> {
        self.size = self
            .size
            .checked_add(bytes.len())
            .ok_or(IrError::SizeOverflow)?;
        if self.buffer.len() - self.cursor < bytes.len() {
            self.flush();
            if bytes.len() > self.buffer.len() {
                self.context.update(bytes);
                return Ok(());
            }
        }
        self.buffer[self.cursor..self.cursor + bytes.len()].copy_from_slice(bytes);
        self.cursor += bytes.len();
        Ok(())
    }

    #[inline(always)]
    fn write_u32(&mut self, n: u32) -> Result<(), IrError> {
        self.write_bytes(&n.to_le_bytes())
    }
}

include!(concat!(env!("OUT_DIR"), "/writer.rs"));

pub(super) fn canonical(v: &IrView<'_>) -> Result<(String, usize), IrError> {
    let mut pool = StrPool::new(v.doc.names.len());
    let mut n_strings_bytes = 0u32;
    let segments = v.doc.names.iter().filter_map(|n| match n {
        NameNode::Str { s, .. } => Some(s.as_str()),
        _ => None,
    });
    let literals = v.doc.exprs.iter().filter_map(|e| match e {
        ExprNode::LitNat(s) | ExprNode::LitStr(s) => Some(s.as_str()),
        _ => None,
    });
    for s in segments.chain(literals) {
        let _ = pool.intern(s, &mut n_strings_bytes)?;
    }
    let header = IrHeader {
        version: IR_VERSION,
        flags: 0,
        n_strings_bytes,
        n_names: v.n_names(),
        n_levels: v.n_levels(),
        n_exprs: v.n_exprs(),
        n_decls: v.n_decls(),
        n_level_lists: v.levels.len() as u32,
        n_name_lists: v.params.len() as u32,
        n_ind_types: v.types.len() as u32,
        n_ind_ctors: v.ctors.len() as u32,
        n_mut_defs: v.items.len() as u32,
    };
    let size = header.total_bytes()?;
    let mut w = DigestWriter {
        context: Context::new(&SHA256),
        buffer: [0; 32768],
        cursor: 0,
        size: 0,
    };
    w.write_header(&header)?;
    for &(s, _) in &pool.entries[1..] {
        w.write_bytes(s.as_bytes())?;
    }
    for i in 0..v.n_names() {
        match v.name(i).unwrap() {
            NameRef::Anon => w.write_name_anon(),
            NameRef::Str { parent, seg } => {
                let (off, len) = pool.lookup(seg);
                w.write_name_str(parent, off, len)
            }
            NameRef::Num { parent, num } => w.write_name_num(parent, num),
        }?;
    }
    for i in 0..v.n_levels() {
        match v.level(i).unwrap() {
            LevelRef::Zero => w.write_level_zero(),
            LevelRef::Succ(a) => w.write_level_succ(a),
            LevelRef::Max(a, b) => w.write_level_max(a, b),
            LevelRef::IMax(a, b) => w.write_level_imax(a, b),
            LevelRef::Param(n) => w.write_level_param(n),
        }?;
    }
    w.write_u32s(&v.levels)?;
    w.write_u32s(&v.params)?;
    for i in 0..v.n_exprs() {
        match v.expr(i).unwrap() {
            ExprRef::BVar(i) => w.write_expr_bvar(i),
            ExprRef::Sort(l) => w.write_expr_sort(l),
            ExprRef::Const {
                name,
                levels_start,
                levels_len,
            } => w.write_expr_const(name, levels_start, levels_len),
            ExprRef::App { fn_expr, arg_expr } => w.write_expr_app(fn_expr, arg_expr),
            ExprRef::Lam { bi, name, ty, body } => w.write_expr_lam(bi, name, ty, body),
            ExprRef::Forall { bi, name, ty, body } => w.write_expr_forall(bi, name, ty, body),
            ExprRef::Let {
                non_dep,
                name,
                ty,
                val,
                body,
            } => w.write_expr_let(non_dep, name, ty, val, body),
            ExprRef::Proj {
                type_name,
                field_idx,
                struct_expr,
            } => w.write_expr_proj(type_name, field_idx, struct_expr),
            ExprRef::LitNat(s) => {
                let (off, len) = pool.lookup(s);
                w.write_expr_lit_nat(off, len)
            }
            ExprRef::LitStr(s) => {
                let (off, len) = pool.lookup(s);
                w.write_expr_lit_str(off, len)
            }
        }?;
    }
    for c in &v.ctors {
        w.write_ind_ctor(c.name, c.ty)?;
    }
    for t in &v.types {
        w.write_ind_type(t.name, t.ty, t.ctor_start, t.ctor_len)?;
    }
    for m in &v.items {
        w.write_mut_def(
            m.name,
            m.lparams_start,
            m.lparams_len,
            m.ty,
            m.val,
            m.hints,
            m.safety,
        )?;
    }
    for &d in &v.decls {
        match d {
            DeclRef::Axiom {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
            } => w.write_decl_axiom(is_unsafe, name, lparams_start, lparams_len, ty),
            DeclRef::Def {
                safety,
                hints,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => w.write_decl_def(safety, hints, name, lparams_start, lparams_len, ty, val),
            DeclRef::Thm {
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => w.write_decl_thm(name, lparams_start, lparams_len, ty, val),
            DeclRef::Opaque {
                is_unsafe,
                name,
                lparams_start,
                lparams_len,
                ty,
                val,
            } => w.write_decl_opaque(is_unsafe, name, lparams_start, lparams_len, ty, val),
            DeclRef::Quot => w.write_decl_quot(),
            DeclRef::Induct {
                is_unsafe,
                lparams_start,
                lparams_len,
                num_params,
                ind_type_start,
                ind_type_len,
            } => w.write_decl_induct(
                is_unsafe,
                lparams_start,
                lparams_len,
                num_params,
                ind_type_start,
                ind_type_len,
            ),
            DeclRef::MutualDef {
                mut_def_start,
                mut_def_len,
            } => w.write_decl_mutual_def(mut_def_start, mut_def_len),
        }?;
    }
    if w.size != size {
        return Err(IrError::SizeOverflow);
    }
    w.flush();
    let bytes = w.context.finish();
    let hash = sha256_hex(bytes.as_ref().try_into().unwrap());
    Ok((String::from_utf8(hash.to_vec()).unwrap(), size))
}
