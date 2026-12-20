//! Fixed-buffer `#![no_std]` writer for `lamb_lean_ir_v1` binary (`.lkir`) files.

use super::{BinderInfo, DeclSafety, IrError, IrHeader, RedHints, IR_MAGIC};

/// Zero-allocation little-endian binary writer over a caller-supplied `&mut [u8]`.
pub struct BufWriter<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> BufWriter<'a> {
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    pub fn len(&self) -> usize {
        self.pos
    }

    pub fn is_empty(&self) -> bool {
        self.pos == 0
    }

    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.pos]
    }

    pub fn into_slice(self) -> &'a [u8] {
        &self.buf[..self.pos]
    }

    pub fn write_bytes(&mut self, data: &[u8]) -> Result<(), IrError> {
        let end = self.pos.checked_add(data.len()).ok_or(IrError::SizeOverflow)?;
        if end > self.buf.len() {
            return Err(IrError::BufferTooSmall {
                needed: end,
                available: self.buf.len(),
            });
        }
        self.buf[self.pos..end].copy_from_slice(data);
        self.pos = end;
        Ok(())
    }

    pub fn write_u32(&mut self, v: u32) -> Result<(), IrError> {
        self.write_bytes(&v.to_le_bytes())
    }

    pub fn write_u32s(&mut self, vals: &[u32]) -> Result<(), IrError> {
        for &v in vals {
            self.write_u32(v)?;
        }
        Ok(())
    }

    pub fn write_header(&mut self, h: &IrHeader) -> Result<(), IrError> {
        self.write_bytes(&IR_MAGIC)?;
        self.write_u32s(&[
            h.version,
            h.flags,
            h.n_strings_bytes,
            h.n_names,
            h.n_levels,
            h.n_level_lists,
            h.n_name_lists,
            h.n_exprs,
            h.n_decls,
            h.n_ind_types,
            h.n_ind_ctors,
            h.n_mut_defs,
            0, // reserved0
            0, // reserved1
        ])
    }

    // --- Name records (16 bytes: [tag, a, b, c]) ---

    pub fn write_name_anon(&mut self) -> Result<(), IrError> {
        self.write_u32s(&[0, 0, 0, 0])
    }

    pub fn write_name_str(&mut self, parent: u32, str_off: u32, str_len: u32) -> Result<(), IrError> {
        self.write_u32s(&[1, parent, str_off, str_len])
    }

    pub fn write_name_num(&mut self, parent: u32, num: u64) -> Result<(), IrError> {
        let lo = num as u32;
        let hi = (num >> 32) as u32;
        self.write_u32s(&[2, parent, lo, hi])
    }

    // --- Level records (12 bytes: [tag, a, b]) ---

    pub fn write_level_zero(&mut self) -> Result<(), IrError> {
        self.write_u32s(&[0, 0, 0])
    }

    pub fn write_level_succ(&mut self, inner: u32) -> Result<(), IrError> {
        self.write_u32s(&[1, inner, 0])
    }

    pub fn write_level_max(&mut self, lhs: u32, rhs: u32) -> Result<(), IrError> {
        self.write_u32s(&[2, lhs, rhs])
    }

    pub fn write_level_imax(&mut self, lhs: u32, rhs: u32) -> Result<(), IrError> {
        self.write_u32s(&[3, lhs, rhs])
    }

    pub fn write_level_param(&mut self, name: u32) -> Result<(), IrError> {
        self.write_u32s(&[4, name, 0])
    }

    // --- Expr records (24 bytes: [tag, flags, a, b, c, d]) ---

    pub fn write_expr_bvar(&mut self, idx: u32) -> Result<(), IrError> {
        self.write_u32s(&[0, 0, idx, 0, 0, 0])
    }

    pub fn write_expr_sort(&mut self, level: u32) -> Result<(), IrError> {
        self.write_u32s(&[1, 0, level, 0, 0, 0])
    }

    pub fn write_expr_const(&mut self, name: u32, lvl_start: u32, lvl_len: u32) -> Result<(), IrError> {
        self.write_u32s(&[2, 0, name, lvl_start, lvl_len, 0])
    }

    pub fn write_expr_app(&mut self, fn_expr: u32, arg_expr: u32) -> Result<(), IrError> {
        self.write_u32s(&[3, 0, fn_expr, arg_expr, 0, 0])
    }

    pub fn write_expr_lam(&mut self, bi: BinderInfo, name: u32, ty: u32, body: u32) -> Result<(), IrError> {
        self.write_u32s(&[4, bi.as_u32(), name, ty, body, 0])
    }

    pub fn write_expr_forall(&mut self, bi: BinderInfo, name: u32, ty: u32, body: u32) -> Result<(), IrError> {
        self.write_u32s(&[5, bi.as_u32(), name, ty, body, 0])
    }

    pub fn write_expr_let(
        &mut self,
        non_dep: bool,
        name: u32,
        ty: u32,
        val: u32,
        body: u32,
    ) -> Result<(), IrError> {
        self.write_u32s(&[6, u32::from(non_dep), name, ty, val, body])
    }

    pub fn write_expr_lit_nat(&mut self, str_off: u32, str_len: u32) -> Result<(), IrError> {
        self.write_u32s(&[7, 0, str_off, str_len, 0, 0])
    }

    pub fn write_expr_lit_str(&mut self, str_off: u32, str_len: u32) -> Result<(), IrError> {
        self.write_u32s(&[8, 0, str_off, str_len, 0, 0])
    }

    pub fn write_expr_proj(&mut self, type_name: u32, field_idx: u32, struct_expr: u32) -> Result<(), IrError> {
        self.write_u32s(&[9, 0, type_name, field_idx, struct_expr, 0])
    }

    // --- Inductive / MutualDef records ---

    pub fn write_ind_ctor(&mut self, ctor_name: u32, ctor_ty: u32) -> Result<(), IrError> {
        self.write_u32s(&[ctor_name, ctor_ty])
    }

    pub fn write_ind_type(
        &mut self,
        name: u32,
        ty: u32,
        ctor_start: u32,
        ctor_len: u32,
    ) -> Result<(), IrError> {
        self.write_u32s(&[name, ty, ctor_start, ctor_len])
    }

    pub fn write_mut_def(
        &mut self,
        name: u32,
        lp_start: u32,
        lp_len: u32,
        ty: u32,
        val: u32,
        hints: RedHints,
        safety: DeclSafety,
    ) -> Result<(), IrError> {
        self.write_u32s(&[
            name,
            lp_start,
            lp_len,
            ty,
            val,
            hints.kind_u32(),
            hints.height_u32(),
            safety.as_u32(),
        ])
    }

    // --- Decl records (32 bytes: [tag, flags, a, b, c, d, e, f]) ---

    pub fn write_decl_axiom(
        &mut self,
        is_unsafe: bool,
        name: u32,
        lp_start: u32,
        lp_len: u32,
        ty: u32,
    ) -> Result<(), IrError> {
        self.write_u32s(&[0, u32::from(is_unsafe), name, lp_start, lp_len, ty, 0, 0])
    }

    pub fn write_decl_def(
        &mut self,
        safety: DeclSafety,
        hints: RedHints,
        name: u32,
        lp_start: u32,
        lp_len: u32,
        ty: u32,
        val: u32,
    ) -> Result<(), IrError> {
        let flags = safety.as_u32() | (hints.kind_u32() << 8);
        self.write_u32s(&[1, flags, name, lp_start, lp_len, ty, val, hints.height_u32()])
    }

    pub fn write_decl_thm(
        &mut self,
        name: u32,
        lp_start: u32,
        lp_len: u32,
        ty: u32,
        val: u32,
    ) -> Result<(), IrError> {
        self.write_u32s(&[2, 0, name, lp_start, lp_len, ty, val, 0])
    }

    pub fn write_decl_opaque(
        &mut self,
        is_unsafe: bool,
        name: u32,
        lp_start: u32,
        lp_len: u32,
        ty: u32,
        val: u32,
    ) -> Result<(), IrError> {
        self.write_u32s(&[3, u32::from(is_unsafe), name, lp_start, lp_len, ty, val, 0])
    }

    pub fn write_decl_quot(&mut self) -> Result<(), IrError> {
        self.write_u32s(&[4, 0, 0, 0, 0, 0, 0, 0])
    }

    pub fn write_decl_induct(
        &mut self,
        is_unsafe: bool,
        lp_start: u32,
        lp_len: u32,
        num_params: u32,
        ind_type_start: u32,
        ind_type_len: u32,
    ) -> Result<(), IrError> {
        self.write_u32s(&[
            5,
            u32::from(is_unsafe),
            lp_start,
            lp_len,
            num_params,
            ind_type_start,
            ind_type_len,
            0,
        ])
    }

    pub fn write_decl_mutual_def(
        &mut self,
        mut_def_start: u32,
        mut_def_len: u32,
    ) -> Result<(), IrError> {
        self.write_u32s(&[6, 0, mut_def_start, mut_def_len, 0, 0, 0, 0])
    }
}
