//! Comprehensive `#![no_std]`, zero-`alloc` unit test suite for `lamb-kernel-core`.

use core::cmp::Ordering;

use crate::ir::{
    BinderInfo, BufWriter, DeclSafety, IrHeader, IrView, RedHints, IR_VERSION,
};
use crate::level;
use crate::primitives::{BigNatSlice, BumpArena, FlatStack, HashConsLevel, InternPool};
use crate::{check_lkir_in_arena, CheckConfig, CheckOutcome, ErrorKind, ARENA_PRIMITIVE_NAMES};

// ---------------------------------------------------------------------------
// Compact zero-alloc IR builder for tests (fixed arrays, zero `alloc`)
// ---------------------------------------------------------------------------

struct TestIrBuilder {
    strings: [u8; 4096],
    strings_len: usize,
    names: [[u32; 4]; 128],
    n_names: u32,
    levels: [[u32; 3]; 64],
    n_levels: u32,
    level_lists: [u32; 128],
    n_level_lists: u32,
    name_lists: [u32; 128],
    n_name_lists: u32,
    exprs: [[u32; 6]; 256],
    n_exprs: u32,
    ind_ctors: [[u32; 2]; 64],
    n_ind_ctors: u32,
    ind_types: [[u32; 4]; 32],
    n_ind_types: u32,
    mut_defs: [[u32; 8]; 16],
    n_mut_defs: u32,
    decls: [[u32; 8]; 64],
    n_decls: u32,
}

#[allow(dead_code)]
impl TestIrBuilder {
    fn new() -> Self {
        let mut b = Self {
            strings: [0u8; 4096],
            strings_len: 0,
            names: [[0u32; 4]; 128],
            n_names: 0,
            levels: [[0u32; 3]; 64],
            n_levels: 0,
            level_lists: [0u32; 128],
            n_level_lists: 0,
            name_lists: [0u32; 128],
            n_name_lists: 0,
            exprs: [[0u32; 6]; 256],
            n_exprs: 0,
            ind_ctors: [[0u32; 2]; 64],
            n_ind_ctors: 0,
            ind_types: [[0u32; 4]; 32],
            n_ind_types: 0,
            mut_defs: [[0u32; 8]; 16],
            n_mut_defs: 0,
            decls: [[0u32; 8]; 64],
            n_decls: 0,
        };
        // names[0] = anon, levels[0] = zero
        b.n_names = 1;
        b.n_levels = 1;
        b
    }

    fn push_str(&mut self, s: &str) -> (u32, u32) {
        let bytes = s.as_bytes();
        let off = self.strings_len as u32;
        let end = self.strings_len + bytes.len();
        self.strings[self.strings_len..end].copy_from_slice(bytes);
        self.strings_len = end;
        (off, bytes.len() as u32)
    }

    fn name_str(&mut self, parent: u32, seg: &str) -> u32 {
        let (off, len) = self.push_str(seg);
        let idx = self.n_names;
        self.names[idx as usize] = [1, parent, off, len];
        self.n_names += 1;
        idx
    }

    fn path(&mut self, segs: &[&str]) -> u32 {
        let mut cur = 0u32;
        for &s in segs {
            cur = self.name_str(cur, s);
        }
        cur
    }

    fn lvl_zero(&self) -> u32 {
        0
    }

    fn lvl_succ(&mut self, a: u32) -> u32 {
        let idx = self.n_levels;
        self.levels[idx as usize] = [1, a, 0];
        self.n_levels += 1;
        idx
    }

    fn lvl_max(&mut self, a: u32, b: u32) -> u32 {
        let idx = self.n_levels;
        self.levels[idx as usize] = [2, a, b];
        self.n_levels += 1;
        idx
    }

    fn lvl_imax(&mut self, a: u32, b: u32) -> u32 {
        let idx = self.n_levels;
        self.levels[idx as usize] = [3, a, b];
        self.n_levels += 1;
        idx
    }

    fn lvl_param(&mut self, name: u32) -> u32 {
        let idx = self.n_levels;
        self.levels[idx as usize] = [4, name, 0];
        self.n_levels += 1;
        idx
    }

    fn push_lvl_list(&mut self, ls: &[u32]) -> (u32, u32) {
        let start = self.n_level_lists;
        for &l in ls {
            self.level_lists[self.n_level_lists as usize] = l;
            self.n_level_lists += 1;
        }
        (start, ls.len() as u32)
    }

    fn push_name_list(&mut self, ns: &[u32]) -> (u32, u32) {
        let start = self.n_name_lists;
        for &n in ns {
            self.name_lists[self.n_name_lists as usize] = n;
            self.n_name_lists += 1;
        }
        (start, ns.len() as u32)
    }

    fn e_bvar(&mut self, i: u32) -> u32 {
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [0, 0, i, 0, 0, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_sort(&mut self, lvl: u32) -> u32 {
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [1, 0, lvl, 0, 0, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_const(&mut self, name: u32, ls: &[u32]) -> u32 {
        let (s, l) = self.push_lvl_list(ls);
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [2, 0, name, s, l, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_app(&mut self, f: u32, a: u32) -> u32 {
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [3, 0, f, a, 0, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_apps(&mut self, mut f: u32, args: &[u32]) -> u32 {
        for &a in args {
            f = self.e_app(f, a);
        }
        f
    }

    fn e_lam(&mut self, bi: BinderInfo, name: u32, ty: u32, body: u32) -> u32 {
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [4, bi.as_u32(), name, ty, body, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_forall(&mut self, bi: BinderInfo, name: u32, ty: u32, body: u32) -> u32 {
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [5, bi.as_u32(), name, ty, body, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_let(&mut self, non_dep: bool, name: u32, ty: u32, val: u32, body: u32) -> u32 {
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [6, u32::from(non_dep), name, ty, val, body];
        self.n_exprs += 1;
        idx
    }

    fn e_lit_nat(&mut self, dec: &str) -> u32 {
        let (off, len) = self.push_str(dec);
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [7, 0, off, len, 0, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_lit_str(&mut self, s: &str) -> u32 {
        let (off, len) = self.push_str(s);
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [8, 0, off, len, 0, 0];
        self.n_exprs += 1;
        idx
    }

    fn e_proj(&mut self, sname: u32, field_idx: u32, s: u32) -> u32 {
        let idx = self.n_exprs;
        self.exprs[idx as usize] = [9, 0, sname, field_idx, s, 0];
        self.n_exprs += 1;
        idx
    }

    fn d_axiom(&mut self, is_unsafe: bool, name: u32, lparams: &[u32], ty: u32) {
        let (s, l) = self.push_name_list(lparams);
        let idx = self.n_decls;
        self.decls[idx as usize] = [0, u32::from(is_unsafe), name, s, l, ty, 0, 0];
        self.n_decls += 1;
    }

    fn d_def(
        &mut self,
        safety: DeclSafety,
        hints: RedHints,
        name: u32,
        lparams: &[u32],
        ty: u32,
        val: u32,
    ) {
        let (s, l) = self.push_name_list(lparams);
        let flags = safety.as_u32() | (hints.kind_u32() << 8);
        let idx = self.n_decls;
        self.decls[idx as usize] = [1, flags, name, s, l, ty, val, hints.height_u32()];
        self.n_decls += 1;
    }

    fn d_thm(&mut self, name: u32, lparams: &[u32], ty: u32, val: u32) {
        let (s, l) = self.push_name_list(lparams);
        let idx = self.n_decls;
        self.decls[idx as usize] = [2, 0, name, s, l, ty, val, 0];
        self.n_decls += 1;
    }

    fn d_opaque(&mut self, is_unsafe: bool, name: u32, lparams: &[u32], ty: u32, val: u32) {
        let (s, l) = self.push_name_list(lparams);
        let idx = self.n_decls;
        self.decls[idx as usize] = [3, u32::from(is_unsafe), name, s, l, ty, val, 0];
        self.n_decls += 1;
    }

    fn d_quot(&mut self) {
        let idx = self.n_decls;
        self.decls[idx as usize] = [4, 0, 0, 0, 0, 0, 0, 0];
        self.n_decls += 1;
    }

    fn d_induct(&mut self, is_unsafe: bool, lparams: &[u32], num_params: u32, types: &[(u32, u32, &[(u32, u32)])]) {
        let (lp_s, lp_l) = self.push_name_list(lparams);
        let it_start = self.n_ind_types;
        for &(iname, ity, ctors) in types {
            let c_start = self.n_ind_ctors;
            for &(cname, cty) in ctors {
                self.ind_ctors[self.n_ind_ctors as usize] = [cname, cty];
                self.n_ind_ctors += 1;
            }
            self.ind_types[self.n_ind_types as usize] = [iname, ity, c_start, ctors.len() as u32];
            self.n_ind_types += 1;
        }
        let idx = self.n_decls;
        self.decls[idx as usize] = [
            5,
            u32::from(is_unsafe),
            lp_s,
            lp_l,
            num_params,
            it_start,
            types.len() as u32,
            0,
        ];
        self.n_decls += 1;
    }

    fn d_mutual_def(
        &mut self,
        items: &[(u32, &[u32], u32, u32, RedHints, DeclSafety)],
    ) {
        let start = self.n_mut_defs;
        for &(name, lparams, ty, val, hints, safety) in items {
            let (ls, ll) = self.push_name_list(lparams);
            self.mut_defs[self.n_mut_defs as usize] = [
                name,
                ls,
                ll,
                ty,
                val,
                hints.kind_u32(),
                hints.height_u32(),
                safety.as_u32(),
            ];
            self.n_mut_defs += 1;
        }
        let idx = self.n_decls;
        self.decls[idx as usize] = [6, 0, start, items.len() as u32, 0, 0, 0, 0];
        self.n_decls += 1;
    }

    /// Add standard `Eq.{u} : {α : Sort u} -> α -> α -> Prop` with `Eq.refl`.
    fn add_eq(&mut self) -> (u32, u32) {
        let u = self.path(&["u"]);
        let lu = self.lvl_param(u);
        let sort_u = self.e_sort(lu);
        let prop = self.e_sort(0);
        let b0 = self.e_bvar(0);
        let b1 = self.e_bvar(1);
        let eq_nm = self.path(&["Eq"]);
        let eq_refl_nm = self.path(&["Eq", "refl"]);
        // Eq : (α : Sort u) -> (a : α) -> α -> Prop
        let f1 = self.e_forall(BinderInfo::Default, 0, b1, prop);
        let f2 = self.e_forall(BinderInfo::Default, 0, b0, f1);
        let eq_ty = self.e_forall(BinderInfo::Implicit, 0, sort_u, f2);
        // Eq.refl : (α : Sort u) -> (a : α) -> Eq.{u} α a a
        let eq_c = self.e_const(eq_nm, &[lu]);
        let ret = self.e_apps(eq_c, &[b1, b0, b0]);
        let c1 = self.e_forall(BinderInfo::Default, 0, b0, ret);
        let ctor_ty = self.e_forall(BinderInfo::Implicit, 0, sort_u, c1);
        self.d_induct(false, &[u], 2, &[(eq_nm, eq_ty, &[(eq_refl_nm, ctor_ty)])]);
        (eq_nm, eq_refl_nm)
    }

    /// Add standard `Nat : Type 0` with `Nat.zero` and `Nat.succ`.
    fn add_nat(&mut self) -> (u32, u32, u32) {
        let l1 = self.lvl_succ(0);
        let type0 = self.e_sort(l1);
        let nat = self.path(&["Nat"]);
        let zero = self.path(&["Nat", "zero"]);
        let succ = self.path(&["Nat", "succ"]);
        let nat_c = self.e_const(nat, &[]);
        let succ_ty = self.e_forall(BinderInfo::Default, 0, nat_c, nat_c);
        self.d_induct(
            false,
            &[],
            0,
            &[(nat, type0, &[(zero, nat_c), (succ, succ_ty)])],
        );
        (nat, zero, succ)
    }

    /// Add standard `Bool : Type 0` with `Bool.false`, `Bool.true`.
    fn add_bool(&mut self) -> (u32, u32, u32) {
        let l1 = self.lvl_succ(0);
        let type0 = self.e_sort(l1);
        let nm = self.path(&["Bool"]);
        let bf = self.path(&["Bool", "false"]);
        let bt = self.path(&["Bool", "true"]);
        let c = self.e_const(nm, &[]);
        self.d_induct(false, &[], 0, &[(nm, type0, &[(bf, c), (bt, c)])]);
        (nm, bf, bt)
    }

    fn encode<'a>(&self, out: &'a mut [u8]) -> &'a [u8] {
        let h = IrHeader {
            version: IR_VERSION,
            flags: 0,
            n_strings_bytes: self.strings_len as u32,
            n_names: self.n_names,
            n_levels: self.n_levels,
            n_level_lists: self.n_level_lists,
            n_name_lists: self.n_name_lists,
            n_exprs: self.n_exprs,
            n_decls: self.n_decls,
            n_ind_types: self.n_ind_types,
            n_ind_ctors: self.n_ind_ctors,
            n_mut_defs: self.n_mut_defs,
        };
        let mut w = BufWriter::new(out);
        w.write_header(&h).unwrap();
        w.write_bytes(&self.strings[..self.strings_len]).unwrap();
        for i in 0..self.n_names as usize {
            w.write_u32s(&self.names[i]).unwrap();
        }
        for i in 0..self.n_levels as usize {
            w.write_u32s(&self.levels[i]).unwrap();
        }
        for i in 0..self.n_level_lists as usize {
            w.write_u32(self.level_lists[i]).unwrap();
        }
        for i in 0..self.n_name_lists as usize {
            w.write_u32(self.name_lists[i]).unwrap();
        }
        for i in 0..self.n_exprs as usize {
            w.write_u32s(&self.exprs[i]).unwrap();
        }
        for i in 0..self.n_ind_ctors as usize {
            w.write_u32s(&self.ind_ctors[i]).unwrap();
        }
        for i in 0..self.n_ind_types as usize {
            w.write_u32s(&self.ind_types[i]).unwrap();
        }
        for i in 0..self.n_mut_defs as usize {
            w.write_u32s(&self.mut_defs[i]).unwrap();
        }
        for i in 0..self.n_decls as usize {
            w.write_u32s(&self.decls[i]).unwrap();
        }
        w.into_slice()
    }
}

#[cfg(miri)]
const TEST_ARENA_WORDS: usize = 24576;
#[cfg(not(miri))]
const TEST_ARENA_WORDS: usize = 65536;

#[cfg(miri)]
const TEST_MEMO_POW2: u32 = 2;
#[cfg(not(miri))]
const TEST_MEMO_POW2: u32 = 8;

fn run_check_with_memo(b: &TestIrBuilder, memo_pow2: u32) -> (CheckOutcome, [u32; 16]) {
    let mut raw = [0u8; 16384];
    let bytes = b.encode(&mut raw);
    let mut arena = [0xDEAD_BEEFu32; TEST_ARENA_WORDS];
    let mut axioms = [0u32; 16];
    let out = check_lkir_in_arena(bytes, &mut arena, CheckConfig { memo_pow2 }, &mut axioms);
    (out, axioms)
}

fn run_check(b: &TestIrBuilder) -> (CheckOutcome, [u32; 16]) {
    run_check_with_memo(b, TEST_MEMO_POW2)
}

// ---------------------------------------------------------------------------
// 1. Primitives & Green polymorphic id + Prop thm
// ---------------------------------------------------------------------------

#[test]
fn test_primitive_names_and_green_poly_id_and_prop_thm() {
    assert_eq!(ARENA_PRIMITIVE_NAMES.len(), 8);
    let mut b = TestIrBuilder::new();
    let u = b.path(&["u"]);
    let lu = b.lvl_param(u);
    let sort_u = b.e_sort(lu);
    let b0 = b.e_bvar(0);
    let b1 = b.e_bvar(1);
    let id_nm = b.path(&["polyId"]);
    // polyId.{u} : (α : Sort u) -> α -> α := fun α x => x
    let ty_inner = b.e_forall(BinderInfo::Default, 0, b0, b1);
    let id_ty = b.e_forall(BinderInfo::Implicit, 0, sort_u, ty_inner);
    let val_inner = b.e_lam(BinderInfo::Default, 0, b0, b0);
    let id_val = b.e_lam(BinderInfo::Implicit, 0, sort_u, val_inner);
    b.d_def(DeclSafety::Safe, RedHints::Abbrev, id_nm, &[u], id_ty, id_val);

    // thm prop_id : (P : Prop) -> P -> P := polyId.{0}
    let prop = b.e_sort(0);
    let thm_nm = b.path(&["propId"]);
    let p_arr_p = b.e_forall(BinderInfo::Default, 0, b0, b1);
    let thm_ty = b.e_forall(BinderInfo::Default, 0, prop, p_arr_p);
    let id0 = b.e_const(id_nm, &[0]);
    b.d_thm(thm_nm, &[], thm_ty, id0);

    let (out, _) = run_check(&b);
    assert!(out.accepted, "expected accepted, got {:?}", out.error_kind);
    assert_eq!(out.decls_checked, 2);
    assert!(!out.has_sorry_ax);
    assert_eq!(out.used_axioms_count, 0);
    assert!(out.arena_words_peak > 0);
    assert!(out.exprs_visited > 0);
}

// ---------------------------------------------------------------------------
// 2. All 12 Kernel-Killer Soundness Traps
// ---------------------------------------------------------------------------

#[test]
fn test_trap_01_type_in_type_rejected() {
    let mut b = TestIrBuilder::new();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nm = b.path(&["girard"]);
    b.d_def(DeclSafety::Safe, RedHints::Regular(1), nm, &[], type0, type0);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::DeclTypeMismatch));
    assert_eq!(out.first_error_decl_idx, Some(0));
    assert_eq!(out.first_error_name_idx, Some(nm));
}

#[test]
fn test_trap_02_imax_zero_rule() {
    // `(P : Prop) -> (x : Type 0) -> P` lives in `Prop` (`imax 1 0 = 0`), NOT `Type 0`!
    let mut b = TestIrBuilder::new();
    let prop = b.e_sort(0);
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let p_nm = b.path(&["P"]);
    b.d_axiom(false, p_nm, &[], prop);
    let p_c = b.e_const(p_nm, &[]);
    // Forall (_ : Type 0), P  has type Sort (imax 2 0) = Sort 0 = Prop!
    let forall_t0_p = b.e_forall(BinderInfo::Default, 0, type0, p_c);
    // Trying to claim it has type Type 0 (`Sort 1`) MUST FAIL (because imax 2 0 == 0 != 1)!
    let bad = b.path(&["badImax"]);
    b.d_def(DeclSafety::Safe, RedHints::Regular(1), bad, &[], type0, forall_t0_p);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::DeclTypeMismatch));

    // Conversely, claiming it has type Prop (`Sort 0`) MUST SUCCEED!
    let mut b2 = TestIrBuilder::new();
    let prop2 = b2.e_sort(0);
    let l1_2 = b2.lvl_succ(0);
    let type0_2 = b2.e_sort(l1_2);
    let p2 = b2.path(&["P"]);
    b2.d_axiom(false, p2, &[], prop2);
    let p2_c = b2.e_const(p2, &[]);
    let forall2 = b2.e_forall(BinderInfo::Default, 0, type0_2, p2_c);
    let ok = b2.path(&["okImax"]);
    b2.d_def(DeclSafety::Safe, RedHints::Regular(1), ok, &[], prop2, forall2);
    let (out2, _) = run_check(&b2);
    assert!(out2.accepted, "got {:?}", out2.error_kind);
}

#[test]
fn test_trap_03_level_param_arity_and_unknown_and_dup() {
    // Arity mismatch
    let mut b = TestIrBuilder::new();
    let u = b.path(&["u"]);
    let lu = b.lvl_param(u);
    let sort_u = b.e_sort(lu);
    let a = b.path(&["A"]);
    b.d_axiom(false, a, &[u], sort_u);
    let bad_c = b.e_const(a, &[]); // 0 levels instead of 1!
    let l1 = b.lvl_succ(0);
    let t0 = b.e_sort(l1);
    let d = b.path(&["badArity"]);
    b.d_def(DeclSafety::Safe, RedHints::Regular(1), d, &[], t0, bad_c);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::LevelParamArity));

    // Duplicate level param
    let mut b2 = TestIrBuilder::new();
    let u2 = b2.path(&["u"]);
    let prop = b2.e_sort(0);
    let a2 = b2.path(&["Dup"]);
    b2.d_axiom(false, a2, &[u2, u2], prop);
    let (out2, _) = run_check(&b2);
    assert!(!out2.accepted);
    assert_eq!(out2.error_kind, Some(ErrorKind::DuplicateLevelParam));

    // Unknown level param
    let mut b3 = TestIrBuilder::new();
    let u3 = b3.path(&["u"]);
    let lu3 = b3.lvl_param(u3);
    let su3 = b3.e_sort(lu3);
    let a3 = b3.path(&["Undef"]);
    b3.d_axiom(false, a3, &[], su3);
    let (out3, _) = run_check(&b3);
    assert!(!out3.accepted);
    assert_eq!(out3.error_kind, Some(ErrorKind::UnknownLevelParam));
}

#[test]
fn test_trap_04_non_positive_inductive_direct_and_via_def() {
    // Direct: inductive Bad : Type | mk : (Bad -> Bad) -> Bad
    let mut b = TestIrBuilder::new();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let bad = b.path(&["Bad"]);
    let mk = b.path(&["Bad", "mk"]);
    let bad_c = b.e_const(bad, &[]);
    let bad_to_bad = b.e_forall(BinderInfo::Default, 0, bad_c, bad_c);
    let mk_ty = b.e_forall(BinderInfo::Default, 0, bad_to_bad, bad_c);
    b.d_induct(false, &[], 0, &[(bad, type0, &[(mk, mk_ty)])]);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::InvalidInduct));

    // Hidden behind transparent `def Neg (A : Type) : Type := A -> Nat`
    let mut b2 = TestIrBuilder::new();
    let (nat, _, _) = b2.add_nat();
    let l1_2 = b2.lvl_succ(0);
    let t0 = b2.e_sort(l1_2);
    let nat_c = b2.e_const(nat, &[]);
    let b0 = b2.e_bvar(0);
    let neg_nm = b2.path(&["Neg"]);
    let neg_ty = b2.e_forall(BinderInfo::Default, 0, t0, t0);
    let arr = b2.e_forall(BinderInfo::Default, 0, b0, nat_c);
    let neg_val = b2.e_lam(BinderInfo::Default, 0, t0, arr);
    b2.d_def(DeclSafety::Safe, RedHints::Abbrev, neg_nm, &[], neg_ty, neg_val);
    let bad2 = b2.path(&["Bad2"]);
    let mk2 = b2.path(&["Bad2", "mk"]);
    let bad2_c = b2.e_const(bad2, &[]);
    let neg_c = b2.e_const(neg_nm, &[]);
    let neg_bad2 = b2.e_app(neg_c, bad2_c);
    let mk2_ty = b2.e_forall(BinderInfo::Default, 0, neg_bad2, bad2_c);
    b2.d_induct(false, &[], 0, &[(bad2, t0, &[(mk2, mk2_ty)])]);
    let (out2, _) = run_check(&b2);
    assert!(!out2.accepted);
    assert_eq!(out2.error_kind, Some(ErrorKind::InvalidInduct));
}

#[test]
fn test_trap_05_induct_universe_too_small() {
    // inductive Small : Type 0 | mk : Type 0 -> Small (field Type 0 lives in Type 1 > Type 0!)
    let mut b = TestIrBuilder::new();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let small = b.path(&["Small"]);
    let mk = b.path(&["Small", "mk"]);
    let small_c = b.e_const(small, &[]);
    let mk_ty = b.e_forall(BinderInfo::Default, 0, type0, small_c);
    b.d_induct(false, &[], 0, &[(small, type0, &[(mk, mk_ty)])]);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::InvalidInduct));
}

#[test]
fn test_trap_06_prop_large_elim_blocked_and_subsingleton_allowed() {
    // 2-ctor Prop inductive `OrProp : Prop | inl : OrProp | inr : OrProp`
    // MUST NOT have a motive universe parameter on `OrProp.rec`!
    let mut b = TestIrBuilder::new();
    let prop = b.e_sort(0);
    let l1 = b.lvl_succ(0);
    let orp = b.path(&["OrProp"]);
    let inl = b.path(&["OrProp", "inl"]);
    let inr = b.path(&["OrProp", "inr"]);
    let orp_c = b.e_const(orp, &[]);
    b.d_induct(false, &[], 0, &[(orp, prop, &[(inl, orp_c), (inr, orp_c)])]);
    let rec_nm = b.path(&["OrProp", "rec"]);
    // Trying to invoke OrProp.rec.{1} fails LevelParamArity (0 expected!)
    let bad_rec = b.e_const(rec_nm, &[l1]);
    let check_nm = b.path(&["tryLarge"]);
    let a = b.path(&["A"]);
    let type0 = b.e_sort(l1);
    b.d_axiom(false, a, &[], type0);
    let a_c = b.e_const(a, &[]);
    b.d_def(DeclSafety::Safe, RedHints::Regular(1), check_nm, &[], a_c, bad_rec);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::LevelParamArity));

    // Subsingleton: `False : Prop` (0 ctors) and `And (a b : Prop) : Prop` DO eliminate to Type 0!
    let mut b2 = TestIrBuilder::new();
    let prop2 = b2.e_sort(0);
    let l1_2 = b2.lvl_succ(0);
    let type0_2 = b2.e_sort(l1_2);
    let false_nm = b2.path(&["MyFalse"]);
    b2.d_induct(false, &[], 0, &[(false_nm, prop2, &[])]);
    let false_c = b2.e_const(false_nm, &[]);
    let false_rec = b2.path(&["MyFalse", "rec"]);
    let rec_1 = b2.e_const(false_rec, &[l1_2]); // Sort 1 = Type 0!
    let b0 = b2.e_bvar(0);
    let b1 = b2.e_bvar(1);
    let b2v = b2.e_bvar(2);
    let f_to_a = b2.e_forall(BinderInfo::Default, 0, false_c, b1);
    let exfalso_ty = b2.e_forall(BinderInfo::Default, 0, type0_2, f_to_a);
    let mot = b2.e_lam(BinderInfo::Default, 0, false_c, b2v);
    let app = b2.e_apps(rec_1, &[mot, b0]);
    let lam2 = b2.e_lam(BinderInfo::Default, 0, false_c, app);
    let exfalso_val = b2.e_lam(BinderInfo::Default, 0, type0_2, lam2);
    let ex_nm = b2.path(&["exFalsoType"]);
    b2.d_def(
        DeclSafety::Safe,
        RedHints::Regular(1),
        ex_nm,
        &[],
        exfalso_ty,
        exfalso_val,
    );
    let (out2, _) = run_check(&b2);
    assert!(out2.accepted, "expected subsingleton elim ok, got {:?}", out2.error_kind);
}

#[test]
fn test_trap_07_type_proof_irrel_blocked_and_prop_proof_irrel_allowed() {
    // Bool.true != Bool.false in Type 0
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (bool_nm, bf, bt) = b.add_bool();
    let l1 = b.lvl_succ(0);
    let bool_c = b.e_const(bool_nm, &[]);
    let bf_c = b.e_const(bf, &[]);
    let bt_c = b.e_const(bt, &[]);
    let eq_c = b.e_const(eq_nm, &[l1]);
    let eq_tf = b.e_apps(eq_c, &[bool_c, bt_c, bf_c]);
    let refl_c = b.e_const(eq_refl, &[l1]);
    let refl_t = b.e_apps(refl_c, &[bool_c, bt_c]);
    let bad = b.path(&["badBoolEq"]);
    b.d_thm(bad, &[], eq_tf, refl_t);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::DeclTypeMismatch));

    // Prop proof irrelevance: for `P : Prop`, `h1 h2 : P`, `Eq.{0} P h1 h2 := Eq.refl.{0} P h1` ACCEPTED!
    let mut b2 = TestIrBuilder::new();
    let (eq_nm2, eq_refl2) = b2.add_eq();
    let prop = b2.e_sort(0);
    let p = b2.path(&["P"]);
    let h1 = b2.path(&["h1"]);
    let h2 = b2.path(&["h2"]);
    b2.d_axiom(false, p, &[], prop);
    let pc = b2.e_const(p, &[]);
    b2.d_axiom(false, h1, &[], pc);
    b2.d_axiom(false, h2, &[], pc);
    let h1c = b2.e_const(h1, &[]);
    let h2c = b2.e_const(h2, &[]);
    let eq0 = b2.e_const(eq_nm2, &[0]);
    let ty = b2.e_apps(eq0, &[pc, h1c, h2c]);
    let r0 = b2.e_const(eq_refl2, &[0]);
    let val = b2.e_apps(r0, &[pc, h1c]);
    let ok = b2.path(&["proofIrrelOk"]);
    b2.d_thm(ok, &[], ty, val);
    let (out2, _) = run_check(&b2);
    assert!(out2.accepted, "expected proof irrel ok, got {:?}", out2.error_kind);
}

#[test]
fn test_trap_08_proj_bounds_and_prop_to_type_blocked() {
    // 1. Out-of-bounds Proj on Prod
    let mut b = TestIrBuilder::new();
    let (nat, zero, _) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let box_nm = b.path(&["Box"]);
    let box_mk = b.path(&["Box", "mk"]);
    let box_c = b.e_const(box_nm, &[]);
    let mk_ty = b.e_forall(BinderInfo::Default, 0, nat_c, box_c);
    b.d_induct(false, &[], 0, &[(box_nm, type0, &[(box_mk, mk_ty)])]);
    let mk_c = b.e_const(box_mk, &[]);
    let bx = b.e_app(mk_c, zero_c);
    let bad_proj = b.e_proj(box_nm, 1, bx); // index 1 out of bounds (num_fields=1)!
    let bad_def = b.path(&["badOobProj"]);
    b.d_def(DeclSafety::Safe, RedHints::Regular(1), bad_def, &[], nat_c, bad_proj);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::InvalidProj));

    // 2. Projecting non-Prop Nat out of Prop structure `NonemptyNat : Prop | intro : Nat -> NonemptyNat`
    let mut b2 = TestIrBuilder::new();
    let (nat2, _, _) = b2.add_nat();
    let prop = b2.e_sort(0);
    let nat2_c = b2.e_const(nat2, &[]);
    let ne = b2.path(&["NeNat"]);
    let ne_mk = b2.path(&["NeNat", "mk"]);
    let ne_c = b2.e_const(ne, &[]);
    let ne_mk_ty = b2.e_forall(BinderInfo::Default, 0, nat2_c, ne_c);
    b2.d_induct(false, &[], 0, &[(ne, prop, &[(ne_mk, ne_mk_ty)])]);
    let h = b2.path(&["h"]);
    b2.d_axiom(false, h, &[], ne_c);
    let hc = b2.e_const(h, &[]);
    let bad_p = b2.e_proj(ne, 0, hc);
    let bad_d = b2.path(&["extractNatFromProp"]);
    b2.d_def(DeclSafety::Safe, RedHints::Regular(1), bad_d, &[], nat2_c, bad_p);
    let (out2, _) = run_check(&b2);
    assert!(!out2.accepted);
    assert_eq!(out2.error_kind, Some(ErrorKind::InvalidProj));
}

#[test]
fn test_trap_09_unsafe_and_partial_in_safe() {
    // Safe def referencing unsafe axiom -> UnsafeInSafe
    let mut b = TestIrBuilder::new();
    let (nat, _, _) = b.add_nat();
    let nat_c = b.e_const(nat, &[]);
    let uax = b.path(&["unsafeVal"]);
    b.d_axiom(true, uax, &[], nat_c);
    let uax_c = b.e_const(uax, &[]);
    let sdef = b.path(&["safeUse"]);
    b.d_def(DeclSafety::Safe, RedHints::Regular(1), sdef, &[], nat_c, uax_c);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::UnsafeInSafe));

    // Safe def referencing partial mutual_def -> PartialInSafe
    let mut b2 = TestIrBuilder::new();
    let (nat2, zero2, _) = b2.add_nat();
    let nat2_c = b2.e_const(nat2, &[]);
    let z2_c = b2.e_const(zero2, &[]);
    let pfn = b2.path(&["partVal"]);
    b2.d_mutual_def(&[(pfn, &[], nat2_c, z2_c, RedHints::Regular(1), DeclSafety::Partial)]);
    let pfn_c = b2.e_const(pfn, &[]);
    let sdef2 = b2.path(&["safeUsePart"]);
    b2.d_def(DeclSafety::Safe, RedHints::Regular(1), sdef2, &[], nat2_c, pfn_c);
    let (out2, _) = run_check(&b2);
    assert!(!out2.accepted);
    assert_eq!(out2.error_kind, Some(ErrorKind::PartialInSafe));
}

#[test]
fn test_trap_10_opaque_unfold_blocked() {
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, _) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let opq = b.path(&["secretZero"]);
    b.d_opaque(false, opq, &[], nat_c, zero_c);
    let opq_c = b.e_const(opq, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let ty = b.e_apps(eq1, &[nat_c, opq_c, zero_c]);
    let r1 = b.e_const(eq_refl, &[l1]);
    let val = b.e_apps(r1, &[nat_c, zero_c]);
    let thm = b.path(&["breakOpaque"]);
    b.d_thm(thm, &[], ty, val);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::DeclTypeMismatch));
}

#[test]
fn test_trap_11_duplicate_const_and_thm_not_prop() {
    let mut b = TestIrBuilder::new();
    let prop = b.e_sort(0);
    let a = b.path(&["A"]);
    b.d_axiom(false, a, &[], prop);
    b.d_axiom(false, a, &[], prop);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::AlreadyDeclared));
    assert_eq!(out.first_error_decl_idx, Some(1));

    // Theorem whose type is Type 0 (not Prop!)
    let mut b2 = TestIrBuilder::new();
    let (nat, zero, _) = b2.add_nat();
    let nat_c = b2.e_const(nat, &[]);
    let zero_c = b2.e_const(zero, &[]);
    let bad_thm = b2.path(&["notAProp"]);
    b2.d_thm(bad_thm, &[], nat_c, zero_c);
    let (out2, _) = run_check(&b2);
    assert!(!out2.accepted);
    assert_eq!(out2.error_kind, Some(ErrorKind::ThmTypeIsNotProp));
}

#[test]
fn test_trap_12_quot_prereq_and_valid_quot_lift_reduction() {
    // Missing Eq -> UnknownConstant
    let mut b0 = TestIrBuilder::new();
    b0.d_quot();
    let (out0, _) = run_check(&b0);
    assert!(!out0.accepted);
    assert_eq!(out0.error_kind, Some(ErrorKind::UnknownConstant));

    // Wrong Eq type -> InvalidQuot
    let mut b1 = TestIrBuilder::new();
    let u = b1.path(&["u"]);
    let prop = b1.e_sort(0);
    let eq_bad = b1.path(&["Eq"]);
    b1.d_axiom(false, eq_bad, &[u], prop);
    b1.d_quot();
    let (out1, _) = run_check(&b1);
    assert!(!out1.accepted);
    assert_eq!(out1.error_kind, Some(ErrorKind::InvalidQuot));

    // Valid Quot + idempotent second Quot + Quot.lift reduction:
    // Quot.lift.{1, 1} Nat r Nat id h (Quot.mk.{1} Nat r 0) == 0
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, _) = b.add_nat();
    b.d_quot();
    b.d_quot(); // idempotent!
    let l1 = b.lvl_succ(0);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let b0 = b.e_bvar(0);
    let b1v = b.e_bvar(1);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);
    // r : Nat -> Nat -> Prop := fun x y => Eq Nat x y
    let eq_xy = b.e_apps(eq1, &[nat_c, b1v, b0]);
    let r_lam1 = b.e_lam(BinderInfo::Default, 0, nat_c, eq_xy);
    let r = b.e_lam(BinderInfo::Default, 0, nat_c, r_lam1);
    let f = b.e_lam(BinderInfo::Default, 0, nat_c, b0);
    // h : ∀ a b : Nat, r a b -> Eq Nat (f a) (f b) := fun a b hab => hab
    let r_ab = b.e_apps(r, &[b1v, b0]);
    let h_inner = b.e_lam(BinderInfo::Default, 0, r_ab, b0);
    let h_mid = b.e_lam(BinderInfo::Default, 0, nat_c, h_inner);
    let h = b.e_lam(BinderInfo::Default, 0, nat_c, h_mid);
    let qmk_nm = b.path(&["Quot", "mk"]);
    let qlift_nm = b.path(&["Quot", "lift"]);
    let qmk1 = b.e_const(qmk_nm, &[l1]);
    let qlift11 = b.e_const(qlift_nm, &[l1, l1]);
    let q_zero = b.e_apps(qmk1, &[nat_c, r, zero_c]);
    let lifted = b.e_apps(qlift11, &[nat_c, r, nat_c, f, h, q_zero]);
    let goal = b.e_apps(eq1, &[nat_c, lifted, zero_c]);
    let proof = b.e_apps(refl1, &[nat_c, zero_c]);
    let thm_nm = b.path(&["quotLiftBeta"]);
    b.d_thm(thm_nm, &[], goal, proof);
    let (out, _) = run_check(&b);
    assert!(out.accepted, "expected Quot.lift reduction ok, got {:?}", out.error_kind);
}

// ---------------------------------------------------------------------------
// 3. Arena-OOM sweep across tiny budgets (ZERO panics!)
// ---------------------------------------------------------------------------

#[test]
fn test_arena_oom_sweep_tiny_budgets() {
    let mut b = TestIrBuilder::new();
    let (_, _, _) = b.add_nat();
    let mut raw = [0u8; 4096];
    let bytes = b.encode(&mut raw);
    let mut axioms = [0u32; 4];

    let mut buf = [0xA5A5_5A5Au32; 8192];
    for &budget in &[0usize, 1, 8, 32, 128, 512, 2048, 8192] {
        // Test with memo_pow2 = 0
        let out0 = check_lkir_in_arena(
            bytes,
            &mut buf[..budget],
            CheckConfig { memo_pow2: 0 },
            &mut axioms,
        );
        if !out0.accepted {
            assert!(
                matches!(
                    out0.error_kind,
                    Some(ErrorKind::ArenaOom) | Some(ErrorKind::StackOverflow)
                ),
                "unexpected error {:?} at budget {}",
                out0.error_kind,
                budget
            );
        }
        assert!(out0.arena_words_peak <= budget as u32);

        // Test with default memo_pow2 = 14 (needs >80K words -> must cleanly OOM!)
        let out14 = check_lkir_in_arena(
            bytes,
            &mut buf[..budget],
            CheckConfig::default(),
            &mut axioms,
        );
        assert!(!out14.accepted);
        assert_eq!(out14.error_kind, Some(ErrorKind::ArenaOom));
    }

    // Invalid memo_pow2 > MAX_MEMO_POW2
    let mut buf = [0u32; 64];
    let out_bad = check_lkir_in_arena(
        bytes,
        &mut buf,
        CheckConfig { memo_pow2: 25 },
        &mut axioms,
    );
    assert_eq!(out_bad.error_kind, Some(ErrorKind::InvalidMemoPow2));
}

// ---------------------------------------------------------------------------
// 4. Nat & String literal kernel reduction + Nat.rec on LitNat
// ---------------------------------------------------------------------------

#[test]
fn test_nat_and_string_literal_reductions() {
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, succ) = b.add_nat();
    let (bool_nm, bf, bt) = b.add_bool();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let succ_c = b.e_const(succ, &[]);
    let bool_c = b.e_const(bool_nm, &[]);
    let bt_c = b.e_const(bt, &[]);
    let bf_c = b.e_const(bf, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);

    let nat2nat = b.e_forall(BinderInfo::Default, 0, nat_c, nat_c);
    let bin_ty = b.e_forall(BinderInfo::Default, 0, nat_c, nat2nat);
    let nat2bool = b.e_forall(BinderInfo::Default, 0, nat_c, bool_c);
    let cmp_ty = b.e_forall(BinderInfo::Default, 0, nat_c, nat2bool);

    let add_nm = b.path(&["Nat", "add"]);
    let mul_nm = b.path(&["Nat", "mul"]);
    let sub_nm = b.path(&["Nat", "sub"]);
    let pow_nm = b.path(&["Nat", "pow"]);
    let div_nm = b.path(&["Nat", "div"]);
    let mod_nm = b.path(&["Nat", "mod"]);
    let beq_nm = b.path(&["Nat", "beq"]);
    let ble_nm = b.path(&["Nat", "ble"]);
    b.d_axiom(false, add_nm, &[], bin_ty);
    b.d_axiom(false, mul_nm, &[], bin_ty);
    b.d_axiom(false, sub_nm, &[], bin_ty);
    b.d_axiom(false, pow_nm, &[], bin_ty);
    b.d_axiom(false, div_nm, &[], bin_ty);
    b.d_axiom(false, mod_nm, &[], bin_ty);
    b.d_axiom(false, beq_nm, &[], cmp_ty);
    b.d_axiom(false, ble_nm, &[], cmp_ty);

    // Big (>64-bit) Nat.add
    let big_a = b.e_lit_nat("1000000000000000000000000");
    let big_b = b.e_lit_nat("234567890123456789012345");
    let big_sum = b.e_lit_nat("1234567890123456789012345");
    let add_c = b.e_const(add_nm, &[]);
    let lhs_add = b.e_apps(add_c, &[big_a, big_b]);
    let ty_add = b.e_apps(eq1, &[nat_c, lhs_add, big_sum]);
    let pf_add = b.e_apps(refl1, &[nat_c, big_sum]);
    let t1 = b.path(&["bigAddOk"]);
    b.d_thm(t1, &[], ty_add, pf_add);

    // Nat.pow 2 70 == 1180591620717411303424
    let n2 = b.e_lit_nat("2");
    let n70 = b.e_lit_nat("70");
    let p70 = b.e_lit_nat("1180591620717411303424");
    let pow_c = b.e_const(pow_nm, &[]);
    let lhs_pow = b.e_apps(pow_c, &[n2, n70]);
    let ty_pow = b.e_apps(eq1, &[nat_c, lhs_pow, p70]);
    let pf_pow = b.e_apps(refl1, &[nat_c, p70]);
    let t2 = b.path(&["bigPowOk"]);
    b.d_thm(t2, &[], ty_pow, pf_pow);

    // Nat.div & Nat.mod & Nat.sub & Nat.mul & Nat.beq & Nat.ble
    let n100 = b.e_lit_nat("100");
    let n7 = b.e_lit_nat("7");
    let n14 = b.e_lit_nat("14");
    let div_c = b.e_const(div_nm, &[]);
    let mod_c = b.e_const(mod_nm, &[]);
    let beq_c = b.e_const(beq_nm, &[]);
    let ble_c = b.e_const(ble_nm, &[]);
    let lhs_div = b.e_apps(div_c, &[n100, n7]);
    let ty_div = b.e_apps(eq1, &[nat_c, lhs_div, n14]);
    let pf_div = b.e_apps(refl1, &[nat_c, n14]);
    let t3 = b.path(&["divOk"]);
    b.d_thm(t3, &[], ty_div, pf_div);

    let lhs_mod = b.e_apps(mod_c, &[n100, n7]);
    let ty_mod = b.e_apps(eq1, &[nat_c, lhs_mod, n2]);
    let pf_mod = b.e_apps(refl1, &[nat_c, n2]);
    let t4 = b.path(&["modOk"]);
    b.d_thm(t4, &[], ty_mod, pf_mod);

    let lhs_beq = b.e_apps(beq_c, &[n7, n7]);
    let ty_beq = b.e_apps(eq1, &[bool_c, lhs_beq, bt_c]);
    let pf_beq = b.e_apps(refl1, &[bool_c, bt_c]);
    let t5 = b.path(&["beqOk"]);
    b.d_thm(t5, &[], ty_beq, pf_beq);

    let lhs_ble = b.e_apps(ble_c, &[n100, n7]);
    let ty_ble = b.e_apps(eq1, &[bool_c, lhs_ble, bf_c]);
    let pf_ble = b.e_apps(refl1, &[bool_c, bf_c]);
    let t6 = b.path(&["bleOk"]);
    b.d_thm(t6, &[], ty_ble, pf_ble);

    // Nat.succ (Nat.succ Nat.zero) == 2
    let s1 = b.e_app(succ_c, zero_c);
    let s2 = b.e_app(succ_c, s1);
    let ty_s2 = b.e_apps(eq1, &[nat_c, s2, n2]);
    let pf_s2 = b.e_apps(refl1, &[nat_c, n2]);
    let t7 = b.path(&["succLitOk"]);
    b.d_thm(t7, &[], ty_s2, pf_s2);

    // String literal expansion + Proj(String, 0, "A")
    let u = b.path(&["u"]);
    let lu = b.lvl_param(u);
    let l_su = b.lvl_succ(lu);
    let type_u = b.e_sort(l_su);
    let list_nm = b.path(&["List"]);
    let nil_nm = b.path(&["List", "nil"]);
    let cons_nm = b.path(&["List", "cons"]);
    let b0 = b.e_bvar(0);
    let b1 = b.e_bvar(1);
    let b2 = b.e_bvar(2);
    let list_ty = b.e_forall(BinderInfo::Default, 0, type_u, type_u);
    let list_c = b.e_const(list_nm, &[lu]);
    let list_b0 = b.e_app(list_c, b0);
    let nil_ty = b.e_forall(BinderInfo::Implicit, 0, type_u, list_b0);
    let list_b1 = b.e_app(list_c, b1);
    let list_b2 = b.e_app(list_c, b2);
    let cons_f2 = b.e_forall(BinderInfo::Default, 0, list_b1, list_b2);
    let cons_f1 = b.e_forall(BinderInfo::Default, 0, b0, cons_f2);
    let cons_ty = b.e_forall(BinderInfo::Implicit, 0, type_u, cons_f1);
    b.d_induct(
        false,
        &[u],
        1,
        &[(list_nm, list_ty, &[(nil_nm, nil_ty), (cons_nm, cons_ty)])],
    );

    let char_nm = b.path(&["Char"]);
    let char_of = b.path(&["Char", "ofNat"]);
    b.d_axiom(false, char_nm, &[], type0);
    let char_c = b.e_const(char_nm, &[]);
    let of_ty = b.e_forall(BinderInfo::Default, 0, nat_c, char_c);
    b.d_axiom(false, char_of, &[], of_ty);

    let str_nm = b.path(&["String"]);
    let str_mk = b.path(&["String", "mk"]);
    let list0_c = b.e_const(list_nm, &[0]);
    let list_char = b.e_app(list0_c, char_c);
    let str_c = b.e_const(str_nm, &[]);
    let str_mk_ty = b.e_forall(BinderInfo::Default, 0, list_char, str_c);
    b.d_induct(false, &[], 0, &[(str_nm, type0, &[(str_mk, str_mk_ty)])]);

    let lit_a = b.e_lit_str("A");
    let nil0 = b.e_const(nil_nm, &[0]);
    let cons0 = b.e_const(cons_nm, &[0]);
    let of_c = b.e_const(char_of, &[]);
    let n65 = b.e_lit_nat("65");
    let ch_a = b.e_app(of_c, n65);
    let nil_ch = b.e_app(nil0, char_c);
    let lst_a = b.e_apps(cons0, &[char_c, ch_a, nil_ch]);
    let smk_c = b.e_const(str_mk, &[]);
    let exp_a = b.e_app(smk_c, lst_a);
    let ty_str = b.e_apps(eq1, &[str_c, lit_a, exp_a]);
    let pf_str = b.e_apps(refl1, &[str_c, exp_a]);
    let t8 = b.path(&["strLitOk"]);
    b.d_thm(t8, &[], ty_str, pf_str);

    // Proj(String, 0, "A") == [Char.ofNat 65]
    let p_str = b.e_proj(str_nm, 0, lit_a);
    let ty_pstr = b.e_apps(eq1, &[list_char, p_str, lst_a]);
    let pf_pstr = b.e_apps(refl1, &[list_char, lst_a]);
    let t9 = b.path(&["strProjOk"]);
    b.d_thm(t9, &[], ty_pstr, pf_pstr);

    let (out, _) = run_check(&b);
    assert!(out.accepted, "expected Nat/String lit tests ok, got {:?}", out.error_kind);
}

// ---------------------------------------------------------------------------
// 5. Proj, Struct-Eta, Lam-Eta, K-like Eq.rec reduction
// ---------------------------------------------------------------------------

#[test]
fn test_struct_eta_lam_eta_and_k_reduction() {
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, _) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);

    // Pair : Type 0 | mk : Nat -> Nat -> Pair
    let pair = b.path(&["Pair"]);
    let pmk = b.path(&["Pair", "mk"]);
    let pair_c = b.e_const(pair, &[]);
    let p1 = b.e_forall(BinderInfo::Default, 0, nat_c, pair_c);
    let p2 = b.e_forall(BinderInfo::Default, 0, nat_c, p1);
    b.d_induct(false, &[], 0, &[(pair, type0, &[(pmk, p2)])]);

    // Struct-eta: ∀ p : Pair, Eq Pair (Pair.mk p.0 p.1) p := fun p => Eq.refl Pair p
    let b0 = b.e_bvar(0);
    let pmk_c = b.e_const(pmk, &[]);
    let pr0 = b.e_proj(pair, 0, b0);
    let pr1 = b.e_proj(pair, 1, b0);
    let rebuilt = b.e_apps(pmk_c, &[pr0, pr1]);
    let eq_eta = b.e_apps(eq1, &[pair_c, rebuilt, b0]);
    let eta_ty = b.e_forall(BinderInfo::Default, 0, pair_c, eq_eta);
    let refl_p = b.e_apps(refl1, &[pair_c, b0]);
    let eta_pf = b.e_lam(BinderInfo::Default, 0, pair_c, refl_p);
    let seta_nm = b.path(&["structEtaOk"]);
    b.d_thm(seta_nm, &[], eta_ty, eta_pf);

    // Lam-eta: ∀ f : Nat -> Nat, Eq (Nat -> Nat) (fun x => f x) f
    let fn_ty = b.e_forall(BinderInfo::Default, 0, nat_c, nat_c);
    let b1 = b.e_bvar(1);
    let fx = b.e_app(b1, b0);
    let eta_fn = b.e_lam(BinderInfo::Default, 0, nat_c, fx);
    let eq_f = b.e_apps(eq1, &[fn_ty, eta_fn, b0]);
    let leta_ty = b.e_forall(BinderInfo::Default, 0, fn_ty, eq_f);
    let refl_f = b.e_apps(refl1, &[fn_ty, b0]);
    let leta_pf = b.e_lam(BinderInfo::Default, 0, fn_ty, refl_f);
    let leta_nm = b.path(&["lamEtaOk"]);
    b.d_thm(leta_nm, &[], leta_ty, leta_pf);

    // K-like reduction on Eq.rec with abstract proof h : Eq Nat 0 0!
    // Eq.rec.{1, 1} Nat 0 (fun _ _ => Nat) 0 0 h == 0
    let eq_rec = b.path(&["Eq", "rec"]);
    let eq_rec_11 = b.e_const(eq_rec, &[l1, l1]);
    let eq_0_0 = b.e_apps(eq1, &[nat_c, zero_c, zero_c]);
    let eq_0_b0 = b.e_apps(eq1, &[nat_c, zero_c, b0]);
    let mot_in = b.e_lam(BinderInfo::Default, 0, eq_0_b0, nat_c);
    let mot = b.e_lam(BinderInfo::Default, 0, nat_c, mot_in);
    let rec_app = b.e_apps(eq_rec_11, &[nat_c, zero_c, mot, zero_c, zero_c, b0]);
    let k_eq = b.e_apps(eq1, &[nat_c, rec_app, zero_c]);
    let k_ty = b.e_forall(BinderInfo::Default, 0, eq_0_0, k_eq);
    let k_pf_body = b.e_apps(refl1, &[nat_c, zero_c]);
    let k_pf = b.e_lam(BinderInfo::Default, 0, eq_0_0, k_pf_body);
    let k_nm = b.path(&["kReductionOk"]);
    b.d_thm(k_nm, &[], k_ty, k_pf);

    let (out, _) = run_check(&b);
    assert!(out.accepted, "expected eta+K ok, got {:?}", out.error_kind);
}

// ---------------------------------------------------------------------------
// 6. Nested & Mutual Inductives
// ---------------------------------------------------------------------------

#[test]
fn test_mutual_and_nested_inductives() {
    // Mutual Even / Odd
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, succ) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let succ_c = b.e_const(succ, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);

    let even = b.path(&["Even"]);
    let odd = b.path(&["Odd"]);
    let e_zero = b.path(&["Even", "zero"]);
    let e_succ = b.path(&["Even", "succ"]);
    let o_succ = b.path(&["Odd", "succ"]);
    let even_c = b.e_const(even, &[]);
    let odd_c = b.e_const(odd, &[]);
    let es_ty = b.e_forall(BinderInfo::Default, 0, odd_c, even_c);
    let os_ty = b.e_forall(BinderInfo::Default, 0, even_c, odd_c);
    b.d_induct(
        false,
        &[],
        0,
        &[
            (even, type0, &[(e_zero, even_c), (e_succ, es_ty)]),
            (odd, type0, &[(o_succ, os_ty)]),
        ],
    );

    // Check Even.rec reduces on Even.succ (Odd.succ Even.zero) to 2!
    let even_rec_nm = b.path(&["Even", "rec"]);
    let even_rec = b.e_const(even_rec_nm, &[l1]);
    let m_e = b.e_lam(BinderInfo::Default, 0, even_c, nat_c);
    let m_o = b.e_lam(BinderInfo::Default, 0, odd_c, nat_c);
    let b0 = b.e_bvar(0);
    let succ_b0 = b.e_app(succ_c, b0);
    // minor for Even.succ: fun (x : Odd) (ih : Nat) => Nat.succ ih
    let m_es_in = b.e_lam(BinderInfo::Default, 0, nat_c, succ_b0);
    let m_es = b.e_lam(BinderInfo::Default, 0, odd_c, m_es_in);
    let m_os_in = b.e_lam(BinderInfo::Default, 0, nat_c, succ_b0);
    let m_os = b.e_lam(BinderInfo::Default, 0, even_c, m_os_in);
    let ez_c = b.e_const(e_zero, &[]);
    let es_c = b.e_const(e_succ, &[]);
    let os_c = b.e_const(o_succ, &[]);
    let os_ez = b.e_app(os_c, ez_c);
    let val2 = b.e_app(es_c, os_ez);
    let reduced = b.e_apps(even_rec, &[m_e, m_o, zero_c, m_es, m_os, val2]);
    let n2 = b.e_lit_nat("2");
    let ty_mut = b.e_apps(eq1, &[nat_c, reduced, n2]);
    let pf_mut = b.e_apps(refl1, &[nat_c, n2]);
    let thm_mut = b.path(&["mutualRecOk"]);
    b.d_thm(thm_mut, &[], ty_mut, pf_mut);

    let (out_mut, _) = run_check(&b);
    assert!(
        out_mut.accepted,
        "expected mutual Even/Odd ok, got {:?}",
        out_mut.error_kind
    );

    // Nested inductive: List + Tree | node : List Tree -> Tree
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, succ) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let succ_c = b.e_const(succ, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);
    let b0 = b.e_bvar(0);
    let succ_b0 = b.e_app(succ_c, b0);
    let u = b.path(&["u"]);
    let lu = b.lvl_param(u);
    let l_su = b.lvl_succ(lu);
    let type_u = b.e_sort(l_su);
    let list_nm = b.path(&["List"]);
    let nil_nm = b.path(&["List", "nil"]);
    let cons_nm = b.path(&["List", "cons"]);
    let b1 = b.e_bvar(1);
    let b2 = b.e_bvar(2);
    let list_ty = b.e_forall(BinderInfo::Default, 0, type_u, type_u);
    let list_c = b.e_const(list_nm, &[lu]);
    let list_b0 = b.e_app(list_c, b0);
    let list_b1 = b.e_app(list_c, b1);
    let list_b2 = b.e_app(list_c, b2);
    let nil_ty = b.e_forall(BinderInfo::Implicit, 0, type_u, list_b0);
    let cons_f2 = b.e_forall(BinderInfo::Default, 0, list_b1, list_b2);
    let cons_f1 = b.e_forall(BinderInfo::Default, 0, b0, cons_f2);
    let cons_ty = b.e_forall(BinderInfo::Implicit, 0, type_u, cons_f1);
    b.d_induct(
        false,
        &[u],
        1,
        &[(list_nm, list_ty, &[(nil_nm, nil_ty), (cons_nm, cons_ty)])],
    );

    let tree = b.path(&["Tree"]);
    let node = b.path(&["Tree", "node"]);
    let tree_c = b.e_const(tree, &[]);
    let list0 = b.e_const(list_nm, &[0]);
    let list_tree = b.e_app(list0, tree_c);
    let node_ty = b.e_forall(BinderInfo::Default, 0, list_tree, tree_c);
    b.d_induct(false, &[], 0, &[(tree, type0, &[(node, node_ty)])]);

    // Check Tree.rec on Tree.node (List.nil Tree)
    let tree_rec_nm = b.path(&["Tree", "rec"]);
    let tree_rec = b.e_const(tree_rec_nm, &[l1]);
    let m_t = b.e_lam(BinderInfo::Default, 0, tree_c, nat_c);
    let m_lt = b.e_lam(BinderInfo::Default, 0, list_tree, nat_c);
    // minor node: fun (cs : List Tree) (ih : Nat) => Nat.succ ih
    let m_node_in = b.e_lam(BinderInfo::Default, 0, nat_c, succ_b0);
    let m_node = b.e_lam(BinderInfo::Default, 0, list_tree, m_node_in);
    // minor nil: 0
    // minor cons: fun (h : Tree) (tl : List Tree) (ih_h : Nat) (ih_tl : Nat) => ih_tl
    let mc1 = b.e_lam(BinderInfo::Default, 0, nat_c, b0);
    let mc2 = b.e_lam(BinderInfo::Default, 0, nat_c, mc1);
    let mc3 = b.e_lam(BinderInfo::Default, 0, list_tree, mc2);
    let m_cons = b.e_lam(BinderInfo::Default, 0, tree_c, mc3);
    let nil0 = b.e_const(nil_nm, &[0]);
    let nil_t = b.e_app(nil0, tree_c);
    let node_c = b.e_const(node, &[]);
    let leaf = b.e_app(node_c, nil_t);
    let red_tree = b.e_apps(tree_rec, &[m_t, m_lt, m_node, zero_c, m_cons, leaf]);
    let n1 = b.e_lit_nat("1");
    let ty_tr = b.e_apps(eq1, &[nat_c, red_tree, n1]);
    let pf_tr = b.e_apps(refl1, &[nat_c, n1]);
    let thm_tr = b.path(&["nestedTreeRecOk"]);
    b.d_thm(thm_tr, &[], ty_tr, pf_tr);

    let (out, _) = run_check(&b);
    assert!(out.accepted, "expected mutual+nested ok, got {:?}", out.error_kind);
}

// ---------------------------------------------------------------------------
// 7. Let local-context memo isolation & sorryAx / used_axioms / mutual_def
// ---------------------------------------------------------------------------

#[test]
fn test_let_lctx_memo_isolation_and_sorry_ax_and_unsafe_self_rec() {
    // Reject `let x := 1 in Eq.refl Nat 0 : Eq Nat x 0` EVEN AFTER `let x := 0 in Eq.refl Nat 0 : Eq Nat x 0`!
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, succ) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let succ_c = b.e_const(succ, &[]);
    let one_c = b.e_app(succ_c, zero_c);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);
    let b0 = b.e_bvar(0);
    let eq_x_0 = b.e_apps(eq1, &[nat_c, b0, zero_c]);
    let refl_0 = b.e_apps(refl1, &[nat_c, zero_c]);
    // First: valid let x := 0 in (Eq.refl 0 : x = 0)
    let ok_ty = b.e_let(false, 0, nat_c, zero_c, eq_x_0);
    let ok_val = b.e_let(false, 0, nat_c, zero_c, refl_0);
    let t_ok = b.path(&["letZeroOk"]);
    b.d_thm(t_ok, &[], ok_ty, ok_val);
    // Second: invalid let x := 1 in (Eq.refl 0 : x = 0) — MUST be rejected!
    let bad_ty = b.e_let(false, 0, nat_c, one_c, eq_x_0);
    let bad_val = b.e_let(false, 0, nat_c, one_c, refl_0);
    let t_bad = b.path(&["letOneBad"]);
    b.d_thm(t_bad, &[], bad_ty, bad_val);
    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.decls_checked, 3); // Eq, Nat, letZeroOk
    assert_eq!(out.error_kind, Some(ErrorKind::DeclTypeMismatch));

    // sorryAx + used_axioms + unsafe self-rec + partial mutual_def
    let mut b2 = TestIrBuilder::new();
    let (nat2, _, _) = b2.add_nat();
    let nat2_c = b2.e_const(nat2, &[]);
    let ax1 = b2.path(&["Init", "sorryAx"]);
    let ax2 = b2.path(&["myAxiom"]);
    b2.d_axiom(false, ax1, &[], nat2_c);
    b2.d_axiom(false, ax2, &[], nat2_c);
    // unsafe self-recursive def loop : Nat := loop
    let loop_nm = b2.path(&["loop"]);
    let loop_c = b2.e_const(loop_nm, &[]);
    b2.d_def(DeclSafety::Unsafe, RedHints::Opaque, loop_nm, &[], nat2_c, loop_c);
    // partial mutual_def f := g, g := f
    let fn_f = b2.path(&["f"]);
    let fn_g = b2.path(&["g"]);
    let fc = b2.e_const(fn_f, &[]);
    let gc = b2.e_const(fn_g, &[]);
    b2.d_mutual_def(&[
        (fn_f, &[], nat2_c, gc, RedHints::Opaque, DeclSafety::Partial),
        (fn_g, &[], nat2_c, fc, RedHints::Opaque, DeclSafety::Partial),
    ]);
    let (out2, ax_ids) = run_check(&b2);
    assert!(out2.accepted, "got {:?}", out2.error_kind);
    assert!(out2.has_sorry_ax);
    assert_eq!(out2.used_axioms_count, 2);
    assert_eq!(ax_ids[0], ax1);
    assert_eq!(ax_ids[1], ax2);
}

// ---------------------------------------------------------------------------
// 8. BigNatSlice & Universe Level Algebra direct primitive tests
// ---------------------------------------------------------------------------

#[test]
fn test_bignat_slice_exact_arithmetic() {
    let mut buf = [0u32; 4096];
    let mut arena = BumpArena::new(&mut buf);
    let mut dec_buf = [0u8; 600];

    let a = BigNatSlice::from_dec(&mut arena, b"123456789012345678901234567890")
        .unwrap()
        .unwrap();
    let b = BigNatSlice::from_dec(&mut arena, b"98765432109876543210")
        .unwrap()
        .unwrap();

    // div_rem: a == q * b + r and r < b
    let (q, r) = BigNatSlice::div_rem(&mut arena, a, b).unwrap();
    assert_eq!(BigNatSlice::cmp(&arena, r, b).unwrap(), Ordering::Less);
    let qb = BigNatSlice::mul(&mut arena, q, b).unwrap();
    let recon = BigNatSlice::add(&mut arena, qb, r).unwrap();
    assert_eq!(BigNatSlice::cmp(&arena, recon, a).unwrap(), Ordering::Equal);

    // sub saturating
    let under = BigNatSlice::sub(&mut arena, b, a).unwrap();
    assert!(under.is_zero());
    let diff = BigNatSlice::sub(&mut arena, a, b).unwrap();
    let sum_back = BigNatSlice::add(&mut arena, diff, b).unwrap();
    assert_eq!(BigNatSlice::cmp(&arena, sum_back, a).unwrap(), Ordering::Equal);

    // div by 0: (0, a)
    let (q0, r0) = BigNatSlice::div_rem(&mut arena, a, BigNatSlice::zero()).unwrap();
    assert!(q0.is_zero());
    assert_eq!(BigNatSlice::cmp(&arena, r0, a).unwrap(), Ordering::Equal);

    // pow_checked valid & overflow (> 512 digits)
    let two = BigNatSlice::from_u64(&mut arena, 2).unwrap();
    let e100 = BigNatSlice::from_u64(&mut arena, 100).unwrap();
    let p100 = BigNatSlice::pow_checked(&mut arena, two, e100)
        .unwrap()
        .unwrap();
    let n = BigNatSlice::to_dec(&mut arena, p100, &mut dec_buf)
        .unwrap()
        .unwrap();
    assert_eq!(&dec_buf[..n], b"1267650600228229401496703205376");

    let e2000 = BigNatSlice::from_u64(&mut arena, 2000).unwrap();
    // 2^2000 has 603 digits > 512 -> None!
    assert!(BigNatSlice::pow_checked(&mut arena, two, e2000)
        .unwrap()
        .is_none());
}

#[test]
fn test_level_leq_and_imax_algebra() {
    let mut buf = [0u32; 4096];
    let mut arena = BumpArena::new(&mut buf);
    let mut pool = InternPool::new_in(&mut arena, 16, 16).unwrap();
    let mut levels = HashConsLevel::new_in(&mut arena, 32).unwrap();
    let mut stack = FlatStack::new_in(&mut arena, 256).unwrap();

    let u_nm = pool.intern_path(&mut arena, &["u"]).unwrap();
    let v_nm = pool.intern_path(&mut arena, &["v"]).unwrap();
    let w_nm = pool.intern_path(&mut arena, &["w"]).unwrap();
    let z = levels.lvl_zero();
    let u = levels.mk_param(&mut arena, u_nm).unwrap();
    let v = levels.mk_param(&mut arena, v_nm).unwrap();
    let w = levels.mk_param(&mut arena, w_nm).unwrap();
    let su = levels.mk_succ(&mut arena, u).unwrap();
    let sv = levels.mk_succ(&mut arena, v).unwrap();

    // imax u 0 == 0
    let im_u0 = levels.mk_imax_raw(&mut arena, u, z, false).unwrap();
    assert!(level::level_eq(&mut arena, &mut levels, &mut stack, im_u0, z).unwrap());

    // imax u (succ v) == max u (succ v)
    let im_usv = levels.mk_imax_raw(&mut arena, u, sv, false).unwrap();
    let mx_usv = levels.mk_max_raw(&mut arena, u, sv, false).unwrap();
    assert!(level::level_eq(&mut arena, &mut levels, &mut stack, im_usv, mx_usv).unwrap());

    // !(u <= imax u v) because v=0 makes imax u 0 = 0
    let im_uv = levels.mk_imax_raw(&mut arena, u, v, false).unwrap();
    assert!(!level::level_leq(&mut arena, &mut levels, &mut stack, u, im_uv).unwrap());
    // imax u v <= max u v
    let mx_uv = levels.mk_max_raw(&mut arena, u, v, false).unwrap();
    assert!(level::level_leq(&mut arena, &mut levels, &mut stack, im_uv, mx_uv).unwrap());
    // !(succ u <= u)
    assert!(!level::level_leq(&mut arena, &mut levels, &mut stack, su, u).unwrap());
    // imax u (imax v w) == max (imax u w) (imax v w)
    let im_vw = levels.mk_imax_raw(&mut arena, v, w, false).unwrap();
    let im_u_vw = levels.mk_imax_raw(&mut arena, u, im_vw, false).unwrap();
    let im_uw = levels.mk_imax_raw(&mut arena, u, w, false).unwrap();
    let rhs = levels.mk_max_raw(&mut arena, im_uw, im_vw, false).unwrap();
    assert!(level::level_eq(&mut arena, &mut levels, &mut stack, im_u_vw, rhs).unwrap());
}

#[test]
fn test_lazy_delta_height_and_monotonic_memo_reuse() {
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, succ) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let succ_c = b.e_const(succ, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);

    // Low-height def `base := Nat.succ Nat.zero` (height 1)
    let base_nm = b.path(&["base"]);
    let one = b.e_app(succ_c, zero_c);
    b.d_def(DeclSafety::Safe, RedHints::Regular(1), base_nm, &[], nat_c, one);
    let base_c = b.e_const(base_nm, &[]);

    // High-height def `wrap1 := base` (height 10) and `wrap2 := base` (height 10)
    let w1 = b.path(&["wrap1"]);
    let w2 = b.path(&["wrap2"]);
    b.d_def(DeclSafety::Safe, RedHints::Regular(10), w1, &[], nat_c, base_c);
    b.d_def(DeclSafety::Safe, RedHints::Regular(10), w2, &[], nat_c, base_c);
    let w1_c = b.e_const(w1, &[]);
    let w2_c = b.e_const(w2, &[]);

    // Three separate theorems checking `wrap1 == wrap2` (cross-decl monotonic memo reuse!)
    let eq_w1_w2 = b.e_apps(eq1, &[nat_c, w1_c, w2_c]);
    let pf = b.e_apps(refl1, &[nat_c, w1_c]);
    for name in &["thmA", "thmB", "thmC"] {
        let nm = b.path(&[name]);
        b.d_thm(nm, &[], eq_w1_w2, pf);
    }

    let (out, _) = run_check_with_memo(&b, 7);
    assert!(out.accepted, "got {:?}", out.error_kind);
    assert_eq!(out.memo_evictions, 0);
    assert_eq!(out.whnf_evictions, 0);
    assert_eq!(out.infer_evictions, 0);
    assert!(
        out.memo_hits > 0 || out.infer_hits > 0,
        "expected cross-decl monotonic memo hits! {:?}",
        out
    );
    // Validate IrView directly too
    let mut raw = [0u8; 8192];
    let bytes = b.encode(&mut raw);
    let mut scr = [0u32; 256];
    assert!(IrView::validate(bytes, &mut scr).is_ok());
}

// ---------------------------------------------------------------------------
// 9. Adversary Soundness Regressions + Multi-Level Nested / Mutual Inductives
// ---------------------------------------------------------------------------

#[test]
fn test_adversary_01_spoofed_quot_lift_without_quot_decl_rejected() {
    // Declare `False`, `Eq`, `opaque Quot.mk`, `def Quot.lift ... := False` WITHOUT `DeclRef::Quot`.
    // Must NOT trigger `W_QUOT_LIFT` beta-reduction on `Quot.lift ... (Quot.mk ...)`!
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, _) = b.add_nat();
    let prop = b.e_sort(0);
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);

    // inductive False : Prop | (0 ctors)
    let false_nm = b.path(&["False"]);
    b.d_induct(false, &[], 0, &[(false_nm, prop, &[])]);
    let false_c = b.e_const(false_nm, &[]);

    // inductive True : Prop | intro : True
    let true_nm = b.path(&["True"]);
    let true_intro = b.path(&["True", "intro"]);
    let true_c = b.e_const(true_nm, &[]);
    b.d_induct(false, &[], 0, &[(true_nm, prop, &[(true_intro, true_c)])]);

    // opaque Quot.mk : Nat -> Nat := fun x => x  (NOT a real CONST_QUOT!)
    let qmk_nm = b.path(&["Quot", "mk"]);
    let nat_to_nat = b.e_forall(BinderInfo::Default, 0, nat_c, nat_c);
    let b0 = b.e_bvar(0);
    let id_nat = b.e_lam(BinderInfo::Default, 0, nat_c, b0);
    b.d_opaque(false, qmk_nm, &[], nat_to_nat, id_nat);
    let qmk_c = b.e_const(qmk_nm, &[]);

    // def Quot.lift (a b c : Nat) (f : Nat -> Prop) (h : Nat) (q : Nat) : Prop := False
    let qlift_nm = b.path(&["Quot", "lift"]);
    let f_ty = b.e_forall(BinderInfo::Default, 0, nat_c, prop);
    let mut qlift_ty = prop;
    qlift_ty = b.e_forall(BinderInfo::Default, 0, nat_c, qlift_ty); // q
    qlift_ty = b.e_forall(BinderInfo::Default, 0, nat_c, qlift_ty); // h
    qlift_ty = b.e_forall(BinderInfo::Default, 0, f_ty, qlift_ty); // f
    qlift_ty = b.e_forall(BinderInfo::Default, 0, nat_c, qlift_ty); // c
    qlift_ty = b.e_forall(BinderInfo::Default, 0, nat_c, qlift_ty); // b
    qlift_ty = b.e_forall(BinderInfo::Default, 0, nat_c, qlift_ty); // a
    let mut qlift_val = false_c;
    qlift_val = b.e_lam(BinderInfo::Default, 0, nat_c, qlift_val);
    qlift_val = b.e_lam(BinderInfo::Default, 0, nat_c, qlift_val);
    qlift_val = b.e_lam(BinderInfo::Default, 0, f_ty, qlift_val);
    qlift_val = b.e_lam(BinderInfo::Default, 0, nat_c, qlift_val);
    qlift_val = b.e_lam(BinderInfo::Default, 0, nat_c, qlift_val);
    qlift_val = b.e_lam(BinderInfo::Default, 0, nat_c, qlift_val);
    b.d_def(
        DeclSafety::Safe,
        RedHints::Regular(1),
        qlift_nm,
        &[],
        qlift_ty,
        qlift_val,
    );
    let qlift_c = b.e_const(qlift_nm, &[]);

    // Exploit attempt: `thm bogus : Eq.{1} Prop (Quot.lift 0 0 0 (fun _ => True) 0 (Quot.mk 0)) True := Eq.refl Prop True`
    // If `W_QUOT_LIFT` fired unsafely, LHS would reduce to `(fun _ => True) 0 == True`!
    // Sound behavior: LHS unfolds to `False`, which is NOT defeq to `True` -> REJECTED!
    let const_true = b.e_lam(BinderInfo::Default, 0, nat_c, true_c);
    let qmk0 = b.e_app(qmk_c, zero_c);
    let lhs = b.e_apps(qlift_c, &[zero_c, zero_c, zero_c, const_true, zero_c, qmk0]);
    let eq_prop = b.e_apps(eq1, &[prop, lhs, true_c]);
    let pf = b.e_apps(refl1, &[prop, true_c]);
    let bogus = b.path(&["bogus"]);
    let _ = type0;
    b.d_thm(bogus, &[], eq_prop, pf);

    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::DeclTypeMismatch));
}

#[test]
fn test_adversary_02_prop_large_elim_sneaky_index_expr_rejected() {
    // `def constT (_ : Bool) : Bool := Bool.true`
    // `inductive Sneaky : Bool -> Prop | mk (b : Bool) : Sneaky (constT b)`
    // Because `constT b` is NOT literally the field FVar `b`, `Sneaky.rec` MUST NOT allow
    // large elimination into Type (`Sneaky.rec` must have 0 universe params, not 1!).
    let mut b = TestIrBuilder::new();
    let (bool_nm, _bf, bt) = b.add_bool();
    let prop = b.e_sort(0);
    let l1 = b.lvl_succ(0);
    let bool_c = b.e_const(bool_nm, &[]);
    let bt_c = b.e_const(bt, &[]);

    let const_t = b.path(&["constT"]);
    let bool_to_bool = b.e_forall(BinderInfo::Default, 0, bool_c, bool_c);
    let const_t_val = b.e_lam(BinderInfo::Default, 0, bool_c, bt_c);
    b.d_def(
        DeclSafety::Safe,
        RedHints::Regular(1),
        const_t,
        &[],
        bool_to_bool,
        const_t_val,
    );
    let const_t_c = b.e_const(const_t, &[]);

    let sneaky = b.path(&["Sneaky"]);
    let sneaky_mk = b.path(&["Sneaky", "mk"]);
    let sneaky_c = b.e_const(sneaky, &[]);
    let sneaky_ty = b.e_forall(BinderInfo::Default, 0, bool_c, prop);
    let b0 = b.e_bvar(0);
    let ct_b0 = b.e_app(const_t_c, b0);
    let ret = b.e_app(sneaky_c, ct_b0);
    let mk_ty = b.e_forall(BinderInfo::Default, 0, bool_c, ret);
    b.d_induct(false, &[], 0, &[(sneaky, sneaky_ty, &[(sneaky_mk, mk_ty)])]);

    // Try referencing `Sneaky.rec.{1}` (which only exists if elim_to_any_sort == true!)
    let sneaky_rec = b.path(&["Sneaky", "rec"]);
    let bad_ref = b.e_const(sneaky_rec, &[l1]);
    let probe = b.path(&["probe"]);
    let l2 = b.lvl_succ(l1);
    let probe_ty = b.e_sort(l2);
    b.d_def(
        DeclSafety::Safe,
        RedHints::Regular(1),
        probe,
        &[],
        probe_ty,
        bad_ref,
    );

    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::LevelParamArity));
}

fn add_list_and_prod(b: &mut TestIrBuilder) -> (u32, u32, u32, u32, u32) {
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let u = b.path(&["u"]);
    let lu = b.lvl_param(u);
    let su = b.lvl_succ(lu);
    let type_u = b.e_sort(su);
    let b0 = b.e_bvar(0);
    let b1 = b.e_bvar(1);
    let b2 = b.e_bvar(2);
    let b3 = b.e_bvar(3);

    let list_nm = b.path(&["List"]);
    let list_nil = b.path(&["List", "nil"]);
    let list_cons = b.path(&["List", "cons"]);
    let list_ty = b.e_forall(BinderInfo::Default, 0, type_u, type_u);
    let list_c = b.e_const(list_nm, &[lu]);
    let list_b0 = b.e_app(list_c, b0);
    let nil_ty = b.e_forall(BinderInfo::Default, 0, type_u, list_b0);
    let list_b1 = b.e_app(list_c, b1);
    let list_b2 = b.e_app(list_c, b2);
    let cons_r = b.e_forall(BinderInfo::Default, 0, list_b1, list_b2);
    let cons_h = b.e_forall(BinderInfo::Default, 0, b0, cons_r);
    let cons_ty = b.e_forall(BinderInfo::Default, 0, type_u, cons_h);
    b.d_induct(
        false,
        &[u],
        1,
        &[(list_nm, list_ty, &[(list_nil, nil_ty), (list_cons, cons_ty)])],
    );

    let prod_nm = b.path(&["Prod"]);
    let prod_mk = b.path(&["Prod", "mk"]);
    let prod_c = b.e_const(prod_nm, &[]);
    let pty1 = b.e_forall(BinderInfo::Default, 0, type0, type0);
    let prod_ty = b.e_forall(BinderInfo::Default, 0, type0, pty1);
    let prod_ret = b.e_apps(prod_c, &[b3, b2]);
    let pm3 = b.e_forall(BinderInfo::Default, 0, b1, prod_ret);
    let pm2 = b.e_forall(BinderInfo::Default, 0, b1, pm3);
    let pm1 = b.e_forall(BinderInfo::Default, 0, type0, pm2);
    let prod_mk_ty = b.e_forall(BinderInfo::Default, 0, type0, pm1);
    b.d_induct(false, &[], 2, &[(prod_nm, prod_ty, &[(prod_mk, prod_mk_ty)])]);
    (list_nm, list_nil, list_cons, prod_nm, prod_mk)
}

#[test]
fn test_adversary_03_nested_aux_recursor_overwrite_rejected() {
    // Pre-declare `axiom Tree.rec_1 : Prop`, then declare nested `inductive Tree | node : List Tree -> Tree`.
    // Must REJECT with `AlreadyDeclared` rather than silently overwriting `Tree.rec_1`!
    let mut b = TestIrBuilder::new();
    let prop = b.e_sort(0);
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let (list_nm, _, _, _, _) = add_list_and_prod(&mut b);

    // Pre-declare colliding `axiom Tree.rec_1 : Prop`
    let tree_rec1 = b.path(&["Tree", "rec_1"]);
    b.d_axiom(false, tree_rec1, &[], prop);

    // Nested inductive `Tree : Type 0 | node : List.{0} Tree -> Tree` -> synthesizes `Tree.rec_1`!
    let tree_nm = b.path(&["Tree"]);
    let tree_node = b.path(&["Tree", "node"]);
    let tree_c = b.e_const(tree_nm, &[]);
    let list0 = b.e_const(list_nm, &[0]);
    let list_tree = b.e_app(list0, tree_c);
    let node_ty = b.e_forall(BinderInfo::Default, 0, list_tree, tree_c);
    b.d_induct(false, &[], 0, &[(tree_nm, type0, &[(tree_node, node_ty)])]);

    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::AlreadyDeclared));
}

#[test]
fn test_multilevel_nested_list_prod_and_structure_rec_eta() {
    // 2-level nested inductive: `inductive Rose : Type 0 | mk : List (Prod Nat Rose) -> Rose`
    // plus `to_cnstr_when_structure` reduction on an abstract `p : Prod Nat Nat` via `Prod.rec`!
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, _zero, _succ) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);
    let b0 = b.e_bvar(0);
    let b1 = b.e_bvar(1);
    let (list_nm, _, _, prod_nm, _) = add_list_and_prod(&mut b);
    let prod_c = b.e_const(prod_nm, &[]);

    // 2-level nested `Rose : Type 0 | mk : List.{0} (Prod Nat Rose) -> Rose`
    let rose_nm = b.path(&["Rose"]);
    let rose_mk = b.path(&["Rose", "mk"]);
    let rose_c = b.e_const(rose_nm, &[]);
    let list0 = b.e_const(list_nm, &[0]);
    let prod_nat_rose = b.e_apps(prod_c, &[nat_c, rose_c]);
    let list_prod = b.e_app(list0, prod_nat_rose);
    let rose_mk_ty = b.e_forall(BinderInfo::Default, 0, list_prod, rose_c);
    b.d_induct(false, &[], 0, &[(rose_nm, type0, &[(rose_mk, rose_mk_ty)])]);

    // Test `to_cnstr_when_structure`: for abstract `p : Prod Nat Nat`,
    // `Prod.rec.{1} Nat Nat (fun _ => Nat) (fun a _ => a) p == p.0`!
    let prod_rec = b.path(&["Prod", "rec"]);
    let prod_rec1 = b.e_const(prod_rec, &[l1]);
    let prod_nn = b.e_apps(prod_c, &[nat_c, nat_c]);
    let motive = b.e_lam(BinderInfo::Default, 0, prod_nn, nat_c);
    let minor_in = b.e_lam(BinderInfo::Default, 0, nat_c, b1);
    let minor = b.e_lam(BinderInfo::Default, 0, nat_c, minor_in);
    let lhs_p = b.e_apps(prod_rec1, &[nat_c, nat_c, motive, minor, b0]);
    let rhs_p = b.e_proj(prod_nm, 0, b0);
    let eq_p = b.e_apps(eq1, &[nat_c, lhs_p, rhs_p]);
    let thm_ty = b.e_forall(BinderInfo::Default, 0, prod_nn, eq_p);
    let pf_body = b.e_apps(refl1, &[nat_c, rhs_p]);
    let thm_pf = b.e_lam(BinderInfo::Default, 0, prod_nn, pf_body);
    let thm_nm = b.path(&["prodRecEta"]);
    b.d_thm(thm_nm, &[], thm_ty, thm_pf);

    let (out, _) = run_check(&b);
    assert!(out.accepted, "expected accepted, got {:?}", out.error_kind);
    assert_eq!(out.decls_checked, 6);
}

#[test]
fn test_mutual_nested_shared_list_distinct_rec_rules() {
    // Mutual + nested inductive with TWO aux targets sharing `List`:
    //   inductive A | mkA : List A -> A
    //   inductive B | mkB : List B -> B
    // Synthesizes `A.rec_1` (for `List A`) and `A.rec_2` (for `List B`) — verify `A.rec_2`
    // reduces `List.nil B` to the `List B` nil minor (`one_c`), NOT `List A`'s (`zero_c`)!
    let mut b = TestIrBuilder::new();
    let (eq_nm, eq_refl) = b.add_eq();
    let (nat, zero, succ) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let zero_c = b.e_const(zero, &[]);
    let succ_c = b.e_const(succ, &[]);
    let one_c = b.e_app(succ_c, zero_c);
    let eq1 = b.e_const(eq_nm, &[l1]);
    let refl1 = b.e_const(eq_refl, &[l1]);
    let (list_nm, list_nil, _, _, _) = add_list_and_prod(&mut b);

    // Mutual nested `A` and `B`
    let a_nm = b.path(&["A"]);
    let mk_a = b.path(&["A", "mkA"]);
    let b_nm = b.path(&["B"]);
    let mk_b = b.path(&["B", "mkB"]);
    let a_c = b.e_const(a_nm, &[]);
    let b_c = b.e_const(b_nm, &[]);
    let list0 = b.e_const(list_nm, &[0]);
    let list_a = b.e_app(list0, a_c);
    let list_b = b.e_app(list0, b_c);
    let mka_ty = b.e_forall(BinderInfo::Default, 0, list_a, a_c);
    let mkb_ty = b.e_forall(BinderInfo::Default, 0, list_b, b_c);
    b.d_induct(
        false,
        &[],
        0,
        &[(a_nm, type0, &[(mk_a, mka_ty)]), (b_nm, type0, &[(mk_b, mkb_ty)])],
    );

    let rec2_nm = b.path(&["A", "rec_2"]);
    let rec2 = b.e_const(rec2_nm, &[l1]);
    let m_a = b.e_lam(BinderInfo::Default, 0, a_c, nat_c);
    let m_b = b.e_lam(BinderInfo::Default, 0, b_c, nat_c);
    let m_la = b.e_lam(BinderInfo::Default, 0, list_a, nat_c);
    let m_lb = b.e_lam(BinderInfo::Default, 0, list_b, nat_c);

    let min_mka_1 = b.e_lam(BinderInfo::Default, 0, nat_c, zero_c);
    let min_mka = b.e_lam(BinderInfo::Default, 0, list_a, min_mka_1);
    let min_mkb_1 = b.e_lam(BinderInfo::Default, 0, nat_c, zero_c);
    let min_mkb = b.e_lam(BinderInfo::Default, 0, list_b, min_mkb_1);

    let cla3 = b.e_lam(BinderInfo::Default, 0, nat_c, zero_c);
    let cla2 = b.e_lam(BinderInfo::Default, 0, nat_c, cla3);
    let cla1 = b.e_lam(BinderInfo::Default, 0, list_a, cla2);
    let min_cons_la = b.e_lam(BinderInfo::Default, 0, a_c, cla1);

    let clb3 = b.e_lam(BinderInfo::Default, 0, nat_c, one_c);
    let clb2 = b.e_lam(BinderInfo::Default, 0, nat_c, clb3);
    let clb1 = b.e_lam(BinderInfo::Default, 0, list_b, clb2);
    let min_cons_lb = b.e_lam(BinderInfo::Default, 0, b_c, clb1);

    let nil0 = b.e_const(list_nil, &[0]);
    let nil_b = b.e_app(nil0, b_c);
    let app = b.e_apps(
        rec2,
        &[
            m_a,
            m_b,
            m_la,
            m_lb,
            min_mka,
            min_mkb,
            zero_c,
            min_cons_la,
            one_c,
            min_cons_lb,
            nil_b,
        ],
    );
    let eq_e = b.e_apps(eq1, &[nat_c, app, one_c]);
    let pf = b.e_apps(refl1, &[nat_c, one_c]);
    let thm = b.path(&["rec2Distinct"]);
    b.d_thm(thm, &[], eq_e, pf);

    let (out, _) = run_check(&b);
    assert!(out.accepted, "expected accepted, got {:?}", out.error_kind);
}

#[test]
fn test_negative_nested_list_prod_positivity_rejected() {
    // Negative occurrence buried 2 levels inside nested inductives:
    //   `inductive Bad : Type 0 | mk : List (Prod Nat (Bad -> Bad)) -> Bad`
    // Must REJECT with `ErrorKind::InvalidInduct`!
    let mut b = TestIrBuilder::new();
    let (nat, _, _) = b.add_nat();
    let l1 = b.lvl_succ(0);
    let type0 = b.e_sort(l1);
    let nat_c = b.e_const(nat, &[]);
    let (list_nm, _, _, prod_nm, _) = add_list_and_prod(&mut b);
    let prod_c = b.e_const(prod_nm, &[]);

    let bad_nm = b.path(&["Bad"]);
    let bad_mk = b.path(&["Bad", "mk"]);
    let bad_c = b.e_const(bad_nm, &[]);
    let bad_to_bad = b.e_forall(BinderInfo::Default, 0, bad_c, bad_c);
    let list0 = b.e_const(list_nm, &[0]);
    let prod_bad = b.e_apps(prod_c, &[nat_c, bad_to_bad]);
    let fld = b.e_app(list0, prod_bad);
    let bad_mk_ty = b.e_forall(BinderInfo::Default, 0, fld, bad_c);
    b.d_induct(false, &[], 0, &[(bad_nm, type0, &[(bad_mk, bad_mk_ty)])]);

    let (out, _) = run_check(&b);
    assert!(!out.accepted);
    assert_eq!(out.error_kind, Some(ErrorKind::InvalidInduct));
}
