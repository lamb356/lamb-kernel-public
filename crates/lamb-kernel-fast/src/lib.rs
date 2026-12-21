#![forbid(unsafe_code)]
//! Safe host checker for validated Lean IR.
//!
//! The scalar kernel is the authority on diagnostics, resource boundaries and
//! any operation the host evaluator cannot establish. Only a complete positive
//! check is published from here. A decline requires replay from the first row.

use lamb_kernel_core::{CheckConfig, CheckOutcome, ErrorKind, MAX_MEMO_POW2};

mod source;
use source::Input;
#[cfg(feature = "typed")]
pub mod typed;

// All IR references retain their original index space. Only declaration
// iteration is projected, in strictly increasing order.
mod ir {
    pub use lamb_kernel_core::ir::{BinderInfo, DeclRef, DeclSafety, ExprRef, LevelRef, NameRef, RedHints};
    use crate::Input;

    pub(crate) struct IrView<'a> {
        pub all: Input<'a>,
        pub rows: &'a [u32],
    }
    impl<'a> std::ops::Deref for IrView<'a> {
        type Target = Input<'a>;
        fn deref(&self) -> &Self::Target { &self.all }
    }
    impl IrView<'_> {
        pub fn n_decls(&self) -> u32 { self.rows.len() as u32 }
        pub fn decl(&self, i: u32) -> Option<DeclRef> { self.all.decl(*self.rows.get(i as usize)?) }
    }
}

// Use the original scalar implementations verbatim. The ABI and its crate
// continue to build independently with the exact original features.
#[allow(dead_code)]
#[path = "../../lamb-kernel-core/src/primitives.rs"]
mod primitives;
#[allow(dead_code)]
#[path = "../../lamb-kernel-core/src/expr_ops.rs"]
mod expr_ops;
#[allow(dead_code)]
#[path = "../../lamb-kernel-core/src/level.rs"]
mod level;
include!(concat!(env!("OUT_DIR"), "/vm.rs"));
include!(concat!(env!("OUT_DIR"), "/decls.rs"));

mod cases;
mod plan;
mod env;
mod shape;
mod lower;
mod cache;
mod universe;
mod term;
mod infer;
mod reduce;
mod convert;
type Checked<T> = Result<T, ErrorKind>;

include!(concat!(env!("OUT_DIR"), "/prelude.rs"));
mod run;
pub use run::{
    check, check_scalar_wire, check_with_options, schedule, schedule_with_options, DedupCache,
    DedupStats, RunOptions,
};
#[cfg(feature = "typed")]
pub use run::check_typed;

#[cfg(test)]
mod tests {
    use super::*;
    use lamb_kernel_core::ir::IrView as Wire;
    #[test]
    #[ignore = "requires a supplied LKIR directory"]
    fn evaluate_modules() {
        let mut paths:Vec<_> = std::fs::read_dir(std::env::var("LAMB_IR_DIR").unwrap()).unwrap()
            .filter_map(|f|f.ok()).map(|f|f.path()).filter(|p|p.extension().is_some_and(|e|e=="lkir")).collect();
        paths.sort();
        let mut failures = Vec::new();
        for path in paths {
            let bin=std::fs::read(&path).unwrap();
            let h=Wire::parse_header(&bin).unwrap();
            let v=Wire::validate(&bin,&mut vec![0;h.n_exprs as usize]).unwrap();
            let start=std::time::Instant::now();
            let (env,_)=lower::lower(&Input::Wire(v),16<<20,CheckConfig::default(),false).unwrap();
            let now=std::time::Instant::now();
            let mut buf=vec![0;crate::term::UNIVERSE_WORDS];
            let mut worker=term::Eval::new(&env,&mut buf).unwrap();
            let mut failed=0;
            let mut slow=Vec::new();
            let only=std::env::var("LAMB_ROWS").ok().map(|s|s.split(',').map(|x|x.parse::<u32>().unwrap()).collect::<Vec<_>>());
            for group in &env.groups {
            for (offset,task) in env.tasks[group.first..group.end].iter().enumerate() {
                if only.as_ref().is_some_and(|v|!v.contains(&env.entry(task.id).row)) {continue;}
                #[cfg(feature="trace")] let before=worker.visited;let begin=std::time::Instant::now();
                if let Err(e)=worker.declaration(task.id,offset==0||only.is_some()) {
                    failed+=1;
                    if failed<9 {eprintln!("FAIL {} {} {:?} {:?}",path.display(),worker.row,v.name(env.entry(task.id).name),e);}
                }
                #[cfg(feature="trace")]
                if std::env::var_os("LAMB_CSV").is_some() {
                    eprintln!("ROW {} {} {} {} {} {} {:?}",worker.row,env.entry(task.id).name,env.entry(task.id).kind(),worker.visited-before,begin.elapsed().as_nanos(),task.cost,worker.stats);
                }
                #[cfg(feature="trace")]
                if only.is_some() || begin.elapsed().as_micros()>1500 {eprintln!("COST {} {:?} {}",worker.row,begin.elapsed(),worker.diag());}
                slow.push((begin.elapsed(),worker.row));
            }
            }
            slow.sort_unstable_by(|a,b|b.cmp(a));
            eprintln!("MODULE {} total={:?} eval={:?} fail={}/{} visits={} peak={} slow={:?}",path.display(),start.elapsed(),now.elapsed(),failed,env.tasks.len(),worker.visited,worker.words(),&slow[..slow.len().min(3)]);
            if failed!=0 {failures.push(path);}
        }
        assert!(failures.is_empty(),"{failures:?}");
    }
    #[test]
    #[ignore = "requires a supplied LKIR directory"]
    fn load_modules() {
        let mut paths:Vec<_> = std::fs::read_dir(std::env::var("LAMB_IR_DIR").expect("LAMB_IR_DIR")).unwrap()
            .filter_map(|f|f.ok()).map(|f|f.path()).filter(|p|p.extension().is_some_and(|e|e=="lkir")).collect();
        paths.sort();
        let mut failures = Vec::new();
        for path in paths {
            let bin = std::fs::read(&path).unwrap();
            let h = Wire::parse_header(&bin).unwrap();
            let v = Wire::validate(&bin,&mut vec![0;h.n_exprs as usize]).unwrap();
            let now = std::time::Instant::now();
            let result = lower::lower(&Input::Wire(v),16<<20,CheckConfig::default(),false);
            eprintln!("{} {:?} {:?}",path.display(),now.elapsed(),result.as_ref().map(|(e,o)|(e.tasks.len(),o.exprs_visited)));
            if result.is_err() {failures.push(path);}
        }
        assert!(failures.is_empty(),"{failures:?}");
    }
}

#[cfg(test)]
mod v9_regressions {
    use super::*;
    use crate::env::{Builtins, Inductive, Node, SharedEnv, APP, BIG, CONST, NAT, VAR};
    use crate::ir::{BinderInfo, DeclSafety, RedHints};
    use crate::plan::{Entry, ARITY_SHIFT};
    use crate::primitives::{CONST_AXIOM, CONST_DEF, CONST_INDUCT};
    use crate::term::{Eval, Term, UNIVERSE_WORDS};
    use lamb_kernel_core::ir::{IrHeader, IrView as Wire};

    struct Lkir {
        strings: Vec<u8>,
        names: Vec<[u32; 4]>,
        levels: Vec<[u32; 3]>,
        level_lists: Vec<u32>,
        name_lists: Vec<u32>,
        exprs: Vec<[u32; 6]>,
        ind_ctors: Vec<[u32; 2]>,
        ind_types: Vec<[u32; 4]>,
        mut_defs: Vec<[u32; 8]>,
        decls: Vec<[u32; 8]>,
    }

    impl Lkir {
        fn new() -> Self {
            Self {
                strings: Vec::new(),
                names: vec![[0; 4]],
                levels: Vec::new(),
                level_lists: Vec::new(),
                name_lists: Vec::new(),
                exprs: Vec::new(),
                ind_ctors: Vec::new(),
                ind_types: Vec::new(),
                mut_defs: Vec::new(),
                decls: Vec::new(),
            }
        }
        fn s(&mut self, s: &str) -> (u32, u32) {
            let off = self.strings.len() as u32;
            self.strings.extend_from_slice(s.as_bytes());
            (off, s.len() as u32)
        }
        fn name(&mut self, parent: u32, seg: &str) -> u32 {
            let (off, len) = self.s(seg);
            let id = self.names.len() as u32;
            self.names.push([1, parent, off, len]);
            id
        }
        fn lvl_zero(&mut self) -> u32 {
            let id = self.levels.len() as u32;
            self.levels.push([0, 0, 0]);
            id
        }
        fn lvl_succ(&mut self, inner: u32) -> u32 {
            let id = self.levels.len() as u32;
            self.levels.push([1, inner, 0]);
            id
        }
        fn lvl_param(&mut self, nm: u32) -> u32 {
            let id = self.levels.len() as u32;
            self.levels.push([4, nm, 0]);
            id
        }
        fn push_ll(&mut self, ls: &[u32]) -> (u32, u32) {
            let st = self.level_lists.len() as u32;
            self.level_lists.extend_from_slice(ls);
            (st, ls.len() as u32)
        }
        fn push_nl(&mut self, ns: &[u32]) -> (u32, u32) {
            let st = self.name_lists.len() as u32;
            self.name_lists.extend_from_slice(ns);
            (st, ns.len() as u32)
        }
        fn bvar(&mut self, i: u32) -> u32 {
            let id = self.exprs.len() as u32;
            self.exprs.push([0, 0, i, 0, 0, 0]);
            id
        }
        fn sort(&mut self, l: u32) -> u32 {
            let id = self.exprs.len() as u32;
            self.exprs.push([1, 0, l, 0, 0, 0]);
            id
        }
        fn cnst(&mut self, nm: u32, ls: &[u32]) -> u32 {
            let (s, l) = self.push_ll(ls);
            let id = self.exprs.len() as u32;
            self.exprs.push([2, 0, nm, s, l, 0]);
            id
        }
        fn app(&mut self, f: u32, a: u32) -> u32 {
            let id = self.exprs.len() as u32;
            self.exprs.push([3, 0, f, a, 0, 0]);
            id
        }
        fn lam(&mut self, bi: BinderInfo, nm: u32, ty: u32, body: u32) -> u32 {
            let id = self.exprs.len() as u32;
            self.exprs.push([4, bi.as_u32(), nm, ty, body, 0]);
            id
        }
        fn pi(&mut self, bi: BinderInfo, nm: u32, ty: u32, body: u32) -> u32 {
            let id = self.exprs.len() as u32;
            self.exprs.push([5, bi.as_u32(), nm, ty, body, 0]);
            id
        }
        fn proj(&mut self, ty_nm: u32, field: u32, s: u32) -> u32 {
            let id = self.exprs.len() as u32;
            self.exprs.push([9, 0, ty_nm, field, s, 0]);
            id
        }
        fn axiom(&mut self, is_unsafe: bool, nm: u32, lp: &[u32], ty: u32) {
            let (s, l) = self.push_nl(lp);
            self.decls.push([0, u32::from(is_unsafe), nm, s, l, ty, 0, 0]);
        }
        fn def(&mut self, safety: DeclSafety, hints: RedHints, nm: u32, lp: &[u32], ty: u32, val: u32) {
            let (s, l) = self.push_nl(lp);
            let flags = safety.as_u32() | (hints.kind_u32() << 8);
            self.decls.push([1, flags, nm, s, l, ty, val, hints.height_u32()]);
        }
        fn thm(&mut self, nm: u32, lp: &[u32], ty: u32, val: u32) {
            let (s, l) = self.push_nl(lp);
            self.decls.push([2, 0, nm, s, l, ty, val, 0]);
        }
        fn induct(&mut self, is_unsafe: bool, lp: &[u32], num_params: u32, types: &[(u32, u32, &[(u32, u32)])]) {
            let (ls, ll) = self.push_nl(lp);
            let it_start = self.ind_types.len() as u32;
            for &(nm, ty, ctors) in types {
                let c_start = self.ind_ctors.len() as u32;
                for &(cnm, cty) in ctors {
                    self.ind_ctors.push([cnm, cty]);
                }
                self.ind_types.push([nm, ty, c_start, ctors.len() as u32]);
            }
            self.decls.push([5, u32::from(is_unsafe), ls, ll, num_params, it_start, types.len() as u32, 0]);
        }
        fn encode(&self) -> Vec<u8> {
            let h = IrHeader {
                version: 1,
                flags: 0,
                n_strings_bytes: self.strings.len() as u32,
                n_names: self.names.len() as u32,
                n_levels: self.levels.len() as u32,
                n_level_lists: self.level_lists.len() as u32,
                n_name_lists: self.name_lists.len() as u32,
                n_exprs: self.exprs.len() as u32,
                n_decls: self.decls.len() as u32,
                n_ind_types: self.ind_types.len() as u32,
                n_ind_ctors: self.ind_ctors.len() as u32,
                n_mut_defs: self.mut_defs.len() as u32,
            };
            let mut out = Vec::new();
            out.extend_from_slice(b"LKLIR001");
            for v in [
                h.version, h.flags, h.n_strings_bytes, h.n_names, h.n_levels,
                h.n_level_lists, h.n_name_lists, h.n_exprs, h.n_decls,
                h.n_ind_types, h.n_ind_ctors, h.n_mut_defs, 0, 0,
            ] {
                out.extend_from_slice(&v.to_le_bytes());
            }
            out.extend_from_slice(&self.strings);
            for x in &self.names { for v in x { out.extend_from_slice(&v.to_le_bytes()); } }
            for x in &self.levels { for v in x { out.extend_from_slice(&v.to_le_bytes()); } }
            for v in &self.level_lists { out.extend_from_slice(&v.to_le_bytes()); }
            for v in &self.name_lists { out.extend_from_slice(&v.to_le_bytes()); }
            for x in &self.exprs { for v in x { out.extend_from_slice(&v.to_le_bytes()); } }
            for x in &self.ind_ctors { for v in x { out.extend_from_slice(&v.to_le_bytes()); } }
            for x in &self.ind_types { for v in x { out.extend_from_slice(&v.to_le_bytes()); } }
            for x in &self.mut_defs { for v in x { out.extend_from_slice(&v.to_le_bytes()); } }
            for x in &self.decls { for v in x { out.extend_from_slice(&v.to_le_bytes()); } }
            out
        }
    }

    fn run_fast_and_scalar(bin: &[u8]) -> (Option<CheckOutcome>, CheckOutcome) {
        let h = Wire::parse_header(bin).unwrap();
        let view = Wire::validate(bin, &mut vec![0; h.n_exprs as usize]).unwrap();
        let cfg = CheckConfig::default();
        let budget = lamb_kernel_core::DEFAULT_ARENA_WORDS;
        let mut ax = vec![0u32; 64];
        let fast = check(&view, budget, cfg, &mut ax, 1);
        let mut arena = vec![0u32; budget as usize];
        let mut s_ax = vec![0u32; 64];
        let rows: Vec<u32> = (0..view.n_decls()).collect();
        let sub = crate::ir::IrView {
            all: Input::Wire(view),
            rows: &rows,
        };
        let scalar = decls::check_ir_view(&sub, &mut arena, cfg, &mut s_ax);
        (fast, scalar)
    }

    #[test]
    fn unsafe_mutual_inductive_with_opaque_container_accepts_but_safe_rejects() {
        for is_unsafe in [true, false] {
            let mut b = Lkir::new();
            let l0 = b.lvl_zero();
            let l1 = b.lvl_succ(l0);
            let t0 = b.sort(l1);
            let ref_nm = b.name(0, "OpaqueRef");
            let ref_ty = b.pi(BinderInfo::Default, 0, t0, t0);
            b.axiom(false, ref_nm, &[], ref_ty);

            let a_nm = b.name(0, "MutA");
            let a_mk = b.name(a_nm, "mk");
            let b_nm = b.name(0, "MutB");
            let b_mk = b.name(b_nm, "mk");
            let a_c = b.cnst(a_nm, &[]);
            let b_c = b.cnst(b_nm, &[]);
            let ref_c = b.cnst(ref_nm, &[]);
            let ref_b = b.app(ref_c, b_c);
            let ref_a = b.app(ref_c, a_c);
            let a_mk_ty = b.pi(BinderInfo::Default, 0, ref_b, a_c);
            let b_mk_ty = b.pi(BinderInfo::Default, 0, ref_a, b_c);
            b.induct(is_unsafe, &[], 0, &[(a_nm, t0, &[(a_mk, a_mk_ty)]), (b_nm, t0, &[(b_mk, b_mk_ty)])]);
            let bin = b.encode();
            let (fast, scalar) = run_fast_and_scalar(&bin);
            if is_unsafe {
                assert!(scalar.accepted, "scalar={scalar:?}");
                assert!(fast.as_ref().is_some_and(|o| o.accepted), "fast={fast:?} scalar={scalar:?}");
            } else {
                assert!(fast.is_none());
                assert!(!scalar.accepted);
                assert_eq!(scalar.error_kind, Some(ErrorKind::InvalidInduct));
            }
        }
    }

    #[test]
    fn unsafe_inductive_nested_in_bound_param_accepts_but_safe_rejects() {
        for is_unsafe in [true, false] {
            let mut b = Lkir::new();
            let l0 = b.lvl_zero();
            let l1 = b.lvl_succ(l0);
            let t0 = b.sort(l1);
            let u = b.name(0, "u");
            let lu = b.lvl_param(u);
            let lsu = b.lvl_succ(lu);
            let sort_u = b.sort(lsu);
            let f_ty = b.pi(BinderInfo::Default, 0, sort_u, sort_u);
            let unit_nm = b.name(0, "MyUnit");
            let unit_mk = b.name(unit_nm, "mk");
            let unit_c = b.cnst(unit_nm, &[]);
            b.induct(false, &[], 0, &[(unit_nm, t0, &[(unit_mk, unit_c)])]);

            let m_nm = b.name(0, "MLListImpl");
            let m_sq = b.name(m_nm, "squash");
            let m_ty_2 = b.pi(BinderInfo::Default, 0, sort_u, sort_u);
            let m_ty = b.pi(BinderInfo::Default, 0, f_ty, m_ty_2);
            let m_c = b.cnst(m_nm, &[lu]);
            let _bv0 = b.bvar(0);
            let bv1 = b.bvar(1);
            let bv2 = b.bvar(2);
            let m_f = b.app(m_c, bv2);
            let m_f_a = b.app(m_f, bv1);
            let f_m = b.app(bv2, m_f_a);
            let thunk = b.pi(BinderInfo::Default, 0, unit_c, f_m);
            let sq_f = b.app(m_c, bv2);
            let sq_ret = b.app(sq_f, bv1);
            let sq_body = b.pi(BinderInfo::Default, 0, thunk, sq_ret);
            let sq_p1 = b.pi(BinderInfo::Default, 0, sort_u, sq_body);
            let sq_ty = b.pi(BinderInfo::Default, 0, f_ty, sq_p1);
            b.induct(is_unsafe, &[u], 2, &[(m_nm, m_ty, &[(m_sq, sq_ty)])]);
            let bin = b.encode();
            let (fast, scalar) = run_fast_and_scalar(&bin);
            if is_unsafe {
                assert!(scalar.accepted, "scalar={scalar:?}");
                assert!(fast.as_ref().is_some_and(|o| o.accepted), "fast={fast:?} scalar={scalar:?}");
            } else {
                assert!(fast.is_none());
                assert!(!scalar.accepted);
                assert_eq!(scalar.error_kind, Some(ErrorKind::InvalidInduct));
            }
        }
    }

    #[test]
    fn unit_like_zero_field_struct_eta_and_opaque_hint_accept() {
        let mut b = Lkir::new();
        let l0 = b.lvl_zero();
        let prop = b.sort(l0);
        let l1 = b.lvl_succ(l0);
        let t0 = b.sort(l1);
        let u = b.name(0, "u");
        let lu = b.lvl_param(u);
        let lsu = b.lvl_succ(lu);
        let sort_su = b.sort(lsu);

        // PUnit.{u} : Sort (u+1) with 1 ctor, 0 fields.
        let pu_nm = b.name(0, "MyPUnit");
        let pu_mk = b.name(pu_nm, "unit");
        let pu_u = b.cnst(pu_nm, &[lu]);
        b.induct(false, &[u], 0, &[(pu_nm, sort_su, &[(pu_mk, pu_u)])]);

        // Wrap.{u} : Type u -> Type u with 1 field fst : α.
        let w_nm = b.name(0, "Wrap");
        let w_mk = b.name(w_nm, "mk");
        let w_ty = b.pi(BinderInfo::Default, 0, sort_su, sort_su);
        let w_u = b.cnst(w_nm, &[lu]);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let w_mk_ret = b.app(w_u, bv1);
        let w_mk_body = b.pi(BinderInfo::Default, 0, bv0, w_mk_ret);
        let w_mk_ty = b.pi(BinderInfo::Default, 0, sort_su, w_mk_body);
        b.induct(false, &[u], 1, &[(w_nm, w_ty, &[(w_mk, w_mk_ty)])]);

        // Eq.{u} : (α : Sort u) -> α -> α -> Prop, Eq.refl.{u} : (α : Sort u) -> (a : α) -> Eq.{u} α a a.
        let eq_nm = b.name(0, "MyEq");
        let eq_refl_nm = b.name(eq_nm, "refl");
        let sort_u = b.sort(lu);
        let eq_i1 = b.pi(BinderInfo::Default, 0, bv1, prop);
        let eq_i2 = b.pi(BinderInfo::Default, 0, bv0, eq_i1);
        let eq_ty = b.pi(BinderInfo::Default, 0, sort_u, eq_i2);
        b.axiom(false, eq_nm, &[u], eq_ty);
        let eq_c = b.cnst(eq_nm, &[lu]);
        let eq_a = b.app(eq_c, bv1);
        let eq_aa = b.app(eq_a, bv0);
        let eq_aaa = b.app(eq_aa, bv0);
        let refl_i = b.pi(BinderInfo::Default, 0, bv0, eq_aaa);
        let refl_ty = b.pi(BinderInfo::Default, 0, sort_u, refl_i);
        b.axiom(false, eq_refl_nm, &[u], refl_ty);

        // RedHints::Opaque def (mirrors Lean.Grind.*._autoParam).
        let op_nm = b.name(0, "autoOpaque");
        let id_ty = b.pi(BinderInfo::Default, 0, t0, t0);
        let id_val = b.lam(BinderInfo::Default, 0, t0, bv0);
        b.def(DeclSafety::Safe, RedHints::Opaque, op_nm, &[], id_ty, id_val);

        // theorem modify_eq_like (p : Wrap.{1} MyPUnit.{1}) (x : MyPUnit.{1}) : MyEq.{2} MyPUnit.{1} p.0 x := Eq.refl MyPUnit.{1} x
        let pu_1 = b.cnst(pu_nm, &[l0]);
        let w_1 = b.cnst(w_nm, &[l0]);
        let w_pu_1 = b.app(w_1, pu_1);
        let p_fst = b.proj(w_nm, 0, bv1);
        let eq_2 = b.cnst(eq_nm, &[l1]);
        let refl_2 = b.cnst(eq_refl_nm, &[l1]);
        let eq_2_pu = b.app(eq_2, pu_1);
        let eq_2_pfst = b.app(eq_2_pu, p_fst);
        let thm_body_ty = b.app(eq_2_pfst, bv0);
        let thm_ty_i = b.pi(BinderInfo::Default, 0, pu_1, thm_body_ty);
        let thm_ty = b.pi(BinderInfo::Default, 0, w_pu_1, thm_ty_i);
        let refl_pu = b.app(refl_2, pu_1);
        let refl_pu_x = b.app(refl_pu, bv0);
        let thm_val_i = b.lam(BinderInfo::Default, 0, pu_1, refl_pu_x);
        let thm_val = b.lam(BinderInfo::Default, 0, w_pu_1, thm_val_i);
        let thm_nm = b.name(0, "modify_eq_like");
        b.thm(thm_nm, &[], thm_ty, thm_val);

        let bin = b.encode();
        let (fast, scalar) = run_fast_and_scalar(&bin);
        assert!(scalar.accepted, "scalar={scalar:?}");
        assert!(fast.as_ref().is_some_and(|o| o.accepted), "fast={fast:?} scalar={scalar:?}");
    }

    #[test]
    fn nat_offset_eq_collapses_large_nat_add_without_unfolding() {
        let mut env = SharedEnv::default();
        let nat_id = 1u32;
        let zero_id = 2u32;
        let succ_id = 3u32;
        let add_id = 4u32;
        env.entries.push(Entry::default()); // slot 0 sentinel
        env.levels.push(crate::primitives::LevelView::Zero);
        env.levels.push(crate::primitives::LevelView::Succ(0));
        let nat_ty = env.append(Node::new(crate::env::SORT, 1, 0, 0)).unwrap();
        let push_e = |env: &mut SharedEnv, kind: u32, row: u32, flags: u32| {
            let id = env.entries.len() as u32;
            env.entries.push(Entry { row, flags: kind | flags, ..Entry::default() });
            id
        };
        let i_nat = push_e(&mut env, CONST_INDUCT, 1, 0);
        let i_zero = push_e(&mut env, CONST_AXIOM, 2, 0);
        let i_succ = push_e(&mut env, CONST_AXIOM, 3, 0);
        let i_add = push_e(&mut env, CONST_DEF, 4, 2u32 << crate::plan::HINT_SHIFT);
        assert_eq!((i_nat, i_zero, i_succ, i_add), (nat_id, zero_id, succ_id, add_id));
        env.entries[i_nat as usize].ty = nat_ty;
        env.entries[i_nat as usize].value = 0;
        env.ind.push(Inductive { positive_sort: true, sort_level: 1, ..Inductive::default() });
        env.entries[i_add as usize].flags |= 0 << ARITY_SHIFT;
        // Dummy self-referential `val` never unfolded because `nat_offset_eq` collapses first.
        let c_add = env.append(Node::new(CONST, add_id, 0, 0)).unwrap();
        let c_nat = env.append(Node::new(CONST, nat_id, 0, 0)).unwrap();
        let c_succ = env.append(Node::new(CONST, succ_id, 0, 0)).unwrap();
        env.entries[i_add as usize].value = c_add;
        env.entries[i_add as usize].ty = c_nat;
        env.builtins = Builtins {
            nat: nat_id,
            zero: zero_id,
            succ: succ_id,
            nat_ops: [add_id, 0, 0, 0, 0, 0, 0, 0],
            ..Builtins::default()
        };
        let n_57343 = env.append(Node::new(NAT, 57343, 0, 0)).unwrap();
        let n_1 = env.append(Node::new(NAT, 1, 0, 0)).unwrap();
        let n_57344 = env.append(Node::new(NAT, 57344, 0, 0)).unwrap();
        let n_57345 = env.append(Node::new(NAT, 57345, 0, 0)).unwrap();
        let x_var = env.append(Node::new(VAR, 0, 0, 0)).unwrap();
        let add_57343_1 = {
            let f = env.append(Node::new(APP, c_add, n_57343, 0)).unwrap();
            env.append(Node::new(APP, f, n_1, 0)).unwrap()
        };
        let add_x_57344 = {
            let f = env.append(Node::new(APP, c_add, x_var, 0)).unwrap();
            env.append(Node::new(APP, f, n_57344, 0)).unwrap()
        };
        let add_x_57343_1 = {
            let f = env.append(Node::new(APP, c_add, x_var, 0)).unwrap();
            env.append(Node::new(APP, f, add_57343_1, 0)).unwrap()
        };
        let add_x_57345 = {
            let f = env.append(Node::new(APP, c_add, x_var, 0)).unwrap();
            env.append(Node::new(APP, f, n_57345, 0)).unwrap()
        };
        let add_add_x_57344_1 = {
            let f = env.append(Node::new(APP, c_add, add_x_57344, 0)).unwrap();
            env.append(Node::new(APP, f, n_1, 0)).unwrap()
        };
        let add_add_x_57344_57344 = {
            let f = env.append(Node::new(APP, c_add, add_x_57344, 0)).unwrap();
            env.append(Node::new(APP, f, n_57344, 0)).unwrap()
        };
        let wrap = |env: &mut SharedEnv, body: u32| {
            let l = env.append(Node::new(crate::env::LAM, c_nat, body, 0)).unwrap();
            let id = env.entries.len() as u32;
            env.entries.push(Entry { row: 1, ty: l, ..Entry::default() });
            id
        };
        let wa = wrap(&mut env, add_x_57344);
        let wb = wrap(&mut env, add_x_57343_1);
        let wc = wrap(&mut env, add_x_57345);
        let wd = wrap(&mut env, add_add_x_57344_1);
        let wf = wrap(&mut env, add_add_x_57344_57344);
        let _ = (c_succ, BIG);
        env.live_variables();
        env.templates();
        env.mark_non_prop();
        env.encode();
        let mut buf = vec![0; UNIVERSE_WORDS];
        let mut eval = Eval::new(&env, &mut buf).unwrap();
        eval.start(10, true).unwrap();
        let x = eval.fresh(Term::constant(nat_id), crate::term::EMPTY).unwrap();
        let open = |eval: &mut Eval<'_>, wid: u32| {
            let code = env.node(env.entries[wid as usize].ty).b;
            eval.enter(code, 0, x).unwrap()
        };
        let a = open(&mut eval, wa);
        let b = open(&mut eval, wb);
        let c = open(&mut eval, wc);
        let d = open(&mut eval, wd);
        let f = open(&mut eval, wf);
        assert_eq!(eval.equal(a, b, 0), Ok(true), "a==b");
        assert_eq!(eval.equal(c, d, 0), Ok(true), "c==d");
        assert_eq!(eval.equal(a, f, 0), Ok(false), "a==f");
        assert_eq!(eval.equal(a, x, 0), Ok(false), "a==x");
    }

    #[test]
    #[ignore = "requires a supplied LKIR directory"]
    fn check_scalar_modules() {
        let mut paths: Vec<_> = std::fs::read_dir(std::env::var("LAMB_IR_DIR").unwrap()).unwrap()
            .filter_map(|f| f.ok()).map(|f| f.path()).filter(|p| p.extension().is_some_and(|e| e == "lkir")).collect();
        paths.sort();
        for path in paths {
            let bin = std::fs::read(&path).unwrap();
            let h = Wire::parse_header(&bin).unwrap();
            let view = Wire::validate(&bin, &mut vec![0; h.n_exprs as usize]).unwrap();
            let rows: Vec<u32> = (0..view.n_decls()).collect();
            let sub = crate::ir::IrView { all: Input::Wire(view), rows: &rows };
            let budget = 16u32 << 20;
            let mut arena = vec![0u32; budget as usize];
            let mut ax = vec![0u32; 256];
            let t0 = std::time::Instant::now();
            let out = decls::check_ir_view(&sub, &mut arena, CheckConfig::default(), &mut ax);
            eprintln!("SCALAR {} {:?} accepted={} decls={} err={:?} fail_idx={:?}", path.display(), t0.elapsed(), out.accepted, out.decls_checked, out.error_kind, out.first_error_decl_idx);
            assert!(out.accepted, "{out:?}");
        }
    }

    #[test]
    fn string_of_byte_array_proj_and_rec_via_of_list() {
        // Minimal Lean 4.32.2-style `String` structure with ctor `String.ofByteArray`
        // and `String.ofList` (without `String.mk`), verifying `Proj String 0`
        // and `String.rec` on a `LitStr` literal in scalar VM (`vm.rs`).
        let mut storage = vec![0u32; 1 << 18];
        let mut ks = vm::KernelState::new(&mut storage, CheckConfig::default(), 64, 16, 256, 32).unwrap();
        let l0 = ks.levels.lvl_zero();
        let l1 = ks.levels.mk_succ(&mut ks.arena, l0).unwrap();
        let prop = ks.exprs.mk_sort(&mut ks.arena, &ks.levels, l0).unwrap();
        let t0 = ks.exprs.mk_sort(&mut ks.arena, &ks.levels, l1).unwrap();
        let anon = ks.pool.anon_id();
        let nm_ba = ks.pool.intern_path(&mut ks.arena, &["BA"]).unwrap();
        let nm_valid = ks.pool.intern_path(&mut ks.arena, &["IsValid"]).unwrap();
        let nm_enc = ks.pool.intern_path(&mut ks.arena, &["utf8Enc"]).unwrap();
        let nm_proof = ks.pool.intern_path(&mut ks.arena, &["mkValid"]).unwrap();
        let nm_oba = ks.pool.intern_path(&mut ks.arena, &["String", "ofByteArray"]).unwrap();
        let nm_str_rec = ks.pool.intern_path(&mut ks.arena, &["String", "rec"]).unwrap();
        let nm_of_list = ks.pool.intern_path(&mut ks.arena, &["String", "ofList"]).unwrap();
        let nm_nat = ks.nm_nat;
        let nm_char = ks.nm_char;
        let nm_char_of_nat = ks.nm_char_of_nat;
        let nm_list = ks.pool.intern_path(&mut ks.arena, &["List"]).unwrap();
        let nm_nil = ks.nm_list_nil;
        let nm_cons = ks.nm_list_cons;
        let nm_str = ks.nm_string;

        let e_nat = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_nat, &[]).unwrap();
        let e_char = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_char, &[]).unwrap();
        let e_ba = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_ba, &[]).unwrap();
        let e_str = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_str, &[]).unwrap();
        let u_nm = ks.pool.intern_path(&mut ks.arena, &["u"]).unwrap();
        let lu = ks.levels.mk_param(&mut ks.arena, u_nm).unwrap();
        let lp_u = ks.arena.alloc_perm_slice(&[u_nm]).unwrap();
        let sort_u = ks.exprs.mk_sort(&mut ks.arena, &ks.levels, lu).unwrap();
        let e_bv0 = ks.exprs.mk_bvar(&mut ks.arena, 0).unwrap();
        let e_bv1 = ks.exprs.mk_bvar(&mut ks.arena, 1).unwrap();
        let list_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_list, &[lu]).unwrap();
        let list_a = ks.exprs.mk_app(&mut ks.arena, list_c, e_bv0).unwrap();
        let list_char_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_list, &[l0]).unwrap();
        let list_char = ks.exprs.mk_app(&mut ks.arena, list_char_c, e_char).unwrap();
        let list_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, sort_u, sort_u).unwrap();
        let nil_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, sort_u, list_a).unwrap();
        let list_a2 = ks.exprs.mk_app(&mut ks.arena, list_c, e_bv1).unwrap();
        let cons_r = ks.exprs.mk_forall(&mut ks.arena, anon, 0, list_a2, list_a2).unwrap();
        let cons_h = ks.exprs.mk_forall(&mut ks.arena, anon, 0, e_bv0, cons_r).unwrap();
        let cons_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, sort_u, cons_h).unwrap();
        let valid_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, e_ba, prop).unwrap();
        let enc_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, list_char, e_ba).unwrap();
        let enc_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_enc, &[]).unwrap();
        let valid_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_valid, &[]).unwrap();
        let enc_b0 = ks.exprs.mk_app(&mut ks.arena, enc_c, e_bv0).unwrap();
        let valid_enc = ks.exprs.mk_app(&mut ks.arena, valid_c, enc_b0).unwrap();
        let proof_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, list_char, valid_enc).unwrap();
        let con_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, e_nat, e_char).unwrap();

        ks.env.insert_axiom(&mut ks.arena, nm_nat, 0, 0, t0, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_char, 0, 0, t0, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_char_of_nat, 0, 0, con_ty, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_ba, 0, 0, t0, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_valid, 0, 0, valid_ty, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_enc, 0, 0, enc_ty, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_proof, 0, 0, proof_ty, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_list, lp_u, 1, list_ty, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_nil, lp_u, 1, nil_ty, false).unwrap();
        ks.env.insert_axiom(&mut ks.arena, nm_cons, lp_u, 1, cons_ty, false).unwrap();

        // Register `String` with single ctor `String.ofByteArray`.
        let ctors_perm = ks.arena.alloc_perm_slice(&[nm_oba]).unwrap();
        let all_str = ks.arena.alloc_perm_slice(&[nm_str]).unwrap();
        let valid_b0 = ks.exprs.mk_app(&mut ks.arena, valid_c, e_bv0).unwrap();
        let oba_h = ks.exprs.mk_forall(&mut ks.arena, anon, 0, valid_b0, e_str).unwrap();
        let oba_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, e_ba, oba_h).unwrap();
        ks.env.insert_induct(&mut ks.arena, crate::primitives::InductData {
            name: nm_str, ty: t0, lparams_off: 0, lparams_len: 0, sort_level: l1,
            num_params: 0, num_indices: 0, all_names_off: all_str, all_names_len: 1,
            ctors_off: ctors_perm, ctors_len: 1, is_unsafe: false, is_rec: false,
            is_prop: false, elim_to_any_sort: true, is_k_target: false,
        }).unwrap();
        ks.env.insert_ctor(&mut ks.arena, crate::primitives::CtorData {
            name: nm_oba, ind_name: nm_str, ctor_idx: 0, ty: oba_ty,
            lparams_off: 0, lparams_len: 0, num_params: 0, num_fields: 2, is_unsafe: false,
        }).unwrap();
        // Rule rhs: `fun (motive) (minor) (ba) (h) => minor ba h` -> 4 lambdas around `(#2 #1) #0`.
        let e_bv2 = ks.exprs.mk_bvar(&mut ks.arena, 2).unwrap();
        let rhs_body = ks.exprs.mk_apps_slice(&mut ks.arena, e_bv2, &[e_bv1, e_bv0]).unwrap();
        let mut rhs = rhs_body;
        for _ in 0..4 { rhs = ks.exprs.mk_lam(&mut ks.arena, anon, 0, prop, rhs).unwrap(); }
        let rules_perm = ks.arena.alloc_perm_slice(&[nm_oba, 2, rhs]).unwrap();
        let mot_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, e_str, sort_u).unwrap();
        ks.env.insert_rec(&mut ks.arena, crate::primitives::RecData {
            name: nm_str_rec, ind_name: nm_str, ty: mot_ty, lparams_off: lp_u, lparams_len: 1,
            num_params: 0, num_motives: 1, num_minors: 1, num_indices: 0,
            rules_off: rules_perm, rules_len: 1, k_ctor_ret_ty: crate::primitives::SENTINEL,
            is_k_target: false, elim_to_any_sort: true, is_unsafe: false,
        }).unwrap();

        // Define `String.ofList := fun cs => String.ofByteArray (utf8Enc cs) (mkValid cs)`.
        let oba_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_oba, &[]).unwrap();
        let proof_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_proof, &[]).unwrap();
        let proof_b0 = ks.exprs.mk_app(&mut ks.arena, proof_c, e_bv0).unwrap();
        let of_list_body = ks.exprs.mk_apps_slice(&mut ks.arena, oba_c, &[enc_b0, proof_b0]).unwrap();
        let of_list_val = ks.exprs.mk_lam(&mut ks.arena, anon, 0, list_char, of_list_body).unwrap();
        let of_list_ty = ks.exprs.mk_forall(&mut ks.arena, anon, 0, list_char, e_str).unwrap();
        ks.env.insert_def(&mut ks.arena, nm_of_list, 0, 0, of_list_ty, of_list_val, RedHints::Regular(1), DeclSafety::Safe).unwrap();

        // Build `lit = "hi"`, expected `ba = utf8Enc [Char.ofNat 104, Char.ofNat 105]`.
        let sid_hi = ks.pool.intern_bytes(&mut ks.arena, b"hi").unwrap();
        let e_hi = ks.exprs.mk_lit_str_sid(&mut ks.arena, sid_hi).unwrap();
        let sid_104 = ks.pool.intern_bytes(&mut ks.arena, b"104").unwrap();
        let sid_105 = ks.pool.intern_bytes(&mut ks.arena, b"105").unwrap();
        let n104 = ks.exprs.mk_lit_nat_sid(&mut ks.arena, sid_104).unwrap();
        let n105 = ks.exprs.mk_lit_nat_sid(&mut ks.arena, sid_105).unwrap();
        let con_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_char_of_nat, &[]).unwrap();
        let c_h = ks.exprs.mk_app(&mut ks.arena, con_c, n104).unwrap();
        let c_i = ks.exprs.mk_app(&mut ks.arena, con_c, n105).unwrap();
        let nil_0 = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_nil, &[l0]).unwrap();
        let cons_0 = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_cons, &[l0]).unwrap();
        let list_nil = ks.exprs.mk_app(&mut ks.arena, nil_0, e_char).unwrap();
        let l1_list = ks.exprs.mk_apps_slice(&mut ks.arena, cons_0, &[e_char, c_i, list_nil]).unwrap();
        let l2_list = ks.exprs.mk_apps_slice(&mut ks.arena, cons_0, &[e_char, c_h, l1_list]).unwrap();
        let exp_ba = ks.exprs.mk_app(&mut ks.arena, enc_c, l2_list).unwrap();

        // `Proj String 0 "hi" === utf8Enc [Char.ofNat 104, Char.ofNat 105]`.
        let proj0 = ks.exprs.mk_proj(&mut ks.arena, nm_str, 0, e_hi).unwrap();
        assert_eq!(ks.is_def_eq(proj0, exp_ba), Ok(true));

        // `String.rec (fun _ => BA) (fun ba _ => ba) "hi" === utf8Enc [Char.ofNat 104, Char.ofNat 105]`.
        let rec_c = ks.exprs.mk_const(&mut ks.arena, &ks.levels, nm_str_rec, &[l1]).unwrap();
        let mot = ks.exprs.mk_lam(&mut ks.arena, anon, 0, e_str, e_ba).unwrap();
        let minor_inner = ks.exprs.mk_lam(&mut ks.arena, anon, 0, valid_b0, e_bv1).unwrap();
        let minor = ks.exprs.mk_lam(&mut ks.arena, anon, 0, e_ba, minor_inner).unwrap();
        let rec_app = ks.exprs.mk_apps_slice(&mut ks.arena, rec_c, &[mot, minor, e_hi]).unwrap();
        assert_eq!(ks.is_def_eq(rec_app, exp_ba), Ok(true));
    }

    #[test]
    fn recursive_struct_proj_allowed_but_eta_and_prop_proj_rejected() {
        let mut b = Lkir::new();
        let l0 = b.lvl_zero();
        let l1 = b.lvl_succ(l0);
        let prop = b.sort(l0);
        let t0 = b.sort(l1);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);

        let false_nm = b.name(0, "MyFalse");
        b.induct(false, &[], 0, &[(false_nm, prop, &[])]);
        let false_c = b.cnst(false_nm, &[]);

        let nat_nm = b.name(0, "MyNat");
        b.axiom(false, nat_nm, &[], t0);
        let nat_c = b.cnst(nat_nm, &[]);

        // Recursive 1-type, 1-ctor, 0-index Type 0 structure: `mk : (MyFalse -> RecBox) -> MyNat -> RecBox`.
        let rbox_nm = b.name(0, "RecBox");
        let rbox_mk_nm = b.name(rbox_nm, "mk");
        let rbox_c = b.cnst(rbox_nm, &[]);
        let f_to_rbox = b.pi(BinderInfo::Default, 0, false_c, rbox_c);
        let mk_tail = b.pi(BinderInfo::Default, 0, nat_c, rbox_c);
        let mk_ty = b.pi(BinderInfo::Default, 0, f_to_rbox, mk_tail);
        b.induct(false, &[], 0, &[(rbox_nm, t0, &[(rbox_mk_nm, mk_ty)])]);
        let _rbox_mk_c = b.cnst(rbox_mk_nm, &[]);

        // Projection on recursive 1-ctor Type struct must be accepted by both scalar VM and fast checker.
        let p1 = b.proj(rbox_nm, 1, bv0);
        let get_n_ty = b.pi(BinderInfo::Default, 0, rbox_c, nat_c);
        let get_n_val = b.lam(BinderInfo::Default, 0, rbox_c, p1);
        let get_n_nm = b.name(0, "getN");
        b.def(DeclSafety::Safe, RedHints::Regular(1), get_n_nm, &[], get_n_ty, get_n_val);

        // `struct_eta` MUST remain disabled when `is_rec == true`: `mk (x.0) (x.1) = x` cannot prove by `refl`.
        let eq_nm = b.name(0, "Eq");
        let eq_refl_nm = b.name(eq_nm, "refl");
        let u = b.name(0, "u");
        let lu = b.lvl_param(u);
        let sort_u = b.sort(lu);
        let eq_i1 = b.pi(BinderInfo::Default, 0, bv1, prop);
        let eq_i2 = b.pi(BinderInfo::Default, 0, bv0, eq_i1);
        let eq_ty = b.pi(BinderInfo::Default, 0, sort_u, eq_i2);
        b.axiom(false, eq_nm, &[u], eq_ty);
        let eq_c = b.cnst(eq_nm, &[lu]);
        let eq_a = b.app(eq_c, bv1);
        let eq_aa = b.app(eq_a, bv0);
        let eq_aaa = b.app(eq_aa, bv0);
        let refl_i = b.pi(BinderInfo::Default, 0, bv0, eq_aaa);
        let refl_ty = b.pi(BinderInfo::Default, 0, sort_u, refl_i);
        b.axiom(false, eq_refl_nm, &[u], refl_ty);

        let bin = b.encode();
        let h = Wire::parse_header(&bin).unwrap();
        let v = Wire::validate(&bin, &mut vec![0; h.n_exprs as usize]).unwrap();
        let mut ax = vec![0u32; 32];
        let mut arena = vec![0u32; 1 << 18];
        let rows: Vec<u32> = (0..v.n_decls()).collect();
        let sub = crate::ir::IrView { all: Input::Wire(v), rows: &rows };
        let scalar = decls::check_ir_view(&sub, &mut arena, CheckConfig::default(), &mut ax);
        assert!(scalar.accepted, "scalar rec proj failed: {scalar:?}");
        let fast = check(&v, lamb_kernel_core::DEFAULT_ARENA_WORDS, CheckConfig::default(), &mut ax, 1);
        assert!(fast.is_some_and(|r| r.accepted), "fast rec proj failed: {fast:?}");

        // Verify `struct_eta` stays false on recursive `RecBox` in `Eval`.
        let (env, _) = lower::lower(&Input::Wire(v), lamb_kernel_core::DEFAULT_ARENA_WORDS, CheckConfig::default(), false).unwrap();
        let rbox_id = env.entries.iter().position(|e| e.name == rbox_nm).unwrap() as u32;
        let mk_id = env.entries.iter().position(|e| e.name == rbox_mk_nm).unwrap() as u32;
        assert!(env.ind[env.entry(rbox_id).value as usize].is_rec);
        let mut ubuf = vec![0u32; UNIVERSE_WORDS];
        let mut eval = Eval::new(&env, &mut ubuf).unwrap();
        eval.start(10, true).unwrap();
        let x = eval.fresh(Term::constant(rbox_id), crate::term::EMPTY).unwrap();
        let p0 = eval.project(rbox_id, 0, x).unwrap();
        let p1 = eval.project(rbox_id, 1, x).unwrap();
        let mk_p0 = eval.app(Term::constant(mk_id), p0).unwrap();
        let rebuilt = eval.app(mk_p0, p1).unwrap();
        assert_eq!(eval.equal(rebuilt, x, 0), Ok(false));

        // `Prop -> Type` projection must stay rejected even for a 1-ctor 0-index Prop struct.
        let mut b2 = Lkir::new();
        let l0 = b2.lvl_zero();
        let l1 = b2.lvl_succ(l0);
        let prop = b2.sort(l0);
        let t0 = b2.sort(l1);
        let bv0 = b2.bvar(0);
        let nat_nm = b2.name(0, "MyNat");
        b2.axiom(false, nat_nm, &[], t0);
        let nat_c = b2.cnst(nat_nm, &[]);
        let pbox_nm = b2.name(0, "PBox");
        let pbox_mk_nm = b2.name(pbox_nm, "mk");
        let pbox_c = b2.cnst(pbox_nm, &[]);
        let pmk_ty = b2.pi(BinderInfo::Default, 0, nat_c, pbox_c);
        b2.induct(false, &[], 0, &[(pbox_nm, prop, &[(pbox_mk_nm, pmk_ty)])]);
        let bad_proj = b2.proj(pbox_nm, 0, bv0);
        let bad_ty = b2.pi(BinderInfo::Default, 0, pbox_c, nat_c);
        let bad_val = b2.lam(BinderInfo::Default, 0, pbox_c, bad_proj);
        let bad_nm = b2.name(0, "badProj");
        b2.def(DeclSafety::Safe, RedHints::Regular(1), bad_nm, &[], bad_ty, bad_val);
        let bin2 = b2.encode();
        let h2 = Wire::parse_header(&bin2).unwrap();
        let v2 = Wire::validate(&bin2, &mut vec![0; h2.n_exprs as usize]).unwrap();
        let rows2: Vec<u32> = (0..v2.n_decls()).collect();
        let sub2 = crate::ir::IrView { all: Input::Wire(v2), rows: &rows2 };
        let s2 = decls::check_ir_view(&sub2, &mut arena, CheckConfig::default(), &mut ax);
        assert!(!s2.accepted && s2.error_kind == Some(ErrorKind::InvalidProj), "scalar Prop->Type: {s2:?}");
        assert!(check(&v2, lamb_kernel_core::DEFAULT_ARENA_WORDS, CheckConfig::default(), &mut ax, 1).is_none());
    }

    #[test]
    fn rec_major_unfolds_thm_but_not_axiom_or_opaque() {
        // Mirrors `Rat.instEncodable`: `abstractNestedProofs` lifts `And.intro ...`
        // into a `THM` (`_proof_1`), which Lean 4 reduces when it is a recursor major premise,
        // while `axiom h : Box` (`prop_iota`) and `opaque` stay strictly unreduced.
        let run_case = |kind: u8| -> (bool, bool) {
            let mut b = Lkir::new();
            let l0 = b.lvl_zero();
            let l1 = b.lvl_succ(l0);
            let l2 = b.lvl_succ(l1);
            let prop = b.sort(l0);
            let t0 = b.sort(l1);
            let bv0 = b.bvar(0);
            let p_nm = b.name(0, "P");
            let p_val_nm = b.name(0, "p");
            let a_nm = b.name(0, "A");
            let b_val_nm = b.name(0, "b");
            let box_nm = b.name(0, "Box");
            let mk_nm = b.name(box_nm, "mk");
            let rec_nm = b.name(box_nm, "rec");
            b.axiom(false, p_nm, &[], prop);
            let p_ty = b.cnst(p_nm, &[]);
            b.axiom(false, p_val_nm, &[], p_ty);
            let p_c = b.cnst(p_val_nm, &[]);
            b.axiom(false, a_nm, &[], t0);
            let a_ty = b.cnst(a_nm, &[]);
            let box_c = b.cnst(box_nm, &[]);
            let mk_ty = b.pi(BinderInfo::Default, 0, p_ty, box_c);
            b.induct(false, &[], 0, &[(box_nm, prop, &[(mk_nm, mk_ty)])]);
            let mk_c = b.cnst(mk_nm, &[]);
            let mk_p = b.app(mk_c, p_c);
            let major_nm = b.name(0, "pf");
            match kind {
                0 => {
                    let lam_body = b.app(mk_c, bv0);
                    let pf_ty = b.pi(BinderInfo::Default, 0, p_ty, box_c);
                    let pf_val = b.lam(BinderInfo::Default, 0, p_ty, lam_body);
                    b.thm(major_nm, &[], pf_ty, pf_val);
                }
                1 => {
                    b.axiom(false, major_nm, &[], box_c);
                }
                _ => {
                    let (s, l) = b.push_nl(&[]);
                    b.decls.push([3, 0, major_nm, s, l, box_c, mk_p, 0]);
                }
            }
            let pf_c = b.cnst(major_nm, &[]);
            let major = if kind == 0 {
                b.app(pf_c, p_c)
            } else {
                pf_c
            };
            let motive = b.lam(BinderInfo::Default, 0, box_c, t0);
            let minor = b.lam(BinderInfo::Default, 0, p_ty, a_ty);
            let rec_c = b.cnst(rec_nm, &[l2]);
            let r1 = b.app(rec_c, motive);
            let r2 = b.app(r1, minor);
            let r3 = b.app(r2, major);
            b.axiom(false, b_val_nm, &[], r3);
            let b_val_c = b.cnst(b_val_nm, &[]);
            let check_nm = b.name(0, "check");
            b.def(DeclSafety::Safe, RedHints::Regular(1), check_nm, &[], a_ty, b_val_c);
            let bin = b.encode();
            let (fast, scalar) = run_fast_and_scalar(&bin);
            (fast.is_some_and(|r| r.accepted), scalar.accepted)
        };
        assert!(run_case(0).0, "fast THM major should reduce to ctor");
        assert_eq!(run_case(1), (false, false), "AXIOM major must NOT reduce");
        assert_eq!(run_case(2), (false, false), "OPAQUE major must NOT reduce");
    }
}
