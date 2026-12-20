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
#[allow(dead_code)]
#[path = "../../lamb-kernel-core/src/vm.rs"]
mod vm;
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
    check, check_with_options, schedule, schedule_with_options, DedupCache, DedupStats, RunOptions,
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
