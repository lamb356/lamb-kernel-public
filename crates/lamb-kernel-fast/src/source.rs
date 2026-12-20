//! Only validated tables can enter the shared checker. Both transports
//! borrow literal bytes and return the same small, copyable record types.
//! The binary-only build has no dependency on mmap or the module loader.
use lamb_kernel_core::ir::{
    DeclRef, ExprRef, IndCtorRef, IndTypeRef, IrView as Wire, LevelRef, MutDefRef, NameRef,
};

#[derive(Clone, Copy)]
pub(crate) enum Input<'a> {
    Wire(Wire<'a>),
    #[cfg(feature = "typed")]
    Typed(&'a crate::typed::IrView<'a>),
}

macro_rules! records {
    ($($method:ident($($arg:ident),*) -> $ty:ty;)+) => {$(
        #[inline]
        pub fn $method(&self, $($arg:u32),*) -> $ty {
            match self {
                Self::Wire(v) => v.$method($($arg),*),
                #[cfg(feature = "typed")]
                Self::Typed(v) => v.$method($($arg),*),
            }
        }
    )+};
}

impl Input<'_> {
    records! {
        n_names() -> u32;
        n_levels() -> u32;
        n_exprs() -> u32;
        n_decls() -> u32;
        n_ind_types() -> u32;
        n_ind_ctors() -> u32;
        n_name_lists() -> u32;
        n_level_lists() -> u32;
        name(i) -> Option<NameRef<'_>>;
        name_eq(i,j) -> bool;
        level(i) -> Option<LevelRef>;
        expr(i) -> Option<ExprRef<'_>>;
        decl(i) -> Option<DeclRef>;
        ind_type(i) -> Option<IndTypeRef>;
        ind_ctor(i) -> Option<IndCtorRef>;
        mut_def(i) -> Option<MutDefRef>;
        name_list_at(i) -> Option<u32>;
        level_list_at(i) -> Option<u32>;
    }

    pub fn level_list_iter(&self, start:u32, len:u32) -> impl ExactSizeIterator<Item=u32> + '_ {
        (start..start+len).map(|i|self.level_list_at(i).expect("validated level list"))
    }

    pub fn name_list_iter(&self, start:u32, len:u32) -> impl ExactSizeIterator<Item=u32> + '_ {
        (start..start+len).map(|i|self.name_list_at(i).expect("validated name list"))
    }
}
