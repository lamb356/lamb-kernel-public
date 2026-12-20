#![no_std]
#![forbid(unsafe_code)]

//! `lamb-kernel-core`: `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`alloc`,
//! zero-recursion Lean 4 (`4.32`--`4.36`) type-checking kernel operating purely
//! inside a caller-supplied flat `&mut [u32]` arena.
//!
//! All internal state is organized into 8 explicit arena primitives
//! (designed for unbounded Stage 2 Lean v4.34.0 verification and scalar
//! Stage 3 `x86-model` ELF verification):
//! 1. `BumpArena`
//! 2. `FlatStack`
//! 3. `InternPool`
//! 4. `HashConsLevel`
//! 5. `HashConsExpr`
//! 6. `EnvTable`
//! 7. `MemoTable` (`WhnfMemo`, `DefEqMemo`, `InferMemo`)
//! 8. `BigNatSlice`

pub mod ir;
pub mod primitives;

mod decls;
mod expr_ops;
mod level;
mod vm;

#[cfg(test)]
mod tests;

use ir::{IrError, IrView};
pub use primitives::{
    BigNatSlice, BumpArena, DefEqMemo, EnvTable, FlatStack, HashConsExpr, HashConsLevel, InferMemo,
    InternPool, LocalCtx, MemoTable, WhnfMemo,
};

pub const DEFAULT_ARENA_WORDS: u32 = 4_194_304;
pub const DEFAULT_MEMO_POW2: u32 = 14;
pub const MAX_MEMO_POW2: u32 = 24;

pub const ARENA_PRIMITIVE_NAMES: [&str; 8] = [
    "BumpArena",
    "FlatStack",
    "InternPool",
    "HashConsLevel",
    "HashConsExpr",
    "EnvTable",
    "MemoTable",
    "BigNatSlice",
];

/// Configuration passed into the `#![no_std]` kernel checker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckConfig {
    pub memo_pow2: u32,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            memo_pow2: DEFAULT_MEMO_POW2,
        }
    }
}

/// Canonical kernel error kinds matching `lkc_kernel_check_v1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    ArenaOom,
    MalformedIr,
    InvalidMemoPow2,
    AlreadyDeclared,
    UnknownConstant,
    DeclTypeMismatch,
    ThmTypeIsNotProp,
    AppTypeMismatch,
    ExprTypeMismatch,
    LetTypeMismatch,
    FunExpected,
    TypeExpected,
    InvalidProj,
    DuplicateLevelParam,
    UnknownLevelParam,
    LevelParamArity,
    InvalidInduct,
    InvalidQuot,
    UnsafeInSafe,
    PartialInSafe,
    WhnfLimit,
    StackOverflow,
    Other,
}

impl ErrorKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            ErrorKind::ArenaOom => "arena_oom",
            ErrorKind::MalformedIr => "malformed_ir",
            ErrorKind::InvalidMemoPow2 => "invalid_memo_pow2",
            ErrorKind::AlreadyDeclared => "already_declared",
            ErrorKind::UnknownConstant => "unknown_constant",
            ErrorKind::DeclTypeMismatch => "decl_type_mismatch",
            ErrorKind::ThmTypeIsNotProp => "thm_type_is_not_prop",
            ErrorKind::AppTypeMismatch => "app_type_mismatch",
            ErrorKind::ExprTypeMismatch => "expr_type_mismatch",
            ErrorKind::LetTypeMismatch => "let_type_mismatch",
            ErrorKind::FunExpected => "fun_expected",
            ErrorKind::TypeExpected => "type_expected",
            ErrorKind::InvalidProj => "invalid_proj",
            ErrorKind::DuplicateLevelParam => "duplicate_level_param",
            ErrorKind::UnknownLevelParam => "unknown_level_param",
            ErrorKind::LevelParamArity => "level_param_arity",
            ErrorKind::InvalidInduct => "invalid_induct",
            ErrorKind::InvalidQuot => "invalid_quot",
            ErrorKind::UnsafeInSafe => "unsafe_in_safe",
            ErrorKind::PartialInSafe => "partial_in_safe",
            ErrorKind::WhnfLimit => "whnf_limit",
            ErrorKind::StackOverflow => "stack_overflow",
            ErrorKind::Other => "other",
        }
    }

    pub const fn is_input_or_oom(self) -> bool {
        matches!(
            self,
            ErrorKind::ArenaOom | ErrorKind::MalformedIr | ErrorKind::InvalidMemoPow2
        )
    }
}

/// Pure `#![no_std]` deterministic kernel check outcome (zero `alloc`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckOutcome {
    pub accepted: bool,
    pub arena_words_budget: u32,
    pub arena_words_peak: u32,
    pub decls_checked: u32,
    pub exprs_visited: u64,
    pub error_kind: Option<ErrorKind>,
    pub ir_error: Option<IrError>,
    pub first_error_decl_idx: Option<u32>,
    pub first_error_name_idx: Option<u32>,
    pub has_sorry_ax: bool,
    pub memo_pow2: u32,
    pub memo_hits: u64,
    pub memo_misses: u64,
    pub memo_evictions: u64,
    pub whnf_hits: u64,
    pub whnf_misses: u64,
    pub whnf_evictions: u64,
    pub infer_hits: u64,
    pub infer_misses: u64,
    pub infer_evictions: u64,
    pub used_axioms_count: u32,
}

impl CheckOutcome {
    pub const fn error(
        kind: ErrorKind,
        ir_error: Option<IrError>,
        arena_words_budget: u32,
        arena_words_peak: u32,
        memo_pow2: u32,
    ) -> Self {
        Self {
            accepted: false,
            arena_words_budget,
            arena_words_peak,
            decls_checked: 0,
            exprs_visited: 0,
            error_kind: Some(kind),
            ir_error,
            first_error_decl_idx: None,
            first_error_name_idx: None,
            has_sorry_ax: false,
            memo_pow2,
            memo_hits: 0,
            memo_misses: 0,
            memo_evictions: 0,
            whnf_hits: 0,
            whnf_misses: 0,
            whnf_evictions: 0,
            infer_hits: 0,
            infer_misses: 0,
            infer_evictions: 0,
            used_axioms_count: 0,
        }
    }
}

/// Validate and type-check a `lamb_lean_ir_v1` binary `.lkir` buffer purely inside `arena`.
///
/// Writes accepted axiom `IrView` name indices into `out_used_axiom_name_ids` (up to its len)
/// and sets `used_axioms_count` to the total number of accepted axioms.
pub fn check_lkir_in_arena(
    lkir_bytes: &[u8],
    arena: &mut [u32],
    config: CheckConfig,
    out_used_axiom_name_ids: &mut [u32],
) -> CheckOutcome {
    let budget = if arena.len() > (u32::MAX as usize) {
        u32::MAX
    } else {
        arena.len() as u32
    };
    if config.memo_pow2 > MAX_MEMO_POW2 {
        return CheckOutcome::error(ErrorKind::InvalidMemoPow2, None, budget, 0, config.memo_pow2);
    }
    let hdr = match IrView::parse_header(lkir_bytes) {
        Ok(h) => h,
        Err(e) => {
            return CheckOutcome::error(ErrorKind::MalformedIr, Some(e), budget, 0, config.memo_pow2);
        }
    };
    let scratch_len = hdr.n_exprs as usize;
    let Some(scratch) = arena.get_mut(..scratch_len) else {
        return CheckOutcome::error(ErrorKind::ArenaOom, None, budget, 0, config.memo_pow2);
    };
    let view = match IrView::validate(lkir_bytes, scratch) {
        Ok(v) => v,
        Err(e) => {
            return CheckOutcome::error(ErrorKind::MalformedIr, Some(e), budget, 0, config.memo_pow2);
        }
    };
    let mut outcome = check_ir_view_in_arena(&view, arena, config, out_used_axiom_name_ids);
    if hdr.n_exprs > outcome.arena_words_peak {
        outcome.arena_words_peak = hdr.n_exprs;
    }
    outcome
}

/// Type-check an already-validated `IrView` purely inside `arena`.
pub fn check_ir_view_in_arena(
    view: &IrView<'_>,
    arena: &mut [u32],
    config: CheckConfig,
    out_used_axiom_name_ids: &mut [u32],
) -> CheckOutcome {
    decls::check_ir_view(view, arena, config, out_used_axiom_name_ids)
}
