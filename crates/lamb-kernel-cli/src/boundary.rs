//! The scalar checker recognizes primitive names. Only grant that interpretation
//! to an environment with the corresponding validated declarations.

use crate::prelude::valid_prelude;
use lamb_kernel_core::ir::IrView;
use lamb_kernel_core::{
    check_ir_view_in_arena, CheckConfig, CheckOutcome, ErrorKind, MAX_MEMO_POW2,
};

pub(super) fn check_lkir_in_arena(
    bin: &[u8],
    arena: &mut [u32],
    config: CheckConfig,
    axiom_ids: &mut [u32],
) -> CheckOutcome {
    if config.memo_pow2 > MAX_MEMO_POW2 {
        return lamb_kernel_core::check_lkir_in_arena(bin, arena, config, axiom_ids);
    }
    let Ok(view) = IrView::validate(bin, arena) else {
        // Preserve the core's precedence of header errors and scratch exhaustion.
        return lamb_kernel_core::check_lkir_in_arena(bin, arena, config, axiom_ids);
    };
    if !valid_prelude(&view) {
        return CheckOutcome::error(
            ErrorKind::InvalidInduct,
            None,
            u32::try_from(arena.len()).unwrap_or(u32::MAX),
            view.n_exprs(),
            config.memo_pow2,
        );
    }
    let mut result = check_ir_view_in_arena(&view, arena, config, axiom_ids);
    result.arena_words_peak = result.arena_words_peak.max(view.n_exprs());
    result
}
