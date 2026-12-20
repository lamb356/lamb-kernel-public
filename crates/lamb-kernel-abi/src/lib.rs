#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

//! The only raw-pointer boundary of the scalar checker. See `lamb_kernel.h`.
//! There are no callbacks or retained references. The caller owns all storage.

use core::{mem, slice};
use lamb_kernel_core::{check_lkir_in_arena, CheckConfig, ErrorKind};

/// All fields are native-endian u32s. `error_kind` is a stable code, never a
/// transmute of a Rust enum. Zero means no error.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct AbiCheckOutcome {
    pub accepted: u32,
    pub error_kind: u32,
    pub decls_checked: u32,
    pub has_sorry_ax: u32,
    pub used_axioms_count: u32,
    pub arena_words_peak: u32,
    pub arena_words_budget: u32,
    pub memo_pow2: u32,
}

const _: () = assert!(mem::size_of::<AbiCheckOutcome>() == 32);
const _: () = assert!(mem::align_of::<AbiCheckOutcome>() == 4);

fn error_code(kind: ErrorKind) -> u32 {
    match kind {
        ErrorKind::ArenaOom => 1,
        ErrorKind::MalformedIr => 2,
        ErrorKind::InvalidMemoPow2 => 3,
        ErrorKind::AlreadyDeclared => 4,
        ErrorKind::UnknownConstant => 5,
        ErrorKind::DeclTypeMismatch => 6,
        ErrorKind::ThmTypeIsNotProp => 7,
        ErrorKind::AppTypeMismatch => 8,
        ErrorKind::ExprTypeMismatch => 9,
        ErrorKind::LetTypeMismatch => 10,
        ErrorKind::FunExpected => 11,
        ErrorKind::TypeExpected => 12,
        ErrorKind::InvalidProj => 13,
        ErrorKind::DuplicateLevelParam => 14,
        ErrorKind::UnknownLevelParam => 15,
        ErrorKind::LevelParamArity => 16,
        ErrorKind::InvalidInduct => 17,
        ErrorKind::InvalidQuot => 18,
        ErrorKind::UnsafeInSafe => 19,
        ErrorKind::PartialInSafe => 20,
        ErrorKind::WhnfLimit => 21,
        ErrorKind::StackOverflow => 22,
        ErrorKind::Other => 23,
    }
}

// Check address arithmetic BEFORE creating either reference. In particular, the
// ABI itself must not promise LLVM noalias on the paths rejecting overlap.
#[inline(never)]
fn valid_layout(input: usize, len: usize, arena: usize, words: usize, out: usize) -> bool {
    if input == 0
        || arena == 0
        || out == 0
        || (arena | out) & 3 != 0
        || len > isize::MAX as usize
        || words > isize::MAX as usize / 4
    {
        return false;
    }
    let Some(input_end) = input.checked_add(len) else {
        return false;
    };
    let Some(arena_end) = arena.checked_add(words * 4) else {
        return false;
    };
    let Some(out_end) = out.checked_add(mem::size_of::<AbiCheckOutcome>()) else {
        return false;
    };
    (input_end <= arena || arena_end <= input)
        && (input_end <= out || out_end <= input)
        && (arena_end <= out || out_end <= arena)
}

/// Returns 0 for acceptance, 1 for rejection, 2 for malformed input, OOM
/// or invalid memo size, and 3 for invalid layout (no storage touched).
///
/// # Safety
///
/// After layout checks, `lkir_ptr` must be readable for `lkir_len` initialized
/// bytes, `arena_ptr` exclusively accessible for `arena_words` initialized u32s,
/// and `out_ptr` exclusively writable for one outcome. Each span must lie in a
/// single live allocation with valid provenance. No other thread may modify
/// input or access the arena or output until return. Non-null, alignment,
/// bounds on sizes, address wrap and disjointness are checked here. Mappings,
/// initialization, external aliases and liveness cannot be checked by the ABI.
#[no_mangle]
pub unsafe extern "C" fn lamb_check_lkir_abi(
    lkir_ptr: *const u8,
    lkir_len: usize,
    arena_ptr: *mut u32,
    arena_words: usize,
    memo_pow2: u32,
    out_ptr: *mut AbiCheckOutcome,
) -> u32 {
    if !valid_layout(
        lkir_ptr.addr(),
        lkir_len,
        arena_ptr.addr(),
        arena_words,
        out_ptr.addr(),
    ) {
        return 3;
    }
    // SAFETY: the layout check above separates both regions, the caller
    // supplies the remaining guarantees. Both borrows end at this call.
    let check = unsafe {
        check_lkir_in_arena(
            slice::from_raw_parts(lkir_ptr, lkir_len),
            slice::from_raw_parts_mut(arena_ptr, arena_words),
            CheckConfig { memo_pow2 },
            &mut [],
        )
    };
    let result = AbiCheckOutcome {
        accepted: u32::from(check.accepted),
        error_kind: check.error_kind.map_or(0, error_code),
        decls_checked: check.decls_checked,
        has_sorry_ax: u32::from(check.has_sorry_ax),
        used_axioms_count: check.used_axioms_count,
        arena_words_peak: check.arena_words_peak,
        arena_words_budget: check.arena_words_budget,
        memo_pow2: check.memo_pow2,
    };
    // SAFETY: caller supplied live, exclusive output. No read of old bytes.
    unsafe { out_ptr.write(result) };
    if check.accepted {
        0
    } else if check.error_kind.is_some_and(ErrorKind::is_input_or_oom) {
        2
    } else {
        1
    }
}

#[cfg(test)]
mod tests;
