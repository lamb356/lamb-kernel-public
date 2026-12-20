#ifndef LAMB_KERNEL_H
#define LAMB_KERNEL_H

#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    uint32_t accepted, error_kind, decls_checked, has_sorry_ax;
    uint32_t used_axioms_count, arena_words_peak, arena_words_budget, memo_pow2;
} AbiCheckOutcome;

enum LambErrorKind {
    LAMB_OK = 0, LAMB_ARENA_OOM = 1, LAMB_MALFORMED_IR = 2,
    LAMB_INVALID_MEMO_POW2 = 3, LAMB_ALREADY_DECLARED = 4,
    LAMB_UNKNOWN_CONSTANT = 5, LAMB_DECL_TYPE_MISMATCH = 6,
    LAMB_THM_TYPE_IS_NOT_PROP = 7, LAMB_APP_TYPE_MISMATCH = 8,
    LAMB_EXPR_TYPE_MISMATCH = 9, LAMB_LET_TYPE_MISMATCH = 10,
    LAMB_FUN_EXPECTED = 11, LAMB_TYPE_EXPECTED = 12, LAMB_INVALID_PROJ = 13,
    LAMB_DUPLICATE_LEVEL_PARAM = 14, LAMB_UNKNOWN_LEVEL_PARAM = 15,
    LAMB_LEVEL_PARAM_ARITY = 16, LAMB_INVALID_INDUCT = 17,
    LAMB_INVALID_QUOT = 18, LAMB_UNSAFE_IN_SAFE = 19,
    LAMB_PARTIAL_IN_SAFE = 20, LAMB_WHNF_LIMIT = 21,
    LAMB_STACK_OVERFLOW = 22, LAMB_OTHER = 23
};

/* Returns 0 for acceptance, 1 for rejection, 2 for invalid input, memo size
 * or arena exhaustion, and 3 for an invalid layout. Layout failure leaves
 * storage untouched. All other returns initialize every output field.
 *
 * Supply three disjoint spans with live provenance. The input is stable and
 * readable, the initialized arena and writable output are exclusive until
 * return. Each span lies within a single allocation. Output may initially
 * be uninitialized. All pointers must be non-NULL even for empty spans.
 * Empty spans must start outside the interior of the other spans.
 * The checker validates address arithmetic, alignment and separation.
 * It cannot validate mappings, initialization or other aliases. */
uint32_t lamb_check_lkir_abi(const uint8_t *lkir_ptr, size_t lkir_len,
                             uint32_t *arena_ptr, size_t arena_words,
                             uint32_t memo_pow2, AbiCheckOutcome *out_ptr);
#ifdef __cplusplus
}
#endif
#endif
