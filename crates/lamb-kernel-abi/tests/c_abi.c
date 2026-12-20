/* Host-side contract test. Link the exact two objects used by the ELF. */
#include "lamb_kernel.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

_Static_assert(sizeof(AbiCheckOutcome) == 32, "wire length");
_Static_assert(_Alignof(AbiCheckOutcome) == 4, "wire alignment");
_Static_assert(offsetof(AbiCheckOutcome, memo_pow2) == 28, "last word");

/* The same little-endian x86-64 fixtures as the hosted Rust zoo test.
 * Call the exact linked objects through the public header for every case. */
static void check_zoo(const char *path, size_t count) {
    FILE *file = fopen(path, "rb");
    assert(file);
    for (size_t i = 0; i < count; ++i) {
        uint32_t header[3];
        assert(fread(header, sizeof(*header), 3, file) == 3);
        const uint32_t length = header[0], expected = header[1], memo = header[2];
        const size_t words = memo == 11 ? 1048576 : 65536;
        uint8_t *data = malloc(length ? length : 1);
        uint32_t *storage = calloc(words + 2, sizeof(*storage));
        assert(data && storage && fread(data, 1, length, file) == length);
        storage[0] = storage[words + 1] = 0xfeedface;
        AbiCheckOutcome out;
        uint32_t code = lamb_check_lkir_abi(data, length, storage + 1, words, memo, &out);
        assert(code == expected && code <= 2 && out.accepted == (code == 0));
        assert(out.arena_words_budget == words && out.arena_words_peak <= words);
        assert(out.memo_pow2 == memo && storage[0] == 0xfeedface && storage[words + 1] == 0xfeedface);
        if (code == 0) assert(out.error_kind == LAMB_OK);
        if (code == 1) assert(out.error_kind >= LAMB_ALREADY_DECLARED && out.error_kind <= LAMB_OTHER);
        if (code == 2) assert(out.error_kind == LAMB_MALFORMED_IR);
        free(storage);
        free(data);
    }
    assert(fgetc(file) == EOF && feof(file) && !ferror(file));
    assert(fclose(file) == 0);
}

int main(int argc, char **argv) {
    assert(argc == 1 || argc == 3);
    if (argc == 3) {
        check_zoo(argv[1], strtoul(argv[2], NULL, 10));
        return 0;
    }
    static uint32_t arena[65536];
    uint8_t ir[197] = {
        'L', 'K', 'L', 'I', 'R', '0', '0', '1', 1,
        [16] = 1, [20] = 2, [24] = 1, [36] = 1, [40] = 1, [64] = 'c',
        [81] = 1, [93] = 1, [109] = 1, [141] = 1, [173] = 1
    };
    AbiCheckOutcome out;
    assert(lamb_check_lkir_abi(ir, 165, arena, 65536, 4, &out) == 0);
    assert(out.accepted == 1 && out.error_kind == LAMB_OK && out.decls_checked == 1);
    assert(out.has_sorry_ax == 0 && out.used_axioms_count == 1);
    assert(out.arena_words_peak <= 65536 && out.arena_words_budget == 65536 && out.memo_pow2 == 4);
    ir[40] = 2;
    assert(lamb_check_lkir_abi(ir, 197, arena, 65536, 4, &out) == 1);
    assert(out.accepted == 0 && out.error_kind == LAMB_ALREADY_DECLARED);
    assert(lamb_check_lkir_abi(ir, 197, arena, 0, 4, &out) == 2);
    assert(out.error_kind == LAMB_ARENA_OOM);
    assert(lamb_check_lkir_abi(ir, 0, arena, 65536, 4, &out) == 2);
    assert(out.error_kind == LAMB_MALFORMED_IR);
    assert(lamb_check_lkir_abi(ir, 197, arena, 65536, 25, &out) == 2);
    assert(out.error_kind == LAMB_INVALID_MEMO_POW2);
    assert(lamb_check_lkir_abi((uint8_t *)arena, 4, arena, 65536, 4, &out) == 3);
    assert(out.error_kind == LAMB_INVALID_MEMO_POW2 && out.memo_pow2 == 25);
    return 0;
}
