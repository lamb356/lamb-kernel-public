//! Exercise the public pointer boundary with the exact arena and memo settings
//! used by start.S. The hosted test can pass files beyond the reader's limit.
//! It checks all output words against independent CLI runs at this same budget.
#![cfg(lamb_abi_zoo)]

use lamb_kernel_abi::{lamb_check_lkir_abi, AbiCheckOutcome};
use std::mem::MaybeUninit;

const DATA: &[u8] = include_bytes!(env!("LAMB_ABI_ZOO"));
const WORDS: usize = 65536;
const POISON: u32 = 0xfeed_face;

fn word(bytes: &[u8], index: usize) -> u32 {
    let start = 4 * index;
    u32::from_le_bytes(bytes[start..start + 4].try_into().unwrap())
}

#[test]
fn runner_budget() {
    let mut remaining = DATA;
    let mut count = 0usize;
    while !remaining.is_empty() {
        let (header, tail) = remaining.split_at(40);
        let (bytes, tail) = tail.split_at(word(header, 0) as usize);
        remaining = tail;
        let mut storage = vec![0u32; WORDS + 2];
        storage[0] = POISON;
        storage[WORDS + 1] = POISON;
        let mut out = MaybeUninit::<AbiCheckOutcome>::uninit();
        // SAFETY: valid immutable input, private initialized storage, and an
        // exclusive disjoint output slot. The canaries are outside the slice.
        let status = unsafe {
            lamb_check_lkir_abi(
                bytes.as_ptr(),
                bytes.len(),
                storage[1..=WORDS].as_mut_ptr(),
                WORDS,
                4,
                out.as_mut_ptr(),
            )
        };
        assert_ne!(status, 3);
        // SAFETY: the successful layout check guarantees eight written words.
        let result = unsafe { out.assume_init() };
        assert_eq!(storage[0], POISON);
        assert_eq!(storage[WORDS + 1], POISON);
        let actual = [
            status,
            result.accepted,
            result.error_kind,
            result.decls_checked,
            result.has_sorry_ax,
            result.used_axioms_count,
            result.arena_words_peak,
            result.arena_words_budget,
            result.memo_pow2,
        ];
        assert_eq!(actual, std::array::from_fn(|i| word(header, i + 1)));
        count += 1;
    }
    assert_eq!(count, env!("LAMB_ABI_CASES").parse::<usize>().unwrap());
}
