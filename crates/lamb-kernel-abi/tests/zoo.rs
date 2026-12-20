//! Prepared from an LKIR test bundle. Gray
//! entries exercise their paired Red input on the unmodified checker.
#![cfg(lamb_abi_zoo)]

use lamb_kernel_abi::{lamb_check_lkir_abi, AbiCheckOutcome};
use std::mem::MaybeUninit;

const DATA: &[u8] = include_bytes!(env!("LAMB_ABI_ZOO"));

#[test]
fn check_zoo() {
    let mut data = DATA;
    let mut cases = 0;
    while !data.is_empty() {
        let (header, rest) = data.split_at(12);
        let len = u32::from_le_bytes(header[..4].try_into().unwrap()) as usize;
        let expected = u32::from_le_bytes(header[4..8].try_into().unwrap());
        let memo = u32::from_le_bytes(header[8..].try_into().unwrap());
        let (bytes, tail) = rest.split_at(len);
        data = tail;
        // Real module slices use a larger arena and 2^11 memo entries.
        // Each input gets a fresh allocation, as in a separate caller.
        let mut arena = vec![0u32; if memo == 11 { 1 << 20 } else { 1 << 16 }];
        let mut out = MaybeUninit::<AbiCheckOutcome>::uninit();
        // SAFETY: immutable static input, private initialized arena and
        // separate writable outcome. Only layout errors leave out untouched.
        let rc = unsafe {
            lamb_check_lkir_abi(
                bytes.as_ptr(),
                bytes.len(),
                arena.as_mut_ptr(),
                arena.len(),
                memo,
                out.as_mut_ptr(),
            )
        };
        assert_ne!(rc, 3);
        // SAFETY: the preceding call has initialized every field.
        let out = unsafe { out.assume_init() };
        assert_eq!(rc, expected, "case {cases}: {out:?}");
        assert_eq!(out.accepted, u32::from(expected == 0));
        assert_eq!(out.memo_pow2, memo);
        assert_eq!(out.arena_words_budget, arena.len() as u32);
        assert!(out.arena_words_peak <= out.arena_words_budget);
        match expected {
            0 => assert_eq!(out.error_kind, 0),
            1 => assert!((4..=23).contains(&out.error_kind)),
            2 => assert_eq!(out.error_kind, 2), // malformed, never OOM
            _ => unreachable!(),
        }
        cases += 1;
        eprintln!("checked case {cases}, {len} bytes, exit {rc}");
    }
    assert_eq!(cases, env!("LAMB_ABI_CASES").parse::<usize>().unwrap());
}
