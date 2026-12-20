use super::*;
use core::{mem::MaybeUninit, ptr};

/// A canonical v1 file with one axiom c : Prop. The second declaration, when
/// present, is a duplicate. Neither case needs the core's ir-tools feature.
fn fixture(decls: u8) -> [u8; 197] {
    let mut bytes = [0; 197];
    bytes[..8].copy_from_slice(b"LKLIR001");
    bytes[8] = 1;
    bytes[16] = 1;
    bytes[20] = 2;
    bytes[24] = 1;
    bytes[36] = 1;
    bytes[40] = decls;
    bytes[64] = b'c';
    bytes[81] = 1;
    bytes[93] = 1;
    bytes[109] = 1;
    bytes[141] = 1;
    bytes[173] = 1;
    bytes
}

fn run(bytes: &[u8], arena: &mut [u32], memo: u32) -> (u32, AbiCheckOutcome) {
    let mut out = MaybeUninit::uninit();
    // SAFETY: live, initialized input/arena slices and separate uninitialized
    // writable outcome. Only a layout failure would leave it uninitialized.
    unsafe {
        let status = lamb_check_lkir_abi(
            bytes.as_ptr(),
            bytes.len(),
            arena.as_mut_ptr(),
            arena.len(),
            memo,
            out.as_mut_ptr(),
        );
        assert_ne!(status, 3);
        (status, out.assume_init())
    }
}

#[test]
fn outcomes_match_core() {
    let mut arena = [0xdead_beef; 32_768];
    let mut reference = arena;
    for (bytes, memo, status, error) in [
        (&fixture(1)[..165], 4, 0, 0),
        (&fixture(2)[..], 4, 1, 4),
        (&fixture(1)[..64], 4, 2, 2),
        (&[][..], 25, 2, 3),
        (&[][..], 0, 2, 2),
    ] {
        let result = run(bytes, &mut arena, memo);
        let check = check_lkir_in_arena(
            bytes,
            &mut reference,
            CheckConfig { memo_pow2: memo },
            &mut [],
        );
        assert_eq!(
            result,
            (
                status,
                AbiCheckOutcome {
                    accepted: u32::from(check.accepted),
                    error_kind: error,
                    decls_checked: check.decls_checked,
                    has_sorry_ax: u32::from(check.has_sorry_ax),
                    used_axioms_count: check.used_axioms_count,
                    arena_words_peak: check.arena_words_peak,
                    arena_words_budget: check.arena_words_budget,
                    memo_pow2: check.memo_pow2,
                }
            )
        );
        assert_eq!(arena, reference);
    }
}

#[test]
fn rejects_bad_layout_before_forming_references() {
    let mut storage = [0x1234_5678_u32; 64];
    let base = storage.as_mut_ptr();
    let input = base.cast::<u8>();
    let arena = base.wrapping_add(8);
    let out = base.wrapping_add(16).cast::<AbiCheckOutcome>();
    let bad_word = ptr::without_provenance_mut::<u32>(usize::MAX - 3);
    for (p, n, a, w, o) in [
        (ptr::null(), 0, arena, 8, out),
        (input, 32, ptr::null_mut(), 0, out),
        (input, 32, arena, 8, ptr::null_mut()),
        (input, 32, arena.cast::<u8>().wrapping_add(1).cast(), 4, out),
        (input, 32, arena, 8, out.cast::<u8>().wrapping_add(2).cast()),
        (input, 33, arena, 8, out),
        (input.wrapping_add(63), 2, base, 1, out),
        (input, 32, arena, 9, out),
        (input, 32, base, 8, out),
        (input, 32, arena, 8, base.cast()),
        (input, 32, arena, 8, arena.cast()),
        (input, usize::MAX, arena, 8, out),
        (input, 32, arena, isize::MAX as usize / 4 + 1, out),
        (bad_word.cast(), 4, arena, 8, out),
        (input, 32, bad_word, 1, out),
        (input, 32, arena, 8, bad_word.cast()),
    ] {
        // SAFETY: each layout fails a checked precondition. The ABI promises
        // to reject it without dereferencing any of the raw arguments.
        assert_eq!(unsafe { lamb_check_lkir_abi(p, n, a, w, 4, o) }, 3);
        assert_eq!(storage, [0x1234_5678_u32; 64]);
    }
    // SAFETY: adjacent, disjoint spans within one live allocation.
    assert_eq!(
        unsafe { lamb_check_lkir_abi(input, 32, arena, 8, 4, out) },
        2
    );
    assert_eq!(storage[16..24], [0, 2, 0, 0, 0, 0, 8, 4]);
    assert_eq!(storage[..16], [0x1234_5678; 16]);
    assert_eq!(storage[24..], [0x1234_5678; 40]);
}

#[test]
fn tight_arena_oom_preserves_canaries() {
    let fixture = fixture(1);
    let mut storage = [0xfeed_face; 32_770];
    let mut seed = 0x51a9_3847_u32;
    for idx in 0..64 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let words = if idx < 4 {
            idx
        } else {
            (seed as usize) % 32_769
        };
        let memo = (seed >> 24) % 16;
        storage[words + 1] = 0xfeed_face;
        let (status, outcome) = run(&fixture[..165], &mut storage[1..1 + words], memo);
        assert_eq!(storage[0], 0xfeed_face);
        assert_eq!(storage[words + 1], 0xfeed_face);
        assert_eq!(outcome.arena_words_budget, words as u32);
        assert!(outcome.arena_words_peak <= words as u32);
        assert_eq!(outcome.memo_pow2, memo);
        assert!(matches!((status, outcome.error_kind), (2, 1) | (0, 0)));
        if words < 4 {
            assert_eq!(status, 2);
        }
    }
}
