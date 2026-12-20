use super::*;
use crate::json::json_bytes_to_lkir_bin;
use lamb_kernel_core::DEFAULT_ARENA_WORDS;

fn program(n: u32, decl: impl Fn(u32) -> String) -> Vec<u8> {
    let names = (1..=n)
        .map(|i| {
            if i == 5 {
                r#"{"k":"str","p":0,"s":"sorryAx"}"#.to_string()
            } else {
                format!(r#"{{"k":"num","p":0,"n":{i}}}"#)
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let decls = (1..=n).map(decl).collect::<Vec<_>>().join(",");
    let json = format!(
        r#"{{
        "schema":"lamb_lean_ir_v1","names":[{{"k":"anon"}},{names}],
        "levels":[{{"k":"zero"}},{{"k":"succ","a":0}},{{"k":"param","name":1}}],
        "exprs":[{{"k":"sort","l":0}},{{"k":"const","name":1,"ls":[]}},
                 {{"k":"const","name":2,"ls":[]}},{{"k":"sort","l":1}},
                 {{"k":"sort","l":2}},{{"k":"app","fn":1,"arg":2}}],
        "decls":[{decls}]
    }}"#
    );
    json_bytes_to_lkir_bin(json.as_bytes()).unwrap()
}

fn axiom(name: u32, ty: u32) -> String {
    format!(r#"{{"k":"axiom","name":{name},"lparams":[],"ty":{ty},"unsafe":false}}"#)
}

fn mixed(name: u32) -> String {
    match name {
        1 => axiom(name, 0),
        2 | 5 => axiom(name, 1),
        _ => match name % 5 {
            0 => format!(
                r#"{{"k":"def","name":{name},"lparams":[],"ty":1,"val":2,"hint_height":1,"hints":"regular","safety":"safe"}}"#
            ),
            1 => format!(r#"{{"k":"thm","name":{name},"lparams":[],"ty":1,"val":2}}"#),
            2 => format!(
                r#"{{"k":"opaque","name":{name},"lparams":[],"ty":3,"val":0,"unsafe":false}}"#
            ),
            3 => format!(r#"{{"k":"axiom","name":{name},"lparams":[1],"ty":4,"unsafe":false}}"#),
            _ => axiom(name, 0),
        },
    }
}

fn oracle(bin: &[u8], words: u32, config: CheckConfig) -> (CheckOutcome, Vec<u32>) {
    let mut ids = vec![0; IrView::parse_header(bin).map_or(1, |h| h.n_decls as usize)];
    let outcome = check_lkir_in_arena(bin, &mut vec![0; words as usize], config, &mut ids);
    (outcome, ids)
}

#[test]
fn shards_match_every_counter_and_axiom_id() {
    // Cross both env bucket and unfold cache sizing boundaries. Checking
    // strata directly makes accidental fallback a test failure.
    for (n, jobs, memo_pow2) in [
        (2, 4, 0),
        (9, 8, 1),
        (65, 4, 3),
        (257, 8, 14),
        (1025, 4, 12),
    ] {
        let bin = if n == 2 {
            program(n, |i| axiom(i, 0))
        } else {
            program(n, mixed)
        };
        let config = CheckConfig { memo_pow2 };
        let (expected, expected_ids) = oracle(&bin, DEFAULT_ARENA_WORDS, config);
        assert!(expected.accepted, "{expected:?}");
        let mut arena = vec![0; DEFAULT_ARENA_WORDS as usize];
        let view = IrView::validate(&bin, &mut arena).unwrap();
        let mut ids = vec![0; n as usize];
        let actual = strata::check(&view, &mut arena, config, &mut ids, jobs);
        assert_eq!(actual, Some(expected), "n={n}");
        assert_eq!(ids, expected_ids);
    }
}

#[test]
fn invalid_and_tight_inputs_keep_the_original_first_failure() {
    let normal = program(20, mixed);
    let duplicate = program(10, |i| axiom(i.min(9), 0));
    let forward = program(10, |i| axiom(i, u32::from(i == 1)));
    let unsupported = program(10, |i| if i == 3 { axiom(i, 5) } else { mixed(i) });
    let failed_shard = program(12, |i| {
        if i == 7 {
            // An independent peer fails even though another declaration of
            // exactly the same type passed in the first worker.
            axiom(i, 4)
        } else {
            mixed(i)
        }
    });
    let config = CheckConfig { memo_pow2: 0 };
    for (bin, words) in [
        (&normal[..], 1),
        (&normal[..], 500),
        (&normal[..16], DEFAULT_ARENA_WORDS),
        (&duplicate[..], DEFAULT_ARENA_WORDS),
        (&forward[..], DEFAULT_ARENA_WORDS),
        (&unsupported[..], DEFAULT_ARENA_WORDS),
        (&failed_shard[..], DEFAULT_ARENA_WORDS),
    ] {
        let (expected, expected_ids) = oracle(bin, words, config);
        assert!(!expected.accepted);
        for jobs in [1, 4, 8] {
            let mut ids = vec![0; expected_ids.len()];
            let actual = check(bin, &mut vec![0; words as usize], config, &mut ids, jobs);
            assert_eq!(actual, expected);
            assert_eq!(ids, expected_ids);
        }
    }
}

#[test]
fn batch_preserves_order_and_reuses_private_arenas() {
    let mut items: Vec<_> = [18, 12, 3, 7, 15, 24, 14, 5, 9, 7]
        .into_iter()
        .map(|n| {
            let bin = program(n, |i| {
                if i == n && n % 2 == 0 {
                    axiom(1, 0)
                } else {
                    mixed(i)
                }
            });
            LoadedBatchItem {
                path: format!("p{n}"),
                ir_sha256: String::new(),
                bin,
                n_decls: n as usize,
            }
        })
        .collect();
    let config = CheckConfig { memo_pow2: 0 };
    for words in [4, 32_768] {
        let expected = items
            .iter()
            .map(|item| oracle(&item.bin, words, config).0)
            .collect::<Vec<_>>();
        for jobs in [1, 4, 8] {
            for item in &mut items {
                item.ir_sha256.clear();
            }
            let (actual, times, _) = batch(&mut items, words, config, jobs, 1, 2);
            assert_eq!(actual, expected);
            assert_eq!(times.len(), items.len());
            for item in &items {
                assert_eq!(item.ir_sha256, crate::sha256_hex_str(&item.bin));
            }
        }
    }
}

#[test]
fn worker_assignments_use_distinct_threads() {
    let mut workers = vec![None; 4];
    run_workers(&mut workers, |id| *id = Some(thread::current().id()));
    let ids: std::collections::HashSet<_> = workers.into_iter().flatten().collect();
    assert_eq!(ids.len(), 4);
}

#[test]
fn jobs_values_are_exact() {
    for n in [1, 4, 8] {
        assert_eq!(parse(Some(&n.to_string())), Ok(n));
    }
    assert!(parse(None).is_err());
    for invalid in ["", "0", "-1", "2", "04", "+8", "32", "all"] {
        assert!(parse(Some(&invalid.to_string())).is_err());
    }
}

#[test]
fn equivalent_sort_records_and_nontrivial_levels_split() {
    // The declaration table uses two different DAG nodes for the same sort.
    // A projection must keep the normalization of imax/max in the first lane.
    let ir = r#"{
        "schema":"lamb_lean_ir_v1",
        "names":[{"k":"anon"},{"k":"str","p":0,"s":"u"},
                 {"k":"str","p":0,"s":"A"},{"k":"str","p":0,"s":"B"}],
        "levels":[{"k":"zero"},{"k":"param","name":1},{"k":"succ","a":0},
                  {"k":"max","a":1,"b":2},{"k":"imax","a":2,"b":3}],
        "exprs":[{"k":"sort","l":4},{"k":"sort","l":4}],
        "decls":[{"k":"axiom","name":2,"lparams":[1],"ty":0,"unsafe":false},
                 {"k":"axiom","name":3,"lparams":[1],"ty":1,"unsafe":false}]
    }"#;
    let bin = json_bytes_to_lkir_bin(ir.as_bytes()).unwrap();
    let config = CheckConfig { memo_pow2: 0 };
    let (expected, _) = oracle(&bin, DEFAULT_ARENA_WORDS, config);
    assert!(expected.accepted);
    let mut arena = vec![0; DEFAULT_ARENA_WORDS as usize];
    let view = IrView::validate(&bin, &mut arena).unwrap();
    let mut short_ids = [0; 1];
    assert_eq!(
        strata::check(&view, &mut arena, config, &mut short_ids, 4),
        Some(expected)
    );
    assert_eq!(short_ids, [2]);

    let duplicate =
        json_bytes_to_lkir_bin(ir.replace(r#""s":"B""#, r#""s":"A""#).as_bytes()).unwrap();
    let view = IrView::validate(&duplicate, &mut arena).unwrap();
    assert!(strata::check(&view, &mut arena, config, &mut short_ids, 4).is_none());
    let outcome = check(&duplicate, &mut arena, config, &mut short_ids, 8);
    assert_eq!(outcome.error_kind, Some(ErrorKind::AlreadyDeclared));
}

#[test]
fn repeated_passes_are_exactly_partitioned() {
    for lanes in 1..=8 {
        for passes in [0, 1, 3, 7, 8, 513, u32::MAX] {
            let count: u32 = (0..lanes).map(|i| share(passes, i, lanes)).sum();
            assert_eq!(count, passes);
        }
    }
}

#[test]
fn interleaved_dependency_strata_preserve_all_counters() {
    // Allow non-contiguous dependencies and two independent components. Vary
    // memo and env capacities, duplicate leaf IDs, and positions of uses.
    for seed in 0..36u32 {
        let n = 24 + seed * 3;
        let exprs = (1..=n)
            .map(|i| format!(r#"{{"k":"const","name":{i},"ls":[]}}"#))
            .collect::<Vec<_>>()
            .join(",");
        let names = (1..=n)
            .map(|i| format!(r#"{{"k":"num","p":0,"n":{i}}}"#))
            .collect::<Vec<_>>()
            .join(",");
        let decls = (1..=n)
            .map(|i| {
                let turn = (seed.wrapping_mul(31) ^ i.wrapping_mul(97)) % 13;
                match i {
                    1 | 4 => axiom(i, 0),
                    2 | 3 => axiom(i, 1),
                    5 | 6 => axiom(i, 4),
                    _ if turn == 0 => axiom(i, 0),
                    _ if turn <= 2 => axiom(i, 4),
                    _ if turn <= 4 => format!(
                        r#"{{"k":"axiom","name":{i},"lparams":[1,2,3,4,5,6,7,8],"ty":1,"unsafe":false}}"#
                    ),
                    _ => {
                        let ty = if turn % 2 == 0 { 4 } else { 1 };
                        let val = ty + 1 + (i % 2);
                        match turn % 3 {
                            0 => format!(
                                r#"{{"k":"def","name":{i},"lparams":[],"ty":{ty},"val":{val},"hint_height":1,"hints":"regular","safety":"safe"}}"#
                            ),
                            1 => format!(r#"{{"k":"thm","name":{i},"lparams":[],"ty":{ty},"val":{val}}}"#),
                            _ => format!(
                                r#"{{"k":"opaque","name":{i},"lparams":[],"ty":{ty},"val":{val},"unsafe":false}}"#
                            ),
                        }
                    }
                }
            })
            .collect::<Vec<_>>()
            .join(",");
        let ir = format!(
            r#"{{
          "schema":"lamb_lean_ir_v1","names":[{{"k":"anon"}},{names}],
          "levels":[{{"k":"zero"}}],"exprs":[{{"k":"sort","l":0}},{exprs}],
          "decls":[{decls}]
        }}"#
        );
        let bin = json_bytes_to_lkir_bin(ir.as_bytes()).unwrap();
        let config = CheckConfig {
            memo_pow2: [0, 3, 11, 14][(seed % 4) as usize],
        };
        let (serial, expected_ids) = oracle(&bin, DEFAULT_ARENA_WORDS, config);
        assert!(serial.accepted, "{serial:?}");
        let mut arena = vec![0; DEFAULT_ARENA_WORDS as usize];
        let view = IrView::validate(&bin, &mut arena).unwrap();
        for jobs in [4, 8] {
            let mut ids = vec![0; n as usize];
            let actual = strata::check(&view, &mut arena, config, &mut ids, jobs);
            assert_eq!(actual, Some(serial), "seed={seed}, jobs={jobs}");
            assert_eq!(ids, expected_ids);
        }
    }
}
