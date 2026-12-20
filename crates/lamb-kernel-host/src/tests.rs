use super::*;
use crate::{boundary::check_lkir_in_arena, report};
use lamb_kernel_core::ir::sha256;

fn fixture(name: &str) -> Vec<u8> {
    let source = format!(
        r#"{{
            "schema":"lamb_lean_ir_v1",
            "names":[{{"k":"anon"}},{{"k":"str","p":0,"s":"{name}"}}],
            "levels":[{{"k":"zero"}}],
            "exprs":[{{"k":"sort","l":0}},{{"k":"sort","l":0}}],
            "decls":[{{"k":"axiom","name":1,"lparams":[],"ty":0,"unsafe":false}}]
        }}"#
    );
    json_bytes_to_lkir_bin(source.as_bytes()).unwrap()
}

#[test]
fn hash_matches_core_at_block_and_padding_boundaries() {
    let bytes: Vec<_> = (0..=65536u32).map(|i| i.wrapping_mul(101) as u8).collect();
    for n in [
        0, 1, 55, 56, 63, 64, 65, 119, 120, 127, 128, 129, 4095, 4096, 65537,
    ] {
        assert_eq!(
            digest(&bytes[..n]).as_bytes(),
            sha256_hex(&sha256(&bytes[..n]))
        );
    }
}

#[test]
fn budget_precedes_primitive_guard_and_guard_precedes_checker() {
    let bin = fixture("Nat");
    let view = validate(&bin).unwrap();
    assert!(!valid_prelude(&view));
    for (budget, kind) in [(1, ErrorKind::ArenaOom), (2, ErrorKind::InvalidInduct)] {
        let args = Args {
            budget,
            ..Args::default()
        };
        let mut worker = Worker::new(8);
        let got = worker.check(&view, &args);
        assert_eq!(got.error_kind, Some(kind));
        assert_eq!(
            got,
            check_lkir_in_arena(&bin, &mut vec![0; budget as usize], args.config, &mut [0])
        );
        assert!(worker.arena.is_empty());
    }
}

#[test]
fn truncated_header_does_not_reserve_claimed_scratch() {
    let mut bin = fixture("A");
    bin.truncate(64);
    bin[36..40].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(
        validate(&bin).err(),
        IrView::validate(&bin, &mut []).err().map(|e| e.to_string())
    );
}

#[test]
fn scheduling_conserves_workers_and_passes() {
    for jobs in 1..=8 {
        for costs in [
            &[1][..],
            &[8, 1],
            &[100, 2, 1],
            &[500, 3, 2, 2, 2, 2, 2, 1, 1],
        ] {
            let pool = workers(costs, jobs);
            assert_eq!(pool.iter().map(|w| w.jobs).sum::<usize>(), jobs);
            assert!(pool.iter().all(|w| w.jobs > 0));
            assert!(pool.len() <= costs.len());
        }
        for n in [0, 1, 2, 3, 8, 9, u32::MAX] {
            let lanes = jobs as u32;
            assert_eq!((0..lanes).map(|i| share(n, i, lanes)).sum::<u32>(), n);
        }
    }
}

#[test]
fn batch_repeats_and_failures_stay_in_argument_order() {
    let bins = [fixture("A"), fixture("Nat"), fixture("B")];
    let inputs: Vec<_> = bins
        .iter()
        .map(|bin| Input {
            path: "p",
            view: validate(bin).unwrap(),
            sha: digest(bin),
        })
        .collect();
    for jobs in [1, 4, 8] {
        let args = Args {
            jobs,
            repeat: 3,
            warmup: 1,
            ..Args::default()
        };
        let (measured, elapsed) = batch(&inputs, &args);
        let perf = report::batch_perf(&args, &inputs, &measured, elapsed);
        assert_eq!(perf["decls_checked"], 2);
        assert_eq!(perf["repeat"], 3);
        for (i, result) in measured.iter().enumerate() {
            assert_eq!(result.index, i);
            assert_eq!(result.outcome.accepted, i != 1);
            assert_eq!(perf["files"][i]["ir_sha256"], inputs[i].sha);
        }
    }
}

#[test]
fn cli_stops_at_first_invalid_option() {
    let values = [
        "--jobs",
        "auto",
        "--arena-words",
        "512",
        "--memo-pow2",
        "25",
        "--unknown",
    ]
    .map(String::from);
    let mut args = Args::default();
    let (kind, detail) = args.parse("batch", &values).unwrap_err();
    assert!((1..=16).contains(&args.jobs));
    assert_eq!(args.budget, 512);
    assert_eq!(
        (kind, detail.as_str()),
        ("invalid_memo_pow2", "invalid --memo-pow2 '25'")
    );
}

#[test]
fn jobs_accepts_12_16_and_auto_and_rejects_invalid() {
    for (flag, expected) in [("1", 1), ("4", 4), ("8", 8), ("12", 12), ("16", 16)] {
        let mut args = Args::default();
        let argv = ["file.lkir", "--jobs", flag].map(String::from);
        args.parse("check", &argv).unwrap();
        assert_eq!(args.jobs, expected);
    }
    let mut args = Args::default();
    let argv = ["file.lkir", "--jobs", "auto"].map(String::from);
    args.parse("check", &argv).unwrap();
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get().min(16));
    assert_eq!(args.jobs, cpus);

    let mut bad = Args::default();
    let argv = ["file.lkir", "--jobs", "2"].map(String::from);
    let (kind, detail) = bad.parse("check", &argv).unwrap_err();
    assert_eq!(kind, "cli_error");
    assert_eq!(detail, "invalid --jobs '2', expected 1|4|8|12|16|auto");
}

#[test]
fn no_hash_skips_digest_and_emits_null_ir_sha256() {
    let mut args = Args::default();
    let argv = ["a.lkir", "--no-hash"].map(String::from);
    args.parse("check", &argv).unwrap();
    assert!(args.no_hash);

    let mut batch_args = Args::default();
    let bargv = ["a.lkir", "--no-hash", "--jobs", "12"].map(String::from);
    batch_args.parse("batch", &bargv).unwrap();
    assert!(batch_args.no_hash);
    assert_eq!(batch_args.jobs, 12);

    let mut olean_args = Args::default();
    let oargv = ["--module", "Foo", "--no-hash"].map(String::from);
    assert_eq!(olean_args.parse("olean", &oargv).unwrap_err().0, "cli_error");

    let bin = fixture("A");
    let view = validate(&bin).unwrap();
    let sha = digest(&bin);
    let oc = Worker::new(1).check(&view, &Args::default());
    assert_eq!(report::check(&view, &oc, &[0], Some(&sha))["ir_sha256"], sha);
    assert!(report::check(&view, &oc, &[0], None)["ir_sha256"].is_null());
    assert_eq!(report::check_perf(&oc, 10, Some(&sha))["ir_sha256"], sha);
    assert!(report::check_perf(&oc, 10, None)["ir_sha256"].is_null());

    let inputs = [Input {
        path: "p",
        view,
        sha: String::new(),
    }];
    let (measured, elapsed) = batch(&inputs, &batch_args);
    let perf = report::batch_perf(&batch_args, &inputs, &measured, elapsed);
    assert!(perf["files"][0]["ir_sha256"].is_null());
    let default_inputs = [Input {
        path: "p",
        view: validate(&bin).unwrap(),
        sha: sha.clone(),
    }];
    let default_args = Args::default();
    let (dm, de) = batch(&default_inputs, &default_args);
    let dperf = report::batch_perf(&default_args, &default_inputs, &dm, de);
    assert_eq!(dperf["files"][0]["ir_sha256"], sha);
}

#[test]
fn json_output_remains_ascii_and_sorted() {
    let value = serde_json::json!({"z": "x\u{1d11e}\u{7f}", "a": "a\tb"});
    assert_eq!(
        report::line(&value),
        "{\"a\":\"a\\tb\",\"z\":\"x\\ud834\\udd1e\\u007f\"}\n"
    );
}

#[test]
fn compat_dedup_and_cache_flags_parse_and_validate() {
    let mut args = Args::default();
    let argv = [
        "a.lkir",
        "--compat",
        "lean4",
        "--cache-dir",
        "/dev/shm/c",
        "--dedup",
    ]
    .map(String::from);
    args.parse("batch", &argv).unwrap();
    assert_eq!(args.compat, crate::args::Compat::Lean4);
    assert_eq!(args.cache_dir, Some("/dev/shm/c"));
    assert!(args.dedup);

    let mut bad_compat = Args::default();
    let argv = ["a.lkir", "--compat", "v2"].map(String::from);
    assert_eq!(bad_compat.parse("check", &argv).unwrap_err().0, "cli_error");

    let mut bad_dedup = Args::default();
    let argv = ["a.lkir", "--dedup"].map(String::from);
    assert_eq!(bad_dedup.parse("check", &argv).unwrap_err().0, "cli_error");

    let mut bad_cache = Args::default();
    let argv = ["--module", "Foo", "--cache-dir", "/tmp/x"].map(String::from);
    assert_eq!(bad_cache.parse("olean", &argv).unwrap_err().0, "cli_error");
}

#[test]
fn cache_store_hit_and_five_case_invalidation() {
    let dir = format!(
        "/dev/shm/lamb-cache-unit-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let store = CacheStore::open(&dir).unwrap();
    let bin_a = fixture("Alpha");
    let bin_b = fixture("Beta1");
    let sha_a = digest(&bin_a);
    let sha_b = digest(&bin_b);
    assert_ne!(sha_a, sha_b);

    let base_args = Args::default();
    let key_base = store.key("check", &base_args, &sha_a);
    let rec = CachedRecord {
        key: key_base.clone(),
        mode: "check".into(),
        compat: "v1".into(),
        ir_sha256: sha_a.clone(),
        accepted: true,
        arena_words_budget: base_args.budget,
        arena_words_peak: 100,
        decls_checked: 1,
        error_kind: None,
        error_detail: None,
        exprs_visited: 2,
        first_error_decl: None,
        has_sorry_ax: false,
        memo_evictions: 0,
        memo_hits: 0,
        memo_misses: 0,
        memo_pow2: base_args.config.memo_pow2,
        used_axioms: vec!["Alpha".into()],
        used_axioms_count: 1,
    };
    store.put(&rec).unwrap();
    assert!(store.get(&key_base, "check", &base_args, &sha_a).is_some());

    // (a) 1-byte / input change
    let key_input = store.key("check", &base_args, &sha_b);
    assert_ne!(key_input, key_base);
    assert!(store.get(&key_input, "check", &base_args, &sha_b).is_none());

    // (b) --arena-words change
    let arena_args = Args {
        budget: base_args.budget + 1024,
        ..Args::default()
    };
    let key_arena = store.key("check", &arena_args, &sha_a);
    assert_ne!(key_arena, key_base);
    assert!(store.get(&key_arena, "check", &arena_args, &sha_a).is_none());

    // (c) --memo-pow2 change
    let memo_args = Args {
        config: lamb_kernel_core::CheckConfig {
            memo_pow2: base_args.config.memo_pow2 - 1,
        },
        ..Args::default()
    };
    let key_memo = store.key("check", &memo_args, &sha_a);
    assert_ne!(key_memo, key_base);
    assert!(store.get(&key_memo, "check", &memo_args, &sha_a).is_none());

    // (d) --compat change
    let compat_args = Args {
        compat: crate::args::Compat::Lean4,
        ..Args::default()
    };
    let key_compat = store.key("check", &compat_args, &sha_a);
    assert_ne!(key_compat, key_base);
    assert!(store
        .get(&key_compat, "check", &compat_args, &sha_a)
        .is_none());

    // (e) corrupted cache file (flip 1 byte inside JSON payload)
    let entry_path = format!("{dir}/{key_base}.json");
    let mut raw = fs::read(&entry_path).unwrap();
    let idx = raw.windows(3).position(|w| w == b"100").unwrap();
    raw[idx] = b'9';
    fs::write(&entry_path, &raw).unwrap();
    assert!(store.get(&key_base, "check", &base_args, &sha_a).is_none());

    let _ = fs::remove_dir_all(&dir);
}
