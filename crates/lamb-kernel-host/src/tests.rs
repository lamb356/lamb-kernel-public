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
    olean_args.parse("olean", &oargv).unwrap();
    assert!(olean_args.no_hash);

    let mut serve_args = Args::default();
    let sargv = ["--stdio", "--no-hash"].map(String::from);
    assert_eq!(serve_args.parse("serve", &sargv).unwrap_err().0, "cli_error");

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
        "{}/lamb-cache-unit-{}-{}",
        std::env::temp_dir().display(),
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

fn pure_cert_fixture() -> Vec<u8> {
    // Pure non-primitive CIC covering: Sort, Axiom, polymorphic Def (id),
    // delta + beta + zeta (let), eta, and proof irrelevance (two proofs of P).
    let source = r#"{
        "schema":"lamb_lean_ir_v1",
        "names":[
            {"k":"anon"},
            {"k":"str","p":0,"s":"u"},
            {"k":"str","p":0,"s":"A"},
            {"k":"str","p":0,"s":"id_poly"},
            {"k":"str","p":0,"s":"use_let"},
            {"k":"str","p":0,"s":"P"},
            {"k":"str","p":0,"s":"p1"},
            {"k":"str","p":0,"s":"p2"},
            {"k":"str","p":0,"s":"pf_eq_box"},
            {"k":"str","p":0,"s":"wp"},
            {"k":"str","p":0,"s":"eta_id"},
            {"k":"str","p":0,"s":"box_eta"},
            {"k":"str","p":0,"s":"w_eta"},
            {"k":"str","p":0,"s":"use_pf_irrel"},
            {"k":"str","p":0,"s":"eta_thm"}
        ],
        "levels":[
            {"k":"zero"},
            {"k":"succ","a":0},
            {"k":"param","name":1},
            {"k":"succ","a":2}
        ],
        "exprs":[
            {"k":"sort","l":0},
            {"k":"sort","l":1},
            {"k":"sort","l":2},
            {"k":"sort","l":3},
            {"k":"bvar","i":0},
            {"k":"bvar","i":1},
            {"k":"forall","name":0,"bi":"default","ty":4,"body":5},
            {"k":"forall","name":0,"bi":"default","ty":2,"body":6},
            {"k":"lam","name":0,"bi":"default","ty":4,"body":4},
            {"k":"lam","name":0,"bi":"default","ty":2,"body":8},
            {"k":"const","name":2,"ls":[]},
            {"k":"forall","name":0,"bi":"default","ty":10,"body":10},
            {"k":"lam","name":0,"bi":"default","ty":10,"body":4},
            {"k":"const","name":3,"ls":[1]},
            {"k":"app","fn":13,"arg":10},
            {"k":"let","name":0,"non_dep":false,"ty":11,"val":14,"body":4},
            {"k":"const","name":5,"ls":[]},
            {"k":"const","name":6,"ls":[]},
            {"k":"const","name":7,"ls":[]},
            {"k":"forall","name":0,"bi":"default","ty":16,"body":0},
            {"k":"const","name":8,"ls":[]},
            {"k":"app","fn":20,"arg":17},
            {"k":"app","fn":20,"arg":18},
            {"k":"const","name":9,"ls":[]},
            {"k":"forall","name":0,"bi":"default","ty":11,"body":0},
            {"k":"const","name":10,"ls":[]},
            {"k":"app","fn":25,"arg":4},
            {"k":"lam","name":0,"bi":"default","ty":10,"body":26},
            {"k":"const","name":11,"ls":[]},
            {"k":"app","fn":28,"arg":25},
            {"k":"app","fn":28,"arg":27},
            {"k":"const","name":12,"ls":[]}
        ],
        "decls":[
            {"k":"axiom","name":2,"lparams":[],"ty":1,"unsafe":false},
            {"k":"def","name":3,"lparams":[1],"ty":7,"val":9,"hints":"regular","hint_height":1,"safety":"safe"},
            {"k":"def","name":4,"lparams":[],"ty":11,"val":15,"hints":"abbrev","hint_height":0,"safety":"safe"},
            {"k":"axiom","name":5,"lparams":[],"ty":0,"unsafe":false},
            {"k":"axiom","name":6,"lparams":[],"ty":16,"unsafe":false},
            {"k":"axiom","name":7,"lparams":[],"ty":16,"unsafe":false},
            {"k":"axiom","name":8,"lparams":[],"ty":19,"unsafe":false},
            {"k":"axiom","name":9,"lparams":[],"ty":21,"unsafe":false},
            {"k":"thm","name":13,"lparams":[],"ty":22,"val":23},
            {"k":"axiom","name":10,"lparams":[],"ty":11,"unsafe":false},
            {"k":"axiom","name":11,"lparams":[],"ty":24,"unsafe":false},
            {"k":"axiom","name":12,"lparams":[],"ty":29,"unsafe":false},
            {"k":"thm","name":14,"lparams":[],"ty":30,"val":31}
        ]
    }"#;
    json_bytes_to_lkir_bin(source.as_bytes()).unwrap()
}

fn verify_cert_structure(text: &str) -> (usize, usize, usize, usize) {
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() >= 2);
    let hdr: Vec<&str> = lines[0].split_whitespace().collect();
    assert_eq!(hdr[0], "LAMBCERT1");
    let n_names: usize = hdr[3].parse().unwrap();
    let n_levels: usize = hdr[4].parse().unwrap();
    let n_exprs: usize = hdr[5].parse().unwrap();
    let n_decls: usize = hdr[6].parse().unwrap();
    let n_steps: usize = hdr[7].parse().unwrap();
    let n_eqs: usize = hdr[8].parse().unwrap();
    let n_prim: usize = hdr[9].parse().unwrap();
    let expected = 1 + n_names + n_levels + n_exprs + n_steps + n_eqs + n_decls + 1;
    assert_eq!(lines.len(), expected);
    assert_eq!(lines[lines.len() - 1], format!("END {expected}"));
    let mut off = 1;
    let mut nm_c = 0;
    let mut lv_c = 0;
    let mut ex_c = 0;
    let mut st_c = 0;
    let mut eq_c = 0;
    let mut d_c = 0;
    for l in &lines[off..off + n_names] {
        assert!(l.starts_with("NM "));
        nm_c += 1;
    }
    off += n_names;
    for l in &lines[off..off + n_levels] {
        assert!(l.starts_with("LV "));
        lv_c += 1;
    }
    off += n_levels;
    for l in &lines[off..off + n_exprs] {
        assert!(l.starts_with("EX "));
        ex_c += 1;
    }
    off += n_exprs;
    for (idx, l) in lines[off..off + n_steps].iter().enumerate() {
        let tok: Vec<&str> = l.split_whitespace().collect();
        assert_eq!(tok[0], "ST");
        // Postorder DAG references strictly precede current index.
        match tok[1] {
            "AP" => {
                assert!(tok[2].parse::<usize>().unwrap() < idx);
                assert!(tok[3].parse::<usize>().unwrap() < idx);
                assert!(tok[4].parse::<usize>().unwrap() < n_eqs);
            }
            "LM" | "PI" => {
                assert!(tok[3].parse::<usize>().unwrap() < idx);
                assert!(tok[4].parse::<usize>().unwrap() < idx);
            }
            "LT" => {
                assert!(tok[4].parse::<usize>().unwrap() < idx);
                assert!(tok[5].parse::<usize>().unwrap() < idx);
                assert!(tok[7].parse::<usize>().unwrap() < idx);
            }
            "CV" => {
                assert!(tok[2].parse::<usize>().unwrap() < idx);
                assert!(tok[3].parse::<usize>().unwrap() < n_eqs);
            }
            "BV" | "SO" | "CN" | "PR" => {}
            other => panic!("unexpected ST opcode {other}"),
        }
        st_c += 1;
    }
    off += n_steps;
    for (idx, l) in lines[off..off + n_eqs].iter().enumerate() {
        let tok: Vec<&str> = l.split_whitespace().collect();
        assert_eq!(tok[0], "EQ");
        match tok[1] {
            "SY" => assert!(tok[2].parse::<usize>().unwrap() < idx),
            "TR" | "CA" | "CLM" | "CPI" => {
                assert!(tok[2].parse::<usize>().unwrap() < idx);
                assert!(tok[3].parse::<usize>().unwrap() < idx);
            }
            "CLT" => {
                assert!(tok[2].parse::<usize>().unwrap() < idx);
                assert!(tok[3].parse::<usize>().unwrap() < idx);
                assert!(tok[4].parse::<usize>().unwrap() < idx);
            }
            "EL" => assert!(tok[4].parse::<usize>().unwrap() < idx),
            "ER" => assert!(tok[5].parse::<usize>().unwrap() < idx),
            "PF" => {
                assert!(tok[2].parse::<usize>().unwrap() < n_steps);
                assert!(tok[3].parse::<usize>().unwrap() < n_steps);
                assert!(tok[4].parse::<usize>().unwrap() < idx);
                assert!(tok[5].parse::<usize>().unwrap() < n_steps);
            }
            "RF" | "SL" | "CL" | "BT" | "ZT" | "DL" | "DC" | "PR" => {}
            other => panic!("unexpected EQ opcode {other}"),
        }
        eq_c += 1;
    }
    off += n_eqs;
    for l in &lines[off..off + n_decls] {
        assert!(l.starts_with("D "));
        d_c += 1;
    }
    assert_eq!((nm_c, lv_c, ex_c, st_c, eq_c, d_c), (n_names, n_levels, n_exprs, n_steps, n_eqs, n_decls));
    (n_decls, n_steps, n_eqs, n_prim)
}

#[test]
fn emit_cert_pure_and_primitive_fixtures() {
    let bin = pure_cert_fixture();
    let view = validate(&bin).unwrap();
    let oc = Worker::new(1).check(&view, &Args::default());
    assert!(oc.accepted, "pure fixture failed: {:?}", oc.error_kind);
    let sha = digest(&bin);
    let (cert, stats) = crate::cert::emit_cert(&view, Some(&sha), false);
    assert_eq!(stats.prim, 0, "pure fixture must emit 0 prims, cert:\n{cert}");
    let (d, s, q, p) = verify_cert_structure(&cert);
    assert_eq!((d, s, q, p), (13, stats.steps, stats.eqs, 0));
    assert!(cert.contains("EQ PF "), "expected proof irrelevance step in:\n{cert}");
    assert!(cert.contains("EQ EL "), "expected eta step in:\n{cert}");
    assert!(cert.contains("ST LT "), "expected let step in:\n{cert}");

    // Primitive fixture (contains literal nat + inductive -> n_prim > 0)
    let prim_json = r#"{
        "schema":"lamb_lean_ir_v1",
        "names":[
            {"k":"anon"},
            {"k":"str","p":0,"s":"P"},
            {"k":"str","p":0,"s":"Q"},
            {"k":"str","p":0,"s":"bad"}
        ],
        "levels":[{"k":"zero"},{"k":"succ","a":0}],
        "exprs":[
            {"k":"sort","l":0},
            {"k":"sort","l":1},
            {"k":"lit_nat","v":"0"}
        ],
        "decls":[
            {"k":"axiom","name":1,"lparams":[],"ty":1,"unsafe":false},
            {"k":"axiom","name":2,"lparams":[],"ty":0,"unsafe":false},
            {"k":"def","name":3,"lparams":[],"ty":0,"val":2,"hints":"abbrev","hint_height":0,"safety":"partial"}
        ]
    }"#;
    let pbin = json_bytes_to_lkir_bin(prim_json.as_bytes()).unwrap();
    let pview = validate(&pbin).unwrap();
    let (pcert, pstats) = crate::cert::emit_cert(&pview, None, true);
    assert!(pstats.prim >= 1);
    let (_, _, _, pp) = verify_cert_structure(&pcert);
    assert_eq!(pp, pstats.prim);
    assert!(pcert.starts_with("LAMBCERT1 none lean4 "));
}

fn decl_cache_fixture(t1_val_expr: &str, def_body_expr: &str) -> Vec<u8> {
    let source = format!(
        r#"{{
            "schema":"lamb_lean_ir_v1",
            "names":[
                {{"k":"anon"}},
                {{"k":"str","p":0,"s":"P"}},
                {{"k":"str","p":0,"s":"p0"}},
                {{"k":"str","p":0,"s":"idP"}},
                {{"k":"str","p":0,"s":"t1"}},
                {{"k":"str","p":0,"s":"t2"}},
                {{"k":"str","p":0,"s":"Q"}},
                {{"k":"str","p":0,"s":"q0"}}
            ],
            "levels":[{{"k":"zero"}}],
            "exprs":[
                {{"k":"sort","l":0}},
                {{"k":"const","name":1,"ls":[]}},
                {{"k":"const","name":2,"ls":[]}},
                {{"k":"bvar","i":0}},
                {{"k":"forall","name":0,"bi":"default","ty":1,"body":1}},
                {{"k":"lam","name":0,"bi":"default","ty":1,"body":3}},
                {{"k":"const","name":3,"ls":[]}},
                {{"k":"app","fn":6,"arg":2}},
                {{"k":"const","name":4,"ls":[]}},
                {{"k":"const","name":6,"ls":[]}},
                {{"k":"const","name":7,"ls":[]}},
                {{"k":"app","fn":6,"arg":7}},
                {{"k":"app","fn":6,"arg":10}}
            ],
            "decls":[
                {{"k":"axiom","name":1,"lparams":[],"ty":0,"unsafe":false}},
                {{"k":"axiom","name":2,"lparams":[],"ty":1,"unsafe":false}},
                {{"k":"axiom","name":6,"lparams":[],"ty":0,"unsafe":false}},
                {{"k":"axiom","name":7,"lparams":[],"ty":9,"unsafe":false}},
                {{"k":"def","name":3,"lparams":[],"ty":4,"val":{def_body_expr},"hints":"abbrev","hint_height":0,"safety":"safe"}},
                {{"k":"thm","name":4,"lparams":[],"ty":1,"val":{t1_val_expr}}},
                {{"k":"thm","name":5,"lparams":[],"ty":1,"val":8}}
            ]
        }}"#
    );
    json_bytes_to_lkir_bin(source.as_bytes()).unwrap()
}

#[test]
fn decl_cache_merkle_partial_hit_invalidation_and_fail_closed() {
    let dir = format!(
        "{}/lamb-dcache-unit-{}-{}",
        std::env::temp_dir().display(),
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let store = crate::decl_cache::DeclCacheStore::open(&dir).unwrap();
    let args = Args::default();
    let mut worker = Worker::new(1);

    // Base module: P, p0, Q, q0, idP = lam x:P. x, t1 = idP p0, t2 = t1
    let bin_a = decl_cache_fixture("7", "5");
    let view_a = validate(&bin_a).unwrap();
    let cold_a = Worker::new(1).check(&view_a, &args);
    assert!(cold_a.accepted);
    let (oc1, ax1, st1) = store.check(&view_a, &args, &mut worker).unwrap();
    assert_eq!((oc1.accepted, oc1.decls_checked, oc1.has_sorry_ax), (true, 7, false));
    assert_eq!(ax1, vec!["P", "Q", "p0", "q0"]);
    assert_eq!((st1.hits, st1.misses), (0, 7));

    // Warm full hit: 7/7 hits, exact parity
    let (oc2, ax2, st2) = store.check(&view_a, &args, &mut worker).unwrap();
    assert_eq!((oc2.accepted, oc2.decls_checked, oc2.has_sorry_ax), (true, 7, false));
    assert_eq!(ax2, ax1);
    assert_eq!((st2.hits, st2.misses, st2.cone_decls), (7, 0, 0));

    // 1-lemma edit: change t1's proof body from `idP p0` (7) to `p0` (2).
    // t1 misses; t2 depends on t1 so t2's Merkle hash also misses; the other 5 hit!
    let bin_b = decl_cache_fixture("2", "5");
    let view_b = validate(&bin_b).unwrap();
    let (oc3, ax3, st3) = store.check(&view_b, &args, &mut worker).unwrap();
    assert_eq!((oc3.accepted, oc3.decls_checked, oc3.has_sorry_ax), (true, 7, false));
    assert_eq!(ax3, ax1);
    assert_eq!((st3.hits, st3.misses, st3.rechecked_decls), (5, 2, 2));
    assert!(!st3.full_fallback);

    // 1-leaf edit: append a new independent theorem -> rechecked_decls == 1, cone_decls == 1.
    let bin_leaf_json = r#"{
        "schema":"lamb_lean_ir_v1",
        "names":[
            {"k":"anon"},
            {"k":"str","p":0,"s":"P"},
            {"k":"str","p":0,"s":"p0"},
            {"k":"str","p":0,"s":"idP"},
            {"k":"str","p":0,"s":"t1"},
            {"k":"str","p":0,"s":"t2"},
            {"k":"str","p":0,"s":"Q"},
            {"k":"str","p":0,"s":"q0"},
            {"k":"str","p":0,"s":"leaf_thm"}
        ],
        "levels":[{"k":"zero"}],
        "exprs":[
            {"k":"sort","l":0},
            {"k":"const","name":1,"ls":[]},
            {"k":"const","name":2,"ls":[]},
            {"k":"bvar","i":0},
            {"k":"forall","name":0,"bi":"default","ty":1,"body":1},
            {"k":"lam","name":0,"bi":"default","ty":1,"body":3},
            {"k":"const","name":3,"ls":[]},
            {"k":"app","fn":6,"arg":2},
            {"k":"const","name":4,"ls":[]},
            {"k":"const","name":6,"ls":[]},
            {"k":"const","name":7,"ls":[]},
            {"k":"app","fn":6,"arg":7},
            {"k":"app","fn":6,"arg":10},
            {"k":"bvar","i":1},
            {"k":"forall","name":0,"bi":"default","ty":3,"body":13},
            {"k":"forall","name":0,"bi":"default","ty":0,"body":14},
            {"k":"lam","name":0,"bi":"default","ty":3,"body":3},
            {"k":"lam","name":0,"bi":"default","ty":0,"body":16}
        ],
        "decls":[
            {"k":"axiom","name":1,"lparams":[],"ty":0,"unsafe":false},
            {"k":"axiom","name":2,"lparams":[],"ty":1,"unsafe":false},
            {"k":"axiom","name":6,"lparams":[],"ty":0,"unsafe":false},
            {"k":"axiom","name":7,"lparams":[],"ty":9,"unsafe":false},
            {"k":"def","name":3,"lparams":[],"ty":4,"val":5,"hints":"abbrev","hint_height":0,"safety":"safe"},
            {"k":"thm","name":4,"lparams":[],"ty":1,"val":7},
            {"k":"thm","name":5,"lparams":[],"ty":1,"val":8},
            {"k":"thm","name":8,"lparams":[],"ty":15,"val":17}
        ]
    }"#;
    let bin_leaf = json_bytes_to_lkir_bin(bin_leaf_json.as_bytes()).unwrap();
    let view_leaf = validate(&bin_leaf).unwrap();
    let (oc_lf, ax_lf, st_lf) = store.check(&view_leaf, &args, &mut worker).unwrap();
    assert_eq!((oc_lf.accepted, oc_lf.decls_checked), (true, 8));
    assert_eq!(ax_lf, ax1);
    assert_eq!((st_lf.total_decls, st_lf.hits, st_lf.rechecked_decls, st_lf.cone_decls), (8, 7, 1, 1));
    assert!(!st_lf.full_fallback);

    // Changed-dependency invalidation: invalid expr `12` (app idP q0 : Q != P) -> fail closed!
    let bin_bad = decl_cache_fixture("12", "5");
    let view_bad = validate(&bin_bad).unwrap();
    let cold_bad = Worker::new(1).check(&view_bad, &args);
    assert!(!cold_bad.accepted);
    let (oc_bad, _, st_bad) = store.check(&view_bad, &args, &mut worker).unwrap();
    assert!(!oc_bad.accepted);
    assert_eq!(oc_bad.error_kind, cold_bad.error_kind);
    assert!(st_bad.full_fallback);

    // Cross-policy invalidation: `lean4` compat, `budget`, and `memo_pow2` do NOT reuse `v1` entries!
    let l4_args = Args {
        compat: crate::args::Compat::Lean4,
        ..Args::default()
    };
    let (oc_l4, _, st_l4) = store.check(&view_a, &l4_args, &mut worker).unwrap();
    assert!(oc_l4.accepted);
    assert_eq!((st_l4.hits, st_l4.misses, st_l4.rechecked_decls), (0, 7, 7));

    let bud_args = Args {
        budget: args.budget + 1024,
        ..Args::default()
    };
    let (oc_bud, _, st_bud) = store.check(&view_a, &bud_args, &mut worker).unwrap();
    assert!(oc_bud.accepted);
    assert_eq!((st_bud.hits, st_bud.rechecked_decls), (0, 7));

    let memo_args = Args {
        config: lamb_kernel_core::CheckConfig {
            memo_pow2: args.config.memo_pow2 - 1,
        },
        ..Args::default()
    };
    let (oc_memo, _, st_memo) = store.check(&view_a, &memo_args, &mut worker).unwrap();
    assert!(oc_memo.accepted);
    assert_eq!((st_memo.hits, st_memo.rechecked_decls), (0, 7));

    // Executable SHA mismatch invalidation: different `exe_sha` MUST miss all records!
    let other_store = crate::decl_cache::DeclCacheStore::open_with_exe_sha(&dir, [0xAB; 32]).unwrap();
    let (oc_exe, _, st_exe) = other_store.check(&view_a, &args, &mut worker).unwrap();
    assert!(oc_exe.accepted);
    assert_eq!((st_exe.hits, st_exe.rechecked_decls), (0, 7));

    // Byte corruption in shard file without updating SHA-256 trailer -> fail closed!
    let shard_dir = PathBuf::from(&dir).join("s");
    let mut corrupted_any = false;
    for entry in fs::read_dir(&shard_dir).unwrap() {
        let p = entry.unwrap().path();
        if p.extension().is_some_and(|e| e == "bin") {
            let mut raw = fs::read(&p).unwrap();
            let mut off = 0usize;
            while off + 8 + 116 + 32 <= raw.len() {
                if &raw[off..off + 4] == b"LDCR" {
                    // Flip a byte inside every record's payload without updating SHA-256 trailer.
                    raw[off + 12] ^= 0xff;
                    corrupted_any = true;
                }
                off += 8 + 116 + 32;
            }
            if corrupted_any {
                fs::write(&p, &raw).unwrap();
            }
        }
    }
    assert!(corrupted_any);
    let (oc_rec, ax_rec, st_rec) = store.check(&view_a, &args, &mut worker).unwrap();
    assert!(oc_rec.accepted);
    assert_eq!(ax_rec, ax1);
    assert!(st_rec.misses >= 1);

    // Forced hash collision guard on shard record: flip `self_hash` AND recompute valid
    // trailing SHA-256 so decoding succeeds yet `rec.self_hash == plan.self_hash[i]` fails!
    for entry in fs::read_dir(&shard_dir).unwrap() {
        let p = entry.unwrap().path();
        if p.extension().is_some_and(|e| e == "bin") {
            let mut raw = fs::read(&p).unwrap();
            let mut off = 0usize;
            while off + 8 + 116 + 32 <= raw.len() {
                if &raw[off..off + 4] == b"LDCR" {
                    raw[off + 8 + 32] ^= 0x01; // mutate self_hash[0]
                    let new_sum = ring::digest::digest(&ring::digest::SHA256, &raw[off + 8..off + 8 + 116]);
                    raw[off + 8 + 116..off + 8 + 116 + 32].copy_from_slice(new_sum.as_ref());
                }
                off += 8 + 116 + 32;
            }
            fs::write(&p, &raw).unwrap();
        }
    }
    let (oc_col, ax_col, st_col) = store.check(&view_a, &args, &mut worker).unwrap();
    assert!(oc_col.accepted);
    assert_eq!(ax_col, ax1);
    assert_eq!((st_col.hits, st_col.rechecked_decls), (0, 7));

    // Truncate shard mid-record -> fail-closed full miss recovery.
    for entry in fs::read_dir(&shard_dir).unwrap() {
        let p = entry.unwrap().path();
        if p.extension().is_some_and(|e| e == "bin") {
            let mut raw = fs::read(&p).unwrap();
            raw.truncate(raw.len().min(25));
            fs::write(&p, &raw).unwrap();
        }
    }
    let (oc_tr, ax_tr, st_tr) = store.check(&view_a, &args, &mut worker).unwrap();
    assert!(oc_tr.accepted);
    assert_eq!(ax_tr, ax1);
    assert_eq!(st_tr.rechecked_decls, 7);

    // Module manifest fast-path, corruption fail-closed, tree_sha collision guard,
    // and resident delta reuse in `check_file`.
    let dir_f = format!("{dir}-file");
    let fa = format!("{dir_f}.a.lkir");
    let fb = format!("{dir_f}.leaf.lkir");
    let fbad = format!("{dir_f}.bad.lkir");
    fs::write(&fa, &bin_a).unwrap();
    fs::write(&fb, &bin_leaf).unwrap();
    fs::write(&fbad, &bin_bad).unwrap();
    let mut fstore = crate::decl_cache::DeclCacheStore::open(&dir_f).unwrap();
    fstore.enable_resident_delta();
    let (oc_f1, ax_f1, sha_f1, _, st_f1) = fstore
        .check_file(&fa, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(oc_f1.accepted);
    assert_eq!(sha_f1.as_deref(), Some(digest(&bin_a).as_str()));
    assert!(!st_f1.manifest_hit);
    assert_eq!(st_f1.rechecked_decls, 7);

    // Second call hits manifest fast-path in O(1)!
    let (oc_f2, ax_f2, sha_f2, _, st_f2) = fstore
        .check_file(&fa, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(oc_f2.accepted && ax_f2 == ax_f1 && sha_f2 == sha_f1);
    assert!(st_f2.manifest_hit);
    assert_eq!((st_f2.hits, st_f2.rechecked_decls), (7, 0));

    // Append 1-leaf via `check_file` -> misses manifest, reuses delta hashes, rechecks 1 decl!
    let (oc_f3, ax_f3, _, _, st_f3) = fstore
        .check_file(&fb, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(oc_f3.accepted && ax_f3 == ax_f1);
    assert!(!st_f3.manifest_hit);
    assert_eq!((st_f3.total_decls, st_f3.hits, st_f3.rechecked_decls, st_f3.cone_decls), (8, 7, 1, 1));
    assert_eq!(st_f3.delta_reused_decls, 7);

    // Tamper manifest bytes -> fail-closed miss and recovery!
    let mdir = PathBuf::from(&dir_f).join("m");
    let mut mfiles = Vec::new();
    for bucket in fs::read_dir(&mdir).unwrap() {
        let bp = bucket.unwrap().path();
        if bp.is_dir() {
            for e in fs::read_dir(&bp).unwrap() {
                mfiles.push(e.unwrap().path());
            }
        }
    }
    assert!(!mfiles.is_empty());
    for mf in &mfiles {
        let mut raw = fs::read(mf).unwrap();
        raw[16] ^= 0xff;
        fs::write(mf, &raw).unwrap();
    }
    let (oc_mc, _, _, _, st_mc) = fstore
        .check_file(&fa, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(oc_mc.accepted);
    assert!(!st_mc.manifest_hit);
    assert_eq!((st_mc.hits, st_mc.rechecked_decls), (7, 0));

    // Forced manifest `tree_sha` collision with recomputed valid trailer -> MUST miss manifest!
    for mf in &mfiles {
        let mut raw = fs::read(mf).unwrap();
        let len = u32::from_le_bytes(raw[4..8].try_into().unwrap()) as usize;
        raw[8 + 4] ^= 0x01; // flip tree_sha[0]
        let new_sum = ring::digest::digest(&ring::digest::SHA256, &raw[8..8 + len]);
        raw[8 + len..8 + len + 32].copy_from_slice(new_sum.as_ref());
        fs::write(mf, &raw).unwrap();
    }
    let (oc_mcol, _, _, _, st_mcol) = fstore
        .check_file(&fa, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(oc_mcol.accepted);
    assert!(!st_mcol.manifest_hit);

    // Invalid file via resident `check_file` (with warm `prev`) MUST fail closed and reject!
    let (oc_fbad, _, _, _, st_fbad) = fstore
        .check_file(&fbad, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(!oc_fbad.accepted);
    assert!(st_fbad.full_fallback);

    let _ = fs::remove_file(&fa);
    let _ = fs::remove_file(&fb);
    let _ = fs::remove_file(&fbad);
    let _ = fs::remove_dir_all(&dir_f);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn serve_cli_validation_and_state_roundtrip() {
    // Reject --emit-cert on batch/olean/serve
    let mut b = Args::default();
    assert_eq!(b.parse("batch", &["a.lkir", "--emit-cert", "/tmp/x"].map(String::from)).unwrap_err().0, "cli_error");
    let mut o = Args::default();
    assert_eq!(o.parse("olean", &["--module", "M", "--emit-cert", "/tmp/x"].map(String::from)).unwrap_err().0, "cli_error");
    let mut s = Args::default();
    assert_eq!(s.parse("serve", &["--stdio", "--emit-cert", "/tmp/x"].map(String::from)).unwrap_err().0, "cli_error");
    // Require exactly one of --socket or --stdio
    let mut s_none = Args::default();
    assert_eq!(s_none.parse("serve", &[]).unwrap_err().0, "cli_error");
    let mut s_both = Args::default();
    assert_eq!(s_both.parse("serve", &["--stdio", "--socket", "/tmp/s"].map(String::from)).unwrap_err().0, "cli_error");

    // In-process ServerState roundtrip
    let s_args = Args {
        stdio: true,
        ..Args::default()
    };
    let mut state = crate::serve::ServerState::new(&s_args).unwrap();
    let (ping, stop) = state.handle_line(r#"{"op":"ping","id":1}"#);
    assert!(!stop);
    assert_eq!(ping["ok"], true);
    assert_eq!(ping["op"], "ping");
    assert_eq!(ping["id"], 1);

    let tmp_lkir = format!("{}/lamb-serve-test-{}.lkir", std::env::temp_dir().display(), std::process::id());
    fs::write(&tmp_lkir, fixture("Alpha")).unwrap();
    let (chk, stop) = state.handle_line(&format!(r#"{{"op":"check","path":"{tmp_lkir}","id":2}}"#));
    assert!(!stop);
    assert_eq!(chk["ok"], true);
    assert_eq!(chk["accepted"], true);
    assert_eq!(chk["decls_checked"], 1);
    let _ = fs::remove_file(&tmp_lkir);

    let (st, stop) = state.handle_line(r#"{"op":"status"}"#);
    assert!(!stop);
    assert_eq!(st["requests"], 3);

    let (bye, stop) = state.handle_line(r#"{"op":"stop"}"#);
    assert!(stop);
    assert_eq!(bye["ok"], true);
}

#[test]
fn tree_sha256_determinism_tamper_and_hash_mode_parity() {
    let mut big = vec![0x5Au8; 1024 * 1024 + 37];
    for (i, b) in big.iter_mut().enumerate() {
        *b = (i.wrapping_mul(31) ^ (i >> 9)) as u8;
    }
    let (h1, lin1) = crate::decl_cache::compute_tree_sha_bytes(&big, 1);
    let (h4, lin4) = crate::decl_cache::compute_tree_sha_bytes(&big, 4);
    let (h8, lin8) = crate::decl_cache::compute_tree_sha_bytes(&big, 8);
    assert_eq!(h1, h4);
    assert_eq!(h4, h8);
    assert!(lin1.is_none() && lin4.is_none() && lin8.is_none());

    // Single-bit flip anywhere changes tree_sha256.
    let last = big.len() - 1;
    big[last] ^= 0x01;
    let (h_tamper, _) = crate::decl_cache::compute_tree_sha_bytes(&big, 8);
    assert_ne!(h_tamper, h1);
    big[last] ^= 0x01;
    big[512 * 1024] ^= 0x80;
    let (h_mid, _) = crate::decl_cache::compute_tree_sha_bytes(&big, 4);
    assert_ne!(h_mid, h1);

    // CLI `--hash tree|linear` validation + parity on small file.
    let mut a = Args::default();
    let argv_a = ["x.lkir", "--hash", "tree"].map(String::from);
    a.parse("check", &argv_a).unwrap();
    assert_eq!(a.hash_mode, crate::args::HashMode::Tree);
    let mut b = Args::default();
    let argv_b = ["x.lkir", "--hash", "linear"].map(String::from);
    b.parse("check", &argv_b).unwrap();
    assert_eq!(b.hash_mode, crate::args::HashMode::Linear);
    let mut bad = Args::default();
    assert_eq!(bad.parse("check", &["x.lkir", "--hash", "blake3"].map(String::from)).unwrap_err().0, "cli_error");

    let dir = format!(
        "{}/lamb-hashmode-unit-{}-{}",
        std::env::temp_dir().display(),
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let path = format!("{dir}.lkir");
    let bin = decl_cache_fixture("7", "5");
    fs::write(&path, &bin).unwrap();
    let mut store = crate::decl_cache::DeclCacheStore::open(&dir).unwrap();
    store.enable_resident_delta();
    let mut worker = Worker::new(1);
    let tree_args = Args {
        hash_mode: crate::args::HashMode::Tree,
        ..Args::default()
    };
    let (oc_t, _, sha_t, _, st_t) = store.check_file(&path, Format::Bin, &tree_args, &mut worker).unwrap();
    assert!(oc_t.accepted);
    assert!(sha_t.is_none());
    assert_eq!(st_t.hash_mode, Some("tree"));
    assert!(st_t.tree_sha256.is_some());

    // Switching to `--hash linear` misses `has_ir_sha=false` manifest and computes exact linear SHA-256.
    let lin_args = Args {
        hash_mode: crate::args::HashMode::Linear,
        ..Args::default()
    };
    let (oc_l, _, sha_l, _, st_l) = store.check_file(&path, Format::Bin, &lin_args, &mut worker).unwrap();
    assert!(oc_l.accepted);
    assert_eq!(sha_l.as_deref(), Some(digest(&bin).as_str()));
    assert_eq!(st_l.hash_mode, Some("linear"));
    assert_eq!(st_l.tree_sha256, st_t.tree_sha256);

    let _ = fs::remove_file(&path);
    let _ = fs::remove_dir_all(&dir);
}

fn verify_cert_v2_structure(text: &str) -> (usize, usize, usize, usize, usize) {
    let lines: Vec<&str> = text.lines().collect();
    let hdr: Vec<&str> = lines[0].split_whitespace().collect();
    assert_eq!(hdr[0], "LAMBCERT2");
    assert_eq!(hdr.len(), 11, "bad LAMBCERT2 header: {}", lines[0]);
    let n_names: usize = hdr[3].parse().unwrap();
    let n_levels: usize = hdr[4].parse().unwrap();
    let n_exprs: usize = hdr[5].parse().unwrap();
    let n_decls: usize = hdr[6].parse().unwrap();
    let n_steps: usize = hdr[7].parse().unwrap();
    let n_eqs: usize = hdr[8].parse().unwrap();
    let n_prim: usize = hdr[9].parse().unwrap();
    let n_ciq: usize = hdr[10].parse().unwrap();
    let expected = 1 + n_names + n_levels + n_exprs + n_steps + n_eqs + n_decls + 1;
    assert_eq!(lines.len(), expected);
    assert_eq!(lines[lines.len() - 1], format!("END {expected}"));
    let mut off = 1 + n_names + n_levels + n_exprs;
    let mut ciq_seen = 0usize;
    for (idx, l) in lines[off..off + n_steps].iter().enumerate() {
        let tok: Vec<&str> = l.split_whitespace().collect();
        assert_eq!(tok[0], "ST");
        match tok[1] {
            "PJ" => {
                assert_eq!(tok.len(), 7, "bad ST PJ: {l}");
                assert!(tok[4].parse::<usize>().unwrap() < idx);
                assert!(tok[5].parse::<usize>().unwrap() < n_eqs);
                assert!(tok[6].parse::<usize>().unwrap() < idx);
                ciq_seen += 1;
            }
            "BV" | "SO" | "CN" | "AP" | "LM" | "PI" | "LT" | "CV" | "PR" => {}
            other => panic!("unexpected v2 ST opcode {other}"),
        }
    }
    off += n_steps;
    for l in &lines[off..off + n_eqs] {
        let tok: Vec<&str> = l.split_whitespace().collect();
        assert_eq!(tok[0], "EQ");
        match tok[1] {
            "IO" | "QR" | "PRJ" => ciq_seen += 1,
            "RF" | "SY" | "TR" | "SL" | "CL" | "BT" | "ZT" | "DL" | "DC"
            | "EL" | "ER" | "CA" | "CLM" | "CPI" | "CLT" | "PF" | "PR" => {}
            other => panic!("unexpected v2 EQ opcode {other}"),
        }
    }
    off += n_eqs;
    for l in &lines[off..off + n_decls] {
        let tok: Vec<&str> = l.split_whitespace().collect();
        assert_eq!(tok[0], "D");
        if matches!(tok[1], "IN" | "QT") {
            ciq_seen += 1;
        }
    }
    assert_eq!(ciq_seen, n_ciq);
    (n_decls, n_steps, n_eqs, n_prim, n_ciq)
}

#[test]
fn emit_cert_v2_ciq_induct_proj_and_iota() {
    // Declare single-ctor Prop structure `MyAnd (A B : Prop) : Prop | intro : A -> B -> MyAnd A B`,
    // then construct a value and project field 0 (triggers D IN, ST PJ, EQ PRJ, and iota via rec).
    let src = r#"{
        "schema":"lamb_lean_ir_v1",
        "names":[
            {"k":"anon"},
            {"k":"str","p":0,"s":"MyAnd"},
            {"k":"str","p":1,"s":"intro"},
            {"k":"str","p":0,"s":"P"},
            {"k":"str","p":0,"s":"Q"},
            {"k":"str","p":0,"s":"hp"},
            {"k":"str","p":0,"s":"hq"},
            {"k":"str","p":0,"s":"pair_pq"},
            {"k":"str","p":0,"s":"fst_pq"}
        ],
        "levels":[{"k":"zero"}],
        "exprs":[
            {"k":"sort","l":0},
            {"k":"bvar","i":0},
            {"k":"bvar","i":1},
            {"k":"bvar","i":2},
            {"k":"bvar","i":3},
            {"k":"forall","name":0,"bi":"default","ty":0,"body":0},
            {"k":"forall","name":0,"bi":"default","ty":0,"body":5},
            {"k":"const","name":1,"ls":[]},
            {"k":"app","fn":7,"arg":4},
            {"k":"app","fn":8,"arg":3},
            {"k":"forall","name":0,"bi":"default","ty":2,"body":9},
            {"k":"forall","name":0,"bi":"default","ty":2,"body":10},
            {"k":"forall","name":0,"bi":"default","ty":0,"body":11},
            {"k":"forall","name":0,"bi":"default","ty":0,"body":12},
            {"k":"const","name":3,"ls":[]},
            {"k":"const","name":4,"ls":[]},
            {"k":"const","name":5,"ls":[]},
            {"k":"const","name":6,"ls":[]},
            {"k":"app","fn":7,"arg":14},
            {"k":"app","fn":18,"arg":15},
            {"k":"const","name":2,"ls":[]},
            {"k":"app","fn":20,"arg":14},
            {"k":"app","fn":21,"arg":15},
            {"k":"app","fn":22,"arg":16},
            {"k":"app","fn":23,"arg":17},
            {"k":"const","name":7,"ls":[]},
            {"k":"proj","sname":1,"idx":0,"s":25}
        ],
        "decls":[
            {"k":"induct","lparams":[],"num_params":2,"unsafe":false,"types":[{"name":1,"ty":6,"ctors":[{"name":2,"ty":13}]}]},
            {"k":"axiom","name":3,"lparams":[],"ty":0,"unsafe":false},
            {"k":"axiom","name":4,"lparams":[],"ty":0,"unsafe":false},
            {"k":"axiom","name":5,"lparams":[],"ty":14,"unsafe":false},
            {"k":"axiom","name":6,"lparams":[],"ty":15,"unsafe":false},
            {"k":"def","name":7,"lparams":[],"ty":19,"val":24,"hints":"abbrev","hint_height":0,"safety":"safe"},
            {"k":"thm","name":8,"lparams":[],"ty":14,"val":26}
        ]
    }"#;
    let bin = json_bytes_to_lkir_bin(src.as_bytes()).unwrap();
    let view = validate(&bin).unwrap();
    let oc = Worker::new(1).check(&view, &Args::default());
    assert!(oc.accepted, "CIQ fixture failed: {:?}", oc.error_kind);
    let sha = digest(&bin);
    let (cert, stats) = crate::cert::emit_cert_v2(&view, Some(&sha), false);
    let (d, _s, _q, p, ciq) = verify_cert_v2_structure(&cert);
    assert_eq!((d, ciq, p, stats.has_prim_expr), (7, 2, 0, false), "cert:\n{cert}");
    assert!(cert.contains("D IN "), "expected D IN in:\n{cert}");
    assert!(cert.contains("ST PJ "), "expected ST PJ in:\n{cert}");
}

fn synth_large_lkir(n_defs: usize) -> (Vec<u8>, Vec<Vec<u8>>) {
    use lamb_kernel_core::ir::{BinderInfo, BufWriter, DeclSafety, IrHeader, RedHints, IR_VERSION};
    // Build a >600 KiB valid .lkir module with `n_defs` independent safe defs:
    // def d_i : Prop -> Prop := fun x : Prop => x
    // strings: "d000000" ..
    let mut strings = Vec::new();
    let mut names: Vec<(u32, u32, u32)> = vec![(0, 0, 0)]; // (tag, parent, off)
    let mut lens: Vec<u32> = vec![0];
    let mut sec_strs: Vec<Vec<u8>> = Vec::new();
    for i in 0..n_defs {
        let s = format!("def_{i:06}_pad_0123456789abcdef").into_bytes();
        let off = strings.len() as u32;
        strings.extend_from_slice(&s);
        names.push((1, 0, off));
        lens.push(s.len() as u32);
        sec_strs.push(s);
    }
    let n_exprs = 4u32;
    let h = IrHeader {
        version: IR_VERSION,
        flags: 0,
        n_strings_bytes: strings.len() as u32,
        n_names: names.len() as u32,
        n_levels: 1,
        n_level_lists: 0,
        n_name_lists: 0,
        n_exprs,
        n_decls: n_defs as u32,
        n_ind_types: 0,
        n_ind_ctors: 0,
        n_mut_defs: 0,
    };
    let mut out = vec![0u8; h.total_bytes().unwrap()];
    let mut w = BufWriter::new(&mut out);
    w.write_header(&h).unwrap();
    w.write_bytes(&strings).unwrap();
    for i in 0..names.len() {
        if i == 0 {
            w.write_name_anon().unwrap();
        } else {
            w.write_name_str(0, names[i].2, lens[i]).unwrap();
        }
    }
    w.write_level_zero().unwrap();
    w.write_expr_sort(0).unwrap(); // 0: Prop
    w.write_expr_bvar(0).unwrap(); // 1: #0
    w.write_expr_forall(BinderInfo::Default, 0, 0, 0).unwrap(); // 2: Prop -> Prop
    w.write_expr_lam(BinderInfo::Default, 0, 0, 1).unwrap(); // 3: fun _ : Prop => #0
    for i in 0..n_defs {
        w.write_decl_def(
            DeclSafety::Safe,
            RedHints::Abbrev,
            (i + 1) as u32,
            0,
            0,
            2,
            3,
        )
        .unwrap();
    }
    (out, sec_strs)
}

fn append_def_raw(base: &[u8], name: &[u8], bad_expr: Option<[u32; 6]>) -> Vec<u8> {
    use lamb_kernel_core::ir::{HEADER_SIZE, IR_MAGIC};
    let read_u32 = |off: usize| u32::from_le_bytes(base[off..off + 4].try_into().unwrap());
    let n_str = read_u32(16);
    let n_nm = read_u32(20);
    let n_lv = read_u32(24);
    let n_ll = read_u32(28);
    let n_nl = read_u32(32);
    let n_ex = read_u32(36);
    let n_d = read_u32(40);
    let n_it = read_u32(44);
    let n_ic = read_u32(48);
    let n_md = read_u32(52);
    let mut off = HEADER_SIZE;
    let mut take = |c: u32, st: usize| -> Vec<u8> {
        let s = off;
        off += (c as usize) * st;
        base[s..off].to_vec()
    };
    let mut s_str = take(n_str, 1);
    let mut s_nm = take(n_nm, 16);
    let s_lv = take(n_lv, 12);
    let s_ll = take(n_ll, 4);
    let s_nl = take(n_nl, 4);
    let mut s_ex = take(n_ex, 24);
    let s_ic = take(n_ic, 8);
    let s_it = take(n_it, 16);
    let s_md = take(n_md, 32);
    let mut s_d = take(n_d, 32);

    let s_off = s_str.len() as u32;
    s_str.extend_from_slice(name);
    for v in [1u32, 0, s_off, name.len() as u32] {
        s_nm.extend_from_slice(&v.to_le_bytes());
    }
    let mut extra_ex = 0u32;
    if let Some(ex) = bad_expr {
        for v in ex {
            s_ex.extend_from_slice(&v.to_le_bytes());
        }
        extra_ex = 1;
    }
    // def name : expr[2] := expr[3]
    for v in [1u32, 0x100, n_nm, 0, 0, 2, 3, 0] {
        s_d.extend_from_slice(&v.to_le_bytes());
    }
    let mut out = Vec::with_capacity(base.len() + 128);
    out.extend_from_slice(&IR_MAGIC);
    for v in [
        1u32,
        0,
        s_str.len() as u32,
        n_nm + 1,
        n_lv,
        n_ll,
        n_nl,
        n_ex + extra_ex,
        n_d + 1,
        n_it,
        n_ic,
        n_md,
        0,
        0,
    ] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    for s in [s_str, s_nm, s_lv, s_ll, s_nl, s_ex, s_ic, s_it, s_md, s_d] {
        out.extend_from_slice(&s);
    }
    out
}

#[test]
fn decl_cache_prefix_validated_pool_adversarial_tests() {
    // 10,000 defs * ~70 B = ~700 KiB > PAR_HASH_THRESHOLD (512 KiB) -> exercises 8T HashPool!
    let (base, _) = synth_large_lkir(10_000);
    assert!(base.len() > 512 * 1024, "len={}", base.len());
    let dir = format!(
        "{}/lamb-dcache-pool-{}-{}",
        std::env::temp_dir().display(),
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    fs::create_dir_all(&dir).unwrap();
    let f_base = format!("{dir}/base.lkir");
    let f_leaf = format!("{dir}/leaf.lkir");
    let f_flip = format!("{dir}/flip.lkir");
    let f_bad_utf8 = format!("{dir}/bad_utf8.lkir");
    let f_bad_edge = format!("{dir}/bad_edge.lkir");
    let f_bad_tag = format!("{dir}/bad_tag.lkir");
    let f_bad_pad = format!("{dir}/bad_pad.lkir");
    let f_shadow_nat = format!("{dir}/shadow_nat.lkir");
    let f_shadow_quot = format!("{dir}/shadow_quot.lkir");

    let args = Args {
        jobs: 8,
        hash_mode: crate::args::HashMode::Tree,
        ..Args::default()
    };
    let mut worker = Worker::new(8);
    let mut store = crate::decl_cache::DeclCacheStore::open(&dir).unwrap();
    store.enable_resident_delta();

    // Seed cold
    fs::write(&f_base, &base).unwrap();
    let (oc0, ax0, _, _, st0) = store
        .check_file(&f_base, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(oc0.accepted && oc0.decls_checked == 10_000);
    let (exp_tree0, _) = crate::decl_cache::compute_tree_sha_bytes(&base, 1);
    let exp_tree0_hex = String::from_utf8(lamb_kernel_core::ir::sha256_hex(&exp_tree0).to_vec()).unwrap();
    assert_eq!(st0.tree_sha256.as_deref(), Some(exp_tree0_hex.as_str()));

    // (d) & (e): Append-only 1-leaf hit matches non-pooled tree_sha256 and cold check identically!
    let leaf = append_def_raw(&base, b"leaf_ok_01", None);
    fs::write(&f_leaf, &leaf).unwrap();
    let cold_view = validate(&leaf).unwrap();
    let cold_oc = Worker::new(1).check(&cold_view, &args);
    let (oc1, ax1, _, _, st1) = store
        .check_file(&f_leaf, Format::Bin, &args, &mut worker)
        .unwrap();
    assert_eq!(oc1.accepted, cold_oc.accepted);
    assert_eq!(oc1.decls_checked, 10_001);
    assert_eq!(ax1, ax0);
    assert_eq!((st1.rechecked_decls, st1.delta_reused_decls, st1.full_fallback), (1, 10_000, false));
    let (exp_tree1, _) = crate::decl_cache::compute_tree_sha_bytes(&leaf, 1);
    let exp_tree1_hex = String::from_utf8(lamb_kernel_core::ir::sha256_hex(&exp_tree1).to_vec()).unwrap();
    assert_eq!(st1.tree_sha256.as_deref(), Some(exp_tree1_hex.as_str()));

    // (a): 1-bit flip inside unchanged prefix (mutate decl[0]'s val from 3 -> 2) triggers full fallback & rejects!
    let mut flip = leaf.clone();
    let last_base_decl_val_off = flip.len() - 32 - 32 + 24; // decl[last-1] val word
    flip[last_base_decl_val_off] ^= 0x01;
    fs::write(&f_flip, &flip).unwrap();
    let (oc_fl, _, _, _, st_fl) = store
        .check_file(&f_flip, Format::Bin, &args, &mut worker)
        .unwrap();
    assert!(!oc_fl.accepted);
    assert!(st_fl.full_fallback);

    // (b): bad UTF-8, non-backward edge, invalid tag, non-zero padding in appended tail MUST be rejected!
    fs::write(&f_bad_utf8, append_def_raw(&leaf, &[0xff, 0xfe], None)).unwrap();
    assert!(store.check_file(&f_bad_utf8, Format::Bin, &args, &mut worker).is_err());

    fs::write(&f_bad_edge, append_def_raw(&leaf, b"bad_edge", Some([3, 0, 99, 0, 0, 0]))).unwrap();
    assert!(store.check_file(&f_bad_edge, Format::Bin, &args, &mut worker).is_err());

    fs::write(&f_bad_tag, append_def_raw(&leaf, b"bad_tag", Some([99, 0, 0, 0, 0, 0]))).unwrap();
    assert!(store.check_file(&f_bad_tag, Format::Bin, &args, &mut worker).is_err());

    fs::write(&f_bad_pad, append_def_raw(&leaf, b"bad_pad", Some([1, 0, 0, 7, 0, 0]))).unwrap();
    assert!(store.check_file(&f_bad_pad, Format::Bin, &args, &mut worker).is_err());

    // (c): appended decl shadowing prelude name (`Nat` or `Quot.sound`) triggers full prelude check & is rejected!
    fs::write(&f_shadow_nat, append_def_raw(&leaf, b"Nat", None)).unwrap();
    let (oc_sn, _, _, _, st_sn) = store
        .check_file(&f_shadow_nat, Format::Bin, &args, &mut worker)
        .unwrap();
    assert_eq!((oc_sn.accepted, oc_sn.error_kind, st_sn.full_fallback), (false, Some(lamb_kernel_core::ErrorKind::InvalidInduct), true));

    // Append `axiom Quot.sound : Prop` (requires prior `DeclRef::Quot` + exact signature!).
    let mut sq = {
        use lamb_kernel_core::ir::{HEADER_SIZE, IR_MAGIC};
        let r32 = |off: usize| u32::from_le_bytes(leaf[off..off + 4].try_into().unwrap());
        let (n_str, n_nm, n_lv, n_ll, n_nl, n_ex, n_d, n_it, n_ic, n_md) =
            (r32(16), r32(20), r32(24), r32(28), r32(32), r32(36), r32(40), r32(44), r32(48), r32(52));
        let mut off = HEADER_SIZE;
        let mut take = |c: u32, st: usize| -> Vec<u8> {
            let s = off;
            off += (c as usize) * st;
            leaf[s..off].to_vec()
        };
        let mut s_str = take(n_str, 1);
        let mut s_nm = take(n_nm, 16);
        let s_lv = take(n_lv, 12);
        let s_ll = take(n_ll, 4);
        let s_nl = take(n_nl, 4);
        let s_ex = take(n_ex, 24);
        let s_ic = take(n_ic, 8);
        let s_it = take(n_it, 16);
        let s_md = take(n_md, 32);
        let mut s_d = take(n_d, 32);
        let q_off = s_str.len() as u32;
        s_str.extend_from_slice(b"Quot");
        let s_off = s_str.len() as u32;
        s_str.extend_from_slice(b"sound");
        for v in [1u32, 0, q_off, 4, 1, n_nm, s_off, 5] {
            s_nm.extend_from_slice(&v.to_le_bytes());
        }
        // axiom Quot.sound : expr[0] (Prop)
        for v in [0u32, 0, n_nm + 1, 0, 0, 0, 0, 0] {
            s_d.extend_from_slice(&v.to_le_bytes());
        }
        let mut out = Vec::new();
        out.extend_from_slice(&IR_MAGIC);
        for v in [1u32, 0, s_str.len() as u32, n_nm + 2, n_lv, n_ll, n_nl, n_ex, n_d + 1, n_it, n_ic, n_md, 0, 0] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for s in [s_str, s_nm, s_lv, s_ll, s_nl, s_ex, s_ic, s_it, s_md, s_d] {
            out.extend_from_slice(&s);
        }
        out
    };
    let _ = &mut sq;
    fs::write(&f_shadow_quot, &sq).unwrap();
    let (oc_sq, _, _, _, st_sq) = store
        .check_file(&f_shadow_quot, Format::Bin, &args, &mut worker)
        .unwrap();
    assert_eq!((oc_sq.accepted, oc_sq.error_kind, st_sq.full_fallback), (false, Some(lamb_kernel_core::ErrorKind::InvalidInduct), true));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn emit_cert_v3_header_and_backcompat() {
    let src = r#"{
        "schema":"lamb_lean_ir_v1",
        "names":[
            {"k":"anon"},
            {"k":"str","p":0,"s":"Nat"},
            {"k":"str","p":1,"s":"zero"},
            {"k":"str","p":1,"s":"succ"},
            {"k":"str","p":0,"s":"two"},
            {"k":"str","p":0,"s":"t_eq"}
        ],
        "levels":[{"k":"zero"},{"k":"succ","a":0}],
        "exprs":[
            {"k":"sort","l":1},
            {"k":"const","name":1,"ls":[]},
            {"k":"forall","name":0,"bi":"default","ty":1,"body":1},
            {"k":"lit_nat","v":"0"},
            {"k":"lit_nat","v":"2"}
        ],
        "decls":[
            {"k":"induct","lparams":[],"num_params":0,"unsafe":false,"types":[
                {"name":1,"ty":0,"ctors":[
                    {"name":2,"ty":1},
                    {"name":3,"ty":2}
                ]}
            ]},
            {"k":"def","name":4,"lparams":[],"ty":1,"val":4,"hints":"abbrev","hint_height":0,"safety":"safe"},
            {"k":"def","name":5,"lparams":[],"ty":1,"val":3,"hints":"abbrev","hint_height":0,"safety":"safe"}
        ]
    }"#;
    let bin = json_bytes_to_lkir_bin(src.as_bytes()).unwrap();
    let view = validate(&bin).unwrap();
    let oc = Worker::new(1).check(&view, &Args::default());
    assert!(oc.accepted, "{:?}", oc.error_kind);
    let sha = digest(&bin);

    let (c1, _) = crate::cert::emit_cert(&view, Some(&sha), false);
    assert!(c1.starts_with("LAMBCERT1 "));
    let (c2, _) = crate::cert::emit_cert_v2(&view, Some(&sha), false);
    assert!(c2.starts_with("LAMBCERT2 "));
    let (c3, st3) = crate::cert::emit_cert_v3(&view, Some(&sha), false);
    let lines: Vec<&str> = c3.lines().collect();
    let hdr: Vec<&str> = lines[0].split_whitespace().collect();
    assert_eq!(hdr.len(), 13, "hdr={}", lines[0]);
    assert_eq!(hdr[0], "LAMBCERT3");
    assert_eq!(hdr[1], sha);
    assert_eq!(lines.last().copied(), Some(format!("END {}", lines.len()).as_str()));
    assert_eq!(st3.prim, 0, "c3:\n{c3}");
    assert!(st3.lit >= 2, "expected ST LN in:\n{c3}");
    assert!(c3.contains("ST LN "), "expected ST LN in:\n{c3}");
}
