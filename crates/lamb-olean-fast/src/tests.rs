use super::frozen_check::check_lkir_in_arena;
use super::*;
use lamb_kernel_core::DEFAULT_ARENA_WORDS;
use lamb_olean_adapter::{
    export_module, pack_to_bin, sha256_hex_string, DeclNode, ExprNode, LevelNode, NameNode,
};

fn small() -> IrDoc {
    IrDoc {
        names: vec![
            NameNode::Anon,
            NameNode::Str {
                p: 0,
                s: "A".into(),
            },
            NameNode::Num {
                p: 1,
                n: (1u64 << 32) + 2,
            },
        ],
        levels: vec![LevelNode::Zero, LevelNode::Succ(0)],
        exprs: vec![
            ExprNode::Sort(0),
            ExprNode::Sort(1),
            ExprNode::Const {
                name: 1,
                ls: vec![],
            },
        ],
        decls: vec![
            DeclNode::Def {
                name: 1,
                ty: 1,
                val: 0,
                lparams: vec![],
                hints: ir::RedHints::Regular(1),
                safety: ir::DeclSafety::Safe,
            },
            DeclNode::Def {
                name: 2,
                ty: 1,
                val: 2,
                lparams: vec![],
                hints: ir::RedHints::Regular(2),
                safety: ir::DeclSafety::Safe,
            },
        ],
    }
}

fn oracle(doc: IrDoc) -> CheckOutcome {
    let view = validated(canon::canonical(&doc)).unwrap();
    let bytes = pack_to_bin(&view.doc).unwrap();
    assert_eq!(
        digest::canonical(&view).unwrap(),
        (sha256_hex_string(&bytes), bytes.len())
    );
    let mut direct = vec![0; DEFAULT_ARENA_WORDS as usize];
    let mut packed = vec![0; DEFAULT_ARENA_WORDS as usize];
    let config = CheckConfig::default();
    let mut ids = vec![0; view.decls.len()];
    let mut expected = vec![0; ids.len()];
    let result = checked(&view, &mut direct, config, &mut ids, false);
    assert_eq!(
        result,
        check_lkir_in_arena(&bytes, &mut packed, config, &mut expected)
    );
    assert_eq!(ids, expected);
    result
}

#[test]
fn direct_check_matches_wire() {
    let mut doc = small();
    assert!(oracle(doc.clone()).accepted);
    if let DeclNode::Def { val, .. } = &mut doc.decls[1] {
        *val = 1;
    }
    let outcome = oracle(doc);
    assert_eq!(outcome.error_kind, Some(ErrorKind::DeclTypeMismatch));
    assert_eq!(outcome.first_error_decl_idx, Some(1));
    let view = validated(small()).unwrap();
    assert_eq!(display_name(&view, 2), "A.4294967298");
    let error = checked(&view, &mut [], CheckConfig::default(), &mut [], false);
    assert_eq!(error.error_kind, Some(ErrorKind::ArenaOom));
    let config = CheckConfig {
        memo_pow2: MAX_MEMO_POW2 + 1,
    };
    assert_eq!(
        checked(&view, &mut [], config, &mut [], false).error_kind,
        Some(ErrorKind::InvalidMemoPow2)
    );
}

#[test]
fn malformed_export_preserves_frozen_validation_diagnostics() {
    for damaged in [ExprNode::BVar(0), ExprNode::LitNat("01".into())] {
        let mut doc = small();
        doc.exprs[2] = damaged;
        let expected = ir_codec::canonicalize_doc(&doc).err().unwrap().to_string();
        assert_eq!(validated_export(&doc).err().unwrap().to_string(), expected);
    }
}

#[test]
fn direct_input_validation() {
    let mut doc = small();
    for bad in [
        ExprNode::LitNat("01".into()),
        ExprNode::LitNat("".into()),
        ExprNode::BVar(0),
        ExprNode::Const {
            name: 3,
            ls: vec![],
        },
        ExprNode::Sort(10),
        ExprNode::App {
            fn_idx: 2,
            arg_idx: 0,
        },
    ] {
        doc.exprs[2] = bad;
        assert!(validated(doc.clone()).is_err());
    }
    let mut doc = small();
    doc.names[1] = NameNode::Str {
        p: 2,
        s: "A".into(),
    };
    assert!(validated(doc).is_err());
    let mut doc = small();
    doc.levels[1] = LevelNode::Succ(1);
    assert!(validated(doc).is_err());
}

#[test]
fn direct_budget_and_prelude_match_frozen_cli() {
    let mut malicious = small();
    malicious.names[1] = NameNode::Str {
        p: 0,
        s: "Nat".into(),
    };
    for doc in [small(), malicious] {
        let view = validated(canon::canonical(&doc)).unwrap();
        let bytes = pack_to_bin(&view.doc).unwrap();
        for budget in [0, 1, 2, 3, 32, 256, 4096, 65536, 524288] {
            for memo_pow2 in [0, 5, 12, 14, MAX_MEMO_POW2 + 1] {
                let config = CheckConfig { memo_pow2 };
                let direct = checked(&view, &mut vec![0; budget], config, &mut [], false);
                let frozen = check_lkir_in_arena(&bytes, &mut vec![0; budget], config, &mut []);
                assert_eq!(direct, frozen, "budget={budget} memo_pow2={memo_pow2}");
            }
        }
    }
}

#[test]
#[ignore = "set LEAN_PATH and LAMB_TEST_MODULE to a compiled Lean module"]
fn compiled_module_vs_frozen_adapter() {
    let module = std::env::var("LAMB_TEST_MODULE").unwrap();
    let paths: Vec<_> = std::env::split_paths(&std::env::var_os("LEAN_PATH").unwrap()).collect();
    let paths: Vec<_> = paths.iter().map(|p| p.as_path()).collect();
    let mode = if std::env::var_os("LAMB_TEST_FULL").is_some() {
        ExportMode::Full
    } else {
        ExportMode::Slice
    };
    let now = Instant::now();
    let exp = export_module(&module, &paths, mode, false).unwrap();
    let old = now.elapsed();
    let report = check_module(
        &module,
        &paths,
        mode,
        DEFAULT_ARENA_WORDS,
        CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(report.ir_sha256, exp.ir_sha256);
    assert_eq!(report.lkir_bytes, exp.lkir_bytes.len());
    assert_eq!(report.modules_loaded, exp.modules_loaded);
    assert_eq!(report.decls_exported, exp.decls_exported);
    assert_eq!(report.lean_version, exp.lean_version);
    let mut ids = vec![0; exp.decls_exported];
    let expected = check_lkir_in_arena(
        &exp.lkir_bytes,
        &mut vec![0; DEFAULT_ARENA_WORDS as usize],
        CheckConfig::default(),
        &mut ids,
    );
    assert_eq!(report.outcome, expected);
    eprintln!(
        "{module} {} ({}) v1 export {old:?}, v2 export {}µs, check {}µs",
        report.ir_sha256,
        report.decls_exported,
        report.mmap_export_ns / 1000,
        report.kernel_check_ns / 1000
    );
}

fn seed(doc: IrDoc, name: &str) -> Resident {
    let outcome = oracle(doc.clone());
    assert!(outcome.accepted);
    let view = validated(canon::canonical(&doc)).unwrap();
    let (ir_sha256, lkir_bytes) = digest::canonical(&view).unwrap();
    let report = ModuleCheck {
        outcome,
        ir_sha256,
        lkir_bytes,
        decls_exported: view.decls.len(),
        modules_loaded: 1,
        lean_version: "4.34.0".to_owned(),
        used_axioms: vec![],
        first_error_decl: None,
        mmap_export_ns: 0,
        kernel_check_ns: 0,
    };
    Resident::new(view, &report, &[name.to_owned()], CheckConfig::default()).unwrap()
}

#[test]
fn independent_base_survives_failed_replay() {
    let mut doc = small();
    let mut base = seed(doc.clone(), "A");
    doc.decls.truncate(1);
    let first = base.replay(doc.clone()).unwrap();
    assert_eq!(first.outcome.decls_checked, 2);
    assert_eq!(first.rechecked, ["A", "A.4294967298"]);
    assert!(first.outcome.exprs_visited > 0);
    let mut bad = doc.clone();
    if let DeclNode::Def { val, .. } = &mut bad.decls[0] {
        *val = 1;
    }
    assert!(!oracle(bad.clone()).accepted);
    assert!(base.replay(bad).is_none());
    let repaired = base.replay(doc.clone()).unwrap();
    assert_eq!(repaired.outcome, first.outcome);
    assert_eq!(repaired.delta_ir_sha256, first.delta_ir_sha256);
    if let DeclNode::Def { val, .. } = &mut doc.decls[0] {
        *val = u32::MAX;
    }
    assert!(base.replay(doc).is_none());
}

#[test]
fn new_support_is_admitted_and_checked_before_replacement() {
    let mut base = seed(small(), "A");
    let mut doc = small();
    doc.names[2] = NameNode::Str {
        p: 0,
        s: "Helper".into(),
    };
    doc.exprs[2] = ExprNode::Const {
        name: 2,
        ls: vec![],
    };
    if let DeclNode::Def { name, .. } = &mut doc.decls[0] {
        *name = 2;
    }
    if let DeclNode::Def { name, .. } = &mut doc.decls[1] {
        *name = 1;
    }
    assert!(oracle(doc.clone()).accepted);
    let got = base.replay(doc.clone()).unwrap();
    assert_eq!(got.new_imports, ["Helper"]);
    assert_eq!(got.outcome.decls_checked, 3);
    assert_ne!(got.changed_ir_sha256, got.delta_ir_sha256);
    let encoded = pack_to_bin(&canon::canonical(&doc)).unwrap();
    assert_eq!(sha256_hex_string(&encoded), got.delta_ir_sha256);

    let mut changed = doc.clone();
    if let DeclNode::Def { val, .. } = &mut changed.decls[0] {
        *val = 1;
    }
    assert!(!oracle(changed.clone()).accepted);
    assert!(base.replay(changed).is_none());
    for name in ["Nat", "String", "sorryAx"] {
        let mut bad = doc.clone();
        bad.names[2] = NameNode::Str {
            p: 0,
            s: name.into(),
        };
        if name == "sorryAx" {
            bad.decls[0] = DeclNode::Axiom {
                name: 2,
                lparams: vec![],
                ty: 1,
                is_unsafe: false,
            };
        }
        assert!(base.replay(bad).is_none());
    }
    let mut unsafe_def = doc.clone();
    if let DeclNode::Def { safety, .. } = &mut unsafe_def.decls[0] {
        *safety = ir::DeclSafety::Unsafe;
    }
    assert!(base.replay(unsafe_def).is_none());
    let mut bad_sig = doc.clone();
    if let DeclNode::Def { ty, .. } = &mut bad_sig.decls[1] {
        *ty = 0;
    }
    assert!(base.replay(bad_sig).is_none());
    assert_eq!(base.replay(doc).unwrap().outcome, got.outcome);
}

#[test]
fn changed_body_invalidates_a_dependent_proof() {
    // T : Type := Prop, P : Prop, X : T := P. Replacing T by Prop → Prop
    // preserves its declaration type, but X must now fail.
    let mut doc = small();
    doc.names.push(NameNode::Str {
        p: 0,
        s: "P".into(),
    });
    doc.exprs.push(ExprNode::Const {
        name: 3,
        ls: vec![],
    });
    doc.exprs.push(ExprNode::Forall {
        name: 0,
        bi: ir::BinderInfo::Default,
        ty: 0,
        body: 0,
    });
    doc.decls[1] = DeclNode::Def {
        name: 2,
        lparams: vec![],
        ty: 2,
        val: 3,
        hints: ir::RedHints::Regular(2),
        safety: ir::DeclSafety::Safe,
    };
    doc.decls.insert(
        1,
        DeclNode::Axiom {
            name: 3,
            lparams: vec![],
            ty: 0,
            is_unsafe: false,
        },
    );
    let mut base = seed(doc.clone(), "A");
    let good = canon::project(&doc, &doc.decls[..1]);
    assert_eq!(base.replay(good.clone()).unwrap().reused_decls, 1);
    if let DeclNode::Def { val, .. } = &mut doc.decls[0] {
        *val = 4;
    }
    let changed = canon::project(&doc, &doc.decls[..1]);
    assert!(oracle(changed.clone()).accepted);
    assert_eq!(oracle(doc).first_error_decl_idx, Some(2));
    assert!(base.replay(changed).is_none());
    assert!(base.replay(good).is_some());
}

#[cfg(feature = "daemon-compat-435")]
#[test]
#[ignore = "run tests/prelude435.py to build the official fixture and enumerate its rules"]
fn official_435_mutations() {
    let paths: Vec<_> = std::env::split_paths(&std::env::var_os("LEAN_PATH").unwrap()).collect();
    let roots: Vec<_> = paths.iter().map(|p| p.as_path()).collect();
    let module = std::env::var("LAMB_TEST_MODULE").unwrap();
    let config = CheckConfig::default();
    let mode = ExportMode::Slice;
    let frozen = check_module(&module, &roots, mode, DEFAULT_ARENA_WORDS, config).unwrap();
    assert_eq!(frozen.outcome.error_kind, Some(ErrorKind::InvalidInduct));
    assert_eq!(frozen.outcome.decls_checked, 0);
    assert!(seed_official_435(&module, &roots, DEFAULT_ARENA_WORDS, config, &[], "other").is_err());
    for name in ["Changed", "UsesChanged", "Split"] {
        let failure =
            seed_official_435(name, &roots, DEFAULT_ARENA_WORDS, config, &[], LEAN_435_GIT)
                .err()
                .expect("non-release module was accepted");
        let reason = failure.to_string();
        assert!(
            reason.contains("pinned worker")
                || reason.contains("git_hash")
                || reason.contains("git hash"),
            "{name}: {reason}"
        );
    }
    let (fresh, view, extended) = load_and_check(
        &module,
        &roots,
        mode,
        DEFAULT_ARENA_WORDS,
        config,
        Some(LEAN_435_GIT),
    )
    .unwrap();
    assert!(extended);
    assert!(fresh.outcome.accepted, "{:?}", fresh.outcome);
    assert_eq!(fresh.ir_sha256, frozen.ir_sha256);
    assert!(!prelude::valid_prelude(&view));
    assert!(prelude435::valid_prelude(&view));
    // Compare counters and verdict on the identical, structurally approved
    // slice through the frozen packer and scalar entry point.
    let packed = pack_to_bin(&view.doc).unwrap();
    let mut arena = vec![0; DEFAULT_ARENA_WORDS as usize];
    let mut ids = vec![0; view.decls.len()];
    assert_eq!(
        lamb_kernel_core::check_lkir_in_arena(&packed, &mut arena, config, &mut ids),
        fresh.outcome
    );
    let names = std::env::var("LAMB_MUTATE_NAMES").unwrap();
    assert_eq!(names.split(',').count(), 19);
    for label in names.split(',') {
        let i = (0..view.n_decls())
            .find(|&i| primary_name(&view, i).as_deref() == Some(label))
            .unwrap();
        let mut mutation = view.doc.clone().into_owned();
        let wrong = mutation.exprs.len() as u32;
        mutation.exprs.push(ExprNode::Sort(0));
        match &mut mutation.decls[i as usize] {
            DeclNode::Def { val, .. } => *val = wrong,
            DeclNode::Thm { ty, .. } | DeclNode::Axiom { ty, .. } => *ty = wrong,
            DeclNode::Induct { types, .. } => types[0].ctors[0].ty = wrong,
            other => panic!("unexpected rule {label}: {other:?}"),
        }
        let damaged = validated(canon::canonical(&mutation)).unwrap();
        assert!(
            !prelude435::valid_prelude(&damaged),
            "template mutation accepted: {label}"
        );
        let outcome = checked(&damaged, &mut arena, config, &mut ids, true);
        assert_eq!(
            outcome.error_kind,
            Some(ErrorKind::InvalidInduct),
            "{label}"
        );
        assert_eq!(
            outcome.decls_checked, 0,
            "unexpected kernel work for {label}"
        );
    }
}

#[test]
fn shared_typed_and_wire_agree() {
    let doc = small();
    let view = validated(doc.clone()).unwrap();
    let bytes = pack_to_bin(&doc).unwrap();
    let input = lamb_kernel_core::ir::IrView::validate(
        &bytes,
        &mut vec![0; view.n_exprs() as usize],
    ).unwrap();
    let cfg = CheckConfig::default();
    let mut ax = vec![0; view.decls.len()];
    let mut expected = ax.clone();
    let wire = lamb_kernel_fast::check(&input, DEFAULT_ARENA_WORDS, cfg, &mut expected, 1);
    assert!(wire.as_ref().is_some_and(|r|r.accepted));
    for width in [1, 4, 8] {
        let typed = lamb_kernel_fast::check_typed(&view, DEFAULT_ARENA_WORDS, cfg, &mut ax, width);
        assert_eq!(typed, wire);
        assert_eq!(ax, expected);
    }
    let mut invalid = doc;
    if let DeclNode::Def { val, .. } = &mut invalid.decls[1] {
        *val = 1;
    }
    let bad = validated(invalid).unwrap();
    assert!(lamb_kernel_fast::check_typed(&bad, DEFAULT_ARENA_WORDS, cfg, &mut ax, 4).is_none());
}

#[test]
#[ignore = "requires a directory of valid LKIR modules in LAMB_IR_DIR"]
fn shared_typed_real_modules() {
    let dir = std::env::var_os("LAMB_IR_DIR").expect("LAMB_IR_DIR");
    let mut paths = std::fs::read_dir(dir).unwrap().map(|s|s.unwrap().path())
        .filter(|s|s.extension().is_some_and(|x| x=="lkir")).collect::<Vec<_>>();
    paths.sort();
    assert!(!paths.is_empty());
    let cfg = CheckConfig::default();
    let budget = 16 << 20;
    for path in &paths {
        let bytes = std::fs::read(path).unwrap();
        let h = lamb_kernel_core::ir::IrView::parse_header(&bytes).unwrap();
        let input = lamb_kernel_core::ir::IrView::validate(&bytes,&mut vec![0;h.n_exprs as usize]).unwrap();
        let view = validated(lamb_olean_adapter::unpack_from_view(&input)).unwrap();
        let mut expected = vec![0; view.decls.len()];
        let mut ax = expected.clone();
        let wire = lamb_kernel_fast::check(&input, budget, cfg, &mut expected, 1);
        assert!(wire.as_ref().is_some_and(|r|r.accepted),"{path:?}");
        let typed = lamb_kernel_fast::check_typed(&view,budget,cfg,&mut ax,4);
        assert_eq!(typed,wire,"{path:?}");
        assert_eq!(ax,expected,"{path:?}");
        assert_eq!(digest::canonical(&view).unwrap(),(sha256_hex_string(&bytes),bytes.len()));
    }
    eprintln!("{} typed modules matched on both transports", paths.len());
}
