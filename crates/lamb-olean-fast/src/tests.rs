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

fn synth_olean_header(base: u64, root: u64, len: usize) -> Vec<u8> {
    let mut b = vec![0u8; len.max(96)];
    b[0..5].copy_from_slice(b"olean");
    b[5] = 2; // OLEAN_FORMAT_VERSION
    b[6] = 1; // OLEAN_FLAGS_64LE_GMP
    b[7..13].copy_from_slice(b"4.34.0");
    b[40..44].copy_from_slice(b"abcd");
    b[80..88].copy_from_slice(&base.to_le_bytes());
    b[88..96].copy_from_slice(&root.to_le_bytes());
    b
}

fn put_ctor(buf: &mut [u8], off: usize, tag: u8, objs: &[u64], scalars: &[u8]) {
    let cs_sz = 8 + objs.len() * 8 + scalars.len();
    buf[off..off + 4].copy_from_slice(&(-1i32).to_le_bytes());
    buf[off + 4..off + 6].copy_from_slice(&(cs_sz as u16).to_le_bytes());
    buf[off + 6] = objs.len() as u8;
    buf[off + 7] = tag;
    for (i, &o) in objs.iter().enumerate() {
        let p = off + 8 + i * 8;
        buf[p..p + 8].copy_from_slice(&o.to_le_bytes());
    }
    let sc = off + 8 + objs.len() * 8;
    buf[sc..sc + scalars.len()].copy_from_slice(scalars);
}

fn put_string(buf: &mut [u8], off: usize, s: &[u8], nul_terminate: bool) {
    let m_size = s.len() + usize::from(nul_terminate);
    buf[off..off + 4].copy_from_slice(&(-1i32).to_le_bytes());
    buf[off + 4..off + 6].copy_from_slice(&0u16.to_le_bytes());
    buf[off + 6] = 0;
    buf[off + 7] = 249; // LEAN_STRING_TAG
    buf[off + 8..off + 16].copy_from_slice(&(m_size as u64).to_le_bytes());
    buf[off + 16..off + 24].copy_from_slice(&(m_size as u64).to_le_bytes());
    buf[off + 24..off + 32].copy_from_slice(&0u64.to_le_bytes());
    buf[off + 32..off + 32 + s.len()].copy_from_slice(s);
    if nul_terminate {
        buf[off + 32 + s.len()] = 0;
    }
}

fn put_array(buf: &mut [u8], off: usize, elems: &[u64]) {
    buf[off..off + 4].copy_from_slice(&(-1i32).to_le_bytes());
    buf[off + 4..off + 6].copy_from_slice(&0u16.to_le_bytes());
    buf[off + 6] = 0;
    buf[off + 7] = 246; // LEAN_ARRAY_TAG
    buf[off + 8..off + 16].copy_from_slice(&(elems.len() as u64).to_le_bytes());
    buf[off + 16..off + 24].copy_from_slice(&(elems.len() as u64).to_le_bytes());
    for (i, &e) in elems.iter().enumerate() {
        let p = off + 24 + i * 8;
        buf[p..p + 8].copy_from_slice(&e.to_le_bytes());
    }
}

#[test]
fn fast_region_matches_adapter_on_bounds_cycles_and_split() {
    use lamb_olean_adapter::region::{CompactedRegion, RegionChain};
    let base = 0x1000_0000u64;
    let mut raw = synth_olean_header(base, base + 96, 512);
    // off 96: Name.str(Anon, "Init") -> ptr base+96
    // off 120: String "Init\0" (37 bytes -> pad to 8)
    // off 168: Name.str(base+96, "Classical") -> ptr base+168
    // off 192: String "Classical\0"
    // off 240: Cyclic Name.str(base+240, "Init")
    // off 264: List.cons(1, base+264) cyclic list
    // off 288: Array [base+96, base+168]
    // off 328: Corrupt ctor (cs_sz=8, num_objs=2)
    // off 344: Corrupt string missing NUL
    // off 384: Corrupt string invalid UTF-8
    // off 424: Corrupt string m_size=0
    put_ctor(&mut raw, 96, 1, &[1, base + 120], &[]);
    put_string(&mut raw, 120, b"Init", true);
    put_ctor(&mut raw, 168, 1, &[base + 96, base + 192], &[]);
    put_string(&mut raw, 192, b"Classical", true);
    put_ctor(&mut raw, 240, 1, &[base + 240, base + 120], &[]);
    put_ctor(&mut raw, 264, 1, &[1, base + 264], &[]);
    put_array(&mut raw, 288, &[base + 96, base + 168]);
    raw[328..332].copy_from_slice(&(-1i32).to_le_bytes());
    raw[332..334].copy_from_slice(&8u16.to_le_bytes());
    raw[334] = 2;
    raw[335] = 0;
    put_string(&mut raw, 344, b"abc", false);
    put_string(&mut raw, 384, &[0xff, 0xfe], true);
    raw[424 + 7] = 249;

    let fast = fast_region::FastRegionChain::new(CompactedRegion::from_bytes(raw.clone()).unwrap());
    let slow = RegionChain::new(CompactedRegion::from_bytes(raw).unwrap());

    // Valid reads match identically.
    assert_eq!(fast.read_string(base + 120).unwrap(), slow.read_string(base + 120).unwrap());
    assert_eq!(fast.read_string(base + 192).unwrap(), "Classical");
    let fa = fast.read_array(base + 288).unwrap();
    let sa = slow.read_array(base + 288).unwrap();
    assert_eq!((fa.len(), fa.get(0).unwrap(), fa.get(1).unwrap()), (sa.len(), sa.get(0).unwrap(), sa.get(1).unwrap()));
    assert!(fa.get(2).is_err());

    // Fast decode_name 1-hop fast-path + multi-hop + cycle rejection.
    let mut pool = index::NamePool::new();
    let mut memo = index::PtrMap::new();
    let id1 = loader::decode_name(&fast, base + 168, &mut pool, &mut memo).unwrap();
    let id2 = loader::decode_name(&fast, base + 96, &mut pool, &mut memo).unwrap();
    assert_eq!(pool.format_name(id1), "Init.Classical");
    assert_eq!(pool.format_name(id2), "Init");
    // 1-hop fast-path hit on a fresh Name.str pointing to memoized parent `base+168`.
    let mut raw2 = synth_olean_header(base, base + 96, 512);
    put_ctor(&mut raw2, 96, 1, &[1, base + 120], &[]);
    put_string(&mut raw2, 120, b"A", true);
    put_ctor(&mut raw2, 168, 1, &[base + 96, base + 192], &[]);
    put_string(&mut raw2, 192, b"B", true);
    let fast2 = fast_region::FastRegionChain::new(CompactedRegion::from_bytes(raw2).unwrap());
    let mut p2 = index::NamePool::new();
    let mut m2 = index::PtrMap::new();
    let ida = loader::decode_name(&fast2, base + 96, &mut p2, &mut m2).unwrap();
    let idb = loader::decode_name(&fast2, base + 168, &mut p2, &mut m2).unwrap();
    assert_eq!(p2.format_name(ida), "A");
    assert_eq!(p2.format_name(idb), "A.B");

    // Errors: misaligned, null, OOB, overflow, wrong tag, corrupt cs_sz, bad string, cyclic Name/List.
    for bad_ptr in [0u64, base + 97, base + 40, base + 512, u64::MAX - 7] {
        assert!(fast.read_ctor(bad_ptr).is_err() && slow.read_ctor(bad_ptr).is_err());
        assert!(fast.read_string(bad_ptr).is_err() && slow.read_string(bad_ptr).is_err());
        assert!(fast.read_array(bad_ptr).is_err() && slow.read_array(bad_ptr).is_err());
    }
    assert!(fast.read_ctor(base + 328).is_err() && slow.read_ctor(base + 328).is_err());
    assert!(fast.read_ctor(base + 120).is_err());
    assert!(fast.read_string(base + 344).is_err() && slow.read_string(base + 344).is_err());
    assert!(fast.read_string(base + 384).is_err() && slow.read_string(base + 384).is_err());
    assert!(fast.read_string(base + 424).is_err() && slow.read_string(base + 424).is_err());
    assert!(fast.read_list_ptrs(base + 264).is_err() && slow.read_list_ptrs(base + 264).is_err());
    assert!(loader::decode_name(&fast, base + 240, &mut pool, &mut memo).is_err());
    // Truncated object at end of region (only 4 bytes left).
    assert!(fast.read_ctor(base + 508).is_err());

    // Multi-region dependent chain: pointer from region 1 back into region 0 works; overlap rejected.
    let base2 = 0x2000_0000u64;
    let mut dep = synth_olean_header(base2, base + 96, 160);
    put_string(&mut dep, 96, b"Dep", true);
    let mut r0b = synth_olean_header(base, base + 96, 160);
    put_string(&mut r0b, 96, b"Root", true);
    let mut split = fast_region::FastRegionChain::new(CompactedRegion::from_bytes(r0b).unwrap());
    split.push_dependent(CompactedRegion::from_bytes_dependent(dep).unwrap()).unwrap();
    assert_eq!(split.read_string(base + 96).unwrap(), "Root");
    assert_eq!(split.read_string(base2 + 96).unwrap(), "Dep");
    let overlap = synth_olean_header(base + 80, base + 96, 160);
    assert!(split.push_dependent(CompactedRegion::from_bytes_dependent(overlap).unwrap()).is_err());
    let _ = &mut split;
}

fn synth_module_olean(base: u64, import_name: Option<&[u8]>) -> Vec<u8> {
    // ModuleData(isModule=false, imports, constNames=[], constants=[], extraConstNames=[], entries=[])
    let mut b = synth_olean_header(base, base + 96, 512);
    if let Some(imp) = import_name {
        // off 96: ModuleData root
        // off 144: imports Array [base+176]
        // off 176: Import ctor (tag=0, num_objs=1, 3 scalar bytes)
        // off 192: Name.str (Anon=1, base+216)
        // off 216: String imp\0
        // off 288: empty Array
        put_ctor(&mut b, 96, 0, &[base + 144, base + 288, base + 288, base + 288, base + 288], &[0]);
        put_array(&mut b, 144, &[base + 176]);
        put_ctor(&mut b, 176, 0, &[base + 192], &[0, 0, 0]);
        put_ctor(&mut b, 192, 1, &[1, base + 216], &[]);
        put_string(&mut b, 216, imp, true);
        put_array(&mut b, 288, &[]);
    } else {
        put_ctor(&mut b, 96, 0, &[base + 144, base + 144, base + 144, base + 144, base + 144], &[0]);
        put_array(&mut b, 144, &[]);
    }
    b
}

#[test]
fn par_loader_rejects_import_cycle_and_corrupt_bounds() {
    let dir = format!(
        "/dev/shm/lamb-par-olean-unit-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    std::fs::create_dir_all(&dir).unwrap();
    let p = std::path::Path::new(&dir);
    std::fs::write(p.join("A.olean"), synth_module_olean(0x1000_0000, Some(b"B"))).unwrap();
    std::fs::write(p.join("B.olean"), synth_module_olean(0x1000_0000, Some(b"A"))).unwrap();
    let err = par_loader::export_module_parallel("A", &[p], ExportMode::Slice, 4)
        .err()
        .expect("import cycle must be rejected");
    assert!(err.to_string().contains("cyclic module import"), "unexpected err: {err}");

    // Out-of-bounds import pointer in C.olean
    let mut bad = synth_module_olean(0x1000_0000, Some(b"A"));
    put_array(&mut bad, 144, &[0x1000_0000 + 2048]);
    std::fs::write(p.join("C.olean"), bad).unwrap();
    assert!(par_loader::export_module_parallel("C", &[p], ExportMode::Slice, 4).is_err());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn par_loader_init_classical_exact_sha256() {
    let sysroot = format!(
        "{}/.elan/toolchains/leanprover--lean4---v4.34.0/lib/lean",
        std::env::var("HOME").unwrap()
    );
    let sp = std::path::Path::new(&sysroot);
    if !sp.join("Init/Classical.olean").is_file() {
        return;
    }
    let rep = check_module_parallel(
        "Init.Classical",
        &[sp],
        ExportMode::Slice,
        DEFAULT_ARENA_WORDS,
        CheckConfig::default(),
        8,
    )
    .unwrap();
    assert!(rep.outcome.accepted, "{:?}", rep.outcome);
    assert_eq!(
        rep.ir_sha256,
        "f8076374c8ca70dd9f0114d18680b46b7b81d0ce30e8fd24d206f6e8c6149fbb"
    );
    assert_eq!(rep.decls_exported, 151);
    assert_eq!(rep.modules_loaded, 53);
}

#[test]
#[ignore = "requires LAMB_MODS and LAMB_LIB_DIRS"]
fn check_mathlib_modules() {
    let dirs: Vec<String> = std::env::var("LAMB_LIB_DIRS")
        .unwrap()
        .split(':')
        .map(|s| s.to_owned())
        .collect();
    let paths: Vec<&std::path::Path> = dirs.iter().map(|s| std::path::Path::new(s.as_str())).collect();
    for m in std::env::var("LAMB_MODS").unwrap().split(',') {
        let t0 = std::time::Instant::now();
        let res = check_module_parallel(
            m,
            &paths,
            ExportMode::Slice,
            16 << 20,
            CheckConfig::default(),
            4,
        );
        match res {
            Ok(rep) => {
                eprintln!(
                    "MOD {m} {:?} accepted={} decls={} err={:?} fail_decl={:?}",
                    t0.elapsed(),
                    rep.outcome.accepted,
                    rep.outcome.decls_checked,
                    rep.outcome.error_kind,
                    rep.first_error_decl
                );
                assert!(rep.outcome.accepted, "{m}: {:?}", rep.outcome);
            }
            Err(e) => {
                eprintln!("MOD {m} {:?} ERR={e}", t0.elapsed());
                panic!("{m}: {e}");
            }
        }
    }
}

#[test]
fn par_loader_unsafe_def_parent_all_vs_corrupt_mutual() {
    let build = |include_leader_in_all: bool| -> Vec<u8> {
        let base = 0x1000_0000u64;
        let mut b = synth_olean_header(base, base + 96, 2048);
        let nil = 1u64;
        // Empty array at 144.
        put_array(&mut b, 144, &[]);
        // ModuleData at 96: (imports=[], constNames=[ind, def], constants=[ci_ind, ci_def], extra=[], entries=[])
        put_ctor(&mut b, 96, 0, &[base + 144, base + 176, base + 216, base + 144, base + 144], &[0]);
        put_array(&mut b, 176, &[base + 256, base + 288]);
        // Name "T" at 256 (24 bytes -> 280; string "T" at 320, 40 bytes -> 360)
        put_ctor(&mut b, 256, 1, &[1, base + 320], &[]);
        put_string(&mut b, 320, b"T", true);
        // Name "T.rec" at 288 (24 bytes -> 312; string "rec" at 368, 40 bytes -> 408)
        put_ctor(&mut b, 288, 1, &[base + 256, base + 368], &[]);
        put_string(&mut b, 368, b"rec", true);
        // Expr.sort Level.zero at 416 (Level.zero = scalar 1)
        put_ctor(&mut b, 416, 3, &[1], &[]);
        // ConstantInfo.inductInfo (tag=5) at 440 -> InductiveVal at 480
        put_ctor(&mut b, 440, 5, &[base + 480], &[]);
        // ConstantInfo.defnInfo (tag=1) at 456 -> DefinitionVal at 544
        put_ctor(&mut b, 456, 1, &[base + 544], &[]);
        put_array(&mut b, 216, &[base + 440, base + 456]);
        // InductiveVal at 480: (cval=608, np=0(1), ni=0(1), all=[T](640), ctors=nil(1)), scalars=[isRec=0,isUnsafe=0,isRefl=0]
        put_ctor(&mut b, 480, 0, &[base + 608, 1, 1, base + 640, nil], &[0, 0, 0]);
        // List [T] at 640
        put_ctor(&mut b, 640, 1, &[base + 256, nil], &[]);
        // ConstantVal for T at 608: (name=256, lparams=nil, ty=416)
        put_ctor(&mut b, 608, 0, &[base + 256, nil, base + 416], &[]);
        // ConstantVal for T.rec at 672: (name=288, lparams=nil, ty=416)
        put_ctor(&mut b, 672, 0, &[base + 288, nil, base + 416], &[]);
        // `all` list for T.rec: either [T] (Lean 4 standalone helper bug) or [T.rec, T] (corrupt mutual).
        let def_all = if include_leader_in_all {
            put_ctor(&mut b, 704, 1, &[base + 288, base + 640], &[]);
            base + 704
        } else {
            base + 640
        };
        // DefinitionVal at 544: (cval=672, val=416, hints=Opaque(1), all=def_all), scalars=[safety=Unsafe(0)]
        put_ctor(&mut b, 544, 0, &[base + 672, base + 416, 1, def_all], &[0]);
        b
    };

    let dir = format!(
        "/dev/shm/lamb-par-mutdef-unit-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    );
    std::fs::create_dir_all(&dir).unwrap();
    let p = std::path::Path::new(&dir);

    std::fs::write(p.join("Ok.olean"), build(false)).unwrap();
    let loaded = par_loader::export_module_parallel("Ok", &[p], ExportMode::Full, 2).unwrap();
    let mut saw_unsafe_def = false;
    for d in &loaded.decls {
        if let DeclNode::MutualDef { items } = d {
            assert_eq!(items.len(), 1);
            assert_eq!(items[0].safety, lamb_kernel_core::ir::DeclSafety::Unsafe);
            saw_unsafe_def = true;
        }
    }
    assert!(saw_unsafe_def, "expected unsafe MutualDef item for T.rec");

    std::fs::write(p.join("Bad.olean"), build(true)).unwrap();
    let err = par_loader::export_module_parallel("Bad", &[p], ExportMode::Full, 2)
        .err()
        .expect("corrupt mutual block containing leader + inductInfo must be rejected");
    assert!(err.to_string().contains("mutual def member is not defnInfo"), "unexpected err: {err}");

    let _ = std::fs::remove_dir_all(&dir);
}
