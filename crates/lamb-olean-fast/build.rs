//! Compile the frozen v1 rules privately and give the resident adapter access
//! to their private entry points. No source tree is modified. The exported
//! modules retain the v1 loader, canonical order, and ABI record formats.
use std::{env, fs, path::PathBuf};

fn read(name: &str) -> String {
    println!("cargo:rerun-if-changed={name}");
    fs::read_to_string(name).unwrap()
}

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut code = String::new();
    for (name, extension) in [("decls", "replay"), ("vm", "snapshot"), ("primitives", "")] {
        let rules = read(&format!("../lamb-kernel-core/src/{name}.rs"));
        let extra = if extension.is_empty() {
            String::new()
        } else {
            read(&format!("src/{extension}.rs"))
        };
        code.push_str(&format!(
            "#[allow(dead_code)] mod {name} {{\n{rules}\n{extra}\n}}\n"
        ));
    }
    let guard = read("../lamb-kernel-cli/src/prelude.rs")
        .replace("use lamb_kernel_core::ir::", "use crate::ir::")
        .replace(
            "\"../../../lean/LambKernel/Kernel/Prelude.table\"",
            "concat!(env!(\"CARGO_MANIFEST_DIR\"),\"/../../lean/LambKernel/Kernel/Prelude.table\")",
        );
    let protected = r#"
        pub(super) fn protected(view: &IrView<'_>) -> Vec<bool> {
            thread_local! { static TABLE: Templates = templates(); }
            TABLE.with(|t| symbols(view,t).into_iter().map(|s|s != 0).collect())
        }
    "#;
    code.push_str(&format!(
        "mod prelude {{\n{guard}\n#[cfg(not(feature=\"daemon-compat-435\"))]\n{protected}\n}}\n"
    ));
    // The differential oracle uses the frozen wire reader and the complete
    // original CLI admission policy, including prelude and budget failures.
    let boundary = read("../lamb-kernel-cli/src/boundary.rs")
        .replace("crate::prelude::", "crate::frozen_prelude::");
    code.push_str(&format!(
        "#[cfg(test)] mod frozen_check {{\n{boundary}\n}}\n"
    ));

    // The optional daemon-only supplement reuses the exact same matcher.
    // Its two new name-trie entries are appended (v1 IDs stay frozen),
    // so use exact tuple lookup instead of sorted lookup for this table.
    if env::var_os("CARGO_FEATURE_DAEMON_COMPAT_435").is_some() {
        let extra = guard
            .replace(".lines() {", r#".lines().chain(include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/Prelude435.append")).lines()) {"#)
            .replace("t.names.binary_search(&(id, kind, seg)).unwrap_or(0)",
                     "t.names.iter().position(|x| *x == (id,kind,seg)).unwrap_or(0)");
        assert!(extra.contains("Prelude435.append") && extra.contains("t.names.iter().position"));
        code.push_str(&format!("mod prelude435 {{\n{extra}\n{protected}\n}}\n"));
    }

    // Keep every decoding step. Stop immediately before the old exporter's
    // canonicalize + pack call. Its input is the typed, interned expression DAG.
    let loader = read("../lamb-olean-adapter/src/loader.rs");
    let (load, _) = loader.split_once("    // 4. Canonicalize").unwrap();
    // Keep the loader's validation, duplicate-resolution and traversal
    // rules verbatim. Substitute borrowed pending segments, short-stack
    // storage and dense indexes for already-interned constant names.
    let (imports, _) = load.split_once("/// Global interned Lean").unwrap();
    let (_, body) = load.split_once("    pub fn intern_dotted").unwrap();
    let load = format!(
        "{imports}use crate::index::{{ByName, FastMap, FastSet, NamePool, Stack, Visiting}};\n\
        impl NamePool {{\n    pub fn intern_dotted{body}"
    );
    let load = load
        .replace("enum PendingName {\n        Str(u64, String),", "enum PendingName<'a> {\n        Str(u64, &'a str),")
        .replace("let mut chain_stack: Vec<PendingName> = Vec::new();", "let mut chain_stack = Stack::new();")
        .replacen("let mut visiting: HashSet<u64> = HashSet::new();", "let mut visiting = Visiting::default();", 1)
        .replace("let seg = chain.read_string(ctor.obj(1)?)?.to_string();", "let seg = chain.read_string(ctor.obj(1)?)?;")
        .replace("pool.intern_str(parent_id, &seg)?", "pool.intern_str(parent_id, seg)?")
        .replace("const_map: HashMap<u32, ConstRef>", "const_map: ByName<ConstRef>")
        .replace("const2mod: HashMap<u32, usize>", "const2mod: ByName<usize>")
        .replace("ByName<ConstRef> = HashMap::new()", "ByName<ConstRef> = ByName::new(pool.names.len())")
        .replace("ByName<usize> = HashMap::new()", "ByName<usize> = ByName::new(pool.names.len())")
        .replace("const2mod.entry(cname).or_insert(mod_idx);", "const2mod.insert_first(cname, mod_idx);")
        .replace("let mut const_names = Vec::with_capacity(cnames_arr.len());",
                 "name_memo.reserve(cnames_arr.len()); let mut const_names = Vec::with_capacity(cnames_arr.len());")
        .replace("HashMap<", "FastMap<")
        .replace("HashSet<", "FastSet<")
        .replace("HashMap::new()", "FastMap::default()")
        .replace("HashSet::new()", "FastSet::default()")
        .replace(
            "    emitted_leaders: FastSet<u32>,\n    in_progress: FastSet<u32>,\n    quot_emitted: bool,",
            "    emitted_leaders: FastSet<u32>,\n    in_progress: FastSet<u32>,\n    quot_emitted: bool,\n    scratch_seen_expr: FastSet<u64>,\n    scratch_seen_const: FastSet<u32>,\n    scratch_dep_stack: Vec<u64>,\n    scratch_lvl_visiting: FastSet<u64>,\n    scratch_expr_visiting: FastSet<u64>,",
        )
        .replace(
            "        emitted_leaders: FastSet::default(),\n        in_progress: FastSet::default(),\n        quot_emitted: false,",
            "        emitted_leaders: FastSet::default(),\n        in_progress: FastSet::default(),\n        quot_emitted: false,\n        scratch_seen_expr: FastSet::default(),\n        scratch_seen_const: FastSet::default(),\n        scratch_dep_stack: Vec::new(),\n        scratch_lvl_visiting: FastSet::default(),\n        scratch_expr_visiting: FastSet::default(),",
        )
        .replace(
            "        let mut seen_expr: FastSet<u64> = FastSet::default();\n        let mut seen_const: FastSet<u32> = FastSet::default();\n        let mut stack: Vec<u64> = vec![root_ptr];",
            "        self.scratch_seen_expr.clear();\n        self.scratch_seen_const.clear();\n        self.scratch_dep_stack.clear();\n        self.scratch_dep_stack.push(root_ptr);\n        let seen_expr = &mut self.scratch_seen_expr;\n        let seen_const = &mut self.scratch_seen_const;\n        let stack = &mut self.scratch_dep_stack;",
        )
        .replace(
            "        let mut visiting: FastSet<u64> = FastSet::default();\n\n        while let Some((ptr, expanded)) = stack.pop() {\n            if RegionChain::is_scalar(ptr)",
            "        let mut visiting = std::mem::take(&mut self.scratch_lvl_visiting);\n        visiting.clear();\n        let res = (|| -> Result<u32, OleanError> {\n        while let Some((ptr, expanded)) = stack.pop() {\n            if RegionChain::is_scalar(ptr)",
        )
        .replace(
            "        self.modules[mod_idx]\n            .level_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Level\".into()))",
            "        self.modules[mod_idx]\n            .level_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Level\".into()))\n        })();\n        self.scratch_lvl_visiting = visiting;\n        res",
        )
        .replace(
            "        let mut visiting: FastSet<u64> = FastSet::default();\n\n        while let Some((ptr, expanded)) = stack.pop() {\n            if self.modules[mod_idx].expr_memo.contains_key(&ptr)",
            "        let mut visiting = std::mem::take(&mut self.scratch_expr_visiting);\n        visiting.clear();\n        let res = (|| -> Result<u32, OleanError> {\n        while let Some((ptr, expanded)) = stack.pop() {\n            if self.modules[mod_idx].expr_memo.contains_key(&ptr)",
        )
        .replace(
            "        self.modules[mod_idx]\n            .expr_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Expr\".into()))",
            "        self.modules[mod_idx]\n            .expr_memo\n            .get(&root_ptr)\n            .copied()\n            .ok_or_else(|| OleanError::Format(\"failed to decode Expr\".into()))\n        })();\n        self.scratch_expr_visiting = visiting;\n        res",
        );
    let load = load
        .replace("    want_json: bool,\n", "")
        .replace("Result<ExportResult, OleanError>", "Result<crate::Loaded, OleanError>")
        .replace("fn load_from_path(olean_path: &Path, pool: &mut NamePool)",
                 "fn load_from_path(olean_path: &Path, pool: &mut NamePool, pinned: &mut bool, files: &mut Vec<PathBuf>)")
        .replace("let mut chain = RegionChain::new(main);",
                 r#"files.push(olean_path.to_path_buf());
                    *pinned &= main.header.lean_version == "4.35.0" && main.header.git_hash == crate::LEAN_435_GIT;
                    let mut chain = RegionChain::new(main);"#)
        .replace("if server_path.is_file() {",
                 "files.push(server_path.clone()); if server_path.is_file() {")
        .replace("if priv_path.is_file() {",
                 "files.push(priv_path.clone()); if priv_path.is_file() {")
        .replace("let mut pool = NamePool::new();", "let mut official_435 = true; let mut loaded_files = Vec::new(); let mut pool = NamePool::new();")
        .replace("LoadedModule::load_from_path(&path, &mut pool)?", "LoadedModule::load_from_path(&path, &mut pool, &mut official_435, &mut loaded_files)?");
    assert_eq!(
        load.matches("*pinned &=").count(),
        1,
        "missing module release check"
    );
    assert_eq!(
        load.matches("&mut official_435").count(),
        1,
        "missing import release check"
    );
    assert_eq!(
        load.matches("self.scratch_seen_expr.clear()").count(),
        1,
        "missing scratch_seen_expr optimization"
    );
    assert_eq!(
        load.matches("std::mem::take(&mut self.scratch_lvl_visiting)").count(),
        1,
        "missing scratch_lvl_visiting optimization"
    );
    assert_eq!(
        load.matches("std::mem::take(&mut self.scratch_expr_visiting)").count(),
        1,
        "missing scratch_expr_visiting optimization"
    );
    code.push_str(&format!(
        "#[allow(dead_code,unused_imports)] mod loader {{\n{load}\n
        Ok(crate::Loaded {{ doc: raw_doc, modules_loaded, lean_version, official_435, loaded_files }})
    }}\n}}\n"
    ));

    // Reuse the exact alpha-normalization and record layout, routing writes
    // to a bounded streaming digest instead of allocating a .lkir buffer.
    let codec = read("../lamb-olean-adapter/src/ir_codec.rs");
    let (_, canon) = codec.split_once("struct DocCanonBuilder").unwrap();
    let (canon, _) = canon
        .split_once("    let bin = pack_to_bin(&canon_doc)?;")
        .unwrap();
    let canon = canon
        .replace(
            "pub fn canonicalize_doc(doc: &IrDoc) -> Result<(IrDoc, Vec<u8>), OleanError>",
            "pub(super) fn project(doc: &IrDoc, decls: &[DeclNode]) -> IrDoc",
        )
        .replace("doc.decls.len()", "decls.len()")
        .replace("for d in &doc.decls", "for d in decls")
        .replace("HashMap::new()", "HashMap::default()");
    code.push_str(&format!(
        "mod canon {{\nuse crate::index::FastMap as HashMap;\nuse super::ir_codec::*;\n
        pub(super) fn canonical(doc: &IrDoc) -> IrDoc {{ project(doc, &doc.decls) }}
        struct DocCanonBuilder{canon}\ncanon_doc\n}}\n}}\n"
    ));
    let writer = read("../lamb-kernel-core/src/ir/writer.rs");
    let (_, records) = writer.split_once("    pub fn write_u32s").unwrap();
    fs::write(
        out.join("writer.rs"),
        format!("impl DigestWriter {{\n    pub fn write_u32s{records}"),
    )
    .unwrap();
    fs::write(out.join("native.rs"), code).unwrap();
}
