//! Compile the exact v1 declaration rules in a private module. The small adapter
//! is in that module so it can call private methods without changing the frozen
//! source, exposing a general "skip checks" API, or copying the rule bodies.
use std::{env, fs, path::PathBuf};

fn main() {
    let src = "../lamb-kernel-core/src/decls.rs";
    println!("cargo:rerun-if-changed={src}");
    println!("cargo:rerun-if-changed=src/selected.rs");
    let rules = fs::read_to_string(src).unwrap();
    let adapter = fs::read_to_string("src/selected.rs").unwrap();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("decls.rs"), format!(
        "#[allow(dead_code)] mod decls {{\n{rules}\n{adapter}\n}}\n"
    )).unwrap();
    // Use the same frozen template rules for both transports.
    let src = "../lamb-kernel-cli/src/prelude.rs";
    println!("cargo:rerun-if-changed={src}");
    let rules = fs::read_to_string(src).unwrap()
        .replace("ExprRef, IrView, LevelRef", "ExprRef, LevelRef")
        .replace(r#""../../../lean/LambKernel/Kernel/Prelude.table""#,
            r#"concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/LambKernel/Kernel/Prelude.table")"#);
    fs::write(out.join("prelude.rs"), format!(
        "mod prelude {{\n{rules}\nuse crate::Input as IrView;\n}}\n"
    )).unwrap();
}
