//! Untrusted read-only `mmap` `.olean` adapter (Lean v4.32.2, v4.34.0, v4.35.0)
//! emitting canonical `lamb_lean_ir_v1`. Strictly OUTSIDE `lamb-kernel-core` TCB.

pub mod ir_codec;
mod loader;
mod mmap;
pub mod region;

use std::path::Path;

pub use ir_codec::{
    canonicalize_doc, emit_canonical_json, pack_to_bin, sha256_hex_string, unpack_from_view,
    write_json_string, DeclNode, ExprNode, IndCtorNode, IndTypeNode, IrDoc, LevelNode,
    MutDefItemNode, NameNode,
};
pub use loader::parse_single_module_bytes;
pub use region::{parse_olean_header, CompactedRegion, OleanHeader, RegionChain};

#[derive(Debug, Clone)]
pub enum OleanError {
    Io(String),
    Format(String),
    NotImplemented,
}

impl core::fmt::Display for OleanError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            OleanError::Io(s) => write!(f, "olean io error: {}", s),
            OleanError::Format(s) => write!(f, "olean format error: {}", s),
            OleanError::NotImplemented => write!(f, "olean adapter not implemented yet"),
        }
    }
}

impl std::error::Error for OleanError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportMode {
    Slice,
    Full,
}

/// Full result of exporting a compiled Lean 4 `.olean` module to canonical `lamb_lean_ir_v1`.
#[derive(Debug, Clone)]
pub struct ExportResult {
    pub lkir_bytes: Vec<u8>,
    pub canon_json: Option<String>,
    pub ir_sha256: String,
    pub modules_loaded: usize,
    pub decls_exported: usize,
    pub lean_version: String,
}

/// Export a compiled Lean 4 module (with transitive `.olean` + split `.olean.private` imports)
/// into canonical `lamb_lean_ir_v1` binary `.lkir` bytes (and optional canonical JSON).
pub fn export_module(
    module: &str,
    search_paths: &[&Path],
    mode: ExportMode,
    want_json: bool,
) -> Result<ExportResult, OleanError> {
    loader::export_module_impl(module, search_paths, mode, want_json)
}

/// Export a compiled Lean 4 module to canonical `lamb_lean_ir_v1` binary `.lkir` bytes.
pub fn export_module_to_lkir(
    module: &str,
    search_paths: &[&Path],
    mode: ExportMode,
) -> Result<Vec<u8>, OleanError> {
    Ok(export_module(module, search_paths, mode, false)?.lkir_bytes)
}

/// Strictly validate a raw `.olean` header buffer.
pub fn validate_olean_bytes(bytes: &[u8]) -> Result<OleanHeader, OleanError> {
    region::parse_olean_header(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::region::{LEAN_ARRAY_TAG, LEAN_MPZ_TAG, LEAN_STRING_TAG};

    /// Helper to assemble a valid synthetic `.olean` buffer at a chosen `base_addr`.
    struct SynthOlean {
        base: u64,
        buf: Vec<u8>,
    }

    impl SynthOlean {
        fn new(base: u64, lean_ver: &str) -> Self {
            let mut buf = vec![0u8; 96];
            buf[0..5].copy_from_slice(b"olean");
            buf[5] = 2;
            buf[6] = 1;
            let vb = lean_ver.as_bytes();
            buf[7..7 + vb.len()].copy_from_slice(vb);
            buf[40..80].copy_from_slice(b"0123456789abcdef0123456789abcdef01234567");
            buf[80..88].copy_from_slice(&base.to_le_bytes());
            Self { base, buf }
        }

        fn push_ctor(&mut self, tag: u8, objs: &[u64], scalars: &[u8]) -> u64 {
            let ptr = self.base + self.buf.len() as u64;
            let unpadded = 8 + objs.len() * 8 + scalars.len();
            let cs_sz = (unpadded + 7) & !7;
            self.buf.extend_from_slice(&0i32.to_le_bytes());
            self.buf.extend_from_slice(&(cs_sz as u16).to_le_bytes());
            self.buf.push(objs.len() as u8);
            self.buf.push(tag);
            for &o in objs {
                self.buf.extend_from_slice(&o.to_le_bytes());
            }
            self.buf.extend_from_slice(scalars);
            while self.buf.len() % 8 != 0 {
                self.buf.push(0);
            }
            ptr
        }

        fn push_array(&mut self, elems: &[u64]) -> u64 {
            let ptr = self.base + self.buf.len() as u64;
            self.buf.extend_from_slice(&0i32.to_le_bytes());
            self.buf.extend_from_slice(&0u16.to_le_bytes());
            self.buf.push(0);
            self.buf.push(LEAN_ARRAY_TAG);
            self.buf.extend_from_slice(&(elems.len() as u64).to_le_bytes());
            self.buf.extend_from_slice(&(elems.len() as u64).to_le_bytes());
            for &e in elems {
                self.buf.extend_from_slice(&e.to_le_bytes());
            }
            ptr
        }

        fn push_string(&mut self, s: &str) -> u64 {
            let ptr = self.base + self.buf.len() as u64;
            let bytes = s.as_bytes();
            let size = bytes.len() + 1;
            let char_len = s.chars().count();
            self.buf.extend_from_slice(&0i32.to_le_bytes());
            self.buf.extend_from_slice(&0u16.to_le_bytes());
            self.buf.push(0);
            self.buf.push(LEAN_STRING_TAG);
            self.buf.extend_from_slice(&(size as u64).to_le_bytes());
            self.buf.extend_from_slice(&(size as u64).to_le_bytes());
            self.buf.extend_from_slice(&(char_len as u64).to_le_bytes());
            self.buf.extend_from_slice(bytes);
            self.buf.push(0);
            while self.buf.len() % 8 != 0 {
                self.buf.push(0);
            }
            ptr
        }

        fn push_mpz(&mut self, limbs: &[u64]) -> u64 {
            let ptr = self.base + self.buf.len() as u64;
            let mp_d = ptr + 24;
            let cs_sz = 24 + limbs.len() * 8;
            self.buf.extend_from_slice(&0i32.to_le_bytes());
            self.buf.extend_from_slice(&(cs_sz as u16).to_le_bytes());
            self.buf.push(0);
            self.buf.push(LEAN_MPZ_TAG);
            self.buf.extend_from_slice(&(limbs.len() as i32).to_le_bytes());
            self.buf.extend_from_slice(&(limbs.len() as i32).to_le_bytes());
            self.buf.extend_from_slice(&mp_d.to_le_bytes());
            for &l in limbs {
                self.buf.extend_from_slice(&l.to_le_bytes());
            }
            ptr
        }

        fn set_root(&mut self, root: u64) {
            self.buf[88..96].copy_from_slice(&root.to_le_bytes());
        }
    }

    #[test]
    fn test_reject_truncated_buffer() {
        assert!(validate_olean_bytes(&[]).is_err());
        assert!(validate_olean_bytes(b"olean\x02\x014.35.0").is_err());
        assert!(validate_olean_bytes(&vec![0u8; 95]).is_err());
    }

    #[test]
    fn test_reject_corrupt_magic_and_flags() {
        let mut s = SynthOlean::new(0x1000_0000, "4.35.0");
        let empty_arr = s.push_array(&[]);
        let root = s.push_ctor(0, &[empty_arr, empty_arr, empty_arr, empty_arr, empty_arr], &[0]);
        s.set_root(root);

        let mut bad_magic = s.buf.clone();
        bad_magic[0] = b'X';
        assert!(parse_single_module_bytes(bad_magic).is_err());

        let mut bad_fmt_ver = s.buf.clone();
        bad_fmt_ver[5] = 9;
        assert!(parse_single_module_bytes(bad_fmt_ver).is_err());

        let mut bad_flags = s.buf.clone();
        bad_flags[6] = 0;
        assert!(parse_single_module_bytes(bad_flags).is_err());
    }

    #[test]
    fn test_reject_version_mismatch() {
        let mut s = SynthOlean::new(0x1000_0000, "4.11.0");
        let empty_arr = s.push_array(&[]);
        let root = s.push_ctor(0, &[empty_arr, empty_arr, empty_arr, empty_arr, empty_arr], &[0]);
        s.set_root(root);
        assert!(parse_single_module_bytes(s.buf).is_err());
    }

    #[test]
    fn test_reject_split_olean_version_mismatch() {
        let mut s1 = SynthOlean::new(0x1000_0000, "4.35.0");
        let empty1 = s1.push_array(&[]);
        let r1 = s1.push_ctor(0, &[empty1, empty1, empty1, empty1, empty1], &[1]);
        s1.set_root(r1);

        let mut s2 = SynthOlean::new(0x2000_0000, "4.34.0");
        let empty2 = s2.push_array(&[]);
        let r2 = s2.push_ctor(0, &[empty2, empty2, empty2, empty2, empty2], &[1]);
        s2.set_root(r2);

        let mut chain = RegionChain::new(CompactedRegion::from_bytes(s1.buf).unwrap());
        assert!(chain
            .push_dependent(CompactedRegion::from_bytes(s2.buf).unwrap())
            .is_err());
    }

    #[test]
    fn test_reject_bad_pointer_offset_and_misaligned() {
        let mut s = SynthOlean::new(0x1000_0000, "4.35.0");
        let empty = s.push_array(&[]);
        // Point imports array out of region bounds!
        let root = s.push_ctor(0, &[0x9999_0000, empty, empty, empty, empty], &[0]);
        s.set_root(root);
        assert!(parse_single_module_bytes(s.buf).is_err());

        // Misaligned root pointer
        let mut s2 = SynthOlean::new(0x1000_0000, "4.35.0");
        let e2 = s2.push_array(&[]);
        let r2 = s2.push_ctor(0, &[e2, e2, e2, e2, e2], &[0]);
        s2.set_root(r2 + 2);
        assert!(parse_single_module_bytes(s2.buf).is_err());
    }

    #[test]
    fn test_reject_cyclic_name_and_expr_pointers() {
        // 1. Cyclic Name pointer: Name.str(self, "A")
        let mut s = SynthOlean::new(0x1000_0000, "4.35.0");
        let seg_a = s.push_string("A");
        let name_ptr = s.base + s.buf.len() as u64;
        // Self-referential parent pointer!
        let _ = s.push_ctor(1, &[name_ptr, seg_a], &[0u8; 8]);
        let empty = s.push_array(&[]);
        let cnames = s.push_array(&[name_ptr]);
        let consts = s.push_array(&[name_ptr]);
        let root = s.push_ctor(0, &[empty, cnames, consts, empty, empty], &[0]);
        s.set_root(root);
        assert!(parse_single_module_bytes(s.buf).is_err());

        // 2. Cyclic Expr pointer: Expr.app(self, self) inside an Axiom type
        let mut s2 = SynthOlean::new(0x1000_0000, "4.35.0");
        let seg_ax = s2.push_string("Ax");
        let nm_ax = s2.push_ctor(1, &[1, seg_ax], &[0u8; 8]); // scalar 1 => Name.anonymous
        let expr_ptr = s2.base + s2.buf.len() as u64;
        let _ = s2.push_ctor(5, &[expr_ptr, expr_ptr], &[0u8; 8]); // self-loop Expr.app!
        let cval = s2.push_ctor(0, &[nm_ax, 1, expr_ptr], &[]); // scalar 1 => List.nil
        let ax_val = s2.push_ctor(0, &[cval], &[0]);
        let ci = s2.push_ctor(0, &[ax_val], &[]);
        let empty = s2.push_array(&[]);
        let cnames = s2.push_array(&[nm_ax]);
        let consts = s2.push_array(&[ci]);
        let root = s2.push_ctor(0, &[empty, cnames, consts, empty, empty], &[0]);
        s2.set_root(root);
        assert!(parse_single_module_bytes(s2.buf).is_err());
    }

    #[test]
    fn test_synthetic_valid_module_with_mpz_and_mdata() {
        let mut s = SynthOlean::new(0x2000_0000, "4.35.0");
        let seg_p = s.push_string("P");
        let nm_p = s.push_ctor(1, &[1, seg_p], &[0u8; 8]);
        // Expr.sort(Level.zero = scalar 1), wrapped in Expr.mdata(dummy, sort)
        let sort0 = s.push_ctor(3, &[1], &[0u8; 8]);
        let mdata = s.push_ctor(10, &[1, sort0], &[0u8; 8]);
        let cval = s.push_ctor(0, &[nm_p, 1, mdata], &[]);
        let ax_val = s.push_ctor(0, &[cval], &[0]);
        let ci = s.push_ctor(0, &[ax_val], &[]);
        // Also test MPZ 2^64 decoding directly!
        let mpz = s.push_mpz(&[0, 1]);
        let empty = s.push_array(&[]);
        let cnames = s.push_array(&[nm_p]);
        let consts = s.push_array(&[ci]);
        let root = s.push_ctor(0, &[empty, cnames, consts, empty, empty], &[0]);
        s.set_root(root);

        let chain = RegionChain::new(CompactedRegion::from_bytes(s.buf.clone()).unwrap());
        assert_eq!(
            chain.read_nat_decimal(mpz).unwrap(),
            "18446744073709551616"
        );

        let res = parse_single_module_bytes(s.buf).expect("valid synthetic module");
        assert_eq!(res.decls_exported, 1);
        assert_eq!(res.lean_version, "4.35.0");
        let json = res.canon_json.unwrap();
        assert!(json.contains("\"k\":\"axiom\""));
        assert!(json.contains("\"k\":\"sort\""));
    }

    #[test]
    fn test_dependent_96_byte_delta_root_in_parent_and_reject_oob() {
        let mut main = SynthOlean::new(0x1000_0000, "4.35.0");
        let empty = main.push_array(&[]);
        let root = main.push_ctor(0, &[empty, empty, empty, empty, empty], &[1]);
        main.set_root(root);

        // 96-byte dependent .olean.private with zero new objects pointing back to parent root.
        let mut delta_ok = SynthOlean::new(0x2000_0000, "4.35.0");
        delta_ok.set_root(root);
        let mut chain = RegionChain::new(CompactedRegion::from_bytes(main.buf.clone()).unwrap());
        chain
            .push_dependent(CompactedRegion::from_bytes_dependent(delta_ok.buf).unwrap())
            .expect("96-byte delta pointing into parent must succeed");
        assert_eq!(chain.active_root_ptr(), root);

        // 96-byte dependent .olean.private pointing outside ALL regions must fail!
        let mut delta_bad = SynthOlean::new(0x3000_0000, "4.35.0");
        delta_bad.set_root(0x9999_0000);
        assert!(chain
            .push_dependent(CompactedRegion::from_bytes_dependent(delta_bad.buf).unwrap())
            .is_err());
    }

    #[test]
    fn test_reject_cyclic_list_and_level_pointers() {
        // 1. Cyclic List in levelParams of Axiom
        let mut s = SynthOlean::new(0x1000_0000, "4.35.0");
        let seg_a = s.push_string("A");
        let nm_a = s.push_ctor(1, &[1, seg_a], &[0u8; 8]);
        let list_ptr = s.base + s.buf.len() as u64;
        let _ = s.push_ctor(1, &[nm_a, list_ptr], &[]); // cons(A, self)
        let sort0 = s.push_ctor(3, &[1], &[0u8; 8]);
        let cval = s.push_ctor(0, &[nm_a, list_ptr, sort0], &[]);
        let ax_val = s.push_ctor(0, &[cval], &[0]);
        let ci = s.push_ctor(0, &[ax_val], &[]);
        let empty = s.push_array(&[]);
        let cnames = s.push_array(&[nm_a]);
        let consts = s.push_array(&[ci]);
        let root = s.push_ctor(0, &[empty, cnames, consts, empty, empty], &[0]);
        s.set_root(root);
        assert!(parse_single_module_bytes(s.buf).is_err());

        // 2. Cyclic Level: Level.succ(self)
        let mut s2 = SynthOlean::new(0x1000_0000, "4.35.0");
        let seg_b = s2.push_string("B");
        let nm_b = s2.push_ctor(1, &[1, seg_b], &[0u8; 8]);
        let lvl_ptr = s2.base + s2.buf.len() as u64;
        let _ = s2.push_ctor(1, &[lvl_ptr], &[0u8; 8]); // Level.succ(self)
        let sort_cyc = s2.push_ctor(3, &[lvl_ptr], &[0u8; 8]);
        let cval2 = s2.push_ctor(0, &[nm_b, 1, sort_cyc], &[]);
        let ax_val2 = s2.push_ctor(0, &[cval2], &[0]);
        let ci2 = s2.push_ctor(0, &[ax_val2], &[]);
        let empty2 = s2.push_array(&[]);
        let cnames2 = s2.push_array(&[nm_b]);
        let consts2 = s2.push_array(&[ci2]);
        let root2 = s2.push_ctor(0, &[empty2, cnames2, consts2, empty2, empty2], &[0]);
        s2.set_root(root2);
        assert!(parse_single_module_bytes(s2.buf).is_err());
    }
}
