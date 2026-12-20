
//! Zero-copy `#![no_std]`, `#![forbid(unsafe_code)]`, zero-alloc validator and reader
//! for the frozen `lamb_lean_ir_v1` flat binary DAG IR (`.lkir`).

#[cfg(any(feature = "ir-tools", test))]
pub mod sha256;
#[cfg(any(feature = "ir-tools", test))]
pub mod writer;

#[cfg(any(feature = "ir-tools", test))]
pub use sha256::{sha256, sha256_hex, Sha256, Sha256Hex};
#[cfg(any(feature = "ir-tools", test))]
pub use writer::BufWriter;

/// Exact 8-byte ASCII magic header for `.lkir` v1 files.
pub const IR_MAGIC: [u8; 8] = *b"LKLIR001";
/// Frozen binary format version.
pub const IR_VERSION: u32 = 1;
/// Fixed header byte size.
pub const HEADER_SIZE: usize = 64;
/// Maximum allowed decimal digit count for `Expr::LitNat`.
pub const MAX_NAT_LIT_DIGITS: usize = 128;

const NAME_STRIDE: usize = 16;
const LEVEL_STRIDE: usize = 12;
const U32_STRIDE: usize = 4;
const EXPR_STRIDE: usize = 24;
const IND_CTOR_STRIDE: usize = 8;
const IND_TYPE_STRIDE: usize = 16;
const MUT_DEF_STRIDE: usize = 32;
const DECL_STRIDE: usize = 32;

/// Parsed 64-byte header of a `lamb_lean_ir_v1` binary file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IrHeader {
    pub version: u32,
    pub flags: u32,
    pub n_strings_bytes: u32,
    pub n_names: u32,
    pub n_levels: u32,
    pub n_level_lists: u32,
    pub n_name_lists: u32,
    pub n_exprs: u32,
    pub n_decls: u32,
    pub n_ind_types: u32,
    pub n_ind_ctors: u32,
    pub n_mut_defs: u32,
}

impl IrHeader {
    /// Compute exact expected total file byte length with checked arithmetic.
    pub fn total_bytes(&self) -> Result<usize, IrError> {
        let mut total = HEADER_SIZE;
        total = checked_add_mul(total, self.n_strings_bytes, 1)?;
        total = checked_add_mul(total, self.n_names, NAME_STRIDE)?;
        total = checked_add_mul(total, self.n_levels, LEVEL_STRIDE)?;
        total = checked_add_mul(total, self.n_level_lists, U32_STRIDE)?;
        total = checked_add_mul(total, self.n_name_lists, U32_STRIDE)?;
        total = checked_add_mul(total, self.n_exprs, EXPR_STRIDE)?;
        total = checked_add_mul(total, self.n_ind_ctors, IND_CTOR_STRIDE)?;
        total = checked_add_mul(total, self.n_ind_types, IND_TYPE_STRIDE)?;
        total = checked_add_mul(total, self.n_mut_defs, MUT_DEF_STRIDE)?;
        total = checked_add_mul(total, self.n_decls, DECL_STRIDE)?;
        Ok(total)
    }
}

/// Structural validation or serialization error for `lamb_lean_ir_v1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IrError {
    Truncated { expected: usize, actual: usize },
    TrailingBytes { expected: usize, actual: usize },
    BadMagic([u8; 8]),
    UnsupportedVersion(u32),
    NonZeroHeaderField { field: &'static str, value: u32 },
    EmptyTable(&'static str),
    SizeOverflow,
    ScratchTooSmall { needed: usize, provided: usize },
    InvalidTag { section: &'static str, idx: u32, tag: u32 },
    NonZeroPadding { section: &'static str, idx: u32 },
    InvalidAnon { idx: u32 },
    InvalidZeroLevel { idx: u32 },
    NonBackwardEdge { section: &'static str, idx: u32, child: u32 },
    IndexOutOfRange { section: &'static str, idx: u32, target: &'static str, value: u32, limit: u32 },
    AnonymousNameForbidden { section: &'static str, idx: u32 },
    SliceOutOfRange { section: &'static str, idx: u32, target: &'static str, start: u32, len: u32, limit: u32 },
    EmptyRangeForbidden { section: &'static str, idx: u32 },
    InvalidUtf8 { section: &'static str, idx: u32 },
    EmptyNameSegment { idx: u32 },
    NatLitOverflow { idx: u32, len: u32 },
    InvalidNatLit { idx: u32 },
    BvarOverflow { idx: u32 },
    InvalidEnumValue { section: &'static str, idx: u32, field: &'static str, value: u32 },
    DanglingBvar { section: &'static str, idx: u32, expr_idx: u32, loose_bvar_range: u32 },
    BufferTooSmall { needed: usize, available: usize },
}

#[cfg(feature = "fmt")]
impl core::fmt::Display for IrError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            IrError::Truncated { expected, actual } => {
                write!(f, "truncated IR: expected {} bytes, got {}", expected, actual)
            }
            IrError::TrailingBytes { expected, actual } => {
                write!(f, "trailing bytes in IR: expected {} bytes, got {}", expected, actual)
            }
            IrError::BadMagic(_) => write!(f, "bad IR magic header"),
            IrError::UnsupportedVersion(v) => write!(f, "unsupported IR version {}", v),
            IrError::NonZeroHeaderField { field, value } => {
                write!(f, "non-zero header field '{}' = {}", field, value)
            }
            IrError::EmptyTable(tbl) => write!(f, "table '{}' must have at least 1 entry", tbl),
            IrError::SizeOverflow => write!(f, "integer overflow computing IR section size"),
            IrError::ScratchTooSmall { needed, provided } => {
                write!(f, "scratch buffer too small: need {} u32s, got {}", needed, provided)
            }
            IrError::InvalidTag { section, idx, tag } => {
                write!(f, "invalid tag {} in {}[{}]", tag, section, idx)
            }
            IrError::NonZeroPadding { section, idx } => {
                write!(f, "non-zero padding/unused field in {}[{}]", section, idx)
            }
            IrError::InvalidAnon { idx } => write!(f, "invalid anon name placement at names[{}]", idx),
            IrError::InvalidZeroLevel { idx } => write!(f, "invalid zero level placement at levels[{}]", idx),
            IrError::NonBackwardEdge { section, idx, child } => {
                write!(f, "non-backward edge {}[{}] -> {}", section, idx, child)
            }
            IrError::IndexOutOfRange { section, idx, target, value, limit } => {
                write!(f, "index out of range in {}[{}]: {}={} >= {}", section, idx, target, value, limit)
            }
            IrError::AnonymousNameForbidden { section, idx } => {
                write!(f, "anonymous name (0) forbidden in {}[{}]", section, idx)
            }
            IrError::SliceOutOfRange { section, idx, target, start, len, limit } => {
                write!(
                    f,
                    "slice out of range in {}[{}]: {}[{}..+{}] > {}",
                    section, idx, target, start, len, limit
                )
            }
            IrError::EmptyRangeForbidden { section, idx } => {
                write!(f, "empty range forbidden in {}[{}]", section, idx)
            }
            IrError::InvalidUtf8 { section, idx } => {
                write!(f, "invalid UTF-8 string in {}[{}]", section, idx)
            }
            IrError::EmptyNameSegment { idx } => {
                write!(f, "empty Name::str segment at names[{}]", idx)
            }
            IrError::NatLitOverflow { idx, len } => {
                write!(f, "NatLitOverflow at exprs[{}]: {} digits > {}", idx, len, MAX_NAT_LIT_DIGITS)
            }
            IrError::InvalidNatLit { idx } => {
                write!(f, "invalid canonical base-10 nat literal at exprs[{}]", idx)
            }
            IrError::BvarOverflow { idx } => {
                write!(f, "bvar index u32::MAX overflow at exprs[{}]", idx)
            }
            IrError::InvalidEnumValue { section, idx, field, value } => {
                write!(f, "invalid {} value {} in {}[{}]", field, value, section, idx)
            }
            IrError::DanglingBvar { section, idx, expr_idx, loose_bvar_range } => {
                write!(
                    f,
                    "dangling bvar in {}[{}] referencing exprs[{}] (lbr={})",
                    section, idx, expr_idx, loose_bvar_range
                )
            }
            IrError::BufferTooSmall { needed, available } => {
                write!(f, "output buffer too small: need {} bytes, available {}", needed, available)
            }
        }
    }
}

/// Lean 4 binder info enum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum BinderInfo {
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

impl BinderInfo {
    pub const fn from_u32(v: u32) -> Option<Self> {
        match v {
            0 => Some(BinderInfo::Default),
            1 => Some(BinderInfo::Implicit),
            2 => Some(BinderInfo::StrictImplicit),
            3 => Some(BinderInfo::InstImplicit),
            _ => None,
        }
    }

    pub const fn as_u32(self) -> u32 {
        self as u32
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            BinderInfo::Default => "default",
            BinderInfo::Implicit => "implicit",
            BinderInfo::StrictImplicit => "strict_implicit",
            BinderInfo::InstImplicit => "inst_implicit",
        }
    }

    pub fn from_str_name(s: &str) -> Option<Self> {
        let b = s.as_bytes();
        if eq_bytes(b, b"default") {
            Some(BinderInfo::Default)
        } else if eq_bytes(b, b"implicit") {
            Some(BinderInfo::Implicit)
        } else if eq_bytes(b, b"strict_implicit") {
            Some(BinderInfo::StrictImplicit)
        } else if eq_bytes(b, b"inst_implicit") {
            Some(BinderInfo::InstImplicit)
        } else {
            None
        }
    }
}

/// Lean 4 reducibility hints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RedHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

impl RedHints {
    pub const fn kind_u32(self) -> u32 {
        match self {
            RedHints::Opaque => 0,
            RedHints::Abbrev => 1,
            RedHints::Regular(_) => 2,
        }
    }

    pub const fn height_u32(self) -> u32 {
        match self {
            RedHints::Opaque | RedHints::Abbrev => 0,
            RedHints::Regular(h) => h,
        }
    }

    pub const fn kind_str(self) -> &'static str {
        match self {
            RedHints::Opaque => "opaque",
            RedHints::Abbrev => "abbrev",
            RedHints::Regular(_) => "regular",
        }
    }

    pub const fn from_parts(kind: u32, height: u32) -> Option<Self> {
        match kind {
            0 if height == 0 => Some(RedHints::Opaque),
            1 if height == 0 => Some(RedHints::Abbrev),
            2 => Some(RedHints::Regular(height)),
            _ => None,
        }
    }

    pub fn from_str_parts(kind: &str, height: u32) -> Option<Self> {
        let b = kind.as_bytes();
        if eq_bytes(b, b"opaque") && height == 0 {
            Some(RedHints::Opaque)
        } else if eq_bytes(b, b"abbrev") && height == 0 {
            Some(RedHints::Abbrev)
        } else if eq_bytes(b, b"regular") {
            Some(RedHints::Regular(height))
        } else {
            None
        }
    }
}

/// Lean 4 definition safety level.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum DeclSafety {
    Safe = 0,
    Unsafe = 1,
    Partial = 2,
}

impl DeclSafety {
    pub const fn from_u32(v: u32) -> Option<Self> {
        match v {
            0 => Some(DeclSafety::Safe),
            1 => Some(DeclSafety::Unsafe),
            2 => Some(DeclSafety::Partial),
            _ => None,
        }
    }

    pub const fn as_u32(self) -> u32 {
        self as u32
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            DeclSafety::Safe => "safe",
            DeclSafety::Unsafe => "unsafe",
            DeclSafety::Partial => "partial",
        }
    }

    pub fn from_str_name(s: &str) -> Option<Self> {
        let b = s.as_bytes();
        if eq_bytes(b, b"safe") {
            Some(DeclSafety::Safe)
        } else if eq_bytes(b, b"unsafe") {
            Some(DeclSafety::Unsafe)
        } else if eq_bytes(b, b"partial") {
            Some(DeclSafety::Partial)
        } else {
            None
        }
    }
}

/// Zero-copy view of a `Name` entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameRef<'a> {
    Anon,
    Str { parent: u32, seg: &'a str },
    Num { parent: u32, num: u64 },
}

/// Zero-copy view of a universe `Level` entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LevelRef {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Zero-copy view of an `Expr` entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprRef<'a> {
    BVar(u32),
    Sort(u32),
    Const { name: u32, levels_start: u32, levels_len: u32 },
    App { fn_expr: u32, arg_expr: u32 },
    Lam { name: u32, bi: BinderInfo, ty: u32, body: u32 },
    Forall { name: u32, bi: BinderInfo, ty: u32, body: u32 },
    Let { name: u32, non_dep: bool, ty: u32, val: u32, body: u32 },
    LitNat(&'a str),
    LitStr(&'a str),
    Proj { type_name: u32, field_idx: u32, struct_expr: u32 },
}

/// Zero-copy view of an inductive constructor entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndCtorRef {
    pub name: u32,
    pub ty: u32,
}

/// Zero-copy view of an inductive type entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndTypeRef {
    pub name: u32,
    pub ty: u32,
    pub ctor_start: u32,
    pub ctor_len: u32,
}

/// Zero-copy view of a mutual definition item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MutDefRef {
    pub name: u32,
    pub lparams_start: u32,
    pub lparams_len: u32,
    pub ty: u32,
    pub val: u32,
    pub hints: RedHints,
    pub safety: DeclSafety,
}

/// Zero-copy view of a top-level declaration entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclRef {
    Axiom {
        name: u32,
        lparams_start: u32,
        lparams_len: u32,
        ty: u32,
        is_unsafe: bool,
    },
    Def {
        name: u32,
        lparams_start: u32,
        lparams_len: u32,
        ty: u32,
        val: u32,
        hints: RedHints,
        safety: DeclSafety,
    },
    Thm {
        name: u32,
        lparams_start: u32,
        lparams_len: u32,
        ty: u32,
        val: u32,
    },
    Opaque {
        name: u32,
        lparams_start: u32,
        lparams_len: u32,
        ty: u32,
        val: u32,
        is_unsafe: bool,
    },
    Quot,
    Induct {
        lparams_start: u32,
        lparams_len: u32,
        num_params: u32,
        ind_type_start: u32,
        ind_type_len: u32,
        is_unsafe: bool,
    },
    MutualDef {
        mut_def_start: u32,
        mut_def_len: u32,
    },
}

/// Zero-copy iterator over a slice of little-endian `u32` entries in `level_lists` or `name_lists`.
#[derive(Clone, Copy)]
pub struct U32ListIter<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> U32ListIter<'a> {
    pub fn len(&self) -> usize {
        (self.bytes.len() - self.pos) / 4
    }

    pub fn is_empty(&self) -> bool {
        self.pos >= self.bytes.len()
    }
}

impl<'a> Iterator for U32ListIter<'a> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        let v = read_u32_opt(self.bytes, self.pos)?;
        self.pos += 4;
        Some(v)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.len();
        (n, Some(n))
    }
}

impl<'a> ExactSizeIterator for U32ListIter<'a> {}

/// Validated zero-copy view over a `lamb_lean_ir_v1` binary buffer.
#[derive(Clone, Copy)]
pub struct IrView<'a> {
    raw: &'a [u8],
    header: IrHeader,
    strings: &'a [u8],
    names: &'a [u8],
    levels: &'a [u8],
    level_lists: &'a [u8],
    name_lists: &'a [u8],
    exprs: &'a [u8],
    ind_ctors: &'a [u8],
    ind_types: &'a [u8],
    mut_defs: &'a [u8],
    decls: &'a [u8],
}

/// Validate canonical base-10 nat literal bytes (`"0"` or `[1-9][0-9]*`, length `1..=128`).
pub fn validate_nat_lit_bytes(slice: &[u8], expr_idx: u32) -> Result<(), IrError> {
    if slice.is_empty() {
        return Err(IrError::InvalidNatLit { idx: expr_idx });
    }
    if slice.len() > MAX_NAT_LIT_DIGITS {
        return Err(IrError::NatLitOverflow {
            idx: expr_idx,
            len: slice.len() as u32,
        });
    }
    if slice.len() > 1 && slice[0] == b'0' {
        return Err(IrError::InvalidNatLit { idx: expr_idx });
    }
    let mut i = 0;
    while i < slice.len() {
        let b = slice[i];
        if !b.is_ascii_digit() {
            return Err(IrError::InvalidNatLit { idx: expr_idx });
        }
        i += 1;
    }
    Ok(())
}

impl<'a> IrView<'a> {
    /// Parse and validate ONLY the 64-byte header (useful to size the `scratch` buffer before calling `validate`).
    pub fn parse_header(bytes: &[u8]) -> Result<IrHeader, IrError> {
        let Some(hdr_b) = read_bytes_ref::<HEADER_SIZE>(bytes, 0) else {
            return Err(IrError::Truncated {
                expected: HEADER_SIZE,
                actual: bytes.len(),
            });
        };
        let magic = [
            hdr_b[0], hdr_b[1], hdr_b[2], hdr_b[3], hdr_b[4], hdr_b[5], hdr_b[6], hdr_b[7],
        ];
        if !eq_bytes(&magic, &IR_MAGIC) {
            return Err(IrError::BadMagic(magic));
        }
        let version = u32::from_le_bytes([hdr_b[8], hdr_b[9], hdr_b[10], hdr_b[11]]);
        if version != IR_VERSION {
            return Err(IrError::UnsupportedVersion(version));
        }
        let flags = u32::from_le_bytes([hdr_b[12], hdr_b[13], hdr_b[14], hdr_b[15]]);
        if flags != 0 {
            return Err(IrError::NonZeroHeaderField {
                field: "flags",
                value: flags,
            });
        }
        let n_strings_bytes = u32::from_le_bytes([hdr_b[16], hdr_b[17], hdr_b[18], hdr_b[19]]);
        let n_names = u32::from_le_bytes([hdr_b[20], hdr_b[21], hdr_b[22], hdr_b[23]]);
        let n_levels = u32::from_le_bytes([hdr_b[24], hdr_b[25], hdr_b[26], hdr_b[27]]);
        let n_level_lists = u32::from_le_bytes([hdr_b[28], hdr_b[29], hdr_b[30], hdr_b[31]]);
        let n_name_lists = u32::from_le_bytes([hdr_b[32], hdr_b[33], hdr_b[34], hdr_b[35]]);
        let n_exprs = u32::from_le_bytes([hdr_b[36], hdr_b[37], hdr_b[38], hdr_b[39]]);
        let n_decls = u32::from_le_bytes([hdr_b[40], hdr_b[41], hdr_b[42], hdr_b[43]]);
        let n_ind_types = u32::from_le_bytes([hdr_b[44], hdr_b[45], hdr_b[46], hdr_b[47]]);
        let n_ind_ctors = u32::from_le_bytes([hdr_b[48], hdr_b[49], hdr_b[50], hdr_b[51]]);
        let n_mut_defs = u32::from_le_bytes([hdr_b[52], hdr_b[53], hdr_b[54], hdr_b[55]]);
        let reserved0 = u32::from_le_bytes([hdr_b[56], hdr_b[57], hdr_b[58], hdr_b[59]]);
        let reserved1 = u32::from_le_bytes([hdr_b[60], hdr_b[61], hdr_b[62], hdr_b[63]]);
        if reserved0 != 0 {
            return Err(IrError::NonZeroHeaderField {
                field: "reserved0",
                value: reserved0,
            });
        }
        if reserved1 != 0 {
            return Err(IrError::NonZeroHeaderField {
                field: "reserved1",
                value: reserved1,
            });
        }
        if n_names == 0 {
            return Err(IrError::EmptyTable("names"));
        }
        if n_levels == 0 {
            return Err(IrError::EmptyTable("levels"));
        }

        let header = IrHeader {
            version,
            flags,
            n_strings_bytes,
            n_names,
            n_levels,
            n_level_lists,
            n_name_lists,
            n_exprs,
            n_decls,
            n_ind_types,
            n_ind_ctors,
            n_mut_defs,
        };
        let _ = header.total_bytes()?;
        Ok(header)
    }

    /// Perform complete O(N) structural, DAG, UTF-8, Nat-literal, and closedness validation.
    ///
    /// `scratch` MUST have length `>= header.n_exprs as usize`; on return, `scratch[0..n_exprs]`
    /// contains each expression's exact `loose_bvar_range`.
    pub fn validate(bytes: &'a [u8], scratch: &mut [u32]) -> Result<IrView<'a>, IrError> {
        let header = Self::parse_header(bytes)?;
        let expected_total = header.total_bytes()?;
        if bytes.len() < expected_total {
            return Err(IrError::Truncated {
                expected: expected_total,
                actual: bytes.len(),
            });
        }
        if bytes.len() > expected_total {
            return Err(IrError::TrailingBytes {
                expected: expected_total,
                actual: bytes.len(),
            });
        }

        let mut cursor = HEADER_SIZE;
        let strings = take_section(bytes, &mut cursor, header.n_strings_bytes, 1)?;
        let names = take_section(bytes, &mut cursor, header.n_names, NAME_STRIDE)?;
        let levels = take_section(bytes, &mut cursor, header.n_levels, LEVEL_STRIDE)?;
        let level_lists = take_section(bytes, &mut cursor, header.n_level_lists, U32_STRIDE)?;
        let name_lists = take_section(bytes, &mut cursor, header.n_name_lists, U32_STRIDE)?;
        let exprs = take_section(bytes, &mut cursor, header.n_exprs, EXPR_STRIDE)?;
        let ind_ctors = take_section(bytes, &mut cursor, header.n_ind_ctors, IND_CTOR_STRIDE)?;
        let ind_types = take_section(bytes, &mut cursor, header.n_ind_types, IND_TYPE_STRIDE)?;
        let mut_defs = take_section(bytes, &mut cursor, header.n_mut_defs, MUT_DEF_STRIDE)?;
        let decls = take_section(bytes, &mut cursor, header.n_decls, DECL_STRIDE)?;

        let needed = header.n_exprs as usize;
        if scratch.len() < needed {
            return Err(IrError::ScratchTooSmall {
                needed,
                provided: scratch.len(),
            });
        }

        // 1. Validate names
        let mut idx: u32 = 0;
        while idx < header.n_names {
            let [tag, a, b, c] = read_u32_arr4(names, (idx as usize) * NAME_STRIDE)
                .ok_or(IrError::SizeOverflow)?;
            if idx == 0 {
                if tag != 0 {
                    return Err(IrError::InvalidAnon { idx: 0 });
                }
                if a != 0 || b != 0 || c != 0 {
                    return Err(IrError::NonZeroPadding {
                        section: "names",
                        idx: 0,
                    });
                }
            } else {
                match tag {
                    0 => return Err(IrError::InvalidAnon { idx }),
                    1 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge {
                                section: "names",
                                idx,
                                child: a,
                            });
                        }
                        if c == 0 {
                            return Err(IrError::EmptyNameSegment { idx });
                        }
                        let sbytes = checked_str_slice(
                            strings,
                            b,
                            c,
                            header.n_strings_bytes,
                            "names",
                            idx,
                        )?;
                        if core::str::from_utf8(sbytes).is_err() {
                            return Err(IrError::InvalidUtf8 {
                                section: "names",
                                idx,
                            });
                        }
                    }
                    2 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge {
                                section: "names",
                                idx,
                                child: a,
                            });
                        }
                    }
                    _ => {
                        return Err(IrError::InvalidTag {
                            section: "names",
                            idx,
                            tag,
                        });
                    }
                }
            }
            idx += 1;
        }

        // 2. Validate levels
        idx = 0;
        while idx < header.n_levels {
            let [tag, a, b] = read_u32_arr3(levels, (idx as usize) * LEVEL_STRIDE)
                .ok_or(IrError::SizeOverflow)?;
            if idx == 0 {
                if tag != 0 {
                    return Err(IrError::InvalidZeroLevel { idx: 0 });
                }
                if a != 0 || b != 0 {
                    return Err(IrError::NonZeroPadding {
                        section: "levels",
                        idx: 0,
                    });
                }
            } else {
                match tag {
                    0 => return Err(IrError::InvalidZeroLevel { idx }),
                    1 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge {
                                section: "levels",
                                idx,
                                child: a,
                            });
                        }
                        if b != 0 {
                            return Err(IrError::NonZeroPadding {
                                section: "levels",
                                idx,
                            });
                        }
                    }
                    2 | 3 => {
                        if a >= idx {
                            return Err(IrError::NonBackwardEdge {
                                section: "levels",
                                idx,
                                child: a,
                            });
                        }
                        if b >= idx {
                            return Err(IrError::NonBackwardEdge {
                                section: "levels",
                                idx,
                                child: b,
                            });
                        }
                    }
                    4 => {
                        check_nonzero_name(a, header.n_names, "levels", idx)?;
                        if b != 0 {
                            return Err(IrError::NonZeroPadding {
                                section: "levels",
                                idx,
                            });
                        }
                    }
                    _ => {
                        return Err(IrError::InvalidTag {
                            section: "levels",
                            idx,
                            tag,
                        });
                    }
                }
            }
            idx += 1;
        }

        // 3. Validate level_lists
        idx = 0;
        while idx < header.n_level_lists {
            let v = read_u32_opt(level_lists, (idx as usize) * U32_STRIDE)
                .ok_or(IrError::SizeOverflow)?;
            if v >= header.n_levels {
                return Err(IrError::IndexOutOfRange {
                    section: "level_lists",
                    idx,
                    target: "levels",
                    value: v,
                    limit: header.n_levels,
                });
            }
            idx += 1;
        }

        // 4. Validate name_lists
        idx = 0;
        while idx < header.n_name_lists {
            let v = read_u32_opt(name_lists, (idx as usize) * U32_STRIDE)
                .ok_or(IrError::SizeOverflow)?;
            check_nonzero_name(v, header.n_names, "name_lists", idx)?;
            idx += 1;
        }

        // 5. Validate exprs and compute bottom-up loose_bvar_range in scratch[0..n_exprs]
        idx = 0;
        while idx < header.n_exprs {
            let [tag, flags, a, b, c, d] = read_u32_arr6(exprs, (idx as usize) * EXPR_STRIDE)
                .ok_or(IrError::SizeOverflow)?;

            let lbr: u32 = match tag {
                // bvar
                0 => {
                    if flags != 0 || b != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a == u32::MAX {
                        return Err(IrError::BvarOverflow { idx });
                    }
                    a + 1
                }
                // sort
                1 => {
                    if flags != 0 || b != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a >= header.n_levels {
                        return Err(IrError::IndexOutOfRange {
                            section: "exprs",
                            idx,
                            target: "levels",
                            value: a,
                            limit: header.n_levels,
                        });
                    }
                    0
                }
                // const
                2 => {
                    if flags != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    check_nonzero_name(a, header.n_names, "exprs", idx)?;
                    check_slice_range(b, c, header.n_level_lists, "exprs", idx, "level_lists")?;
                    0
                }
                // app
                3 => {
                    if flags != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: a });
                    }
                    if b >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: b });
                    }
                    let la = *scratch.get(a as usize).ok_or(IrError::SizeOverflow)?;
                    let lb = *scratch.get(b as usize).ok_or(IrError::SizeOverflow)?;
                    max_u32(la, lb)
                }
                // lam / forall
                4 | 5 => {
                    if flags > 3 {
                        return Err(IrError::InvalidEnumValue {
                            section: "exprs",
                            idx,
                            field: "binder_info",
                            value: flags,
                        });
                    }
                    if d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    if a >= header.n_names {
                        return Err(IrError::IndexOutOfRange {
                            section: "exprs",
                            idx,
                            target: "names",
                            value: a,
                            limit: header.n_names,
                        });
                    }
                    if b >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: b });
                    }
                    if c >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: c });
                    }
                    let lb = *scratch.get(b as usize).ok_or(IrError::SizeOverflow)?;
                    let lc = *scratch.get(c as usize).ok_or(IrError::SizeOverflow)?;
                    max_u32(lb, lc.saturating_sub(1))
                }
                // let
                6 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "exprs",
                            idx,
                            field: "non_dep",
                            value: flags,
                        });
                    }
                    if a >= header.n_names {
                        return Err(IrError::IndexOutOfRange {
                            section: "exprs",
                            idx,
                            target: "names",
                            value: a,
                            limit: header.n_names,
                        });
                    }
                    if b >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: b });
                    }
                    if c >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: c });
                    }
                    if d >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: d });
                    }
                    let lb = *scratch.get(b as usize).ok_or(IrError::SizeOverflow)?;
                    let lc = *scratch.get(c as usize).ok_or(IrError::SizeOverflow)?;
                    let ld = *scratch.get(d as usize).ok_or(IrError::SizeOverflow)?;
                    max_u32(max_u32(lb, lc), ld.saturating_sub(1))
                }
                // lit_nat
                7 => {
                    if flags != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    let sbytes = checked_str_slice(
                        strings,
                        a,
                        b,
                        header.n_strings_bytes,
                        "exprs",
                        idx,
                    )?;
                    validate_nat_lit_bytes(sbytes, idx)?;
                    0
                }
                // lit_str
                8 => {
                    if flags != 0 || c != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    let sbytes = checked_str_slice(
                        strings,
                        a,
                        b,
                        header.n_strings_bytes,
                        "exprs",
                        idx,
                    )?;
                    if core::str::from_utf8(sbytes).is_err() {
                        return Err(IrError::InvalidUtf8 {
                            section: "exprs",
                            idx,
                        });
                    }
                    0
                }
                // proj
                9 => {
                    if flags != 0 || d != 0 {
                        return Err(IrError::NonZeroPadding { section: "exprs", idx });
                    }
                    check_nonzero_name(a, header.n_names, "exprs", idx)?;
                    if c >= idx {
                        return Err(IrError::NonBackwardEdge { section: "exprs", idx, child: c });
                    }
                    *scratch.get(c as usize).ok_or(IrError::SizeOverflow)?
                }
                _ => {
                    return Err(IrError::InvalidTag {
                        section: "exprs",
                        idx,
                        tag,
                    });
                }
            };
            let slot = scratch.get_mut(idx as usize).ok_or(IrError::SizeOverflow)?;
            *slot = lbr;
            idx += 1;
        }

        // 6. Validate ind_ctors
        idx = 0;
        while idx < header.n_ind_ctors {
            let [ctor_name, ctor_ty] = read_u32_arr2(ind_ctors, (idx as usize) * IND_CTOR_STRIDE)
                .ok_or(IrError::SizeOverflow)?;
            check_nonzero_name(ctor_name, header.n_names, "ind_ctors", idx)?;
            check_closed_expr(ctor_ty, header.n_exprs, scratch, "ind_ctors", idx)?;
            idx += 1;
        }

        // 7. Validate ind_types
        idx = 0;
        while idx < header.n_ind_types {
            let [name, ty, ctor_start, ctor_len] =
                read_u32_arr4(ind_types, (idx as usize) * IND_TYPE_STRIDE)
                    .ok_or(IrError::SizeOverflow)?;
            check_nonzero_name(name, header.n_names, "ind_types", idx)?;
            check_closed_expr(ty, header.n_exprs, scratch, "ind_types", idx)?;
            check_slice_range(
                ctor_start,
                ctor_len,
                header.n_ind_ctors,
                "ind_types",
                idx,
                "ind_ctors",
            )?;
            idx += 1;
        }

        // 8. Validate mut_defs
        idx = 0;
        while idx < header.n_mut_defs {
            let [name, lp_start, lp_len, ty, val, hint_kind, hint_height, safety] =
                read_u32_arr8(mut_defs, (idx as usize) * MUT_DEF_STRIDE)
                    .ok_or(IrError::SizeOverflow)?;

            check_nonzero_name(name, header.n_names, "mut_defs", idx)?;
            check_slice_range(lp_start, lp_len, header.n_name_lists, "mut_defs", idx, "name_lists")?;
            check_closed_expr(ty, header.n_exprs, scratch, "mut_defs", idx)?;
            check_closed_expr(val, header.n_exprs, scratch, "mut_defs", idx)?;
            if hint_kind > 2 {
                return Err(IrError::InvalidEnumValue {
                    section: "mut_defs",
                    idx,
                    field: "hint_kind",
                    value: hint_kind,
                });
            }
            if hint_kind != 2 && hint_height != 0 {
                return Err(IrError::NonZeroPadding {
                    section: "mut_defs",
                    idx,
                });
            }
            if safety > 2 {
                return Err(IrError::InvalidEnumValue {
                    section: "mut_defs",
                    idx,
                    field: "safety",
                    value: safety,
                });
            }
            idx += 1;
        }

        // 9. Validate decls
        idx = 0;
        while idx < header.n_decls {
            let [tag, flags, a, b, c, d, e, f] =
                read_u32_arr8(decls, (idx as usize) * DECL_STRIDE).ok_or(IrError::SizeOverflow)?;

            match tag {
                // axiom
                0 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "is_unsafe",
                            value: flags,
                        });
                    }
                    if e != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nonzero_name(a, header.n_names, "decls", idx)?;
                    check_slice_range(b, c, header.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed_expr(d, header.n_exprs, scratch, "decls", idx)?;
                }
                // def
                1 => {
                    if (flags >> 16) != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    let safety = flags & 0xff;
                    let hint_kind = (flags >> 8) & 0xff;
                    if safety > 2 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "safety",
                            value: safety,
                        });
                    }
                    if hint_kind > 2 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "hint_kind",
                            value: hint_kind,
                        });
                    }
                    if hint_kind != 2 && f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nonzero_name(a, header.n_names, "decls", idx)?;
                    check_slice_range(b, c, header.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed_expr(d, header.n_exprs, scratch, "decls", idx)?;
                    check_closed_expr(e, header.n_exprs, scratch, "decls", idx)?;
                }
                // thm
                2 => {
                    if flags != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nonzero_name(a, header.n_names, "decls", idx)?;
                    check_slice_range(b, c, header.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed_expr(d, header.n_exprs, scratch, "decls", idx)?;
                    check_closed_expr(e, header.n_exprs, scratch, "decls", idx)?;
                }
                // opaque
                3 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "is_unsafe",
                            value: flags,
                        });
                    }
                    if f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_nonzero_name(a, header.n_names, "decls", idx)?;
                    check_slice_range(b, c, header.n_name_lists, "decls", idx, "name_lists")?;
                    check_closed_expr(d, header.n_exprs, scratch, "decls", idx)?;
                    check_closed_expr(e, header.n_exprs, scratch, "decls", idx)?;
                }
                // quot
                4 => {
                    if flags != 0 || a != 0 || b != 0 || c != 0 || d != 0 || e != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                }
                // induct
                5 => {
                    if flags > 1 {
                        return Err(IrError::InvalidEnumValue {
                            section: "decls",
                            idx,
                            field: "is_unsafe",
                            value: flags,
                        });
                    }
                    if f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    check_slice_range(a, b, header.n_name_lists, "decls", idx, "name_lists")?;
                    if e == 0 {
                        return Err(IrError::EmptyRangeForbidden { section: "decls", idx });
                    }
                    check_slice_range(d, e, header.n_ind_types, "decls", idx, "ind_types")?;
                }
                // mutual_def
                6 => {
                    if flags != 0 || c != 0 || d != 0 || e != 0 || f != 0 {
                        return Err(IrError::NonZeroPadding { section: "decls", idx });
                    }
                    if b == 0 {
                        return Err(IrError::EmptyRangeForbidden { section: "decls", idx });
                    }
                    check_slice_range(a, b, header.n_mut_defs, "decls", idx, "mut_defs")?;
                }
                _ => {
                    return Err(IrError::InvalidTag {
                        section: "decls",
                        idx,
                        tag,
                    });
                }
            }
            idx += 1;
        }

        Ok(IrView {
            raw: bytes,
            header,
            strings,
            names,
            levels,
            level_lists,
            name_lists,
            exprs,
            ind_ctors,
            ind_types,
            mut_defs,
            decls,
        })
    }

    pub fn raw_bytes(&self) -> &'a [u8] {
        self.raw
    }

    pub fn header(&self) -> &IrHeader {
        &self.header
    }

    pub fn n_names(&self) -> u32 {
        self.header.n_names
    }

    pub fn n_levels(&self) -> u32 {
        self.header.n_levels
    }

    pub fn n_level_lists(&self) -> u32 {
        self.header.n_level_lists
    }

    pub fn n_name_lists(&self) -> u32 {
        self.header.n_name_lists
    }

    pub fn n_exprs(&self) -> u32 {
        self.header.n_exprs
    }

    pub fn n_ind_ctors(&self) -> u32 {
        self.header.n_ind_ctors
    }

    pub fn n_ind_types(&self) -> u32 {
        self.header.n_ind_types
    }

    pub fn n_mut_defs(&self) -> u32 {
        self.header.n_mut_defs
    }

    pub fn n_decls(&self) -> u32 {
        self.header.n_decls
    }

    pub fn name(&self, idx: u32) -> Option<NameRef<'a>> {
        if idx >= self.header.n_names {
            return None;
        }
        let [tag, a, b, c] = read_u32_arr4(self.names, (idx as usize) * NAME_STRIDE)?;
        match tag {
            0 => Some(NameRef::Anon),
            1 => {
                let start = b as usize;
                let end = start.checked_add(c as usize)?;
                let seg = core::str::from_utf8(self.strings.get(start..end)?).ok()?;
                Some(NameRef::Str { parent: a, seg })
            }
            2 => {
                let num = ((c as u64) << 32) | (b as u64);
                Some(NameRef::Num { parent: a, num })
            }
            _ => None,
        }
    }

    pub fn level(&self, idx: u32) -> Option<LevelRef> {
        if idx >= self.header.n_levels {
            return None;
        }
        let [tag, a, b] = read_u32_arr3(self.levels, (idx as usize) * LEVEL_STRIDE)?;
        match tag {
            0 => Some(LevelRef::Zero),
            1 => Some(LevelRef::Succ(a)),
            2 => Some(LevelRef::Max(a, b)),
            3 => Some(LevelRef::IMax(a, b)),
            4 => Some(LevelRef::Param(a)),
            _ => None,
        }
    }

    pub fn level_list_at(&self, pos: u32) -> Option<u32> {
        if pos >= self.header.n_level_lists {
            return None;
        }
        read_u32_opt(self.level_lists, (pos as usize) * U32_STRIDE)
    }

    pub fn level_list_iter(&self, start: u32, len: u32) -> U32ListIter<'a> {
        let s = (start as usize).saturating_mul(U32_STRIDE);
        let e = s.saturating_add((len as usize).saturating_mul(U32_STRIDE));
        match self.level_lists.get(s..e) {
            Some(bytes) => U32ListIter { bytes, pos: 0 },
            None => U32ListIter { bytes: &[], pos: 0 },
        }
    }

    pub fn name_list_at(&self, pos: u32) -> Option<u32> {
        if pos >= self.header.n_name_lists {
            return None;
        }
        read_u32_opt(self.name_lists, (pos as usize) * U32_STRIDE)
    }

    pub fn name_list_iter(&self, start: u32, len: u32) -> U32ListIter<'a> {
        let s = (start as usize).saturating_mul(U32_STRIDE);
        let e = s.saturating_add((len as usize).saturating_mul(U32_STRIDE));
        match self.name_lists.get(s..e) {
            Some(bytes) => U32ListIter { bytes, pos: 0 },
            None => U32ListIter { bytes: &[], pos: 0 },
        }
    }

    pub fn expr(&self, idx: u32) -> Option<ExprRef<'a>> {
        if idx >= self.header.n_exprs {
            return None;
        }
        let [tag, flags, a, b, c, d] = read_u32_arr6(self.exprs, (idx as usize) * EXPR_STRIDE)?;
        match tag {
            0 => Some(ExprRef::BVar(a)),
            1 => Some(ExprRef::Sort(a)),
            2 => Some(ExprRef::Const {
                name: a,
                levels_start: b,
                levels_len: c,
            }),
            3 => Some(ExprRef::App {
                fn_expr: a,
                arg_expr: b,
            }),
            4 => Some(ExprRef::Lam {
                name: a,
                bi: BinderInfo::from_u32(flags)?,
                ty: b,
                body: c,
            }),
            5 => Some(ExprRef::Forall {
                name: a,
                bi: BinderInfo::from_u32(flags)?,
                ty: b,
                body: c,
            }),
            6 => Some(ExprRef::Let {
                name: a,
                non_dep: flags != 0,
                ty: b,
                val: c,
                body: d,
            }),
            7 => {
                let start = a as usize;
                let end = start.checked_add(b as usize)?;
                let s = core::str::from_utf8(self.strings.get(start..end)?).ok()?;
                Some(ExprRef::LitNat(s))
            }
            8 => {
                let start = a as usize;
                let end = start.checked_add(b as usize)?;
                let s = core::str::from_utf8(self.strings.get(start..end)?).ok()?;
                Some(ExprRef::LitStr(s))
            }
            9 => Some(ExprRef::Proj {
                type_name: a,
                field_idx: b,
                struct_expr: c,
            }),
            _ => None,
        }
    }

    pub fn ind_ctor(&self, idx: u32) -> Option<IndCtorRef> {
        if idx >= self.header.n_ind_ctors {
            return None;
        }
        let [name, ty] = read_u32_arr2(self.ind_ctors, (idx as usize) * IND_CTOR_STRIDE)?;
        Some(IndCtorRef { name, ty })
    }

    pub fn ind_type(&self, idx: u32) -> Option<IndTypeRef> {
        if idx >= self.header.n_ind_types {
            return None;
        }
        let [name, ty, ctor_start, ctor_len] =
            read_u32_arr4(self.ind_types, (idx as usize) * IND_TYPE_STRIDE)?;
        Some(IndTypeRef {
            name,
            ty,
            ctor_start,
            ctor_len,
        })
    }

    pub fn mut_def(&self, idx: u32) -> Option<MutDefRef> {
        if idx >= self.header.n_mut_defs {
            return None;
        }
        let [name, lparams_start, lparams_len, ty, val, hint_kind, hint_height, safety_raw] =
            read_u32_arr8(self.mut_defs, (idx as usize) * MUT_DEF_STRIDE)?;
        Some(MutDefRef {
            name,
            lparams_start,
            lparams_len,
            ty,
            val,
            hints: RedHints::from_parts(hint_kind, hint_height)?,
            safety: DeclSafety::from_u32(safety_raw)?,
        })
    }

    pub fn decl(&self, idx: u32) -> Option<DeclRef> {
        if idx >= self.header.n_decls {
            return None;
        }
        let [tag, flags, a, b, c, d, e, f] =
            read_u32_arr8(self.decls, (idx as usize) * DECL_STRIDE)?;
        match tag {
            0 => Some(DeclRef::Axiom {
                name: a,
                lparams_start: b,
                lparams_len: c,
                ty: d,
                is_unsafe: flags != 0,
            }),
            1 => {
                let safety = DeclSafety::from_u32(flags & 0xff)?;
                let hints = RedHints::from_parts((flags >> 8) & 0xff, f)?;
                Some(DeclRef::Def {
                    name: a,
                    lparams_start: b,
                    lparams_len: c,
                    ty: d,
                    val: e,
                    hints,
                    safety,
                })
            }
            2 => Some(DeclRef::Thm {
                name: a,
                lparams_start: b,
                lparams_len: c,
                ty: d,
                val: e,
            }),
            3 => Some(DeclRef::Opaque {
                name: a,
                lparams_start: b,
                lparams_len: c,
                ty: d,
                val: e,
                is_unsafe: flags != 0,
            }),
            4 => Some(DeclRef::Quot),
            5 => Some(DeclRef::Induct {
                lparams_start: a,
                lparams_len: b,
                num_params: c,
                ind_type_start: d,
                ind_type_len: e,
                is_unsafe: flags != 0,
            }),
            6 => Some(DeclRef::MutualDef {
                mut_def_start: a,
                mut_def_len: b,
            }),
            _ => None,
        }
    }

    /// Structural equality on two `Name` indices (even in non-canonical deduplicated IRs).
    /// Zero recursion, guaranteed O(depth) termination via backward edges.
    pub fn name_eq(&self, mut a: u32, mut b: u32) -> bool {
        if a >= self.header.n_names || b >= self.header.n_names {
            return false;
        }
        loop {
            if a == b {
                return true;
            }
            match (self.name(a), self.name(b)) {
                (Some(NameRef::Anon), Some(NameRef::Anon)) => return true,
                (
                    Some(NameRef::Str { parent: pa, seg: sa }),
                    Some(NameRef::Str { parent: pb, seg: sb }),
                ) if eq_bytes(sa.as_bytes(), sb.as_bytes()) => {
                    a = pa;
                    b = pb;
                }
                (
                    Some(NameRef::Num { parent: pa, num: na }),
                    Some(NameRef::Num { parent: pb, num: nb }),
                ) if na == nb => {
                    a = pa;
                    b = pb;
                }
                _ => return false,
            }
        }
    }

    /// Check whether `names[idx]` matches a hierarchical string path like `&["Quot", "mk"]` or `&["sorryAx"]`.
    pub fn name_matches_path(&self, mut idx: u32, path: &[&str]) -> bool {
        if idx >= self.header.n_names {
            return false;
        }
        let mut i = path.len();
        while i > 0 {
            i -= 1;
            let Some(&want) = path.get(i) else {
                return false;
            };
            match self.name(idx) {
                Some(NameRef::Str { parent, seg }) if eq_bytes(seg.as_bytes(), want.as_bytes()) => {
                    idx = parent;
                }
                _ => return false,
            }
        }
        matches!(self.name(idx), Some(NameRef::Anon))
    }
}

#[inline]
fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0usize;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
fn read_bytes_ref<const N: usize>(bytes: &[u8], off: usize) -> Option<&[u8; N]> {
    let end = off.checked_add(N)?;
    bytes.get(off..end)?.try_into().ok()
}

#[inline]
fn read_u32_opt(bytes: &[u8], off: usize) -> Option<u32> {
    let b = read_bytes_ref::<4>(bytes, off)?;
    Some(u32::from_le_bytes(*b))
}

#[inline]
fn read_u32_arr2(bytes: &[u8], off: usize) -> Option<[u32; 2]> {
    let b = read_bytes_ref::<8>(bytes, off)?;
    Some([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
    ])
}

#[inline]
fn read_u32_arr3(bytes: &[u8], off: usize) -> Option<[u32; 3]> {
    let b = read_bytes_ref::<12>(bytes, off)?;
    Some([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
    ])
}

#[inline]
fn read_u32_arr4(bytes: &[u8], off: usize) -> Option<[u32; 4]> {
    let b = read_bytes_ref::<16>(bytes, off)?;
    Some([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
    ])
}

#[inline]
fn read_u32_arr6(bytes: &[u8], off: usize) -> Option<[u32; 6]> {
    let b = read_bytes_ref::<24>(bytes, off)?;
    Some([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
        u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
        u32::from_le_bytes([b[20], b[21], b[22], b[23]]),
    ])
}

#[inline]
fn read_u32_arr8(bytes: &[u8], off: usize) -> Option<[u32; 8]> {
    let b = read_bytes_ref::<32>(bytes, off)?;
    Some([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
        u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
        u32::from_le_bytes([b[20], b[21], b[22], b[23]]),
        u32::from_le_bytes([b[24], b[25], b[26], b[27]]),
        u32::from_le_bytes([b[28], b[29], b[30], b[31]]),
    ])
}

#[inline]
fn max_u32(a: u32, b: u32) -> u32 {
    if a >= b { a } else { b }
}

fn checked_add_mul(acc: usize, count: u32, stride: usize) -> Result<usize, IrError> {
    let n = usize::try_from(count).map_err(|_| IrError::SizeOverflow)?;
    let prod = n.checked_mul(stride).ok_or(IrError::SizeOverflow)?;
    acc.checked_add(prod).ok_or(IrError::SizeOverflow)
}

fn take_section<'a>(
    bytes: &'a [u8],
    cursor: &mut usize,
    count: u32,
    stride: usize,
) -> Result<&'a [u8], IrError> {
    let end = checked_add_mul(*cursor, count, stride)?;
    let slice = bytes.get(*cursor..end).ok_or(IrError::SizeOverflow)?;
    *cursor = end;
    Ok(slice)
}

fn check_nonzero_name(
    val: u32,
    n_names: u32,
    section: &'static str,
    idx: u32,
) -> Result<(), IrError> {
    if val >= n_names {
        return Err(IrError::IndexOutOfRange {
            section,
            idx,
            target: "names",
            value: val,
            limit: n_names,
        });
    }
    if val == 0 {
        return Err(IrError::AnonymousNameForbidden { section, idx });
    }
    Ok(())
}

fn check_slice_range(
    start: u32,
    len: u32,
    limit: u32,
    section: &'static str,
    idx: u32,
    target: &'static str,
) -> Result<(), IrError> {
    match start.checked_add(len) {
        Some(end) if end <= limit => Ok(()),
        _ => Err(IrError::SliceOutOfRange {
            section,
            idx,
            target,
            start,
            len,
            limit,
        }),
    }
}

fn checked_str_slice<'a>(
    strings: &'a [u8],
    start: u32,
    len: u32,
    limit: u32,
    section: &'static str,
    idx: u32,
) -> Result<&'a [u8], IrError> {
    check_slice_range(start, len, limit, section, idx, "strings")?;
    let s = start as usize;
    let e = s.checked_add(len as usize).ok_or(IrError::SizeOverflow)?;
    strings.get(s..e).ok_or(IrError::SizeOverflow)
}

fn check_closed_expr(
    expr_idx: u32,
    n_exprs: u32,
    scratch: &[u32],
    section: &'static str,
    idx: u32,
) -> Result<(), IrError> {
    if expr_idx >= n_exprs {
        return Err(IrError::IndexOutOfRange {
            section,
            idx,
            target: "exprs",
            value: expr_idx,
            limit: n_exprs,
        });
    }
    let lbr = *scratch.get(expr_idx as usize).ok_or(IrError::SizeOverflow)?;
    if lbr != 0 {
        return Err(IrError::DanglingBvar {
            section,
            idx,
            expr_idx,
            loose_bvar_range: lbr,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn minimal_empty_ir(buf: &mut [u8]) -> usize {
        let h = IrHeader {
            version: IR_VERSION,
            flags: 0,
            n_strings_bytes: 0,
            n_names: 1,
            n_levels: 1,
            n_level_lists: 0,
            n_name_lists: 0,
            n_exprs: 0,
            n_decls: 0,
            n_ind_types: 0,
            n_ind_ctors: 0,
            n_mut_defs: 0,
        };
        let mut w = BufWriter::new(buf);
        w.write_header(&h).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.len()
    }

    #[test]
    fn test_sha256_vectors() {
        let empty = Sha256Hex::from_bytes(b"");
        assert_eq!(
            empty.as_str(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        let abc = Sha256Hex::from_bytes(b"abc");
        assert_eq!(
            abc.as_str(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let long = Sha256Hex::from_bytes(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        );
        assert_eq!(
            long.as_str(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // Streaming update across block boundary
        let mut h = Sha256::new();
        h.update(b"abcdbcdecdefdefg");
        h.update(b"efghfghighijhijkijkljklmklmnlmnomnopnopq");
        let dig = h.finalize();
        assert_eq!(
            Sha256Hex::from_digest(&dig).as_str(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn test_valid_rich_ir_and_helpers() {
        // Build an IR with:
        // strings: "Nat" (0..3), "zero" (3..7), "id" (7..9), "u" (9..10), "0" (10..11), "42" (11..13), "\u{03b1}" (13..15)
        let strings = b"Natzeroidu042\xce\xb1";
        assert_eq!(strings.len(), 15);

        let h = IrHeader {
            version: 1,
            flags: 0,
            n_strings_bytes: strings.len() as u32,
            n_names: 7, // 0:anon, 1:Nat, 2:Nat.zero, 3:id, 4:u, 5:Nat.0 (num), 6:Nat (dup for name_eq)
            n_levels: 5, // 0:zero, 1:succ(0), 2:param(u), 3:max(1,2), 4:imax(2,1)
            n_level_lists: 1, // [2]
            n_name_lists: 1,  // [4]
            n_exprs: 11,
            n_decls: 4, // induct, def, quot, axiom
            n_ind_types: 1,
            n_ind_ctors: 1,
            n_mut_defs: 0,
        };

        let mut buf = [0u8; 2048];
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h).unwrap();
        w.write_bytes(strings).unwrap();

        // names
        w.write_name_anon().unwrap(); // 0
        w.write_name_str(0, 0, 3).unwrap(); // 1: Nat
        w.write_name_str(1, 3, 4).unwrap(); // 2: Nat.zero
        w.write_name_str(0, 7, 2).unwrap(); // 3: id
        w.write_name_str(0, 9, 1).unwrap(); // 4: u
        w.write_name_num(1, 0x0001_0000_0002).unwrap(); // 5: Nat.<u64>
        w.write_name_str(0, 0, 3).unwrap(); // 6: Nat (duplicate)

        // levels
        w.write_level_zero().unwrap(); // 0
        w.write_level_succ(0).unwrap(); // 1
        w.write_level_param(4).unwrap(); // 2
        w.write_level_max(1, 2).unwrap(); // 3
        w.write_level_imax(2, 1).unwrap(); // 4

        // level_lists & name_lists
        w.write_u32(2).unwrap();
        w.write_u32(4).unwrap();

        // exprs
        w.write_expr_sort(1).unwrap(); // 0: Type 0
        w.write_expr_const(1, 0, 0).unwrap(); // 1: Nat
        w.write_expr_bvar(0).unwrap(); // 2: #0 (lbr=1)
        w.write_expr_forall(BinderInfo::Default, 0, 1, 1).unwrap(); // 3: Nat -> Nat (lbr=0)
        w.write_expr_lam(BinderInfo::Default, 4, 1, 2).unwrap(); // 4: fun u : Nat => #0 (lbr=0)
        w.write_expr_lit_nat(10, 1).unwrap(); // 5: "0"
        w.write_expr_lit_nat(11, 2).unwrap(); // 6: "42"
        w.write_expr_lit_str(13, 2).unwrap(); // 7: "α"
        w.write_expr_app(4, 6).unwrap(); // 8: (fun u : Nat => #0) 42 (lbr=0)
        w.write_expr_let(false, 4, 1, 5, 2).unwrap(); // 9: let u : Nat := 0 in #0 (lbr=0)
        w.write_expr_proj(1, 0, 8).unwrap(); // 10: Nat.0 (app) (lbr=0)

        // ind_ctors
        w.write_ind_ctor(2, 1).unwrap(); // Nat.zero : Nat
        // ind_types
        w.write_ind_type(1, 0, 0, 1).unwrap(); // Nat : Type 0, ctors 0..1
        // decls
        w.write_decl_induct(false, 0, 0, 0, 0, 1).unwrap(); // 0: induct Nat
        w.write_decl_def(DeclSafety::Safe, RedHints::Regular(1), 3, 0, 1, 3, 4).unwrap(); // 1: def id
        w.write_decl_quot().unwrap(); // 2: quot
        w.write_decl_axiom(false, 5, 0, 0, 0).unwrap(); // 3: axiom

        let len = w.len();
        let mut scratch = [0u32; 16];
        let view = IrView::validate(&buf[..len], &mut scratch).unwrap();

        assert_eq!(view.n_names(), 7);
        assert_eq!(view.n_exprs(), 11);
        assert_eq!(scratch[2], 1);
        assert_eq!(scratch[4], 0);
        assert_eq!(scratch[9], 0);
        assert!(view.name_eq(1, 6));
        assert!(!view.name_eq(1, 2));
        assert!(view.name_matches_path(2, &["Nat", "zero"]));
        assert!(!view.name_matches_path(2, &["Nat"]));
        assert!(view.name_matches_path(0, &[]));
        assert_eq!(view.expr(7), Some(ExprRef::LitStr("\u{03b1}")));
        assert_eq!(view.expr(6), Some(ExprRef::LitNat("42")));
        assert_eq!(
            view.name(5),
            Some(NameRef::Num {
                parent: 1,
                num: 0x0001_0000_0002
            })
        );
    }

    #[test]
    fn test_malformed_header_and_sizing() {
        let mut buf = [0u8; 256];
        let len = minimal_empty_ir(&mut buf);
        let mut scratch = [0u32; 4];
        assert!(IrView::validate(&buf[..len], &mut scratch).is_ok());

        // Truncated header
        assert!(matches!(
            IrView::validate(&buf[..10], &mut scratch),
            Err(IrError::Truncated { expected: 64, actual: 10 })
        ));
        // Truncated body
        assert!(matches!(
            IrView::validate(&buf[..len - 1], &mut scratch),
            Err(IrError::Truncated { .. })
        ));
        // Trailing bytes
        assert!(matches!(
            IrView::validate(&buf[..len + 1], &mut scratch),
            Err(IrError::TrailingBytes { .. })
        ));
        // Bad magic
        let mut bad = buf;
        bad[0] = b'X';
        assert!(matches!(
            IrView::validate(&bad[..len], &mut scratch),
            Err(IrError::BadMagic(_))
        ));
        // Bad version
        let mut bad_v = buf;
        bad_v[8..12].copy_from_slice(&2u32.to_le_bytes());
        assert!(matches!(
            IrView::validate(&bad_v[..len], &mut scratch),
            Err(IrError::UnsupportedVersion(2))
        ));
        // Non-zero flags
        let mut bad_f = buf;
        bad_f[12..16].copy_from_slice(&1u32.to_le_bytes());
        assert!(matches!(
            IrView::validate(&bad_f[..len], &mut scratch),
            Err(IrError::NonZeroHeaderField { field: "flags", value: 1 })
        ));
        // Non-zero reserved0
        let mut bad_r = buf;
        bad_r[56..60].copy_from_slice(&7u32.to_le_bytes());
        assert!(matches!(
            IrView::validate(&bad_r[..len], &mut scratch),
            Err(IrError::NonZeroHeaderField { field: "reserved0", value: 7 })
        ));
    }

    #[test]
    fn test_malformed_dag_utf8_nat_bvar_scratch() {
        let mut scratch = [0u32; 16];

        // 1. Forward/cyclic name edge
        let mut buf = [0u8; 512];
        let h = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 1, n_names: 2, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 0, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h).unwrap();
        w.write_bytes(b"a").unwrap();
        w.write_name_anon().unwrap();
        w.write_name_str(1, 0, 1).unwrap(); // self-edge 1 -> 1!
        w.write_level_zero().unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::NonBackwardEdge { section: "names", idx: 1, child: 1 })
        ));

        // 2. Duplicate anon at idx > 0
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h).unwrap();
        w.write_bytes(b"a").unwrap();
        w.write_name_anon().unwrap();
        w.write_name_anon().unwrap(); // forbidden!
        w.write_level_zero().unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::InvalidAnon { idx: 1 })
        ));

        // 3. Invalid UTF-8 in Name::str
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h).unwrap();
        w.write_bytes(&[0xff]).unwrap();
        w.write_name_anon().unwrap();
        w.write_name_str(0, 0, 1).unwrap();
        w.write_level_zero().unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::InvalidUtf8 { section: "names", idx: 1 })
        ));

        // 4. Empty Name::str segment
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h).unwrap();
        w.write_bytes(b"a").unwrap();
        w.write_name_anon().unwrap();
        w.write_name_str(0, 0, 0).unwrap();
        w.write_level_zero().unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::EmptyNameSegment { idx: 1 })
        ));

        // 5. Leading-zero nat literal "01"
        let h_nat = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 2, n_names: 1, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 1, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h_nat).unwrap();
        w.write_bytes(b"01").unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_lit_nat(0, 2).unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::InvalidNatLit { idx: 0 })
        ));

        // 6. >128-digit nat literal overflow
        let h_over = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 129, n_names: 1, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 1, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut big_digits = [b'9'; 129];
        big_digits[0] = b'1';
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h_over).unwrap();
        w.write_bytes(&big_digits).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_lit_nat(0, 129).unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::NatLitOverflow { idx: 0, len: 129 })
        ));

        // 7. Scratch too small
        let mut tiny_scratch = [0u32; 0];
        assert!(matches!(
            IrView::validate(&buf[..len], &mut tiny_scratch),
            Err(IrError::ScratchTooSmall { needed: 1, provided: 0 })
        ));

        // 8. Dangling bvar at top-level and under binder
        let h_bvar = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 1, n_names: 2, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 3, n_decls: 1,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h_bvar).unwrap();
        w.write_bytes(b"p").unwrap();
        w.write_name_anon().unwrap();
        w.write_name_str(0, 0, 1).unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_sort(0).unwrap(); // 0: Prop
        w.write_expr_bvar(1).unwrap(); // 1: #1 (lbr=2)
        w.write_expr_lam(BinderInfo::Default, 0, 0, 1).unwrap(); // 2: fun _ : Prop => #1 (lbr=1!)
        w.write_decl_axiom(false, 1, 0, 0, 2).unwrap(); // dangling bvar under binder!
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::DanglingBvar { section: "decls", idx: 0, expr_idx: 2, loose_bvar_range: 1 })
        ));

        // 9. Non-zero padding in exprs (sort with non-zero b)
        let h_pad = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 0, n_names: 1, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 1, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h_pad).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_u32s(&[1, 0, 0, 1, 0, 0]).unwrap(); // sort with b=1!
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::NonZeroPadding { section: "exprs", idx: 0 })
        ));

        // 10. Forward level edge & out-of-range level index
        let h_lvl = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 0, n_names: 1, n_levels: 2,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 0, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h_lvl).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_level_succ(1).unwrap(); // cycle 1 -> 1!
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::NonBackwardEdge { section: "levels", idx: 1, child: 1 })
        ));

        // 11. Forward expr edge
        let h_e = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 0, n_names: 1, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 2, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h_e).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_sort(0).unwrap();
        w.write_expr_app(0, 1).unwrap(); // self edge 1 -> 1!
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::NonBackwardEdge { section: "exprs", idx: 1, child: 1 })
        ));
    }

    #[test]
    fn test_more_malformed_traps_and_all_decls() {
        let mut scratch = [0u32; 16];
        let mut buf = [0u8; 1024];

        // 1. Top-level dangling bvar #0 directly in axiom ty
        let h1 = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 1, n_names: 2, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 1, n_decls: 1,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h1).unwrap();
        w.write_bytes(b"a").unwrap();
        w.write_name_anon().unwrap();
        w.write_name_str(0, 0, 1).unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_bvar(0).unwrap();
        w.write_decl_axiom(false, 1, 0, 0, 0).unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::DanglingBvar { section: "decls", idx: 0, expr_idx: 0, loose_bvar_range: 1 })
        ));

        // 2. Duplicate zero level at idx > 0
        let h2 = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 0, n_names: 1, n_levels: 2,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 0, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h2).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_level_zero().unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::InvalidZeroLevel { idx: 1 })
        ));

        // 3. Out-of-range level index in sort
        let h3 = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 0, n_names: 1, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 1, n_decls: 0,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h3).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_sort(5).unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::IndexOutOfRange { section: "exprs", idx: 0, target: "levels", value: 5, limit: 1 })
        ));

        // 4. Bvar u32::MAX overflow
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h3).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_bvar(u32::MAX).unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::BvarOverflow { idx: 0 })
        ));

        // 5. Anonymous name forbidden in level_param
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h2).unwrap();
        w.write_name_anon().unwrap();
        w.write_level_zero().unwrap();
        w.write_level_param(0).unwrap();
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::AnonymousNameForbidden { section: "levels", idx: 1 })
        ));

        // 6. Valid mutual_def, thm, opaque, plus non-zero hint_height rejection on opaque hint
        let h6 = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 3, n_names: 4, n_levels: 2,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 2, n_decls: 3,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 1,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h6).unwrap();
        w.write_bytes(b"fgt").unwrap();
        w.write_name_anon().unwrap();
        w.write_name_str(0, 0, 1).unwrap(); // f
        w.write_name_str(0, 1, 1).unwrap(); // g
        w.write_name_str(0, 2, 1).unwrap(); // t
        w.write_level_zero().unwrap();
        w.write_level_succ(0).unwrap();
        w.write_expr_sort(1).unwrap(); // Type 0
        w.write_expr_sort(0).unwrap(); // Prop
        w.write_mut_def(1, 0, 0, 0, 1, RedHints::Abbrev, DeclSafety::Partial).unwrap();
        w.write_decl_thm(3, 0, 0, 0, 1).unwrap();
        w.write_decl_opaque(true, 2, 0, 0, 0, 1).unwrap();
        w.write_decl_mutual_def(0, 1).unwrap();
        let len = w.len();
        let view = IrView::validate(&buf[..len], &mut scratch).unwrap();
        assert_eq!(view.n_decls(), 3);
        assert_eq!(view.n_mut_defs(), 1);
        assert!(matches!(view.decl(0), Some(DeclRef::Thm { .. })));
        assert!(matches!(view.decl(1), Some(DeclRef::Opaque { is_unsafe: true, .. })));
        assert!(matches!(view.decl(2), Some(DeclRef::MutualDef { mut_def_start: 0, mut_def_len: 1 })));
        assert_eq!(view.mut_def(0).unwrap().safety, DeclSafety::Partial);
        assert_eq!(view.mut_def(0).unwrap().hints, RedHints::Abbrev);

        // 7. Non-zero hint_height when hint_kind == opaque in def
        let h7 = IrHeader {
            version: 1, flags: 0, n_strings_bytes: 1, n_names: 2, n_levels: 1,
            n_level_lists: 0, n_name_lists: 0, n_exprs: 1, n_decls: 1,
            n_ind_types: 0, n_ind_ctors: 0, n_mut_defs: 0,
        };
        let mut w = BufWriter::new(&mut buf);
        w.write_header(&h7).unwrap();
        w.write_bytes(b"d").unwrap();
        w.write_name_anon().unwrap();
        w.write_name_str(0, 0, 1).unwrap();
        w.write_level_zero().unwrap();
        w.write_expr_sort(0).unwrap();
        w.write_u32s(&[1, 0, 1, 0, 0, 0, 0, 99]).unwrap(); // def with hint_kind=0 (opaque) and f=99!
        let len = w.len();
        assert!(matches!(
            IrView::validate(&buf[..len], &mut scratch),
            Err(IrError::NonZeroPadding { section: "decls", idx: 0 })
        ));
    }
}
