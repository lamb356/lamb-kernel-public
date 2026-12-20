#![forbid(unsafe_code)]

//! Bounds-checked Lean 4 `.olean` compacted-region reader (v4.32.2, v4.34.0, v4.35.0+).
//!
//! NEVER dereferences raw pointers from `.olean` files. Every compacted-region
//! pointer is translated via checked arithmetic `(ptr - base_addr) as usize`
//! against `[base_addr + 96, base_addr + len)` across the module's region chain
//! (`[main]` or `[main, server, private]`).

use std::collections::HashSet;
use std::path::Path;

use crate::mmap::{Backing, MmapFile};
use crate::OleanError;

pub const OLEAN_MAGIC: &[u8; 5] = b"olean";
pub const OLEAN_FORMAT_VERSION: u8 = 2;
pub const OLEAN_FLAGS_64LE_GMP: u8 = 1;
pub const OLEAN_MIN_SIZE: usize = 96; // 88-byte header + 8-byte root pointer

// Lean 4 runtime object tags (from `include/lean/lean.h`).
pub const LEAN_MAX_CTOR_TAG: u8 = 243;
pub const LEAN_ARRAY_TAG: u8 = 246;
pub const LEAN_STRING_TAG: u8 = 249;
pub const LEAN_MPZ_TAG: u8 = 250;

const MAX_LIST_LEN: usize = 1 << 20;
const MAX_MPZ_LIMBS: usize = 1024;

/// Parsed and strictly validated `.olean` header (96 bytes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OleanHeader {
    pub version: u8,
    pub flags: u8,
    pub lean_version: String,
    pub git_hash: String,
    pub base_addr: u64,
    pub root_ptr: u64,
    pub file_len: usize,
}

/// Decoded 8-byte `lean_object` header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjHeader {
    pub rc: i32,
    pub cs_sz: u16,
    pub num_objs: u8,
    pub tag: u8,
}

/// Bounds-checked view into a `lean_ctor_object`.
#[derive(Clone, Copy)]
pub struct CtorView<'a> {
    pub tag: u8,
    pub num_objs: usize,
    objs_bytes: &'a [u8],
    scalars: &'a [u8],
}

impl<'a> CtorView<'a> {
    #[inline]
    pub fn obj(&self, idx: usize) -> Result<u64, OleanError> {
        if idx >= self.num_objs {
            return Err(OleanError::Format(format!(
                "ctor obj index {} out of range (num_objs={})",
                idx, self.num_objs
            )));
        }
        let off = idx * 8;
        Ok(u64::from_le_bytes(
            self.objs_bytes[off..off + 8].try_into().unwrap(),
        ))
    }

    #[inline]
    pub fn scalars(&self) -> &'a [u8] {
        self.scalars
    }

    #[inline]
    pub fn scalar_u8(&self, off: usize) -> Result<u8, OleanError> {
        self.scalars.get(off).copied().ok_or_else(|| {
            OleanError::Format(format!(
                "ctor scalar u8 offset {} out of range (len={})",
                off,
                self.scalars.len()
            ))
        })
    }

    #[inline]
    pub fn scalar_u32(&self, off: usize) -> Result<u32, OleanError> {
        let end = off
            .checked_add(4)
            .ok_or_else(|| OleanError::Format("scalar u32 offset overflow".into()))?;
        if end > self.scalars.len() {
            return Err(OleanError::Format(format!(
                "ctor scalar u32 range {}..{} out of range (len={})",
                off,
                end,
                self.scalars.len()
            )));
        }
        Ok(u32::from_le_bytes(
            self.scalars[off..end].try_into().unwrap(),
        ))
    }
}

/// Bounds-checked view into a `lean_array_object`.
#[derive(Clone, Copy)]
pub struct ArrayView<'a> {
    len: usize,
    data_bytes: &'a [u8],
}

impl<'a> ArrayView<'a> {
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn get(&self, idx: usize) -> Result<u64, OleanError> {
        if idx >= self.len {
            return Err(OleanError::Format(format!(
                "array index {} out of bounds (len={})",
                idx, self.len
            )));
        }
        let off = idx * 8;
        Ok(u64::from_le_bytes(
            self.data_bytes[off..off + 8].try_into().unwrap(),
        ))
    }
}

/// Check if a Lean version string belongs to the supported Lean 4.32..4.36 range.
fn is_supported_lean_version(ver: &str) -> bool {
    ver.starts_with("4.32.")
        || ver.starts_with("4.34.")
        || ver.starts_with("4.35.")
        || ver.starts_with("4.36.")
        || ver == "4.32"
        || ver == "4.34"
        || ver == "4.35"
        || ver == "4.36"
}

fn parse_nul_padded_ascii(bytes: &[u8], field: &str) -> Result<String, OleanError> {
    let nul_pos = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    // All bytes after the first NUL must also be NUL (reject garbage padding).
    if bytes[nul_pos..].iter().any(|&b| b != 0) {
        return Err(OleanError::Format(format!(
            "non-zero trailing byte after NUL in {}",
            field
        )));
    }
    let slice = &bytes[..nul_pos];
    if !slice.iter().all(|&b| b >= 0x20 && b <= 0x7e) {
        return Err(OleanError::Format(format!(
            "non-printable or non-ASCII byte in {}",
            field
        )));
    }
    let s = core::str::from_utf8(slice)
        .map_err(|_| OleanError::Format(format!("invalid UTF-8 in {}", field)))?;
    Ok(s.to_string())
}

/// Parse and strictly validate a `.olean` header from raw bytes.
/// For standalone/primary `.olean` files, `root_ptr` must fall inside this region.
pub fn parse_olean_header(bytes: &[u8]) -> Result<OleanHeader, OleanError> {
    parse_olean_header_inner(bytes, false)
}

fn parse_olean_header_inner(
    bytes: &[u8],
    allow_parent_root: bool,
) -> Result<OleanHeader, OleanError> {
    if bytes.len() < OLEAN_MIN_SIZE {
        return Err(OleanError::Format(format!(
            "truncated .olean: {} bytes < minimum {}",
            bytes.len(),
            OLEAN_MIN_SIZE
        )));
    }
    if &bytes[0..5] != OLEAN_MAGIC {
        return Err(OleanError::Format(format!(
            "bad .olean magic: {:02x?}",
            &bytes[0..5]
        )));
    }
    let version = bytes[5];
    if version != OLEAN_FORMAT_VERSION {
        return Err(OleanError::Format(format!(
            "unsupported .olean format version {} (expected {})",
            version, OLEAN_FORMAT_VERSION
        )));
    }
    let flags = bytes[6];
    if flags != OLEAN_FLAGS_64LE_GMP {
        return Err(OleanError::Format(format!(
            "unsupported .olean flags 0x{:02x} (expected 0x{:02x})",
            flags, OLEAN_FLAGS_64LE_GMP
        )));
    }
    let lean_version = parse_nul_padded_ascii(&bytes[7..40], "lean_version")?;
    if !is_supported_lean_version(&lean_version) {
        return Err(OleanError::Format(format!(
            "unsupported Lean version '{}' (expected 4.32.x, 4.34.x, 4.35.x, or 4.36.x)",
            lean_version
        )));
    }
    let git_hash = parse_nul_padded_ascii(&bytes[40..80], "git_hash")?;
    let base_addr = u64::from_le_bytes(bytes[80..88].try_into().unwrap());
    let root_ptr = u64::from_le_bytes(bytes[88..96].try_into().unwrap());

    if base_addr == 0 || (base_addr & 7) != 0 {
        return Err(OleanError::Format(format!(
            "invalid .olean base_addr 0x{:016x}",
            base_addr
        )));
    }
    let end_addr = base_addr
        .checked_add(bytes.len() as u64)
        .ok_or_else(|| OleanError::Format("base_addr + file_len overflow".into()))?;
    let min_obj = base_addr
        .checked_add(OLEAN_MIN_SIZE as u64)
        .ok_or_else(|| OleanError::Format("base_addr + header overflow".into()))?;

    if root_ptr == 0 || (root_ptr & 7) != 0 {
        return Err(OleanError::Format(format!(
            "invalid or misaligned root_ptr 0x{:016x}",
            root_ptr
        )));
    }
    if !allow_parent_root
        && (root_ptr < min_obj || root_ptr.checked_add(8).map_or(true, |e| e > end_addr))
    {
        return Err(OleanError::Format(format!(
            "root_ptr 0x{:016x} outside compacted region [0x{:016x}, 0x{:016x})",
            root_ptr, min_obj, end_addr
        )));
    }

    Ok(OleanHeader {
        version,
        flags,
        lean_version,
        git_hash,
        base_addr,
        root_ptr,
        file_len: bytes.len(),
    })
}

/// One validated `.olean` (or `.olean.server` / `.olean.private`) compacted region.
pub struct CompactedRegion {
    pub header: OleanHeader,
    backing: Backing,
    min_obj_addr: u64,
    end_addr: u64,
}

impl CompactedRegion {
    pub fn from_mmap(path: &Path) -> Result<Self, OleanError> {
        let mmap = MmapFile::open_readonly(path)?;
        Self::from_backing(Backing::Mmap(mmap), false)
    }

    /// Open a dependent split `.olean.server` / `.olean.private` region whose `root_ptr`
    /// may point into an earlier parent region in the chain (e.g. a 96-byte delta file).
    pub fn from_mmap_dependent(path: &Path) -> Result<Self, OleanError> {
        let mmap = MmapFile::open_readonly(path)?;
        Self::from_backing(Backing::Mmap(mmap), true)
    }

    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, OleanError> {
        Self::from_backing(Backing::Owned(bytes), false)
    }

    pub fn from_bytes_dependent(bytes: Vec<u8>) -> Result<Self, OleanError> {
        Self::from_backing(Backing::Owned(bytes), true)
    }

    fn from_backing(backing: Backing, allow_parent_root: bool) -> Result<Self, OleanError> {
        let header = parse_olean_header_inner(backing.as_bytes(), allow_parent_root)?;
        let min_obj_addr = header.base_addr + OLEAN_MIN_SIZE as u64;
        let end_addr = header.base_addr + backing.len() as u64;
        Ok(Self {
            header,
            backing,
            min_obj_addr,
            end_addr,
        })
    }

    #[inline]
    pub fn bytes(&self) -> &[u8] {
        self.backing.as_bytes()
    }

    #[inline]
    pub fn base_addr(&self) -> u64 {
        self.header.base_addr
    }

    #[inline]
    pub fn end_addr(&self) -> u64 {
        self.end_addr
    }

    #[inline]
    pub fn root_ptr(&self) -> u64 {
        self.header.root_ptr
    }

    #[inline]
    fn contains_slice(&self, ptr: u64, end: u64) -> Option<&[u8]> {
        if ptr >= self.min_obj_addr && end <= self.end_addr {
            let off = (ptr - self.header.base_addr) as usize;
            let len = (end - ptr) as usize;
            Some(&self.backing.as_bytes()[off..off + len])
        } else {
            None
        }
    }
}

/// A chain of 1 to 3 compacted regions for a single Lean module:
/// `[main]` (non-module) or `[main, server, private]` (module system, where
/// later regions may contain pointers into earlier regions).
pub struct RegionChain {
    regions: Vec<CompactedRegion>,
}

impl RegionChain {
    pub fn new(main: CompactedRegion) -> Self {
        Self {
            regions: vec![main],
        }
    }

    pub fn push_dependent(&mut self, reg: CompactedRegion) -> Result<(), OleanError> {
        let primary = &self.regions[0].header;
        if reg.header.lean_version != primary.lean_version {
            return Err(OleanError::Format(format!(
                "split .olean version mismatch: primary '{}' vs part '{}'",
                primary.lean_version, reg.header.lean_version
            )));
        }
        if reg.header.git_hash != primary.git_hash {
            return Err(OleanError::Format(format!(
                "split .olean git hash mismatch: primary '{}' vs part '{}'",
                primary.git_hash, reg.header.git_hash
            )));
        }
        for existing in &self.regions {
            let overlap = reg.base_addr() < existing.end_addr()
                && existing.base_addr() < reg.end_addr();
            if overlap {
                return Err(OleanError::Format(format!(
                    "overlapping compacted region address ranges [0x{:x},0x{:x}) and [0x{:x},0x{:x})",
                    existing.base_addr(),
                    existing.end_addr(),
                    reg.base_addr(),
                    reg.end_addr()
                )));
            }
        }
        let root = reg.root_ptr();
        self.regions.push(reg);
        // Validate that the dependent region's root_ptr falls inside the chain!
        if let Err(e) = self.slice_at(root, 8) {
            self.regions.pop();
            return Err(e);
        }
        Ok(())
    }

    #[inline]
    pub fn lean_version(&self) -> &str {
        &self.regions[0].header.lean_version
    }

    #[inline]
    pub fn main_root_ptr(&self) -> u64 {
        self.regions[0].root_ptr()
    }

    #[inline]
    pub fn active_root_ptr(&self) -> u64 {
        self.regions.last().unwrap().root_ptr()
    }

    #[inline]
    pub fn is_scalar(ptr: u64) -> bool {
        (ptr & 1) == 1
    }

    #[inline]
    pub fn unbox_scalar(ptr: u64) -> u64 {
        ptr >> 1
    }

    /// Translate a compacted-region pointer to a bounds-checked byte slice.
    #[inline]
    pub fn slice_at(&self, ptr: u64, size: usize) -> Result<&[u8], OleanError> {
        if ptr == 0 || (ptr & 7) != 0 {
            return Err(OleanError::Format(format!(
                "invalid or misaligned pointer 0x{:016x}",
                ptr
            )));
        }
        let end = ptr
            .checked_add(size as u64)
            .ok_or_else(|| OleanError::Format("pointer + size overflow".into()))?;
        for reg in &self.regions {
            if let Some(sl) = reg.contains_slice(ptr, end) {
                return Ok(sl);
            }
        }
        Err(OleanError::Format(format!(
            "pointer 0x{:016x} (+{} bytes) out of compacted region bounds",
            ptr, size
        )))
    }

    #[inline]
    pub fn read_obj_hdr(&self, ptr: u64) -> Result<ObjHeader, OleanError> {
        let b = self.slice_at(ptr, 8)?;
        Ok(ObjHeader {
            rc: i32::from_le_bytes(b[0..4].try_into().unwrap()),
            cs_sz: u16::from_le_bytes(b[4..6].try_into().unwrap()),
            num_objs: b[6],
            tag: b[7],
        })
    }

    pub fn read_ctor(&self, ptr: u64) -> Result<CtorView<'_>, OleanError> {
        let hdr = self.read_obj_hdr(ptr)?;
        if hdr.tag > LEAN_MAX_CTOR_TAG {
            return Err(OleanError::Format(format!(
                "expected ctor object at 0x{:x}, found tag {}",
                ptr, hdr.tag
            )));
        }
        let cs_sz = hdr.cs_sz as usize;
        let num_objs = hdr.num_objs as usize;
        let objs_end = 8usize
            .checked_add(num_objs * 8)
            .ok_or_else(|| OleanError::Format("ctor size overflow".into()))?;
        if cs_sz < objs_end {
            return Err(OleanError::Format(format!(
                "corrupt ctor at 0x{:x}: cs_sz={} < 8 + 8*{}",
                ptr, cs_sz, num_objs
            )));
        }
        let raw = self.slice_at(ptr, cs_sz)?;
        Ok(CtorView {
            tag: hdr.tag,
            num_objs,
            objs_bytes: &raw[8..objs_end],
            scalars: &raw[objs_end..cs_sz],
        })
    }

    pub fn read_array(&self, ptr: u64) -> Result<ArrayView<'_>, OleanError> {
        let hdr = self.read_obj_hdr(ptr)?;
        if hdr.tag != LEAN_ARRAY_TAG {
            return Err(OleanError::Format(format!(
                "expected array (tag {}) at 0x{:x}, found tag {}",
                LEAN_ARRAY_TAG, ptr, hdr.tag
            )));
        }
        let meta = self.slice_at(ptr, 24)?;
        let len_u64 = u64::from_le_bytes(meta[8..16].try_into().unwrap());
        let len = usize::try_from(len_u64)
            .map_err(|_| OleanError::Format("array length overflows usize".into()))?;
        let data_bytes_len = len
            .checked_mul(8)
            .ok_or_else(|| OleanError::Format("array byte size overflow".into()))?;
        let total_size = 24usize
            .checked_add(data_bytes_len)
            .ok_or_else(|| OleanError::Format("array total size overflow".into()))?;
        let full = self.slice_at(ptr, total_size)?;
        Ok(ArrayView {
            len,
            data_bytes: &full[24..total_size],
        })
    }

    pub fn read_string(&self, ptr: u64) -> Result<&str, OleanError> {
        let hdr = self.read_obj_hdr(ptr)?;
        if hdr.tag != LEAN_STRING_TAG {
            return Err(OleanError::Format(format!(
                "expected string (tag {}) at 0x{:x}, found tag {}",
                LEAN_STRING_TAG, ptr, hdr.tag
            )));
        }
        let meta = self.slice_at(ptr, 32)?;
        let size_u64 = u64::from_le_bytes(meta[8..16].try_into().unwrap());
        let size = usize::try_from(size_u64)
            .map_err(|_| OleanError::Format("string size overflows usize".into()))?;
        if size == 0 {
            return Err(OleanError::Format(format!(
                "corrupt string at 0x{:x}: m_size == 0 (missing NUL terminator)",
                ptr
            )));
        }
        let total = 32usize
            .checked_add(size)
            .ok_or_else(|| OleanError::Format("string total size overflow".into()))?;
        let full = self.slice_at(ptr, total)?;
        let payload = &full[32..total];
        if payload[size - 1] != 0 {
            return Err(OleanError::Format(format!(
                "corrupt string at 0x{:x}: missing NUL terminator",
                ptr
            )));
        }
        core::str::from_utf8(&payload[..size - 1])
            .map_err(|_| OleanError::Format(format!("invalid UTF-8 in Lean string at 0x{:x}", ptr)))
    }

    /// Read a Lean `Nat` (tagged 63-bit scalar or `LeanMPZ` big-int) as `u64`.
    pub fn read_nat_u64(&self, ptr: u64) -> Result<u64, OleanError> {
        if Self::is_scalar(ptr) {
            return Ok(Self::unbox_scalar(ptr));
        }
        let limbs = self.read_mpz_limbs(ptr)?;
        if limbs.is_empty() {
            Ok(0)
        } else if limbs.len() == 1 {
            Ok(limbs[0])
        } else {
            Err(OleanError::Format(format!(
                "Nat at 0x{:x} exceeds u64 ({} limbs)",
                ptr,
                limbs.len()
            )))
        }
    }

    /// Read a Lean `Nat` as a canonical base-10 decimal string.
    pub fn read_nat_decimal(&self, ptr: u64) -> Result<String, OleanError> {
        if Self::is_scalar(ptr) {
            return Ok(Self::unbox_scalar(ptr).to_string());
        }
        let mut limbs = self.read_mpz_limbs(ptr)?;
        if limbs.is_empty() {
            return Ok(String::from("0"));
        }
        if limbs.len() == 1 {
            return Ok(limbs[0].to_string());
        }
        // Repeatedly divide by 10^9 to extract base-10^9 chunks.
        const BASE: u128 = 1_000_000_000;
        let mut chunks: Vec<u32> = Vec::new();
        while !limbs.is_empty() {
            let mut rem: u128 = 0;
            for limb in limbs.iter_mut().rev() {
                let cur = (rem << 64) | (*limb as u128);
                *limb = (cur / BASE) as u64;
                rem = cur % BASE;
            }
            chunks.push(rem as u32);
            while limbs.last() == Some(&0) {
                limbs.pop();
            }
        }
        let mut out = String::with_capacity(chunks.len() * 9);
        if let Some(&top) = chunks.last() {
            out.push_str(&top.to_string());
        }
        for &c in chunks.iter().rev().skip(1) {
            use std::fmt::Write as _;
            let _ = write!(out, "{:09}", c);
        }
        Ok(out)
    }

    fn read_mpz_limbs(&self, ptr: u64) -> Result<Vec<u64>, OleanError> {
        let hdr = self.read_obj_hdr(ptr)?;
        if hdr.tag != LEAN_MPZ_TAG {
            return Err(OleanError::Format(format!(
                "expected MPZ (tag {}) at 0x{:x}, found tag {}",
                LEAN_MPZ_TAG, ptr, hdr.tag
            )));
        }
        let raw = self.slice_at(ptr, 24)?;
        let _alloc = i32::from_le_bytes(raw[8..12].try_into().unwrap());
        let size = i32::from_le_bytes(raw[12..16].try_into().unwrap());
        let mp_d = u64::from_le_bytes(raw[16..24].try_into().unwrap());
        if size < 0 {
            return Err(OleanError::Format(format!(
                "negative MPZ size {} for Nat at 0x{:x}",
                size, ptr
            )));
        }
        let n_limbs = size as usize;
        if n_limbs > MAX_MPZ_LIMBS {
            return Err(OleanError::Format(format!(
                "MPZ limb count {} exceeds cap {} at 0x{:x}",
                n_limbs, MAX_MPZ_LIMBS, ptr
            )));
        }
        if n_limbs == 0 {
            return Ok(Vec::new());
        }
        let byte_len = n_limbs
            .checked_mul(8)
            .ok_or_else(|| OleanError::Format("MPZ limb byte size overflow".into()))?;
        let limb_bytes = self.slice_at(mp_d, byte_len)?;
        let mut limbs = Vec::with_capacity(n_limbs);
        for i in 0..n_limbs {
            limbs.push(u64::from_le_bytes(
                limb_bytes[i * 8..i * 8 + 8].try_into().unwrap(),
            ));
        }
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Ok(limbs)
    }

    /// Read a Lean `List α` as raw element pointers, detecting any cycle or truncation.
    pub fn read_list_ptrs(&self, mut ptr: u64) -> Result<Vec<u64>, OleanError> {
        let mut out = Vec::new();
        let mut seen: HashSet<u64> = HashSet::new();
        loop {
            if Self::is_scalar(ptr) {
                if Self::unbox_scalar(ptr) == 0 {
                    return Ok(out);
                }
                return Err(OleanError::Format(format!(
                    "unexpected scalar List tag {}",
                    Self::unbox_scalar(ptr)
                )));
            }
            if !seen.insert(ptr) {
                return Err(OleanError::Format(format!(
                    "cyclic pointer 0x{:x} in Lean List",
                    ptr
                )));
            }
            if out.len() >= MAX_LIST_LEN {
                return Err(OleanError::Format("Lean List exceeds maximum length".into()));
            }
            let ctor = self.read_ctor(ptr)?;
            match ctor.tag {
                0 => return Ok(out),
                1 => {
                    if ctor.num_objs != 2 {
                        return Err(OleanError::Format(format!(
                            "corrupt List.cons at 0x{:x}: num_objs={}",
                            ptr, ctor.num_objs
                        )));
                    }
                    out.push(ctor.obj(0)?);
                    ptr = ctor.obj(1)?;
                }
                other => {
                    return Err(OleanError::Format(format!(
                        "invalid List tag {} at 0x{:x}",
                        other, ptr
                    )));
                }
            }
        }
    }
}
