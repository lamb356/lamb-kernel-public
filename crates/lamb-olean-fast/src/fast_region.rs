#![forbid(unsafe_code)]

//! Fast bounds-checked Lean 4 compacted-region reader with a zero-loop
//! single-region hot path and single-lookup object decoders.

use crate::index::Visiting;
use lamb_olean_adapter::region::{
    CompactedRegion, ObjHeader, LEAN_ARRAY_TAG, LEAN_MAX_CTOR_TAG, LEAN_MPZ_TAG, LEAN_STRING_TAG,
};
use lamb_olean_adapter::OleanError;

const MAX_LIST_LEN: usize = 1 << 20;
const MAX_MPZ_LIMBS: usize = 1024;

#[derive(Clone, Copy)]
pub struct FastCtorView<'a> {
    pub tag: u8,
    pub num_objs: usize,
    objs_bytes: &'a [u8],
    scalars: &'a [u8],
}

impl<'a> FastCtorView<'a> {
    #[inline(always)]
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

    #[inline(always)]
    pub fn scalars(&self) -> &'a [u8] {
        self.scalars
    }

    #[inline(always)]
    pub fn scalar_u8(&self, off: usize) -> Result<u8, OleanError> {
        self.scalars.get(off).copied().ok_or_else(|| {
            OleanError::Format(format!(
                "ctor scalar u8 offset {} out of range (len={})",
                off,
                self.scalars.len()
            ))
        })
    }

    #[inline(always)]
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

#[derive(Clone, Copy)]
pub struct FastArrayView<'a> {
    len: usize,
    data_bytes: &'a [u8],
}

impl<'a> FastArrayView<'a> {
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    #[allow(dead_code)]
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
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

pub struct FastRegionChain {
    r0: CompactedRegion,
    r0_base: u64,
    r0_min: u64,
    r0_end: u64,
    extra: Vec<CompactedRegion>,
}

impl FastRegionChain {
    pub fn new(main: CompactedRegion) -> Self {
        let r0_base = main.base_addr();
        let r0_end = main.end_addr();
        let r0_min = r0_base + 96;
        Self {
            r0: main,
            r0_base,
            r0_min,
            r0_end,
            extra: Vec::new(),
        }
    }

    pub fn push_dependent(&mut self, reg: CompactedRegion) -> Result<(), OleanError> {
        let primary = &self.r0.header;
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
        if reg.base_addr() < self.r0_end && self.r0_base < reg.end_addr() {
            return Err(OleanError::Format(format!(
                "overlapping compacted region address ranges [0x{:x},0x{:x}) and [0x{:x},0x{:x})",
                self.r0_base,
                self.r0_end,
                reg.base_addr(),
                reg.end_addr()
            )));
        }
        for existing in &self.extra {
            if reg.base_addr() < existing.end_addr() && existing.base_addr() < reg.end_addr() {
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
        self.extra.push(reg);
        if let Err(e) = self.slice_at(root, 8) {
            self.extra.pop();
            return Err(e);
        }
        Ok(())
    }

    #[inline(always)]
    pub fn lean_version(&self) -> &str {
        &self.r0.header.lean_version
    }

    #[inline(always)]
    pub fn main_root_ptr(&self) -> u64 {
        self.r0.root_ptr()
    }

    #[inline(always)]
    pub fn active_root_ptr(&self) -> u64 {
        match self.extra.last() {
            Some(r) => r.root_ptr(),
            None => self.r0.root_ptr(),
        }
    }

    #[inline(always)]
    pub fn is_scalar(ptr: u64) -> bool {
        (ptr & 1) == 1
    }

    #[inline(always)]
    pub fn unbox_scalar(ptr: u64) -> u64 {
        ptr >> 1
    }

    #[inline(always)]
    fn tail_at(&self, ptr: u64) -> Result<&[u8], OleanError> {
        if ptr == 0 || (ptr & 7) != 0 {
            return Err(OleanError::Format(format!(
                "invalid or misaligned pointer 0x{:016x}",
                ptr
            )));
        }
        if ptr >= self.r0_min && ptr < self.r0_end {
            let off = (ptr - self.r0_base) as usize;
            return Ok(&self.r0.bytes()[off..]);
        }
        if !self.extra.is_empty() {
            for reg in &self.extra {
                let min_obj = reg.base_addr() + 96;
                if ptr >= min_obj && ptr < reg.end_addr() {
                    let off = (ptr - reg.base_addr()) as usize;
                    return Ok(&reg.bytes()[off..]);
                }
            }
        }
        Err(OleanError::Format(format!(
            "pointer 0x{:016x} out of compacted region bounds",
            ptr
        )))
    }

    #[inline(always)]
    pub fn slice_at(&self, ptr: u64, size: usize) -> Result<&[u8], OleanError> {
        let tail = self.tail_at(ptr)?;
        tail.get(..size).ok_or_else(|| {
            OleanError::Format(format!(
                "pointer 0x{:016x} (+{} bytes) out of compacted region bounds",
                ptr, size
            ))
        })
    }

    #[allow(dead_code)]
    #[inline(always)]
    pub fn read_obj_hdr(&self, ptr: u64) -> Result<ObjHeader, OleanError> {
        let b = self.slice_at(ptr, 8)?;
        Ok(ObjHeader {
            rc: i32::from_le_bytes(b[0..4].try_into().unwrap()),
            cs_sz: u16::from_le_bytes(b[4..6].try_into().unwrap()),
            num_objs: b[6],
            tag: b[7],
        })
    }

    #[inline(always)]
    pub fn read_ctor(&self, ptr: u64) -> Result<FastCtorView<'_>, OleanError> {
        let tail = self.tail_at(ptr)?;
        if tail.len() < 8 {
            return Err(OleanError::Format(format!(
                "pointer 0x{:016x} (+8 bytes) out of compacted region bounds",
                ptr
            )));
        }
        let tag = tail[7];
        if tag > LEAN_MAX_CTOR_TAG {
            return Err(OleanError::Format(format!(
                "expected ctor object at 0x{:x}, found tag {}",
                ptr, tag
            )));
        }
        let cs_sz = u16::from_le_bytes([tail[4], tail[5]]) as usize;
        let num_objs = tail[6] as usize;
        // num_objs <= 255 -> objs_end <= 2048 (cannot overflow).
        let objs_end = 8 + num_objs * 8;
        if cs_sz < objs_end {
            return Err(OleanError::Format(format!(
                "corrupt ctor at 0x{:x}: cs_sz={} < 8 + 8*{}",
                ptr, cs_sz, num_objs
            )));
        }
        if cs_sz > tail.len() {
            return Err(OleanError::Format(format!(
                "pointer 0x{:016x} (+{} bytes) out of compacted region bounds",
                ptr, cs_sz
            )));
        }
        Ok(FastCtorView {
            tag,
            num_objs,
            objs_bytes: &tail[8..objs_end],
            scalars: &tail[objs_end..cs_sz],
        })
    }

    #[inline]
    pub fn read_array(&self, ptr: u64) -> Result<FastArrayView<'_>, OleanError> {
        let tail = self.tail_at(ptr)?;
        if tail.len() < 24 {
            return Err(OleanError::Format(format!(
                "pointer 0x{:016x} (+24 bytes) out of compacted region bounds",
                ptr
            )));
        }
        let tag = tail[7];
        if tag != LEAN_ARRAY_TAG {
            return Err(OleanError::Format(format!(
                "expected array (tag {}) at 0x{:x}, found tag {}",
                LEAN_ARRAY_TAG, ptr, tag
            )));
        }
        let len_u64 = u64::from_le_bytes(tail[8..16].try_into().unwrap());
        let len = usize::try_from(len_u64)
            .map_err(|_| OleanError::Format("array length overflows usize".into()))?;
        let data_bytes_len = len
            .checked_mul(8)
            .ok_or_else(|| OleanError::Format("array byte size overflow".into()))?;
        let total_size = 24usize
            .checked_add(data_bytes_len)
            .ok_or_else(|| OleanError::Format("array total size overflow".into()))?;
        if total_size > tail.len() {
            return Err(OleanError::Format(format!(
                "pointer 0x{:016x} (+{} bytes) out of compacted region bounds",
                ptr, total_size
            )));
        }
        Ok(FastArrayView {
            len,
            data_bytes: &tail[24..total_size],
        })
    }

    #[inline(always)]
    pub fn read_string_bytes(&self, ptr: u64) -> Result<&[u8], OleanError> {
        let tail = self.tail_at(ptr)?;
        if tail.len() < 32 {
            return Err(OleanError::Format(format!(
                "pointer 0x{:016x} (+32 bytes) out of compacted region bounds",
                ptr
            )));
        }
        let tag = tail[7];
        if tag != LEAN_STRING_TAG {
            return Err(OleanError::Format(format!(
                "expected string (tag {}) at 0x{:x}, found tag {}",
                LEAN_STRING_TAG, ptr, tag
            )));
        }
        let size_u64 = u64::from_le_bytes(tail[8..16].try_into().unwrap());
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
        if total > tail.len() {
            return Err(OleanError::Format(format!(
                "pointer 0x{:016x} (+{} bytes) out of compacted region bounds",
                ptr, total
            )));
        }
        let payload = &tail[32..total];
        if payload[size - 1] != 0 {
            return Err(OleanError::Format(format!(
                "corrupt string at 0x{:x}: missing NUL terminator",
                ptr
            )));
        }
        Ok(&payload[..size - 1])
    }

    #[inline(always)]
    pub fn read_string(&self, ptr: u64) -> Result<&str, OleanError> {
        let raw = self.read_string_bytes(ptr)?;
        core::str::from_utf8(raw)
            .map_err(|_| OleanError::Format(format!("invalid UTF-8 in Lean string at 0x{:x}", ptr)))
    }

    #[inline(always)]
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
        let tail = self.tail_at(ptr)?;
        if tail.len() < 24 {
            return Err(OleanError::Format(format!(
                "pointer 0x{:016x} (+24 bytes) out of compacted region bounds",
                ptr
            )));
        }
        let tag = tail[7];
        if tag != LEAN_MPZ_TAG {
            return Err(OleanError::Format(format!(
                "expected MPZ (tag {}) at 0x{:x}, found tag {}",
                LEAN_MPZ_TAG, ptr, tag
            )));
        }
        let size = i32::from_le_bytes(tail[12..16].try_into().unwrap());
        let mp_d = u64::from_le_bytes(tail[16..24].try_into().unwrap());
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

    #[inline]
    pub fn read_list_ptrs(&self, ptr: u64) -> Result<Vec<u64>, OleanError> {
        let mut out = Vec::new();
        self.read_list_ptrs_into(ptr, &mut out)?;
        Ok(out)
    }

    #[inline]
    pub fn read_list_ptrs_into(&self, mut ptr: u64, out: &mut Vec<u64>) -> Result<(), OleanError> {
        out.clear();
        if Self::is_scalar(ptr) {
            return if Self::unbox_scalar(ptr) == 0 {
                Ok(())
            } else {
                Err(OleanError::Format(format!(
                    "unexpected scalar List tag {}",
                    Self::unbox_scalar(ptr)
                )))
            };
        }
        let mut seen = Visiting::default();
        loop {
            if Self::is_scalar(ptr) {
                if Self::unbox_scalar(ptr) == 0 {
                    return Ok(());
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
                0 => return Ok(()),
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
