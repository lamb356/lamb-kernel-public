//! The 8 explicit flat-arena primitives of `lamb-kernel-core`:
//! 1. `BumpArena`
//! 2. `FlatStack`
//! 3. `InternPool`
//! 4. `HashConsLevel`
//! 5. `HashConsExpr`
//! 6. `EnvTable` (+ `LocalCtx`)
//! 7. `MemoTable` (`DefEqMemo`, `WhnfMemo`, `InferMemo`)
//! 8. `BigNatSlice`
//!
//! All primitives operate strictly inside a caller-supplied `&mut [u32]` arena with
//! zero `alloc`, zero `unsafe`, zero floating point, zero recursion, and zero panics.

use core::cmp::Ordering;

use crate::ir::{DeclSafety, RedHints};
use crate::ErrorKind;

/// Universal sentinel for empty bucket chains / `None` offsets.
pub const SENTINEL: u32 = u32::MAX;

/// Maximum decimal digits produced by kernel `Nat.pow` reduction.
pub const MAX_REDUCED_DIGITS: usize = 512;

// ---------------------------------------------------------------------------
// Fast deterministic integer mixing (SplitMix / Murmur3, zero SipHash)
// ---------------------------------------------------------------------------

#[inline]
pub const fn hash_u32(mut x: u32) -> u32 {
    x ^= x >> 16;
    x = x.wrapping_mul(0x7feb_352d);
    x ^= x >> 15;
    x = x.wrapping_mul(0x846c_a68b);
    x ^= x >> 16;
    x
}

#[inline]
pub const fn hash_combine(h: u32, v: u32) -> u32 {
    let x = h.wrapping_mul(0x9e37_79b1).wrapping_add(v);
    x ^ (x >> 13)
}

#[inline]
pub const fn splitmix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[inline]
pub fn hash_bytes(bytes: &[u8]) -> u32 {
    let mut h: u32 = 0x811c_9dc5 ^ (bytes.len() as u32);
    let chunks = bytes.chunks_exact(4);
    let rem = chunks.remainder();
    for c in chunks {
        let w = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
        h = hash_combine(h, w);
    }
    if !rem.is_empty() {
        let b0 = rem.first().copied().unwrap_or(0);
        let b1 = rem.get(1).copied().unwrap_or(0);
        let b2 = rem.get(2).copied().unwrap_or(0);
        let w = u32::from_le_bytes([b0, b1, b2, 0]);
        h = hash_combine(h, w);
    }
    hash_u32(h)
}

#[inline]
pub fn floor_pow2(mut v: u32) -> u32 {
    if v == 0 {
        return 0;
    }
    v |= v >> 1;
    v |= v >> 2;
    v |= v >> 4;
    v |= v >> 8;
    v |= v >> 16;
    v - (v >> 1)
}

#[inline]
pub fn next_pow2_capped(v: u32, min_p2: u32, max_p2: u32) -> u32 {
    if max_p2 == 0 {
        return 0;
    }
    let lo = if min_p2 > max_p2 { max_p2 } else { min_p2 };
    let mut p = 1u32;
    while p < lo && p < max_p2 {
        p <<= 1;
    }
    while p < v && p < max_p2 {
        let Some(next) = p.checked_shl(1) else {
            break;
        };
        if next > max_p2 {
            break;
        }
        p = next;
    }
    p
}

// ===========================================================================
// 1. BumpArena — Double-ended checked flat `&mut [u32]` arena
// ===========================================================================

/// Double-ended flat `&mut [u32]` arena:
/// - Permanent allocations grow UP from `0..pos`.
/// - LIFO scratch allocations (`mark` / `reset`) grow DOWN from `top..cap`.
/// - Invariant `pos <= top <= cap`; `peak` tracks max `pos + (cap - top)`.
pub struct BumpArena<'a> {
    words: &'a mut [u32],
    pos: u32,
    top: u32,
    cap: u32,
    peak: u32,
}

impl<'a> BumpArena<'a> {
    pub fn new(words: &'a mut [u32]) -> Self {
        let cap = if words.len() >= (u32::MAX as usize) {
            u32::MAX - 1
        } else {
            words.len() as u32
        };
        Self {
            words,
            pos: 0,
            top: cap,
            cap,
            peak: 0,
        }
    }

    #[inline]
    pub fn cap(&self) -> u32 {
        self.cap
    }

    #[inline]
    pub(crate) fn words(&self) -> &[u32] {
        self.words
    }

    #[inline]
    pub(crate) fn words_mut(&mut self) -> &mut [u32] {
        self.words
    }

    #[inline]
    pub fn pos(&self) -> u32 {
        self.pos
    }

    #[inline]
    pub fn top(&self) -> u32 {
        self.top
    }

    #[inline]
    pub fn peak(&self) -> u32 {
        self.peak
    }

    #[inline]
    pub fn used(&self) -> u32 {
        self.pos.saturating_add(self.cap.saturating_sub(self.top))
    }

    #[inline]
    pub fn free_words(&self) -> u32 {
        self.top.saturating_sub(self.pos)
    }

    #[inline]
    fn update_peak(&mut self) {
        let u = self.used();
        if u > self.peak {
            self.peak = u;
        }
    }

    #[inline]
    pub fn alloc_perm(&mut self, n: u32) -> Result<u32, ErrorKind> {
        let end = self.pos.checked_add(n).ok_or(ErrorKind::ArenaOom)?;
        if end > self.top {
            return Err(ErrorKind::ArenaOom);
        }
        let off = self.pos;
        self.pos = end;
        self.update_peak();
        Ok(off)
    }

    pub fn alloc_perm_filled(&mut self, n: u32, fill: u32) -> Result<u32, ErrorKind> {
        let off = self.alloc_perm(n)?;
        self.fill_words(off, n, fill)?;
        Ok(off)
    }

    #[inline]
    pub fn alloc_perm_zeroed(&mut self, n: u32) -> Result<u32, ErrorKind> {
        self.alloc_perm_filled(n, 0)
    }

    pub fn alloc_perm_slice(&mut self, src: &[u32]) -> Result<u32, ErrorKind> {
        let n = u32::try_from(src.len()).map_err(|_| ErrorKind::ArenaOom)?;
        let off = self.alloc_perm(n)?;
        self.write_from(off, src)?;
        Ok(off)
    }

    /// Save the current LIFO scratch watermark (`top`).
    #[inline]
    pub fn mark(&self) -> u32 {
        self.top
    }

    /// Restore the LIFO scratch watermark (`top`) without affecting permanent allocations.
    #[inline]
    pub fn reset(&mut self, mark: u32) {
        if mark <= self.cap && mark >= self.top {
            self.top = mark;
        }
    }

    /// Reclaim permanent bump allocations at or above `new_pos`.
    /// Caller MUST first unlink hash chains and clear caches referencing offsets `>= new_pos`.
    #[inline]
    pub fn truncate_perm(&mut self, new_pos: u32) {
        if new_pos <= self.pos {
            self.pos = new_pos;
        }
    }

    #[inline]
    pub fn alloc_scratch(&mut self, n: u32) -> Result<u32, ErrorKind> {
        let new_top = self.top.checked_sub(n).ok_or(ErrorKind::ArenaOom)?;
        if new_top < self.pos {
            return Err(ErrorKind::ArenaOom);
        }
        self.top = new_top;
        self.update_peak();
        Ok(new_top)
    }

    pub fn alloc_scratch_filled(&mut self, n: u32, fill: u32) -> Result<u32, ErrorKind> {
        let off = self.alloc_scratch(n)?;
        self.fill_words(off, n, fill)?;
        Ok(off)
    }

    #[inline]
    pub fn alloc_scratch_zeroed(&mut self, n: u32) -> Result<u32, ErrorKind> {
        self.alloc_scratch_filled(n, 0)
    }

    pub fn alloc_scratch_slice(&mut self, src: &[u32]) -> Result<u32, ErrorKind> {
        let n = u32::try_from(src.len()).map_err(|_| ErrorKind::ArenaOom)?;
        let off = self.alloc_scratch(n)?;
        self.write_from(off, src)?;
        Ok(off)
    }

    #[inline]
    pub fn get(&self, idx: u32) -> Result<u32, ErrorKind> {
        #[cfg(miri)]
        {
            if idx < self.cap {
                Ok(self.words[idx as usize])
            } else {
                Err(ErrorKind::ArenaOom)
            }
        }
        #[cfg(not(miri))]
        {
            self.words
                .get(idx as usize)
                .copied()
                .ok_or(ErrorKind::ArenaOom)
        }
    }

    #[inline]
    pub fn set(&mut self, idx: u32, val: u32) -> Result<(), ErrorKind> {
        #[cfg(miri)]
        {
            if idx < self.cap {
                self.words[idx as usize] = val;
                Ok(())
            } else {
                Err(ErrorKind::ArenaOom)
            }
        }
        #[cfg(not(miri))]
        {
            let slot = self
                .words
                .get_mut(idx as usize)
                .ok_or(ErrorKind::ArenaOom)?;
            *slot = val;
            Ok(())
        }
    }

    #[inline]
    pub fn read_ref<const N: usize>(&self, off: u32) -> Result<&[u32; N], ErrorKind> {
        let n = u32::try_from(N).map_err(|_| ErrorKind::ArenaOom)?;
        let end = off.checked_add(n).ok_or(ErrorKind::ArenaOom)?;
        let src = self
            .words
            .get(off as usize..end as usize)
            .ok_or(ErrorKind::ArenaOom)?;
        src.try_into().map_err(|_| ErrorKind::ArenaOom)
    }

    #[inline]
    pub fn read_mut<const N: usize>(&mut self, off: u32) -> Result<&mut [u32; N], ErrorKind> {
        let n = u32::try_from(N).map_err(|_| ErrorKind::ArenaOom)?;
        let end = off.checked_add(n).ok_or(ErrorKind::ArenaOom)?;
        let dst = self
            .words
            .get_mut(off as usize..end as usize)
            .ok_or(ErrorKind::ArenaOom)?;
        dst.try_into().map_err(|_| ErrorKind::ArenaOom)
    }

    #[inline]
    pub fn read_arr<const N: usize>(&self, off: u32) -> Result<[u32; N], ErrorKind> {
        Ok(*self.read_ref::<N>(off)?)
    }

    #[inline]
    pub fn write_arr<const N: usize>(&mut self, off: u32, vals: &[u32; N]) -> Result<(), ErrorKind> {
        *self.read_mut::<N>(off)? = *vals;
        Ok(())
    }

    #[inline]
    pub fn read_into(&self, off: u32, dst: &mut [u32]) -> Result<(), ErrorKind> {
        let n = u32::try_from(dst.len()).map_err(|_| ErrorKind::ArenaOom)?;
        let end = off.checked_add(n).ok_or(ErrorKind::ArenaOom)?;
        let src = self
            .words
            .get(off as usize..end as usize)
            .ok_or(ErrorKind::ArenaOom)?;
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d = s;
        }
        Ok(())
    }

    #[inline]
    pub fn write_from(&mut self, off: u32, src: &[u32]) -> Result<(), ErrorKind> {
        let n = u32::try_from(src.len()).map_err(|_| ErrorKind::ArenaOom)?;
        let end = off.checked_add(n).ok_or(ErrorKind::ArenaOom)?;
        let dst = self
            .words
            .get_mut(off as usize..end as usize)
            .ok_or(ErrorKind::ArenaOom)?;
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d = s;
        }
        Ok(())
    }

    #[inline]
    pub fn fill_words(&mut self, off: u32, len: u32, val: u32) -> Result<(), ErrorKind> {
        let end = off.checked_add(len).ok_or(ErrorKind::ArenaOom)?;
        let dst = self
            .words
            .get_mut(off as usize..end as usize)
            .ok_or(ErrorKind::ArenaOom)?;
        dst.fill(val);
        Ok(())
    }

    #[inline]
    pub fn slice(&self, off: u32, len: u32) -> Result<&[u32], ErrorKind> {
        let end = off.checked_add(len).ok_or(ErrorKind::ArenaOom)?;
        self.words
            .get(off as usize..end as usize)
            .ok_or(ErrorKind::ArenaOom)
    }

    #[inline]
    pub fn slice_mut(&mut self, off: u32, len: u32) -> Result<&mut [u32], ErrorKind> {
        let end = off.checked_add(len).ok_or(ErrorKind::ArenaOom)?;
        self.words
            .get_mut(off as usize..end as usize)
            .ok_or(ErrorKind::ArenaOom)
    }

    pub fn copy_within_words(&mut self, src: u32, dst: u32, len: u32) -> Result<(), ErrorKind> {
        let s1 = src.checked_add(len).ok_or(ErrorKind::ArenaOom)?;
        let d1 = dst.checked_add(len).ok_or(ErrorKind::ArenaOom)?;
        if s1 as usize > self.words.len() || d1 as usize > self.words.len() {
            return Err(ErrorKind::ArenaOom);
        }
        let s = src as usize;
        let d = dst as usize;
        let n = len as usize;
        if d <= s {
            let mut i = 0usize;
            while i < n {
                if let Some(&v) = self.words.get(s + i) {
                    if let Some(slot) = self.words.get_mut(d + i) {
                        *slot = v;
                    }
                }
                i += 1;
            }
        } else {
            let mut i = n;
            while i > 0 {
                i -= 1;
                if let Some(&v) = self.words.get(s + i) {
                    if let Some(slot) = self.words.get_mut(d + i) {
                        *slot = v;
                    }
                }
            }
        }
        Ok(())
    }
}

// ===========================================================================
// 2. FlatStack — Fixed-region iterative worklist / call-frame stack in arena
// ===========================================================================

/// Explicit `u32` stack carved inside `BumpArena` for all iterative traversals
/// and Kernel VM call frames (100% zero Rust recursion).
#[derive(Debug, Clone, Copy)]
pub struct FlatStack {
    base: u32,
    cap: u32,
    sp: u32,
}

impl FlatStack {
    pub fn new_in(arena: &mut BumpArena<'_>, cap: u32) -> Result<Self, ErrorKind> {
        let base = arena.alloc_perm(cap)?;
        Ok(Self { base, cap, sp: 0 })
    }

    #[inline]
    pub fn len(&self) -> u32 {
        self.sp
    }

    #[inline]
    pub fn cap(&self) -> u32 {
        self.cap
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.sp == 0
    }

    #[inline]
    pub fn clear(&mut self) {
        self.sp = 0;
    }

    #[inline]
    pub fn truncate(&mut self, new_sp: u32) {
        if new_sp <= self.sp {
            self.sp = new_sp;
        }
    }

    #[inline]
    pub fn push(&mut self, arena: &mut BumpArena<'_>, v: u32) -> Result<(), ErrorKind> {
        if self.sp >= self.cap {
            return Err(ErrorKind::StackOverflow);
        }
        let idx = self.base.checked_add(self.sp).ok_or(ErrorKind::StackOverflow)?;
        arena.set(idx, v)?;
        self.sp += 1;
        Ok(())
    }

    #[inline]
    pub fn push_arr<const N: usize>(
        &mut self,
        arena: &mut BumpArena<'_>,
        vals: &[u32; N],
    ) -> Result<(), ErrorKind> {
        let n = u32::try_from(N).map_err(|_| ErrorKind::StackOverflow)?;
        let new_sp = self.sp.checked_add(n).ok_or(ErrorKind::StackOverflow)?;
        if new_sp > self.cap {
            return Err(ErrorKind::StackOverflow);
        }
        let off = self.base.checked_add(self.sp).ok_or(ErrorKind::StackOverflow)?;
        arena.write_arr(off, vals)?;
        self.sp = new_sp;
        Ok(())
    }

    #[inline]
    pub fn push_slice(&mut self, arena: &mut BumpArena<'_>, vals: &[u32]) -> Result<(), ErrorKind> {
        let n = u32::try_from(vals.len()).map_err(|_| ErrorKind::StackOverflow)?;
        let new_sp = self.sp.checked_add(n).ok_or(ErrorKind::StackOverflow)?;
        if new_sp > self.cap {
            return Err(ErrorKind::StackOverflow);
        }
        let off = self.base.checked_add(self.sp).ok_or(ErrorKind::StackOverflow)?;
        arena.write_from(off, vals)?;
        self.sp = new_sp;
        Ok(())
    }

    #[inline]
    pub fn pop(&mut self, arena: &BumpArena<'_>) -> Result<u32, ErrorKind> {
        if self.sp == 0 {
            return Err(ErrorKind::StackOverflow);
        }
        self.sp -= 1;
        let idx = self.base.checked_add(self.sp).ok_or(ErrorKind::StackOverflow)?;
        arena.get(idx)
    }

    #[inline]
    pub fn pop_arr<const N: usize>(&mut self, arena: &BumpArena<'_>) -> Result<[u32; N], ErrorKind> {
        let n = u32::try_from(N).map_err(|_| ErrorKind::StackOverflow)?;
        if self.sp < n {
            return Err(ErrorKind::StackOverflow);
        }
        self.sp -= n;
        let off = self.base.checked_add(self.sp).ok_or(ErrorKind::StackOverflow)?;
        arena.read_arr::<N>(off)
    }

    #[inline]
    pub fn pop_slice(&mut self, arena: &BumpArena<'_>, dst: &mut [u32]) -> Result<(), ErrorKind> {
        let n = u32::try_from(dst.len()).map_err(|_| ErrorKind::StackOverflow)?;
        if self.sp < n {
            return Err(ErrorKind::StackOverflow);
        }
        self.sp -= n;
        let off = self.base.checked_add(self.sp).ok_or(ErrorKind::StackOverflow)?;
        arena.read_into(off, dst)?;
        Ok(())
    }

    #[inline]
    pub fn peek(&self, arena: &BumpArena<'_>) -> Result<u32, ErrorKind> {
        if self.sp == 0 {
            return Err(ErrorKind::StackOverflow);
        }
        let idx = self
            .base
            .checked_add(self.sp - 1)
            .ok_or(ErrorKind::StackOverflow)?;
        arena.get(idx)
    }

    #[inline]
    pub fn peek_at(&self, arena: &BumpArena<'_>, offset_from_top: u32) -> Result<u32, ErrorKind> {
        if offset_from_top >= self.sp {
            return Err(ErrorKind::StackOverflow);
        }
        let idx = self
            .base
            .checked_add(self.sp - 1 - offset_from_top)
            .ok_or(ErrorKind::StackOverflow)?;
        arena.get(idx)
    }
}

// ===========================================================================
// 3. InternPool — Intrusive-chained hash-consed byte/UTF-8 Strings & Names
// ===========================================================================

pub const NAME_ANON: u32 = 0;
pub const NAME_STR: u32 = 1;
pub const NAME_NUM: u32 = 2;
const NAME_FLAG_SORRY_AX: u32 = 1 << 8;
const NAME_NODE_WORDS: u32 = 6; // [tag_flags, parent, a, b, hash, next]
const STR_HDR_WORDS: u32 = 3; // [byte_len, hash, next, packed_bytes...]

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameView {
    Anon,
    Str { parent: u32, str_id: u32 },
    Num { parent: u32, num: u64 },
}

/// Intrusive-chained hash-consed `Name` and byte/string/NatLit pool inside `BumpArena`.
#[derive(Debug, Clone, Copy)]
pub struct InternPool {
    str_buckets_off: u32,
    str_buckets_mask: u32,
    name_buckets_off: u32,
    name_buckets_mask: u32,
    anon_id: u32,
}

impl InternPool {
    pub fn new_in(
        arena: &mut BumpArena<'_>,
        str_buckets_pow2: u32,
        name_buckets_pow2: u32,
    ) -> Result<Self, ErrorKind> {
        if str_buckets_pow2 == 0
            || !str_buckets_pow2.is_power_of_two()
            || name_buckets_pow2 == 0
            || !name_buckets_pow2.is_power_of_two()
        {
            return Err(ErrorKind::ArenaOom);
        }
        let str_buckets_off = arena.alloc_perm_filled(str_buckets_pow2, SENTINEL)?;
        let name_buckets_off = arena.alloc_perm_filled(name_buckets_pow2, SENTINEL)?;
        let mut pool = Self {
            str_buckets_off,
            str_buckets_mask: str_buckets_pow2 - 1,
            name_buckets_off,
            name_buckets_mask: name_buckets_pow2 - 1,
            anon_id: SENTINEL,
        };
        let anon_id = pool.intern_name_raw(arena, NAME_ANON, 0, 0, 0)?;
        pool.anon_id = anon_id;
        Ok(pool)
    }

    #[inline]
    pub fn anon_id(&self) -> u32 {
        self.anon_id
    }

    // --- Interned Byte / UTF-8 Strings ---

    pub fn intern_bytes(&mut self, arena: &mut BumpArena<'_>, bytes: &[u8]) -> Result<u32, ErrorKind> {
        let byte_len = u32::try_from(bytes.len()).map_err(|_| ErrorKind::ArenaOom)?;
        let h = hash_bytes(bytes);
        let b_idx = self.str_buckets_off + (h & self.str_buckets_mask);
        let mut cur = arena.get(b_idx)?;
        while cur != SENTINEL {
            if arena.get(cur + 1)? == h
                && arena.get(cur)? == byte_len
                && self.str_eq_bytes(arena, cur, bytes)?
            {
                return Ok(cur);
            }
            cur = arena.get(cur + 2)?;
        }
        let n_data_words = byte_len.checked_add(3).ok_or(ErrorKind::ArenaOom)? / 4;
        let total = STR_HDR_WORDS
            .checked_add(n_data_words)
            .ok_or(ErrorKind::ArenaOom)?;
        let off = arena.alloc_perm(total)?;
        let prev_head = arena.get(b_idx)?;
        arena.set(off, byte_len)?;
        arena.set(off + 1, h)?;
        arena.set(off + 2, prev_head)?;
        let mut wi = 0u32;
        let chunks = bytes.chunks_exact(4);
        let rem = chunks.remainder();
        for c in chunks {
            arena.set(off + STR_HDR_WORDS + wi, u32::from_le_bytes([c[0], c[1], c[2], c[3]]))?;
            wi += 1;
        }
        if !rem.is_empty() {
            let b0 = rem.first().copied().unwrap_or(0);
            let b1 = rem.get(1).copied().unwrap_or(0);
            let b2 = rem.get(2).copied().unwrap_or(0);
            arena.set(off + STR_HDR_WORDS + wi, u32::from_le_bytes([b0, b1, b2, 0]))?;
        }
        arena.set(b_idx, off)?;
        Ok(off)
    }

    #[inline]
    pub fn intern_str(&mut self, arena: &mut BumpArena<'_>, s: &str) -> Result<u32, ErrorKind> {
        self.intern_bytes(arena, s.as_bytes())
    }

    #[inline]
    pub fn str_len(&self, arena: &BumpArena<'_>, str_id: u32) -> Result<u32, ErrorKind> {
        arena.get(str_id)
    }

    #[inline]
    pub fn str_byte_at(&self, arena: &BumpArena<'_>, str_id: u32, byte_idx: u32) -> Result<u8, ErrorKind> {
        let len = arena.get(str_id)?;
        if byte_idx >= len {
            return Err(ErrorKind::ArenaOom);
        }
        let word = arena.get(str_id + STR_HDR_WORDS + (byte_idx >> 2))?;
        let shift = (byte_idx & 3) * 8;
        Ok(((word >> shift) & 0xff) as u8)
    }

    pub fn str_eq_bytes(&self, arena: &BumpArena<'_>, str_id: u32, bytes: &[u8]) -> Result<bool, ErrorKind> {
        let len = arena.get(str_id)?;
        if (len as usize) != bytes.len() {
            return Ok(false);
        }
        let base = str_id + STR_HDR_WORDS;
        let mut wi = 0u32;
        let chunks = bytes.chunks_exact(4);
        let rem = chunks.remainder();
        for c in chunks {
            if arena.get(base + wi)? != u32::from_le_bytes([c[0], c[1], c[2], c[3]]) {
                return Ok(false);
            }
            wi += 1;
        }
        if !rem.is_empty() {
            let b0 = rem.first().copied().unwrap_or(0);
            let b1 = rem.get(1).copied().unwrap_or(0);
            let b2 = rem.get(2).copied().unwrap_or(0);
            if arena.get(base + wi)? != u32::from_le_bytes([b0, b1, b2, 0]) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Decode the UTF-8 scalar value ending immediately before `end_pos` (for zero-alloc reverse char iteration).
    /// Returns `(scalar_u32, new_end_pos)`.
    pub fn prev_utf8_char(
        &self,
        arena: &BumpArena<'_>,
        str_id: u32,
        end_pos: u32,
    ) -> Result<Option<(u32, u32)>, ErrorKind> {
        if end_pos == 0 {
            return Ok(None);
        }
        let mut start = end_pos - 1;
        let mut back = 0u32;
        while start > 0 && back < 3 {
            let b = self.str_byte_at(arena, str_id, start)?;
            if (b & 0xC0) != 0x80 {
                break;
            }
            start -= 1;
            back += 1;
        }
        let b0 = self.str_byte_at(arena, str_id, start)?;
        let cp = if (b0 & 0x80) == 0 {
            b0 as u32
        } else if (b0 & 0xE0) == 0xC0 && start + 1 < end_pos {
            let b1 = self.str_byte_at(arena, str_id, start + 1)?;
            (((b0 & 0x1F) as u32) << 6) | ((b1 & 0x3F) as u32)
        } else if (b0 & 0xF0) == 0xE0 && start + 2 < end_pos {
            let b1 = self.str_byte_at(arena, str_id, start + 1)?;
            let b2 = self.str_byte_at(arena, str_id, start + 2)?;
            (((b0 & 0x0F) as u32) << 12) | (((b1 & 0x3F) as u32) << 6) | ((b2 & 0x3F) as u32)
        } else if (b0 & 0xF8) == 0xF0 && start + 3 < end_pos {
            let b1 = self.str_byte_at(arena, str_id, start + 1)?;
            let b2 = self.str_byte_at(arena, str_id, start + 2)?;
            let b3 = self.str_byte_at(arena, str_id, start + 3)?;
            (((b0 & 0x07) as u32) << 18)
                | (((b1 & 0x3F) as u32) << 12)
                | (((b2 & 0x3F) as u32) << 6)
                | ((b3 & 0x3F) as u32)
        } else {
            return Err(ErrorKind::MalformedIr);
        };
        Ok(Some((cp, start)))
    }

    // --- Interned Names ---

    fn intern_name_raw(
        &mut self,
        arena: &mut BumpArena<'_>,
        tag_flags: u32,
        parent: u32,
        a: u32,
        b: u32,
    ) -> Result<u32, ErrorKind> {
        let tag = tag_flags & 0xff;
        let mut h = hash_combine(tag, parent);
        h = hash_combine(h, a);
        h = hash_u32(hash_combine(h, b));
        let b_idx = self.name_buckets_off + (h & self.name_buckets_mask);
        let mut cur = arena.get(b_idx)?;
        while cur != SENTINEL {
            let n = arena.read_arr::<6>(cur)?;
            if n[4] == h && (n[0] & 0xff) == tag && n[1] == parent && n[2] == a && n[3] == b {
                return Ok(cur);
            }
            cur = n[5];
        }
        let off = arena.alloc_perm(NAME_NODE_WORDS)?;
        let prev_head = arena.get(b_idx)?;
        arena.set(off, tag_flags)?;
        arena.set(off + 1, parent)?;
        arena.set(off + 2, a)?;
        arena.set(off + 3, b)?;
        arena.set(off + 4, h)?;
        arena.set(off + 5, prev_head)?;
        arena.set(b_idx, off)?;
        Ok(off)
    }

    pub fn intern_name_bytes(
        &mut self,
        arena: &mut BumpArena<'_>,
        parent: u32,
        seg: &[u8],
    ) -> Result<u32, ErrorKind> {
        let str_id = self.intern_bytes(arena, seg)?;
        let is_sorry = seg.len() >= 7
            && (seg.len() == 7 || seg.get(seg.len() - 8) == Some(&b'.'))
            && match seg.get(seg.len() - 7..) {
                Some(t) => {
                    let want = b"sorryAx";
                    let mut eq = t.len() == 7;
                    let mut i = 0usize;
                    while eq && i < 7 {
                        if t.get(i) != want.get(i) {
                            eq = false;
                        }
                        i += 1;
                    }
                    eq
                }
                None => false,
            };
        let tf = NAME_STR | if is_sorry { NAME_FLAG_SORRY_AX } else { 0 };
        self.intern_name_raw(arena, tf, parent, str_id, 0)
    }

    pub fn intern_name_str(
        &mut self,
        arena: &mut BumpArena<'_>,
        parent: u32,
        seg: &str,
    ) -> Result<u32, ErrorKind> {
        self.intern_name_bytes(arena, parent, seg.as_bytes())
    }

    pub fn intern_name_num(
        &mut self,
        arena: &mut BumpArena<'_>,
        parent: u32,
        num: u64,
    ) -> Result<u32, ErrorKind> {
        self.intern_name_raw(arena, NAME_NUM, parent, num as u32, (num >> 32) as u32)
    }

    pub fn intern_path(
        &mut self,
        arena: &mut BumpArena<'_>,
        segs: &[&str],
    ) -> Result<u32, ErrorKind> {
        let mut cur = self.anon_id;
        for &s in segs {
            cur = self.intern_name_str(arena, cur, s)?;
        }
        Ok(cur)
    }

    #[inline]
    pub fn is_sorry_ax(&self, arena: &BumpArena<'_>, name_id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(name_id)? & NAME_FLAG_SORRY_AX) != 0)
    }

    pub fn name_view(&self, arena: &BumpArena<'_>, name_id: u32) -> Result<NameView, ErrorKind> {
        let tag = arena.get(name_id)? & 0xff;
        let parent = arena.get(name_id + 1)?;
        let a = arena.get(name_id + 2)?;
        let b = arena.get(name_id + 3)?;
        match tag {
            NAME_ANON => Ok(NameView::Anon),
            NAME_STR => Ok(NameView::Str { parent, str_id: a }),
            NAME_NUM => Ok(NameView::Num {
                parent,
                num: ((b as u64) << 32) | (a as u64),
            }),
            _ => Err(ErrorKind::MalformedIr),
        }
    }

    /// Unlink all string and name nodes allocated at or above `mark_pos`.
    pub fn reclaim_above(
        &mut self,
        arena: &mut BumpArena<'_>,
        mark_pos: u32,
    ) -> Result<(), ErrorKind> {
        let n_str = self.str_buckets_mask + 1;
        let mut i = 0u32;
        while i < n_str {
            let b_idx = self.str_buckets_off + i;
            let mut cur = arena.get(b_idx)?;
            if cur != SENTINEL && cur >= mark_pos {
                while cur != SENTINEL && cur >= mark_pos {
                    cur = arena.get(cur + 2)?;
                }
                arena.set(b_idx, cur)?;
            }
            i += 1;
        }
        let n_nm = self.name_buckets_mask + 1;
        let mut j = 0u32;
        while j < n_nm {
            let b_idx = self.name_buckets_off + j;
            let mut cur = arena.get(b_idx)?;
            if cur != SENTINEL && cur >= mark_pos {
                while cur != SENTINEL && cur >= mark_pos {
                    cur = arena.get(cur + 5)?;
                }
                arena.set(b_idx, cur)?;
            }
            j += 1;
        }
        Ok(())
    }
}

// ===========================================================================
// 4. HashConsLevel — Intrusive-chained hash-consed universe Level DAG
// ===========================================================================

pub const LVL_ZERO: u32 = 0;
pub const LVL_SUCC: u32 = 1;
pub const LVL_MAX: u32 = 2;
pub const LVL_IMAX: u32 = 3;
pub const LVL_PARAM: u32 = 4;

pub const LVL_FLAG_IS_ZERO: u32 = 1 << 4;
pub const LVL_FLAG_IS_NOT_ZERO: u32 = 1 << 5;
pub const LVL_FLAG_HAS_PARAM: u32 = 1 << 6;
pub const LVL_FLAG_HAS_IMAX: u32 = 1 << 7;
pub const LVL_FLAG_NORMALIZED: u32 = 1 << 8;

const LVL_NODE_WORDS: u32 = 5; // [tag_flags, a, b, hash, next]

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LevelView {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Intrusive-chained hash-consed universe `Level` DAG inside `BumpArena`.
#[derive(Debug, Clone, Copy)]
pub struct HashConsLevel {
    buckets_off: u32,
    buckets_mask: u32,
    lvl_zero: u32,
}

impl HashConsLevel {
    pub fn new_in(arena: &mut BumpArena<'_>, buckets_pow2: u32) -> Result<Self, ErrorKind> {
        if buckets_pow2 == 0 || !buckets_pow2.is_power_of_two() {
            return Err(ErrorKind::ArenaOom);
        }
        let buckets_off = arena.alloc_perm_filled(buckets_pow2, SENTINEL)?;
        let mut hcl = Self {
            buckets_off,
            buckets_mask: buckets_pow2 - 1,
            lvl_zero: SENTINEL,
        };
        let z = hcl.intern_raw(
            arena,
            LVL_ZERO | LVL_FLAG_IS_ZERO | LVL_FLAG_NORMALIZED,
            0,
            0,
        )?;
        hcl.lvl_zero = z;
        Ok(hcl)
    }

    #[inline]
    pub fn lvl_zero(&self) -> u32 {
        self.lvl_zero
    }

    fn intern_raw(
        &mut self,
        arena: &mut BumpArena<'_>,
        tag_flags: u32,
        a: u32,
        b: u32,
    ) -> Result<u32, ErrorKind> {
        let tag = tag_flags & 0xf;
        let h = hash_u32(hash_combine(hash_combine(tag, a), b));
        let b_idx = self.buckets_off + (h & self.buckets_mask);
        let mut cur = arena.get(b_idx)?;
        while cur != SENTINEL {
            let n = arena.read_arr::<5>(cur)?;
            if n[3] == h && (n[0] & 0xf) == tag && n[1] == a && n[2] == b {
                return Ok(cur);
            }
            cur = n[4];
        }
        let off = arena.alloc_perm(LVL_NODE_WORDS)?;
        let prev = arena.get(b_idx)?;
        arena.set(off, tag_flags)?;
        arena.set(off + 1, a)?;
        arena.set(off + 2, b)?;
        arena.set(off + 3, h)?;
        arena.set(off + 4, prev)?;
        arena.set(b_idx, off)?;
        Ok(off)
    }

    #[inline]
    pub fn flags(&self, arena: &BumpArena<'_>, id: u32) -> Result<u32, ErrorKind> {
        arena.get(id)
    }

    #[inline]
    pub fn is_zero(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(id)? & LVL_FLAG_IS_ZERO) != 0)
    }

    #[inline]
    pub fn is_not_zero(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(id)? & LVL_FLAG_IS_NOT_ZERO) != 0)
    }

    #[inline]
    pub fn has_param(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(id)? & LVL_FLAG_HAS_PARAM) != 0)
    }

    #[inline]
    pub fn has_imax(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(id)? & LVL_FLAG_HAS_IMAX) != 0)
    }

    #[inline]
    pub fn is_normalized(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(id)? & LVL_FLAG_NORMALIZED) != 0)
    }

    #[inline]
    pub fn view(&self, arena: &BumpArena<'_>, id: u32) -> Result<LevelView, ErrorKind> {
        let w0 = arena.get(id)?;
        let a = arena.get(id + 1)?;
        let b = arena.get(id + 2)?;
        match w0 & 0xf {
            LVL_ZERO => Ok(LevelView::Zero),
            LVL_SUCC => Ok(LevelView::Succ(a)),
            LVL_MAX => Ok(LevelView::Max(a, b)),
            LVL_IMAX => Ok(LevelView::IMax(a, b)),
            LVL_PARAM => Ok(LevelView::Param(a)),
            _ => Err(ErrorKind::MalformedIr),
        }
    }

    pub fn mk_succ(&mut self, arena: &mut BumpArena<'_>, a: u32) -> Result<u32, ErrorKind> {
        let af = arena.get(a)?;
        let flags = LVL_SUCC
            | LVL_FLAG_IS_NOT_ZERO
            | (af & (LVL_FLAG_HAS_PARAM | LVL_FLAG_HAS_IMAX | LVL_FLAG_NORMALIZED));
        self.intern_raw(arena, flags, a, 0)
    }

    pub fn mk_max_raw(
        &mut self,
        arena: &mut BumpArena<'_>,
        a: u32,
        b: u32,
        normalized: bool,
    ) -> Result<u32, ErrorKind> {
        let af = arena.get(a)?;
        let bf = arena.get(b)?;
        let is_z = if (af & LVL_FLAG_IS_ZERO) != 0 && (bf & LVL_FLAG_IS_ZERO) != 0 {
            LVL_FLAG_IS_ZERO
        } else {
            0
        };
        let is_nz = if (af & LVL_FLAG_IS_NOT_ZERO) != 0 || (bf & LVL_FLAG_IS_NOT_ZERO) != 0 {
            LVL_FLAG_IS_NOT_ZERO
        } else {
            0
        };
        let prop = (af | bf) & (LVL_FLAG_HAS_PARAM | LVL_FLAG_HAS_IMAX);
        let norm = if normalized
            && (af & LVL_FLAG_NORMALIZED) != 0
            && (bf & LVL_FLAG_NORMALIZED) != 0
        {
            LVL_FLAG_NORMALIZED
        } else {
            0
        };
        self.intern_raw(arena, LVL_MAX | is_z | is_nz | prop | norm, a, b)
    }

    pub fn mk_imax_raw(
        &mut self,
        arena: &mut BumpArena<'_>,
        a: u32,
        b: u32,
        normalized: bool,
    ) -> Result<u32, ErrorKind> {
        let af = arena.get(a)?;
        let bf = arena.get(b)?;
        let is_z = bf & LVL_FLAG_IS_ZERO;
        let is_nz = bf & LVL_FLAG_IS_NOT_ZERO;
        let has_p = (af | bf) & LVL_FLAG_HAS_PARAM;
        let norm = if normalized
            && (af & LVL_FLAG_NORMALIZED) != 0
            && (bf & LVL_FLAG_NORMALIZED) != 0
        {
            LVL_FLAG_NORMALIZED
        } else {
            0
        };
        self.intern_raw(
            arena,
            LVL_IMAX | is_z | is_nz | has_p | LVL_FLAG_HAS_IMAX | norm,
            a,
            b,
        )
    }

    pub fn mk_param(&mut self, arena: &mut BumpArena<'_>, name_id: u32) -> Result<u32, ErrorKind> {
        self.intern_raw(
            arena,
            LVL_PARAM | LVL_FLAG_HAS_PARAM | LVL_FLAG_NORMALIZED,
            name_id,
            0,
        )
    }

    /// Unlink all universe level nodes allocated at or above `mark_pos`.
    pub fn reclaim_above(
        &mut self,
        arena: &mut BumpArena<'_>,
        mark_pos: u32,
    ) -> Result<(), ErrorKind> {
        let n = self.buckets_mask + 1;
        let mut i = 0u32;
        while i < n {
            let b_idx = self.buckets_off + i;
            let mut cur = arena.get(b_idx)?;
            if cur != SENTINEL && cur >= mark_pos {
                while cur != SENTINEL && cur >= mark_pos {
                    cur = arena.get(cur + 4)?;
                }
                arena.set(b_idx, cur)?;
            }
            i += 1;
        }
        Ok(())
    }
}

// ===========================================================================
// 5. HashConsExpr — Intrusive-chained hash-consed 8-word Expr DAG
// ===========================================================================

pub const EXPR_BVAR: u32 = 0;
pub const EXPR_FVAR: u32 = 1;
pub const EXPR_SORT: u32 = 2;
pub const EXPR_CONST: u32 = 3;
pub const EXPR_APP: u32 = 4;
pub const EXPR_LAM: u32 = 5;
pub const EXPR_FORALL: u32 = 6;
pub const EXPR_LET: u32 = 7;
pub const EXPR_LIT_NAT: u32 = 8;
pub const EXPR_LIT_STR: u32 = 9;
pub const EXPR_PROJ: u32 = 10;

pub const EXPR_FLAG_HAS_FVAR: u32 = 1 << 8;
pub const EXPR_FLAG_HAS_LPARAM: u32 = 1 << 9;
pub const EXPR_FVAR_RANGE_SHIFT: u32 = 10;
pub const EXPR_FVAR_RANGE_SAT: u32 = (1 << 22) - 1;
const EXPR_FVAR_RANGE_MASK: u32 = EXPR_FVAR_RANGE_SAT << EXPR_FVAR_RANGE_SHIFT;

#[inline]
const fn max_fvar_range_bits(w0_a: u32, w0_b: u32) -> u32 {
    let ra = w0_a & EXPR_FVAR_RANGE_MASK;
    let rb = w0_b & EXPR_FVAR_RANGE_MASK;
    if ra >= rb { ra } else { rb }
}

const EXPR_NODE_WORDS: u32 = 6; // [tag_flags, a, b, c, lbr, cached_ty]
const SMALL_BVAR_CACHE_LEN: u32 = 32;
const SMALL_FVAR_CACHE_LEN: u32 = 64;
const SMALL_CACHE_WORDS: u32 = SMALL_BVAR_CACHE_LEN + SMALL_FVAR_CACHE_LEN;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprView {
    BVar(u32),
    FVar(u32),
    Sort(u32),
    Const { name: u32, ls_off: u32, ls_len: u32 },
    App { fn_id: u32, arg_id: u32 },
    Lam { name: u32, bi: u32, ty: u32, body: u32 },
    Forall { name: u32, bi: u32, ty: u32, body: u32 },
    Let { name: u32, non_dep: bool, ty: u32, val: u32, body: u32 },
    LitNat(u32),
    LitStr(u32),
    Proj { sname: u32, idx: u32, s: u32 },
}

/// Exact two-tier open-addressed `(tag8 << shift) | node_id` hash-consed 6-word (24-byte)
/// `Expr` DAG inside `BumpArena`:
/// - `perm_tbl`: permanent IR-surface nodes (`< perm_floor`), skipped in O(1) whenever any
///   child is ephemeral (`>= perm_floor`), never cleared during proof reclaims!
/// - `ephem_tbl`: ephemeral nodes (`>= perm_floor`), reclaimed via a single sequential `memset`
///   with zero linked-list chases!
/// - Packed upper-byte hash tag rejects 99.6% of collisions in-cache without touching nodes!
#[derive(Debug, Clone, Copy)]
pub struct HashConsExpr {
    perm_tbl_off: u32,
    perm_mask: u32,
    perm_count: u32,
    ephem_tbl_off: u32,
    ephem_mask: u32,
    ephem_count: u32,
    small_cache_off: u32,
    perm_frozen: bool,
    perm_floor: u32,
    tag_shift: u32,
    id_mask: u32,
}

impl HashConsExpr {
    pub fn new_in(arena: &mut BumpArena<'_>, buckets_pow2: u32) -> Result<Self, ErrorKind> {
        let perm_pow2 = (buckets_pow2 / 4).max(4);
        Self::new_in_tiered(arena, perm_pow2, buckets_pow2.max(4))
    }

    pub fn new_in_tiered(
        arena: &mut BumpArena<'_>,
        perm_pow2: u32,
        ephem_pow2: u32,
    ) -> Result<Self, ErrorKind> {
        if perm_pow2 == 0
            || !perm_pow2.is_power_of_two()
            || ephem_pow2 == 0
            || !ephem_pow2.is_power_of_two()
        {
            return Err(ErrorKind::ArenaOom);
        }
        // `0` is empty slot (all expr nodes are allocated after tables, so off >= 8 > 0).
        let perm_tbl_off = arena.alloc_perm_zeroed(perm_pow2)?;
        let ephem_tbl_off = arena.alloc_perm_zeroed(ephem_pow2)?;
        let small_cache_off = if arena.free_words() >= SMALL_CACHE_WORDS + 256 {
            arena.alloc_perm_filled(SMALL_CACHE_WORDS, SENTINEL)?
        } else {
            SENTINEL
        };
        let cap = arena.cap();
        let (tag_shift, id_mask) = if cap <= (1 << 24) {
            (24u32, (1u32 << 24) - 1)
        } else if cap <= (1 << 27) {
            (27u32, (1u32 << 27) - 1)
        } else {
            (32u32, u32::MAX)
        };
        Ok(Self {
            perm_tbl_off,
            perm_mask: perm_pow2 - 1,
            perm_count: 0,
            ephem_tbl_off,
            ephem_mask: ephem_pow2 - 1,
            ephem_count: 0,
            small_cache_off,
            perm_frozen: false,
            perm_floor: 0,
            tag_shift,
            id_mask,
        })
    }

    /// Freeze `perm_tbl` at `floor`: all subsequent allocations go into `ephem_tbl`, and any
    /// lookup with a child `>= floor` skips `perm_tbl` in O(1)!
    #[inline]
    pub fn freeze_perm(&mut self, floor: u32) {
        self.perm_frozen = true;
        self.perm_floor = floor;
    }

    /// Returns `true` when `ephem_tbl` exceeds ~50% load factor so a fast sequential reclaim
    /// should run between declarations to keep average probe length ~1.2!
    #[inline]
    pub fn ephem_load_high(&self) -> bool {
        let cap = self.ephem_mask + 1;
        cap >= 1024 && self.ephem_count >= (cap >> 1)
    }

    #[inline]
    fn tag_bits(&self, h: u32) -> u32 {
        if self.tag_shift < 32 {
            (h >> self.tag_shift) << self.tag_shift
        } else {
            0
        }
    }

    #[inline]
    fn pack_entry(&self, h: u32, node_id: u32) -> u32 {
        self.tag_bits(h) | (node_id & self.id_mask)
    }

    #[inline]
    fn probe_insert_raw(
        tbl_off: u32,
        mask: u32,
        count: &mut u32,
        arena: &mut BumpArena<'_>,
        h: u32,
        entry: u32,
    ) -> Result<(), ErrorKind> {
        let cap = mask + 1;
        // Never exceed 75% load so triangular probing stays O(1) with zero primary clustering
        if *count >= cap - (cap >> 2).max(1) {
            return Ok(());
        }
        let mut slot = h & mask;
        let mut step = 1u32;
        loop {
            let cur = arena.get(tbl_off + slot)?;
            if cur == 0 {
                arena.set(tbl_off + slot, entry)?;
                *count += 1;
                return Ok(());
            }
            slot = (slot + step) & mask;
            step += 1;
        }
    }

    #[inline]
    fn insert_entry(
        &mut self,
        arena: &mut BumpArena<'_>,
        h: u32,
        off: u32,
    ) -> Result<(), ErrorKind> {
        let entry = self.pack_entry(h, off);
        if !self.perm_frozen {
            Self::probe_insert_raw(
                self.perm_tbl_off,
                self.perm_mask,
                &mut self.perm_count,
                arena,
                h,
                entry,
            )
        } else {
            Self::probe_insert_raw(
                self.ephem_tbl_off,
                self.ephem_mask,
                &mut self.ephem_count,
                arena,
                h,
                entry,
            )
        }
    }

    #[inline]
    pub fn tag(&self, arena: &BumpArena<'_>, id: u32) -> Result<u32, ErrorKind> {
        Ok(arena.get(id)? & 0xf)
    }

    #[inline]
    pub fn lbr(&self, arena: &BumpArena<'_>, id: u32) -> Result<u32, ErrorKind> {
        arena.get(id + 4)
    }

    #[inline]
    pub fn has_fvar(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(id)? & EXPR_FLAG_HAS_FVAR) != 0)
    }

    #[inline]
    pub fn fvar_range(&self, arena: &BumpArena<'_>, id: u32) -> Result<u32, ErrorKind> {
        Ok(arena.get(id)? >> EXPR_FVAR_RANGE_SHIFT)
    }

    #[inline]
    pub fn has_lparam(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        Ok((arena.get(id)? & EXPR_FLAG_HAS_LPARAM) != 0)
    }

    #[inline]
    pub fn is_closed(&self, arena: &BumpArena<'_>, id: u32) -> Result<bool, ErrorKind> {
        let s = arena.read_ref::<5>(id)?;
        Ok((s[0] & EXPR_FLAG_HAS_FVAR) == 0 && s[4] == 0)
    }

    #[inline]
    pub fn get_cached_ty(&self, arena: &BumpArena<'_>, id: u32) -> Result<u32, ErrorKind> {
        arena.get(id + 5)
    }

    #[inline]
    pub fn set_cached_ty(
        &self,
        arena: &mut BumpArena<'_>,
        id: u32,
        ty: u32,
    ) -> Result<(), ErrorKind> {
        arena.set(id + 5, ty)
    }

    #[inline]
    pub fn view(&self, arena: &BumpArena<'_>, id: u32) -> Result<ExprView, ErrorKind> {
        let s = arena.read_ref::<4>(id)?;
        let tag = s[0] & 0xf;
        let a = s[1];
        let b = s[2];
        let c = s[3];
        match tag {
            EXPR_BVAR => Ok(ExprView::BVar(a)),
            EXPR_FVAR => Ok(ExprView::FVar(a)),
            EXPR_SORT => Ok(ExprView::Sort(a)),
            EXPR_CONST => Ok(ExprView::Const {
                name: a,
                ls_off: b,
                ls_len: c,
            }),
            EXPR_APP => Ok(ExprView::App { fn_id: a, arg_id: b }),
            EXPR_LAM => Ok(ExprView::Lam {
                name: 0,
                bi: 0,
                ty: a,
                body: b,
            }),
            EXPR_FORALL => Ok(ExprView::Forall {
                name: 0,
                bi: 0,
                ty: a,
                body: b,
            }),
            EXPR_LET => Ok(ExprView::Let {
                name: 0,
                non_dep: false,
                ty: a,
                val: b,
                body: c,
            }),
            EXPR_LIT_NAT => Ok(ExprView::LitNat(a)),
            EXPR_LIT_STR => Ok(ExprView::LitStr(a)),
            EXPR_PROJ => Ok(ExprView::Proj {
                sname: a,
                idx: b,
                s: c,
            }),
            _ => Err(ErrorKind::MalformedIr),
        }
    }

    #[inline]
    fn insert_at_slot(
        &mut self,
        arena: &mut BumpArena<'_>,
        h: u32,
        off: u32,
        slot: u32,
    ) -> Result<(), ErrorKind> {
        let entry = self.pack_entry(h, off);
        if !self.perm_frozen {
            let cap = self.perm_mask + 1;
            if self.perm_count < cap - (cap >> 2).max(1) {
                arena.set(self.perm_tbl_off + slot, entry)?;
                self.perm_count += 1;
            }
        } else {
            let cap = self.ephem_mask + 1;
            if self.ephem_count < cap - (cap >> 2).max(1) {
                arena.set(self.ephem_tbl_off + slot, entry)?;
                self.ephem_count += 1;
            }
        }
        Ok(())
    }

    /// Returns `Ok(Ok(node_id))` on hit, or `Ok(Err(empty_slot))` on miss (single-probe!).
    #[inline]
    fn find_simple_in_tbl(
        &self,
        arena: &BumpArena<'_>,
        tbl_off: u32,
        mask: u32,
        h: u32,
        key_w0: u32,
        a: u32,
        b: u32,
        c: u32,
    ) -> Result<Result<u32, u32>, ErrorKind> {
        let cap = (mask as usize) + 1;
        let tbl_start = tbl_off as usize;
        let tbl = arena
            .words
            .get(tbl_start..tbl_start + cap)
            .ok_or(ErrorKind::ArenaOom)?;
        let want_tag = self.tag_bits(h);
        let id_mask = self.id_mask;
        let tag_mask = !id_mask;
        let mut slot = h & mask;
        let mut step = 1u32;
        loop {
            let entry = tbl[slot as usize];
            if entry == 0 {
                return Ok(Err(slot));
            }
            if (entry & tag_mask) == want_tag {
                let cur = entry & id_mask;
                let n = arena.read_ref::<4>(cur)?;
                if (n[0] & 0xff) == key_w0 && n[1] == a && n[2] == b && n[3] == c {
                    return Ok(Ok(cur));
                }
            }
            slot = (slot + step) & mask;
            step += 1;
        }
    }

    fn alloc_simple(
        &mut self,
        arena: &mut BumpArena<'_>,
        tag_flags: u32,
        a: u32,
        b: u32,
        c: u32,
        lbr: u32,
        can_be_perm: bool,
    ) -> Result<u32, ErrorKind> {
        let key_w0 = tag_flags & 0xff;
        let mut h = hash_combine(key_w0, a);
        h = hash_combine(h, b);
        h = hash_u32(hash_combine(h, c));
        let mut empty_slot = h & if self.perm_frozen { self.ephem_mask } else { self.perm_mask };
        if can_be_perm || !self.perm_frozen {
            match self.find_simple_in_tbl(
                arena,
                self.perm_tbl_off,
                self.perm_mask,
                h,
                key_w0,
                a,
                b,
                c,
            )? {
                Ok(hit) => return Ok(hit),
                Err(slot) => {
                    if !self.perm_frozen {
                        empty_slot = slot;
                    }
                }
            }
        }
        if self.perm_frozen && self.ephem_count > 0 {
            match self.find_simple_in_tbl(
                arena,
                self.ephem_tbl_off,
                self.ephem_mask,
                h,
                key_w0,
                a,
                b,
                c,
            )? {
                Ok(hit) => return Ok(hit),
                Err(slot) => {
                    empty_slot = slot;
                }
            }
        }
        let off = arena.alloc_perm(EXPR_NODE_WORDS)?;
        arena.write_arr(off, &[tag_flags, a, b, c, lbr, SENTINEL])?;
        self.insert_at_slot(arena, h, off, empty_slot)?;
        Ok(off)
    }

    #[inline]
    pub fn mk_bvar(&mut self, arena: &mut BumpArena<'_>, idx: u32) -> Result<u32, ErrorKind> {
        if idx < SMALL_BVAR_CACHE_LEN && self.small_cache_off != SENTINEL {
            let slot = self.small_cache_off + idx;
            let cached = arena.get(slot)?;
            if cached != SENTINEL {
                return Ok(cached);
            }
            let lbr = idx.saturating_add(1);
            let off = self.alloc_simple(arena, EXPR_BVAR, idx, 0, 0, lbr, true)?;
            arena.set(slot, off)?;
            return Ok(off);
        }
        let lbr = idx.saturating_add(1);
        self.alloc_simple(arena, EXPR_BVAR, idx, 0, 0, lbr, true)
    }

    #[inline]
    pub fn mk_fvar(&mut self, arena: &mut BumpArena<'_>, fvar_id: u32) -> Result<u32, ErrorKind> {
        if fvar_id < SMALL_FVAR_CACHE_LEN && self.small_cache_off != SENTINEL {
            let slot = self.small_cache_off + SMALL_BVAR_CACHE_LEN + fvar_id;
            let cached = arena.get(slot)?;
            if cached != SENTINEL {
                return Ok(cached);
            }
            let tf = EXPR_FVAR | EXPR_FLAG_HAS_FVAR | ((fvar_id + 1) << EXPR_FVAR_RANGE_SHIFT);
            let off = self.alloc_simple(arena, tf, fvar_id, 0, 0, 0, true)?;
            arena.set(slot, off)?;
            return Ok(off);
        }
        let range = if fvar_id < EXPR_FVAR_RANGE_SAT {
            fvar_id + 1
        } else {
            EXPR_FVAR_RANGE_SAT
        };
        let tf = EXPR_FVAR | EXPR_FLAG_HAS_FVAR | (range << EXPR_FVAR_RANGE_SHIFT);
        self.alloc_simple(arena, tf, fvar_id, 0, 0, 0, true)
    }

    pub fn mk_sort(
        &mut self,
        arena: &mut BumpArena<'_>,
        levels: &HashConsLevel,
        lvl: u32,
    ) -> Result<u32, ErrorKind> {
        let lp = if levels.has_param(arena, lvl)? {
            EXPR_FLAG_HAS_LPARAM
        } else {
            0
        };
        self.alloc_simple(
            arena,
            EXPR_SORT | lp,
            lvl,
            0,
            0,
            0,
            !self.perm_frozen || lvl < self.perm_floor,
        )
    }

    pub fn mk_const(
        &mut self,
        arena: &mut BumpArena<'_>,
        levels: &HashConsLevel,
        name: u32,
        ls: &[u32],
    ) -> Result<u32, ErrorKind> {
        let ls_len = u32::try_from(ls.len()).map_err(|_| ErrorKind::ArenaOom)?;
        let mut h = hash_combine(EXPR_CONST, name);
        h = hash_combine(h, ls_len);
        let mut has_lp = false;
        for &l in ls {
            h = hash_combine(h, l);
            if !has_lp && levels.has_param(arena, l)? {
                has_lp = true;
            }
        }
        h = hash_u32(h);
        let want_tag = self.tag_bits(h);
        let id_mask = self.id_mask;
        let tag_mask = !id_mask;
        for pass in 0..2 {
            let (tbl_off, mask) = if pass == 0 {
                (self.perm_tbl_off, self.perm_mask)
            } else {
                if !self.perm_frozen || self.ephem_count == 0 {
                    break;
                }
                (self.ephem_tbl_off, self.ephem_mask)
            };
            let mut slot = h & mask;
            let mut step = 1u32;
            loop {
                let entry = arena.get(tbl_off + slot)?;
                if entry == 0 {
                    break;
                }
                if (entry & tag_mask) == want_tag {
                    let cur = entry & id_mask;
                    let n = arena.read_ref::<4>(cur)?;
                    if n[1] == name && n[3] == ls_len && (n[0] & 0xff) == EXPR_CONST {
                        if ls_len == 0 {
                            return Ok(cur);
                        }
                        let node_off = n[2];
                        let stored = arena.slice(node_off, ls_len)?;
                        let mut eq = stored.len() == ls.len();
                        if eq {
                            let mut li = 0usize;
                            while li < ls.len() {
                                if stored[li] != ls[li] {
                                    eq = false;
                                    break;
                                }
                                li += 1;
                            }
                        }
                        if eq {
                            return Ok(cur);
                        }
                    }
                }
                slot = (slot + step) & mask;
                step += 1;
            }
        }
        let ls_off = if ls_len == 0 {
            0
        } else {
            arena.alloc_perm_slice(ls)?
        };
        let off = arena.alloc_perm(EXPR_NODE_WORDS)?;
        let tf = EXPR_CONST | if has_lp { EXPR_FLAG_HAS_LPARAM } else { 0 };
        arena.write_arr(off, &[tf, name, ls_off, ls_len, 0, SENTINEL])?;
        self.insert_entry(arena, h, off)?;
        Ok(off)
    }

    /// Construct a `Const` whose level list currently resides inside `arena[ls_src_off..+ls_len]`.
    pub fn mk_const_from_arena_slice(
        &mut self,
        arena: &mut BumpArena<'_>,
        levels: &HashConsLevel,
        name: u32,
        ls_src_off: u32,
        ls_len: u32,
    ) -> Result<u32, ErrorKind> {
        let mut h = hash_combine(EXPR_CONST, name);
        h = hash_combine(h, ls_len);
        let mut has_lp = false;
        let mut i = 0u32;
        while i < ls_len {
            let l = arena.get(ls_src_off + i)?;
            h = hash_combine(h, l);
            if !has_lp && levels.has_param(arena, l)? {
                has_lp = true;
            }
            i += 1;
        }
        h = hash_u32(h);
        let want_tag = self.tag_bits(h);
        let id_mask = self.id_mask;
        let tag_mask = !id_mask;
        for pass in 0..2 {
            let (tbl_off, mask) = if pass == 0 {
                (self.perm_tbl_off, self.perm_mask)
            } else {
                if !self.perm_frozen || self.ephem_count == 0 {
                    break;
                }
                (self.ephem_tbl_off, self.ephem_mask)
            };
            let mut slot = h & mask;
            let mut step = 1u32;
            loop {
                let entry = arena.get(tbl_off + slot)?;
                if entry == 0 {
                    break;
                }
                if (entry & tag_mask) == want_tag {
                    let cur = entry & id_mask;
                    let n = arena.read_ref::<4>(cur)?;
                    if (n[0] & 0xff) == EXPR_CONST && n[1] == name && n[3] == ls_len {
                        if ls_len == 0 {
                            return Ok(cur);
                        }
                        let node_off = n[2];
                        let mut eq = true;
                        let mut j = 0u32;
                        while j < ls_len {
                            if arena.get(node_off + j)? != arena.get(ls_src_off + j)? {
                                eq = false;
                                break;
                            }
                            j += 1;
                        }
                        if eq {
                            return Ok(cur);
                        }
                    }
                }
                slot = (slot + step) & mask;
                step += 1;
            }
        }
        let ls_off = if ls_len == 0 {
            0
        } else {
            let dst = arena.alloc_perm(ls_len)?;
            arena.copy_within_words(ls_src_off, dst, ls_len)?;
            dst
        };
        let off = arena.alloc_perm(EXPR_NODE_WORDS)?;
        let tf = EXPR_CONST | if has_lp { EXPR_FLAG_HAS_LPARAM } else { 0 };
        arena.write_arr(off, &[tf, name, ls_off, ls_len, 0, SENTINEL])?;
        self.insert_entry(arena, h, off)?;
        Ok(off)
    }

    /// Returns `Ok(Ok(node_id))` on hit, or `Ok(Err(empty_slot))` on miss (single-probe!).
    #[inline]
    fn find_app_in_tbl(
        &self,
        arena: &BumpArena<'_>,
        tbl_off: u32,
        mask: u32,
        h: u32,
        fn_id: u32,
        arg_id: u32,
    ) -> Result<Result<u32, u32>, ErrorKind> {
        let cap = (mask as usize) + 1;
        let tbl_start = tbl_off as usize;
        let tbl = arena
            .words
            .get(tbl_start..tbl_start + cap)
            .ok_or(ErrorKind::ArenaOom)?;
        let want_tag = self.tag_bits(h);
        let id_mask = self.id_mask;
        let tag_mask = !id_mask;
        let mut slot = h & mask;
        let mut step = 1u32;
        loop {
            let entry = tbl[slot as usize];
            if entry == 0 {
                return Ok(Err(slot));
            }
            if (entry & tag_mask) == want_tag {
                let cur = entry & id_mask;
                let n = arena.read_ref::<3>(cur)?;
                if n[1] == fn_id && n[2] == arg_id && (n[0] & 0xff) == EXPR_APP {
                    return Ok(Ok(cur));
                }
            }
            slot = (slot + step) & mask;
            step += 1;
        }
    }

    #[inline]
    pub fn mk_app(
        &mut self,
        arena: &mut BumpArena<'_>,
        fn_id: u32,
        arg_id: u32,
    ) -> Result<u32, ErrorKind> {
        let z = ((fn_id as u64) << 32) | (arg_id as u64);
        let h = ((z ^ (z >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd) >> 32) as u32;
        let can_be_perm = !self.perm_frozen || (fn_id < self.perm_floor && arg_id < self.perm_floor);
        let mut empty_slot = h & if self.perm_frozen { self.ephem_mask } else { self.perm_mask };
        if can_be_perm {
            match self.find_app_in_tbl(
                arena,
                self.perm_tbl_off,
                self.perm_mask,
                h,
                fn_id,
                arg_id,
            )? {
                Ok(hit) => return Ok(hit),
                Err(slot) => {
                    if !self.perm_frozen {
                        empty_slot = slot;
                    }
                }
            }
        }
        if self.perm_frozen && self.ephem_count > 0 {
            match self.find_app_in_tbl(
                arena,
                self.ephem_tbl_off,
                self.ephem_mask,
                h,
                fn_id,
                arg_id,
            )? {
                Ok(hit) => return Ok(hit),
                Err(slot) => {
                    empty_slot = slot;
                }
            }
        }
        let fs = arena.read_ref::<5>(fn_id)?;
        let f_w0 = fs[0];
        let f_lbr = fs[4];
        let as_ = arena.read_ref::<5>(arg_id)?;
        let a_w0 = as_[0];
        let a_lbr = as_[4];
        let lbr = if f_lbr >= a_lbr { f_lbr } else { a_lbr };
        let prop = ((f_w0 | a_w0) & (EXPR_FLAG_HAS_FVAR | EXPR_FLAG_HAS_LPARAM))
            | max_fvar_range_bits(f_w0, a_w0);
        let off = arena.alloc_perm(EXPR_NODE_WORDS)?;
        arena.write_arr(off, &[EXPR_APP | prop, fn_id, arg_id, 0, lbr, SENTINEL])?;
        self.insert_at_slot(arena, h, off, empty_slot)?;
        Ok(off)
    }

    pub fn mk_apps_slice(
        &mut self,
        arena: &mut BumpArena<'_>,
        mut head: u32,
        args: &[u32],
    ) -> Result<u32, ErrorKind> {
        for &a in args {
            head = self.mk_app(arena, head, a)?;
        }
        Ok(head)
    }

    pub fn mk_apps_arena(
        &mut self,
        arena: &mut BumpArena<'_>,
        mut head: u32,
        args_off: u32,
        args_len: u32,
    ) -> Result<u32, ErrorKind> {
        let mut i = 0u32;
        while i < args_len {
            let a = arena.get(args_off + i)?;
            head = self.mk_app(arena, head, a)?;
            i += 1;
        }
        Ok(head)
    }

    #[inline]
    pub fn mk_lam(
        &mut self,
        arena: &mut BumpArena<'_>,
        _name: u32,
        _bi: u32,
        ty: u32,
        body: u32,
    ) -> Result<u32, ErrorKind> {
        let ts = arena.read_ref::<5>(ty)?;
        let t_w0 = ts[0];
        let t_lbr = ts[4];
        let bs = arena.read_ref::<5>(body)?;
        let b_w0 = bs[0];
        let b_lbr = bs[4].saturating_sub(1);
        let lbr = if t_lbr >= b_lbr { t_lbr } else { b_lbr };
        let prop = ((t_w0 | b_w0) & (EXPR_FLAG_HAS_FVAR | EXPR_FLAG_HAS_LPARAM))
            | max_fvar_range_bits(t_w0, b_w0);
        let can_be_perm = !self.perm_frozen || (ty < self.perm_floor && body < self.perm_floor);
        self.alloc_simple(arena, EXPR_LAM | prop, ty, body, 0, lbr, can_be_perm)
    }

    #[inline]
    pub fn mk_forall(
        &mut self,
        arena: &mut BumpArena<'_>,
        _name: u32,
        _bi: u32,
        ty: u32,
        body: u32,
    ) -> Result<u32, ErrorKind> {
        let ts = arena.read_ref::<5>(ty)?;
        let t_w0 = ts[0];
        let t_lbr = ts[4];
        let bs = arena.read_ref::<5>(body)?;
        let b_w0 = bs[0];
        let b_lbr = bs[4].saturating_sub(1);
        let lbr = if t_lbr >= b_lbr { t_lbr } else { b_lbr };
        let prop = ((t_w0 | b_w0) & (EXPR_FLAG_HAS_FVAR | EXPR_FLAG_HAS_LPARAM))
            | max_fvar_range_bits(t_w0, b_w0);
        let can_be_perm = !self.perm_frozen || (ty < self.perm_floor && body < self.perm_floor);
        self.alloc_simple(arena, EXPR_FORALL | prop, ty, body, 0, lbr, can_be_perm)
    }

    pub fn mk_let(
        &mut self,
        arena: &mut BumpArena<'_>,
        _name: u32,
        _non_dep: bool,
        ty: u32,
        val: u32,
        body: u32,
    ) -> Result<u32, ErrorKind> {
        let ts = arena.read_ref::<5>(ty)?;
        let t_w0 = ts[0];
        let t_lbr = ts[4];
        let vs = arena.read_ref::<5>(val)?;
        let v_w0 = vs[0];
        let v_lbr = vs[4];
        let bs = arena.read_ref::<5>(body)?;
        let b_w0 = bs[0];
        let b_lbr = bs[4].saturating_sub(1);
        let mut lbr = if t_lbr >= v_lbr { t_lbr } else { v_lbr };
        if b_lbr > lbr {
            lbr = b_lbr;
        }
        let fvr = max_fvar_range_bits(max_fvar_range_bits(t_w0, v_w0), b_w0);
        let prop = ((t_w0 | v_w0 | b_w0) & (EXPR_FLAG_HAS_FVAR | EXPR_FLAG_HAS_LPARAM)) | fvr;
        let can_be_perm = !self.perm_frozen
            || (ty < self.perm_floor && val < self.perm_floor && body < self.perm_floor);
        self.alloc_simple(arena, EXPR_LET | prop, ty, val, body, lbr, can_be_perm)
    }

    pub fn mk_lit_nat_sid(&mut self, arena: &mut BumpArena<'_>, str_id: u32) -> Result<u32, ErrorKind> {
        self.alloc_simple(
            arena,
            EXPR_LIT_NAT,
            str_id,
            0,
            0,
            0,
            !self.perm_frozen || str_id < self.perm_floor,
        )
    }

    pub fn mk_lit_str_sid(&mut self, arena: &mut BumpArena<'_>, str_id: u32) -> Result<u32, ErrorKind> {
        self.alloc_simple(
            arena,
            EXPR_LIT_STR,
            str_id,
            0,
            0,
            0,
            !self.perm_frozen || str_id < self.perm_floor,
        )
    }

    #[cold]
    #[inline(never)]
    fn hash_existing_node(&self, arena: &BumpArena<'_>, node_id: u32) -> Result<u32, ErrorKind> {
        let n = arena.read_ref::<4>(node_id)?;
        let key_w0 = n[0] & 0xff;
        let a = n[1];
        let b = n[2];
        let c = n[3];
        if key_w0 == EXPR_APP {
            let z = ((a as u64) << 32) | (b as u64);
            Ok(((z ^ (z >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd) >> 32) as u32)
        } else if key_w0 == EXPR_CONST {
            let mut h = hash_combine(EXPR_CONST, a);
            h = hash_combine(h, c);
            let mut i = 0u32;
            while i < c {
                h = hash_combine(h, arena.get(b + i)?);
                i += 1;
            }
            Ok(hash_u32(h))
        } else {
            let mut h = hash_combine(key_w0, a);
            h = hash_combine(h, b);
            Ok(hash_u32(hash_combine(h, c)))
        }
    }

    /// Fast sequential reclaim of all ephemeral expr nodes `>= mark_pos`:
    /// - Common case (`mark_pos == perm_floor`): single sequential `memset(0)` on `ephem_tbl`!
    /// - Rare case (`mark_pos > perm_floor`, after `add_induct`/`add_quot`): promote any
    ///   surviving `< mark_pos` entries from `ephem_tbl` into `perm_tbl`, then zero `ephem_tbl`.
    pub fn reclaim_above(
        &mut self,
        arena: &mut BumpArena<'_>,
        mark_pos: u32,
    ) -> Result<(), ErrorKind> {
        if self.small_cache_off != SENTINEL {
            let sc = arena.slice_mut(self.small_cache_off, SMALL_CACHE_WORDS)?;
            for slot in sc.iter_mut() {
                if *slot != SENTINEL && *slot >= mark_pos {
                    *slot = SENTINEL;
                }
            }
        }
        let ephem_cap = self.ephem_mask + 1;
        if self.perm_frozen && mark_pos > self.perm_floor && self.ephem_count > 0 {
            let id_mask = self.id_mask;
            let mut i = 0u32;
            while i < ephem_cap {
                let entry = arena.get(self.ephem_tbl_off + i)?;
                if entry != 0 {
                    let cur = entry & id_mask;
                    if cur < mark_pos {
                        let h = self.hash_existing_node(arena, cur)?;
                        Self::probe_insert_raw(
                            self.perm_tbl_off,
                            self.perm_mask,
                            &mut self.perm_count,
                            arena,
                            h,
                            entry,
                        )?;
                    }
                }
                i += 1;
            }
            self.perm_floor = mark_pos;
        }
        if self.ephem_count > 0 {
            arena.fill_words(self.ephem_tbl_off, ephem_cap, 0)?;
            self.ephem_count = 0;
        }
        Ok(())
    }

    pub fn mk_proj(
        &mut self,
        arena: &mut BumpArena<'_>,
        sname: u32,
        idx: u32,
        s: u32,
    ) -> Result<u32, ErrorKind> {
        let ss = arena.read_ref::<5>(s)?;
        let s_w0 = ss[0];
        let lbr = ss[4];
        let prop = s_w0 & (EXPR_FLAG_HAS_FVAR | EXPR_FLAG_HAS_LPARAM | EXPR_FVAR_RANGE_MASK);
        let can_be_perm = !self.perm_frozen || s < self.perm_floor;
        self.alloc_simple(arena, EXPR_PROJ | prop, sname, idx, s, lbr, can_be_perm)
    }
}

// ===========================================================================
// 6. EnvTable + LocalCtx — Intrusive ConstInfo environment & flat local context
// ===========================================================================

pub const CONST_AXIOM: u32 = 0;
pub const CONST_DEF: u32 = 1;
pub const CONST_THM: u32 = 2;
pub const CONST_OPAQUE: u32 = 3;
pub const CONST_QUOT: u32 = 4;
pub const CONST_INDUCT: u32 = 5;
pub const CONST_CTOR: u32 = 6;
pub const CONST_REC: u32 = 7;

pub const IND_FLAG_IS_REC: u32 = 1 << 8;
pub const IND_FLAG_IS_PROP: u32 = 1 << 9;
pub const IND_FLAG_ELIM_ANY: u32 = 1 << 10;
pub const IND_FLAG_K_TARGET: u32 = 1 << 11;
pub const CONST_FLAG_PLACEHOLDER: u32 = 1 << 16;

pub const QUOT_KIND_TYPE: u32 = 0;
pub const QUOT_KIND_MK: u32 = 1;
pub const QUOT_KIND_LIFT: u32 = 2;
pub const QUOT_KIND_IND: u32 = 3;

const CONST_BASE_WORDS: u32 = 8;
const CONST_INDUCT_WORDS: u32 = 14;
const CONST_CTOR_WORDS: u32 = 10;
const CONST_REC_WORDS: u32 = 16;

/// Decoded header common to every `EnvTable` entry.
#[derive(Debug, Clone, Copy)]
pub struct ConstHeader {
    pub entry_off: u32,
    pub kind: u32,
    pub safety: DeclSafety,
    pub hints: RedHints,
    pub flags: u32,
    pub name: u32,
    pub ty: u32,
    pub lparams_off: u32,
    pub lparams_len: u32,
    pub val_or_extra0: u32,
    pub extra1: u32,
}

impl ConstHeader {
    #[inline]
    pub fn is_non_safe(self) -> bool {
        self.safety != DeclSafety::Safe
    }

    #[inline]
    pub fn is_unsafe_only(self) -> bool {
        self.safety == DeclSafety::Unsafe
    }
}

#[derive(Debug, Clone, Copy)]
pub struct InductData {
    pub name: u32,
    pub ty: u32,
    pub lparams_off: u32,
    pub lparams_len: u32,
    pub sort_level: u32,
    pub num_params: u32,
    pub num_indices: u32,
    pub all_names_off: u32,
    pub all_names_len: u32,
    pub ctors_off: u32,
    pub ctors_len: u32,
    pub is_unsafe: bool,
    pub is_rec: bool,
    pub is_prop: bool,
    pub elim_to_any_sort: bool,
    pub is_k_target: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct CtorData {
    pub name: u32,
    pub ind_name: u32,
    pub ctor_idx: u32,
    pub ty: u32,
    pub lparams_off: u32,
    pub lparams_len: u32,
    pub num_params: u32,
    pub num_fields: u32,
    pub is_unsafe: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct RecData {
    pub name: u32,
    pub ind_name: u32,
    pub ty: u32,
    pub lparams_off: u32,
    pub lparams_len: u32,
    pub num_params: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub num_indices: u32,
    pub rules_off: u32,
    pub rules_len: u32,
    pub k_ctor_ret_ty: u32, // SENTINEL if None
    pub is_k_target: bool,
    pub elim_to_any_sort: bool,
    pub is_unsafe: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct RecRuleData {
    pub ctor_name: u32,
    pub num_fields: u32,
    pub rhs: u32,
}

/// Intrusive-chained `name_id -> ConstInfo` table inside `BumpArena`.
#[derive(Debug, Clone, Copy)]
pub struct EnvTable {
    buckets_off: u32,
    buckets_mask: u32,
    slab_pos: u32,
    slab_end: u32,
    max_perm_end: u32,
}

impl EnvTable {
    pub fn new_in(arena: &mut BumpArena<'_>, buckets_pow2: u32) -> Result<Self, ErrorKind> {
        Self::new_in_with_slab(arena, buckets_pow2, 0)
    }

    pub fn new_in_with_slab(
        arena: &mut BumpArena<'_>,
        buckets_pow2: u32,
        slab_words: u32,
    ) -> Result<Self, ErrorKind> {
        if buckets_pow2 == 0 || !buckets_pow2.is_power_of_two() {
            return Err(ErrorKind::ArenaOom);
        }
        let buckets_off = arena.alloc_perm_filled(buckets_pow2, SENTINEL)?;
        let (slab_pos, slab_end) = if slab_words > 0 {
            let off = arena.alloc_perm(slab_words)?;
            (off, off + slab_words)
        } else {
            (0, 0)
        };
        Ok(Self {
            buckets_off,
            buckets_mask: buckets_pow2 - 1,
            slab_pos,
            slab_end,
            max_perm_end: 0,
        })
    }

    #[inline]
    pub fn max_perm_end(&self) -> u32 {
        self.max_perm_end
    }

    /// Allocate `n` words for `EnvTable` metadata (`ConstHeader` or `lparams` list)
    /// from the pre-reserved slab when available, falling back to `arena.alloc_perm`
    /// (and recording `max_perm_end` so ephemeral reclaim never truncates below it).
    #[inline]
    pub fn alloc_meta(&mut self, arena: &mut BumpArena<'_>, n: u32) -> Result<u32, ErrorKind> {
        if let Some(end) = self.slab_pos.checked_add(n) {
            if end <= self.slab_end {
                let off = self.slab_pos;
                self.slab_pos = end;
                return Ok(off);
            }
        }
        let off = arena.alloc_perm(n)?;
        let end = arena.pos();
        if end > self.max_perm_end {
            self.max_perm_end = end;
        }
        Ok(off)
    }

    #[inline]
    fn bucket_idx(&self, name_id: u32) -> u32 {
        self.buckets_off + (hash_u32(name_id) & self.buckets_mask)
    }

    pub fn lookup(&self, arena: &BumpArena<'_>, name_id: u32) -> Result<Option<u32>, ErrorKind> {
        let mut cur = arena.get(self.bucket_idx(name_id))?;
        while cur != SENTINEL {
            if arena.get(cur + 1)? == name_id {
                return Ok(Some(cur));
            }
            cur = arena.get(cur + 7)?;
        }
        Ok(None)
    }

    #[inline]
    pub fn contains(&self, arena: &BumpArena<'_>, name_id: u32) -> Result<bool, ErrorKind> {
        Ok(self.lookup(arena, name_id)?.is_some())
    }

    pub fn read_header(&self, arena: &BumpArena<'_>, entry_off: u32) -> Result<ConstHeader, ErrorKind> {
        let s = arena.read_arr::<8>(entry_off)?;
        let w0 = s[0];
        let kind = w0 & 0xf;
        let safety = DeclSafety::from_u32((w0 >> 4) & 3).unwrap_or(DeclSafety::Safe);
        let hint_kind = (w0 >> 6) & 3;
        let hints = match hint_kind {
            0 => RedHints::Opaque,
            1 => RedHints::Abbrev,
            _ => RedHints::Regular(s[6]),
        };
        Ok(ConstHeader {
            entry_off,
            kind,
            safety,
            hints,
            flags: w0,
            name: s[1],
            ty: s[2],
            lparams_off: s[3],
            lparams_len: s[4],
            val_or_extra0: s[5],
            extra1: s[6],
        })
    }

    pub fn read_induct(&self, arena: &BumpArena<'_>, entry_off: u32) -> Result<InductData, ErrorKind> {
        let s = arena.read_arr::<14>(entry_off)?;
        let w0 = s[0];
        Ok(InductData {
            name: s[1],
            ty: s[2],
            lparams_off: s[3],
            lparams_len: s[4],
            sort_level: s[5],
            num_params: s[6],
            num_indices: s[8],
            all_names_off: s[9],
            all_names_len: s[10],
            ctors_off: s[11],
            ctors_len: s[12],
            is_unsafe: ((w0 >> 4) & 3) == DeclSafety::Unsafe.as_u32(),
            is_rec: (w0 & IND_FLAG_IS_REC) != 0,
            is_prop: (w0 & IND_FLAG_IS_PROP) != 0,
            elim_to_any_sort: (w0 & IND_FLAG_ELIM_ANY) != 0,
            is_k_target: (w0 & IND_FLAG_K_TARGET) != 0,
        })
    }

    pub fn read_ctor(&self, arena: &BumpArena<'_>, entry_off: u32) -> Result<CtorData, ErrorKind> {
        let s = arena.read_arr::<10>(entry_off)?;
        let w0 = s[0];
        Ok(CtorData {
            name: s[1],
            ty: s[2],
            lparams_off: s[3],
            lparams_len: s[4],
            ind_name: s[5],
            num_params: s[6],
            ctor_idx: s[8],
            num_fields: s[9],
            is_unsafe: ((w0 >> 4) & 3) == DeclSafety::Unsafe.as_u32(),
        })
    }

    pub fn read_rec(&self, arena: &BumpArena<'_>, entry_off: u32) -> Result<RecData, ErrorKind> {
        let s = arena.read_arr::<16>(entry_off)?;
        let w0 = s[0];
        Ok(RecData {
            name: s[1],
            ty: s[2],
            lparams_off: s[3],
            lparams_len: s[4],
            ind_name: s[5],
            num_params: s[6],
            num_motives: s[8],
            num_minors: s[9],
            num_indices: s[10],
            rules_off: s[11],
            rules_len: s[12],
            k_ctor_ret_ty: s[13],
            is_k_target: (w0 & IND_FLAG_K_TARGET) != 0,
            elim_to_any_sort: (w0 & IND_FLAG_ELIM_ANY) != 0,
            is_unsafe: ((w0 >> 4) & 3) == DeclSafety::Unsafe.as_u32(),
        })
    }

    #[inline]
    pub fn read_rec_rule(
        &self,
        arena: &BumpArena<'_>,
        rules_off: u32,
        rule_idx: u32,
    ) -> Result<RecRuleData, ErrorKind> {
        let base = rules_off
            .checked_add(rule_idx.checked_mul(3).ok_or(ErrorKind::ArenaOom)?)
            .ok_or(ErrorKind::ArenaOom)?;
        let s = arena.read_arr::<3>(base)?;
        Ok(RecRuleData {
            ctor_name: s[0],
            num_fields: s[1],
            rhs: s[2],
        })
    }

    /// Link a newly allocated entry into the hash bucket. Refuses to overwrite any
    /// already-declared non-placeholder constant (`AlreadyDeclared`), ensuring structural
    /// append-only environment soundness.
    pub fn insert_or_replace(
        &mut self,
        arena: &mut BumpArena<'_>,
        name_id: u32,
        entry_off: u32,
    ) -> Result<(), ErrorKind> {
        let b_idx = self.bucket_idx(name_id);
        let head = arena.get(b_idx)?;
        let mut prev = SENTINEL;
        let mut cur = head;
        while cur != SENTINEL {
            if arena.get(cur + 1)? == name_id {
                if (arena.get(cur)? & CONST_FLAG_PLACEHOLDER) == 0 {
                    return Err(ErrorKind::AlreadyDeclared);
                }
                let next = arena.get(cur + 7)?;
                arena.set(entry_off + 7, next)?;
                if prev == SENTINEL {
                    arena.set(b_idx, entry_off)?;
                } else {
                    arena.set(prev + 7, entry_off)?;
                }
                return Ok(());
            }
            prev = cur;
            cur = arena.get(cur + 7)?;
        }
        arena.set(entry_off + 7, head)?;
        arena.set(b_idx, entry_off)?;
        Ok(())
    }

    pub fn insert_axiom(
        &mut self,
        arena: &mut BumpArena<'_>,
        name: u32,
        lparams_off: u32,
        lparams_len: u32,
        ty: u32,
        is_unsafe: bool,
    ) -> Result<u32, ErrorKind> {
        let off = self.alloc_meta(arena, CONST_BASE_WORDS)?;
        let safety = if is_unsafe {
            DeclSafety::Unsafe.as_u32()
        } else {
            DeclSafety::Safe.as_u32()
        };
        let w0 = CONST_AXIOM | (safety << 4);
        arena.write_arr(off, &[w0, name, ty, lparams_off, lparams_len, 0, 0, SENTINEL])?;
        self.insert_or_replace(arena, name, off)?;
        Ok(off)
    }

    /// Insert a temporary placeholder axiom (only for `unsafe def` self-rec, `mutual_def`,
    /// and `induct` constructor checking) that is allowed to be replaced once by the final entry.
    pub fn insert_placeholder_axiom(
        &mut self,
        arena: &mut BumpArena<'_>,
        name: u32,
        lparams_off: u32,
        lparams_len: u32,
        ty: u32,
        is_unsafe: bool,
    ) -> Result<u32, ErrorKind> {
        let off = self.alloc_meta(arena, CONST_BASE_WORDS)?;
        let safety = if is_unsafe {
            DeclSafety::Unsafe.as_u32()
        } else {
            DeclSafety::Safe.as_u32()
        };
        let w0 = CONST_AXIOM | (safety << 4) | CONST_FLAG_PLACEHOLDER;
        arena.write_arr(off, &[w0, name, ty, lparams_off, lparams_len, 0, 0, SENTINEL])?;
        self.insert_or_replace(arena, name, off)?;
        Ok(off)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn insert_def(
        &mut self,
        arena: &mut BumpArena<'_>,
        name: u32,
        lparams_off: u32,
        lparams_len: u32,
        ty: u32,
        val: u32,
        hints: RedHints,
        safety: DeclSafety,
    ) -> Result<u32, ErrorKind> {
        let off = self.alloc_meta(arena, CONST_BASE_WORDS)?;
        let w0 = CONST_DEF | (safety.as_u32() << 4) | (hints.kind_u32() << 6);
        arena.write_arr(
            off,
            &[
                w0,
                name,
                ty,
                lparams_off,
                lparams_len,
                val,
                hints.height_u32(),
                SENTINEL,
            ],
        )?;
        self.insert_or_replace(arena, name, off)?;
        Ok(off)
    }

    pub fn insert_thm(
        &mut self,
        arena: &mut BumpArena<'_>,
        name: u32,
        lparams_off: u32,
        lparams_len: u32,
        ty: u32,
        val: u32,
    ) -> Result<u32, ErrorKind> {
        let off = self.alloc_meta(arena, CONST_BASE_WORDS)?;
        arena.write_arr(
            off,
            &[CONST_THM, name, ty, lparams_off, lparams_len, val, 0, SENTINEL],
        )?;
        self.insert_or_replace(arena, name, off)?;
        Ok(off)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn insert_opaque(
        &mut self,
        arena: &mut BumpArena<'_>,
        name: u32,
        lparams_off: u32,
        lparams_len: u32,
        ty: u32,
        val: u32,
        is_unsafe: bool,
    ) -> Result<u32, ErrorKind> {
        let off = self.alloc_meta(arena, CONST_BASE_WORDS)?;
        let safety = if is_unsafe {
            DeclSafety::Unsafe.as_u32()
        } else {
            DeclSafety::Safe.as_u32()
        };
        arena.write_arr(
            off,
            &[
                CONST_OPAQUE | (safety << 4),
                name,
                ty,
                lparams_off,
                lparams_len,
                val,
                0,
                SENTINEL,
            ],
        )?;
        self.insert_or_replace(arena, name, off)?;
        Ok(off)
    }

    pub fn insert_quot(
        &mut self,
        arena: &mut BumpArena<'_>,
        name: u32,
        lparams_off: u32,
        lparams_len: u32,
        ty: u32,
        quot_kind: u32,
    ) -> Result<u32, ErrorKind> {
        let off = arena.alloc_perm(CONST_BASE_WORDS)?;
        arena.write_arr(
            off,
            &[
                CONST_QUOT | ((quot_kind & 3) << 8),
                name,
                ty,
                lparams_off,
                lparams_len,
                0,
                0,
                SENTINEL,
            ],
        )?;
        self.insert_or_replace(arena, name, off)?;
        Ok(off)
    }

    pub fn insert_induct(
        &mut self,
        arena: &mut BumpArena<'_>,
        info: InductData,
    ) -> Result<u32, ErrorKind> {
        let off = arena.alloc_perm(CONST_INDUCT_WORDS)?;
        let safety = if info.is_unsafe {
            DeclSafety::Unsafe.as_u32()
        } else {
            DeclSafety::Safe.as_u32()
        };
        let mut w0 = CONST_INDUCT | (safety << 4);
        if info.is_rec {
            w0 |= IND_FLAG_IS_REC;
        }
        if info.is_prop {
            w0 |= IND_FLAG_IS_PROP;
        }
        if info.elim_to_any_sort {
            w0 |= IND_FLAG_ELIM_ANY;
        }
        if info.is_k_target {
            w0 |= IND_FLAG_K_TARGET;
        }
        arena.write_arr(
            off,
            &[
                w0,
                info.name,
                info.ty,
                info.lparams_off,
                info.lparams_len,
                info.sort_level,
                info.num_params,
                SENTINEL,
                info.num_indices,
                info.all_names_off,
                info.all_names_len,
                info.ctors_off,
                info.ctors_len,
                0,
            ],
        )?;
        self.insert_or_replace(arena, info.name, off)?;
        Ok(off)
    }

    pub fn insert_ctor(
        &mut self,
        arena: &mut BumpArena<'_>,
        info: CtorData,
    ) -> Result<u32, ErrorKind> {
        let off = arena.alloc_perm(CONST_CTOR_WORDS)?;
        let safety = if info.is_unsafe {
            DeclSafety::Unsafe.as_u32()
        } else {
            DeclSafety::Safe.as_u32()
        };
        arena.write_arr(
            off,
            &[
                CONST_CTOR | (safety << 4),
                info.name,
                info.ty,
                info.lparams_off,
                info.lparams_len,
                info.ind_name,
                info.num_params,
                SENTINEL,
                info.ctor_idx,
                info.num_fields,
            ],
        )?;
        self.insert_or_replace(arena, info.name, off)?;
        Ok(off)
    }

    pub fn insert_rec(
        &mut self,
        arena: &mut BumpArena<'_>,
        info: RecData,
    ) -> Result<u32, ErrorKind> {
        let off = arena.alloc_perm(CONST_REC_WORDS)?;
        let safety = if info.is_unsafe {
            DeclSafety::Unsafe.as_u32()
        } else {
            DeclSafety::Safe.as_u32()
        };
        let mut w0 = CONST_REC | (safety << 4);
        if info.elim_to_any_sort {
            w0 |= IND_FLAG_ELIM_ANY;
        }
        if info.is_k_target {
            w0 |= IND_FLAG_K_TARGET;
        }
        arena.write_arr(
            off,
            &[
                w0,
                info.name,
                info.ty,
                info.lparams_off,
                info.lparams_len,
                info.ind_name,
                info.num_params,
                SENTINEL,
                info.num_motives,
                info.num_minors,
                info.num_indices,
                info.rules_off,
                info.rules_len,
                info.k_ctor_ret_ty,
                0,
                0,
            ],
        )?;
        self.insert_or_replace(arena, info.name, off)?;
        Ok(off)
    }
}

// --- LocalCtx (part of primitive #6) ---

const LCTX_ENTRY_WORDS: u32 = 6; // [fvar_id, ty, val_or_sentinel, prev_h_lo, prev_h_hi, prev_in_bucket]
const LCTX_INIT_HASH: u64 = 0x243f_6a88_85a3_08d3;

/// Flat arena-backed LIFO local context with O(1) push, O(1) pop, O(1) `fvar_id` lookup,
/// and rolling 64-bit hash for context-dependent memoization.
#[derive(Debug, Clone, Copy)]
pub struct LocalCtx {
    entries_off: u32,
    max_entries: u32,
    len: u32,
    buckets_off: u32,
    buckets_mask: u32,
    hash: u64,
    non_monotonic_from: u32,
}

impl LocalCtx {
    pub fn new_in(
        arena: &mut BumpArena<'_>,
        max_entries: u32,
        buckets_pow2: u32,
    ) -> Result<Self, ErrorKind> {
        if buckets_pow2 == 0 || !buckets_pow2.is_power_of_two() {
            return Err(ErrorKind::ArenaOom);
        }
        let entries_words = max_entries
            .checked_mul(LCTX_ENTRY_WORDS)
            .ok_or(ErrorKind::ArenaOom)?;
        let entries_off = arena.alloc_perm(entries_words)?;
        let buckets_off = arena.alloc_perm_filled(buckets_pow2, SENTINEL)?;
        Ok(Self {
            entries_off,
            max_entries,
            len: 0,
            buckets_off,
            buckets_mask: buckets_pow2 - 1,
            hash: LCTX_INIT_HASH,
            non_monotonic_from: SENTINEL,
        })
    }

    #[inline]
    pub fn len(&self) -> u32 {
        self.len
    }

    #[inline]
    pub fn ty_at(&self, arena: &BumpArena<'_>, idx: u32) -> Result<u32, ErrorKind> {
        if idx >= self.len {
            return Err(ErrorKind::MalformedIr);
        }
        arena.get(self.entries_off + idx * LCTX_ENTRY_WORDS + 1)
    }

    #[inline]
    pub fn fvar_id_at(&self, arena: &BumpArena<'_>, idx: u32) -> Result<u32, ErrorKind> {
        if idx >= self.len {
            return Err(ErrorKind::MalformedIr);
        }
        arena.get(self.entries_off + idx * LCTX_ENTRY_WORDS)
    }

    #[inline]
    pub fn hash(&self) -> u64 {
        self.hash
    }

    /// O(1) prefix hash of `lctx[0..min(prefix_len, self.len)]`, using the `prev_hash`
    /// already stored in `entries[prefix_len]`. Returns `0` for `prefix_len == 0` (closed expr).
    #[inline]
    pub fn hash_at_len(&self, arena: &BumpArena<'_>, prefix_len: u32) -> Result<u64, ErrorKind> {
        if prefix_len == 0 {
            return Ok(0);
        }
        if prefix_len >= self.len || self.non_monotonic_from != SENTINEL {
            return Ok(self.hash);
        }
        let base = self.entries_off + prefix_len * LCTX_ENTRY_WORDS;
        let s = arena.read_ref::<6>(base)?;
        Ok(((s[4] as u64) << 32) | (s[3] as u64))
    }

    #[inline]
    fn mix(h: u64, fvar_id: u32, ty: u32, val: u32) -> u64 {
        let mut z = h ^ (fvar_id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        z ^= (ty as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let v_tag = if val != SENTINEL {
            (val as u64) | (1u64 << 32)
        } else {
            0u64
        };
        z ^= v_tag.wrapping_mul(0x94d0_49bb_1331_11eb);
        splitmix64(z)
    }

    #[inline]
    fn bucket_idx(&self, fvar_id: u32) -> u32 {
        self.buckets_off + (hash_u32(fvar_id) & self.buckets_mask)
    }

    pub fn push(
        &mut self,
        arena: &mut BumpArena<'_>,
        fvar_id: u32,
        ty: u32,
        val: u32,
    ) -> Result<(), ErrorKind> {
        if self.len >= self.max_entries {
            return Err(ErrorKind::StackOverflow);
        }
        let prev_hash = self.hash;
        self.hash = Self::mix(prev_hash, fvar_id, ty, val);
        let idx = self.len;
        if fvar_id < idx && self.non_monotonic_from == SENTINEL {
            self.non_monotonic_from = idx;
        }
        let base = self.entries_off + idx * LCTX_ENTRY_WORDS;
        let b_idx = self.bucket_idx(fvar_id);
        let prev_in_bucket = arena.get(b_idx)?;
        arena.write_arr(
            base,
            &[
                fvar_id,
                ty,
                val,
                prev_hash as u32,
                (prev_hash >> 32) as u32,
                prev_in_bucket,
            ],
        )?;
        arena.set(b_idx, idx)?;
        self.len += 1;
        Ok(())
    }

    pub fn pop(&mut self, arena: &mut BumpArena<'_>) -> Result<(), ErrorKind> {
        if self.len == 0 {
            return Ok(());
        }
        self.len -= 1;
        let idx = self.len;
        if idx <= self.non_monotonic_from {
            self.non_monotonic_from = SENTINEL;
        }
        let base = self.entries_off + idx * LCTX_ENTRY_WORDS;
        let s = arena.read_arr::<6>(base)?;
        let fvar_id = s[0];
        let ph_lo = s[3];
        let ph_hi = s[4];
        let prev_in_bucket = s[5];
        let b_idx = self.bucket_idx(fvar_id);
        arena.set(b_idx, prev_in_bucket)?;
        self.hash = ((ph_hi as u64) << 32) | (ph_lo as u64);
        Ok(())
    }

    pub fn pop_to(&mut self, arena: &mut BumpArena<'_>, target_len: u32) -> Result<(), ErrorKind> {
        while self.len > target_len {
            self.pop(arena)?;
        }
        Ok(())
    }

    /// Returns `Some((ty, val_or_sentinel))` if `fvar_id` is in scope.
    pub fn get(&self, arena: &BumpArena<'_>, fvar_id: u32) -> Result<Option<(u32, u32)>, ErrorKind> {
        let mut cur = arena.get(self.bucket_idx(fvar_id))?;
        while cur != SENTINEL {
            let base = self.entries_off + cur * LCTX_ENTRY_WORDS;
            if arena.get(base)? == fvar_id {
                let ty = arena.get(base + 1)?;
                let val = arena.get(base + 2)?;
                return Ok(Some((ty, val)));
            }
            cur = arena.get(base + 5)?;
        }
        Ok(None)
    }
}

// ===========================================================================
// 7. MemoTable — 4-way set-associative (Tree-PLRU) flat u32 memo table in arena
// ===========================================================================

const MEMO_WAY_WORDS: u32 = 5;
const MEMO_SET4_WORDS: u32 = MEMO_WAY_WORDS * 4;
const MEMO_FLAG_OCCUPIED: u32 = 1 << 31;
const MEMO_FLAG_AUX: u32 = 1 << 30;
const MEMO_FLAG_PLRU: u32 = 1 << 29;
pub const MEMO_MAX_EPOCH: u32 = (1 << 29) - 1;

#[inline]
fn plru4_touch(s: &mut [u32; 20], way: usize) {
    match way {
        0 => {
            s[4] |= MEMO_FLAG_PLRU;
            s[9] |= MEMO_FLAG_PLRU;
        }
        1 => {
            s[4] |= MEMO_FLAG_PLRU;
            s[9] &= !MEMO_FLAG_PLRU;
        }
        2 => {
            s[4] &= !MEMO_FLAG_PLRU;
            s[14] |= MEMO_FLAG_PLRU;
        }
        _ => {
            s[4] &= !MEMO_FLAG_PLRU;
            s[14] &= !MEMO_FLAG_PLRU;
        }
    }
}

#[inline]
fn plru4_victim(s: &[u32; 20], epoch: u32) -> usize {
    let mut w = 0usize;
    while w < 4 {
        if (s[w * 5 + 4] & MEMO_MAX_EPOCH) != epoch {
            return w;
        }
        w += 1;
    }
    if (s[4] & MEMO_FLAG_PLRU) == 0 {
        if (s[9] & MEMO_FLAG_PLRU) == 0 { 0 } else { 1 }
    } else if (s[14] & MEMO_FLAG_PLRU) == 0 {
        2
    } else {
        3
    }
}

/// Parameterized 4-way set-associative (Tree-PLRU) power-of-2 flat `u32` memo table inside `BumpArena`.
/// Instantiated as `DefEqMemo`, `WhnfMemo`, and `InferMemo`.
#[derive(Debug, Clone, Copy)]
pub struct MemoTable {
    base: u32,
    pow2: u32,
    set_mask: u32,
    pub hits: u64,
    pub misses: u64,
    pub evictions: u64,
}

impl MemoTable {
    pub fn disabled() -> Self {
        Self {
            base: 0,
            pow2: 0,
            set_mask: 0,
            hits: 0,
            misses: 0,
            evictions: 0,
        }
    }

    /// Total words required for a `2^pow2`-entry set-associative table.
    pub fn words_needed(pow2: u32) -> Option<u32> {
        if pow2 == 0 {
            return Some(0);
        }
        if pow2 > 24 {
            return None;
        }
        let n_entries = 1u64 << (pow2 as u64);
        let words = n_entries.checked_mul(MEMO_WAY_WORDS as u64)?;
        u32::try_from(words).ok()
    }

    pub fn new_in(arena: &mut BumpArena<'_>, pow2: u32) -> Result<Self, ErrorKind> {
        if pow2 == 0 {
            return Ok(Self::disabled());
        }
        let words = Self::words_needed(pow2).ok_or(ErrorKind::InvalidMemoPow2)?;
        let base = arena.alloc_perm_zeroed(words)?;
        let n_sets = if pow2 >= 2 { 1u32 << (pow2 - 2) } else { 1 };
        Ok(Self {
            base,
            pow2,
            set_mask: n_sets - 1,
            hits: 0,
            misses: 0,
            evictions: 0,
        })
    }

    #[inline]
    pub fn pow2(&self) -> u32 {
        self.pow2
    }

    pub fn clear(&mut self, arena: &mut BumpArena<'_>) -> Result<(), ErrorKind> {
        if self.pow2 == 0 {
            return Ok(());
        }
        let words = Self::words_needed(self.pow2).ok_or(ErrorKind::ArenaOom)?;
        arena.fill_words(self.base, words, 0)?;
        Ok(())
    }

    #[inline]
    fn set_base(&self, k0: u32, k1: u32, lctx_hash: u64, env_epoch: u32) -> u32 {
        let mut z = ((k0 as u64) << 32) | (k1 as u64);
        z ^= lctx_hash.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        z ^= (env_epoch as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let set_idx = (splitmix64(z) as u32) & self.set_mask;
        self.base + set_idx * MEMO_SET4_WORDS
    }

    // --- DefEqMemo: key=(min(a,b), max(a,b), lctx_hash, epoch), value=bool in AUX ---

    pub fn lookup_defeq(
        &mut self,
        arena: &mut BumpArena<'_>,
        a: u32,
        b: u32,
        lctx_hash: u64,
        env_epoch: u32,
    ) -> Result<Option<bool>, ErrorKind> {
        if self.pow2 < 2 {
            return Ok(None);
        }
        let (x, y) = if a <= b { (a, b) } else { (b, a) };
        let sb = self.set_base(x, y, lctx_hash, env_epoch);
        let l_lo = lctx_hash as u32;
        let l_hi = (lctx_hash >> 32) as u32;
        let epoch = env_epoch & MEMO_MAX_EPOCH;

        let s = arena.read_mut::<20>(sb)?;
        let mut w = 0usize;
        while w < 4 {
            let off = w * 5;
            let m = s[off + 4];
            if (m & MEMO_FLAG_OCCUPIED) != 0
                && (m & MEMO_MAX_EPOCH) == epoch
                && s[off] == x
                && s[off + 1] == y
                && s[off + 2] == l_lo
                && s[off + 3] == l_hi
            {
                plru4_touch(s, w);
                self.hits += 1;
                return Ok(Some((m & MEMO_FLAG_AUX) != 0));
            }
            w += 1;
        }
        self.misses += 1;
        Ok(None)
    }

    pub fn insert_defeq(
        &mut self,
        arena: &mut BumpArena<'_>,
        a: u32,
        b: u32,
        lctx_hash: u64,
        env_epoch: u32,
        res: bool,
    ) -> Result<(), ErrorKind> {
        if self.pow2 < 2 {
            return Ok(());
        }
        let (x, y) = if a <= b { (a, b) } else { (b, a) };
        let sb = self.set_base(x, y, lctx_hash, env_epoch);
        let l_lo = lctx_hash as u32;
        let l_hi = (lctx_hash >> 32) as u32;
        let epoch = env_epoch & MEMO_MAX_EPOCH;
        let aux = if res { MEMO_FLAG_AUX } else { 0 };
        let new_meta = MEMO_FLAG_OCCUPIED | aux | epoch;

        let s = arena.read_mut::<20>(sb)?;
        let mut empty_way = 4usize;
        let mut w = 0usize;
        while w < 4 {
            let off = w * 5;
            let m = s[off + 4];
            if (m & MEMO_FLAG_OCCUPIED) == 0 || (m & MEMO_MAX_EPOCH) != epoch {
                if empty_way == 4 {
                    empty_way = w;
                }
            } else if s[off] == x && s[off + 1] == y && s[off + 2] == l_lo && s[off + 3] == l_hi {
                s[off + 4] = (m & MEMO_FLAG_PLRU) | new_meta;
                plru4_touch(s, w);
                return Ok(());
            }
            w += 1;
        }
        let target = if empty_way < 4 {
            empty_way
        } else {
            self.evictions += 1;
            plru4_victim(s, epoch)
        };
        let off = target * 5;
        let keep_plru = s[off + 4] & MEMO_FLAG_PLRU;
        s[off] = x;
        s[off + 1] = y;
        s[off + 2] = l_lo;
        s[off + 3] = l_hi;
        s[off + 4] = keep_plru | new_meta;
        plru4_touch(s, target);
        Ok(())
    }

    // --- WhnfMemo / InferMemo: key=(e, aux_flag, lctx_hash, epoch), value=u32 ---

    pub fn lookup_expr(
        &mut self,
        arena: &mut BumpArena<'_>,
        e: u32,
        aux_flag: bool,
        lctx_hash: u64,
        env_epoch: u32,
    ) -> Result<Option<u32>, ErrorKind> {
        if self.pow2 < 2 {
            return Ok(None);
        }
        let aux_u32 = u32::from(aux_flag);
        let sb = self.set_base(e, aux_u32, lctx_hash, env_epoch);
        let l_lo = lctx_hash as u32;
        let l_hi = (lctx_hash >> 32) as u32;
        let want_meta_mask = MEMO_FLAG_OCCUPIED | MEMO_FLAG_AUX | MEMO_MAX_EPOCH;
        let want_meta = MEMO_FLAG_OCCUPIED
            | (if aux_flag { MEMO_FLAG_AUX } else { 0 })
            | (env_epoch & MEMO_MAX_EPOCH);

        let s = arena.read_mut::<20>(sb)?;
        let mut w = 0usize;
        while w < 4 {
            let off = w * 5;
            let m = s[off + 4];
            if (m & want_meta_mask) == want_meta
                && s[off] == e
                && s[off + 2] == l_lo
                && s[off + 3] == l_hi
            {
                let val = s[off + 1];
                plru4_touch(s, w);
                self.hits += 1;
                return Ok(Some(val));
            }
            w += 1;
        }
        self.misses += 1;
        Ok(None)
    }

    pub fn insert_expr(
        &mut self,
        arena: &mut BumpArena<'_>,
        e: u32,
        aux_flag: bool,
        lctx_hash: u64,
        env_epoch: u32,
        val: u32,
    ) -> Result<(), ErrorKind> {
        if self.pow2 < 2 {
            return Ok(());
        }
        let aux_u32 = u32::from(aux_flag);
        let sb = self.set_base(e, aux_u32, lctx_hash, env_epoch);
        let l_lo = lctx_hash as u32;
        let l_hi = (lctx_hash >> 32) as u32;
        let epoch = env_epoch & MEMO_MAX_EPOCH;
        let want_meta_mask = MEMO_FLAG_OCCUPIED | MEMO_FLAG_AUX | MEMO_MAX_EPOCH;
        let new_meta = MEMO_FLAG_OCCUPIED | (if aux_flag { MEMO_FLAG_AUX } else { 0 }) | epoch;

        let s = arena.read_mut::<20>(sb)?;
        let mut empty_way = 4usize;
        let mut w = 0usize;
        while w < 4 {
            let off = w * 5;
            let m = s[off + 4];
            if (m & MEMO_FLAG_OCCUPIED) == 0 || (m & MEMO_MAX_EPOCH) != epoch {
                if empty_way == 4 {
                    empty_way = w;
                }
            } else if (m & want_meta_mask) == new_meta
                && s[off] == e
                && s[off + 2] == l_lo
                && s[off + 3] == l_hi
            {
                s[off + 1] = val;
                s[off + 4] = (m & MEMO_FLAG_PLRU) | new_meta;
                plru4_touch(s, w);
                return Ok(());
            }
            w += 1;
        }
        let target = if empty_way < 4 {
            empty_way
        } else {
            self.evictions += 1;
            plru4_victim(s, epoch)
        };
        let off = target * 5;
        let keep_plru = s[off + 4] & MEMO_FLAG_PLRU;
        s[off] = e;
        s[off + 1] = val;
        s[off + 2] = l_lo;
        s[off + 3] = l_hi;
        s[off + 4] = keep_plru | new_meta;
        plru4_touch(s, target);
        Ok(())
    }
}

/// Type alias for the definitional equality memo table.
pub type DefEqMemo = MemoTable;
/// Type alias for the WHNF memo table.
pub type WhnfMemo = MemoTable;
/// Type alias for the type inference memo table.
pub type InferMemo = MemoTable;

// ===========================================================================
// 8. BigNatSlice — Zero-alloc base-2^32 arbitrary-precision natural arithmetic
// ===========================================================================

/// Arena-backed little-endian base-`2^32` arbitrary-precision natural number.
/// Normalized: no trailing zero limbs (`0` has `len == 0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BigNatSlice {
    pub off: u32,
    pub len: u32,
}

impl BigNatSlice {
    #[inline]
    pub const fn zero() -> Self {
        Self { off: 0, len: 0 }
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.len == 0
    }

    pub fn from_u64(arena: &mut BumpArena<'_>, v: u64) -> Result<Self, ErrorKind> {
        if v == 0 {
            return Ok(Self::zero());
        }
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        if hi == 0 {
            let off = arena.alloc_scratch(1)?;
            arena.set(off, lo)?;
            Ok(Self { off, len: 1 })
        } else {
            let off = arena.alloc_scratch(2)?;
            arena.set(off, lo)?;
            arena.set(off + 1, hi)?;
            Ok(Self { off, len: 2 })
        }
    }

    pub fn to_u64(self, arena: &BumpArena<'_>) -> Result<Option<u64>, ErrorKind> {
        match self.len {
            0 => Ok(Some(0)),
            1 => Ok(Some(arena.get(self.off)? as u64)),
            2 => {
                let lo = arena.get(self.off)? as u64;
                let hi = arena.get(self.off + 1)? as u64;
                Ok(Some((hi << 32) | lo))
            }
            _ => Ok(None),
        }
    }

    pub fn is_one(self, arena: &BumpArena<'_>) -> Result<bool, ErrorKind> {
        Ok(self.len == 1 && arena.get(self.off)? == 1)
    }

    fn normalize(arena: &BumpArena<'_>, off: u32, mut len: u32) -> Result<Self, ErrorKind> {
        while len > 0 && arena.get(off + len - 1)? == 0 {
            len -= 1;
        }
        if len == 0 {
            Ok(Self::zero())
        } else {
            Ok(Self { off, len })
        }
    }

    pub fn clone_scratch(self, arena: &mut BumpArena<'_>) -> Result<Self, ErrorKind> {
        if self.len == 0 {
            return Ok(Self::zero());
        }
        let dst = arena.alloc_scratch(self.len)?;
        arena.copy_within_words(self.off, dst, self.len)?;
        Ok(Self {
            off: dst,
            len: self.len,
        })
    }

    pub fn cmp(arena: &BumpArena<'_>, a: Self, b: Self) -> Result<Ordering, ErrorKind> {
        if a.len != b.len {
            return Ok(a.len.cmp(&b.len));
        }
        let mut i = a.len;
        while i > 0 {
            i -= 1;
            let la = arena.get(a.off + i)?;
            let lb = arena.get(b.off + i)?;
            if la != lb {
                return Ok(la.cmp(&lb));
            }
        }
        Ok(Ordering::Equal)
    }

    /// Parse base-10 ASCII digits into a base-`2^32` `BigNatSlice` on arena scratch.
    #[cold]
    #[inline(never)]
    pub fn from_dec(arena: &mut BumpArena<'_>, digits: &[u8]) -> Result<Option<Self>, ErrorKind> {
        if digits.is_empty() {
            return Ok(None);
        }
        for &b in digits {
            if !b.is_ascii_digit() {
                return Ok(None);
            }
        }
        let mut start = 0usize;
        while let Some(&b'0') = digits.get(start) {
            start += 1;
        }
        let Some(sig) = digits.get(start..) else {
            return Ok(Some(Self::zero()));
        };
        if sig.is_empty() {
            return Ok(Some(Self::zero()));
        }
        let cap = u32::try_from((sig.len() / 9).saturating_add(2)).map_err(|_| ErrorKind::ArenaOom)?;
        let off = arena.alloc_scratch_zeroed(cap)?;
        let mut len = 0u32;

        let mut pos = 0usize;
        while pos < sig.len() {
            let chunk_len = if sig.len() - pos >= 9 { 9 } else { sig.len() - pos };
            let mut chunk_val: u64 = 0;
            let mut mult: u64 = 1;
            let mut j = 0usize;
            while j < chunk_len {
                chunk_val = chunk_val * 10 + (sig[pos + j] - b'0') as u64;
                mult *= 10;
                j += 1;
            }
            pos += chunk_len;

            let mut carry = chunk_val;
            let mut i = 0u32;
            while i < len {
                let prod = (arena.get(off + i)? as u64) * mult + carry;
                arena.set(off + i, prod as u32)?;
                carry = prod >> 32;
                i += 1;
            }
            while carry > 0 {
                if len >= cap {
                    return Err(ErrorKind::ArenaOom);
                }
                arena.set(off + len, carry as u32)?;
                carry >>= 32;
                len += 1;
            }
        }
        Ok(Some(Self::normalize(arena, off, len)?))
    }

    /// Parse an interned decimal string in `InternPool` directly into a `BigNatSlice`.
    #[cold]
    #[inline(never)]
    pub fn from_interned_str(
        arena: &mut BumpArena<'_>,
        pool: &InternPool,
        str_id: u32,
    ) -> Result<Option<Self>, ErrorKind> {
        let slen = pool.str_len(arena, str_id)?;
        if slen == 0 {
            return Ok(None);
        }
        let mut i = 0u32;
        while i < slen {
            let b = pool.str_byte_at(arena, str_id, i)?;
            if !b.is_ascii_digit() {
                return Ok(None);
            }
            i += 1;
        }
        let mut start = 0u32;
        while start < slen && pool.str_byte_at(arena, str_id, start)? == b'0' {
            start += 1;
        }
        if start == slen {
            return Ok(Some(Self::zero()));
        }
        let sig_len = slen - start;
        let cap = (sig_len / 9).saturating_add(2);
        let off = arena.alloc_scratch_zeroed(cap)?;
        let mut len = 0u32;

        let mut pos = start;
        while pos < slen {
            let rem = slen - pos;
            let chunk_len = if rem >= 9 { 9 } else { rem };
            let mut chunk_val: u64 = 0;
            let mut mult: u64 = 1;
            let mut j = 0u32;
            while j < chunk_len {
                let b = pool.str_byte_at(arena, str_id, pos + j)?;
                chunk_val = chunk_val * 10 + (b - b'0') as u64;
                mult *= 10;
                j += 1;
            }
            pos += chunk_len;

            let mut carry = chunk_val;
            let mut k = 0u32;
            while k < len {
                let prod = (arena.get(off + k)? as u64) * mult + carry;
                arena.set(off + k, prod as u32)?;
                carry = prod >> 32;
                k += 1;
            }
            while carry > 0 {
                if len >= cap {
                    return Err(ErrorKind::ArenaOom);
                }
                arena.set(off + len, carry as u32)?;
                carry >>= 32;
                len += 1;
            }
        }
        Ok(Some(Self::normalize(arena, off, len)?))
    }

    /// Format as canonical base-10 ASCII into caller slice `out`. Returns `Ok(Some(written_len))`
    /// or `Ok(None)` if `out` is too small.
    #[cold]
    #[inline(never)]
    pub fn to_dec(
        arena: &mut BumpArena<'_>,
        a: Self,
        out: &mut [u8],
    ) -> Result<Option<usize>, ErrorKind> {
        if a.is_zero() {
            if out.is_empty() {
                return Ok(None);
            }
            out[0] = b'0';
            return Ok(Some(1));
        }
        let mark = arena.mark();
        let res = (|| -> Result<Option<usize>, ErrorKind> {
            let work = a.clone_scratch(arena)?;
            let mut cur_len = work.len;
            let mut written = 0usize;
            while cur_len > 0 {
                let mut rem: u64 = 0;
                let mut i = cur_len;
                while i > 0 {
                    i -= 1;
                    let cur = (rem << 32) | (arena.get(work.off + i)? as u64);
                    arena.set(work.off + i, (cur / 1_000_000_000) as u32)?;
                    rem = cur % 1_000_000_000;
                }
                while cur_len > 0 && arena.get(work.off + cur_len - 1)? == 0 {
                    cur_len -= 1;
                }
                let mut r = rem as u32;
                if cur_len > 0 {
                    let mut d = 0usize;
                    while d < 9 {
                        if written >= out.len() {
                            return Ok(None);
                        }
                        out[written] = b'0' + (r % 10) as u8;
                        r /= 10;
                        written += 1;
                        d += 1;
                    }
                } else {
                    if r == 0 && written == 0 {
                        if out.is_empty() {
                            return Ok(None);
                        }
                        out[0] = b'0';
                        written = 1;
                    } else {
                        while r > 0 {
                            if written >= out.len() {
                                return Ok(None);
                            }
                            out[written] = b'0' + (r % 10) as u8;
                            r /= 10;
                            written += 1;
                        }
                    }
                }
            }
            // Reverse in place
            let mut lo = 0usize;
            let mut hi = written;
            while lo + 1 < hi {
                hi -= 1;
                if let (Some(&a_b), Some(&b_b)) = (out.get(lo), out.get(hi)) {
                    if let Some(dst_lo) = out.get_mut(lo) {
                        *dst_lo = b_b;
                    }
                    if let Some(dst_hi) = out.get_mut(hi) {
                        *dst_hi = a_b;
                    }
                }
                lo += 1;
            }
            Ok(Some(written))
        })();
        arena.reset(mark);
        res
    }

    /// Format as canonical base-10 ASCII and intern into `InternPool` (arbitrary digit length).
    #[cold]
    #[inline(never)]
    pub fn to_interned_str(
        arena: &mut BumpArena<'_>,
        pool: &mut InternPool,
        a: Self,
    ) -> Result<u32, ErrorKind> {
        if a.is_zero() {
            return pool.intern_bytes(arena, b"0");
        }
        // Fast stack path for <= 544 digits (covers all <= 512-digit kernel reductions!)
        if a.len <= 56 {
            let mut buf = [0u8; 560];
            if let Some(n) = Self::to_dec(arena, a, &mut buf)? {
                if let Some(sl) = buf.get(..n) {
                    return pool.intern_bytes(arena, sl);
                }
            }
        }
        // General arena-backed path for huge numbers (> 544 digits)
        let mark = arena.mark();
        let res = (|| -> Result<u32, ErrorKind> {
            let work = a.clone_scratch(arena)?;
            let max_chunks = work
                .len
                .checked_mul(2)
                .and_then(|v| v.checked_add(2))
                .ok_or(ErrorKind::ArenaOom)?;
            let chunks_off = arena.alloc_scratch(max_chunks)?;
            let mut n_chunks = 0u32;
            let mut cur_len = work.len;
            while cur_len > 0 {
                let mut rem: u64 = 0;
                let mut i = cur_len;
                while i > 0 {
                    i -= 1;
                    let cur = (rem << 32) | (arena.get(work.off + i)? as u64);
                    arena.set(work.off + i, (cur / 1_000_000_000) as u32)?;
                    rem = cur % 1_000_000_000;
                }
                while cur_len > 0 && arena.get(work.off + cur_len - 1)? == 0 {
                    cur_len -= 1;
                }
                if n_chunks >= max_chunks {
                    return Err(ErrorKind::ArenaOom);
                }
                arena.set(chunks_off + n_chunks, rem as u32)?;
                n_chunks += 1;
            }
            // Count exact decimal length & intern directly via packed bytes in scratch
            let top_chunk = arena.get(chunks_off + n_chunks - 1)?;
            let mut top_digits = 1u32;
            let mut t = top_chunk;
            while t >= 10 {
                t /= 10;
                top_digits += 1;
            }
            let total_bytes = (n_chunks - 1)
                .checked_mul(9)
                .and_then(|v| v.checked_add(top_digits))
                .ok_or(ErrorKind::ArenaOom)?;
            let n_words = total_bytes.checked_add(3).ok_or(ErrorKind::ArenaOom)? / 4;
            let packed_off = arena.alloc_scratch_zeroed(n_words)?;
            let mut write_pos = 0u32;
            // Write top chunk
            let mut tmp = [0u8; 9];
            let td = (top_digits as usize).min(9);
            let mut d = td;
            let mut v = top_chunk;
            while d > 0 {
                d -= 1;
                if let Some(slot) = tmp.get_mut(d) {
                    *slot = b'0' + (v % 10) as u8;
                }
                v /= 10;
            }
            let mut k = 0usize;
            while k < td {
                let wi = write_pos >> 2;
                let sh = (write_pos & 3) * 8;
                let prev = arena.get(packed_off + wi)?;
                let byte = tmp.get(k).copied().unwrap_or(0);
                arena.set(packed_off + wi, prev | ((byte as u32) << sh))?;
                write_pos += 1;
                k += 1;
            }
            let mut ci = n_chunks - 1;
            while ci > 0 {
                ci -= 1;
                let mut v2 = arena.get(chunks_off + ci)?;
                let mut j = 9usize;
                while j > 0 {
                    j -= 1;
                    tmp[j] = b'0' + (v2 % 10) as u8;
                    v2 /= 10;
                }
                let mut m = 0usize;
                while m < 9 {
                    let wi = write_pos >> 2;
                    let sh = (write_pos & 3) * 8;
                    let prev = arena.get(packed_off + wi)?;
                    arena.set(packed_off + wi, prev | ((tmp[m] as u32) << sh))?;
                    write_pos += 1;
                    m += 1;
                }
            }
            // Intern from packed words directly
            intern_packed_words(arena, pool, packed_off, total_bytes)
        })();
        arena.reset(mark);
        res
    }

    pub fn dec_digits(arena: &mut BumpArena<'_>, a: Self) -> Result<usize, ErrorKind> {
        if a.is_zero() {
            return Ok(1);
        }
        // Quick lower bound for huge numbers
        let mut buf = [0u8; 560];
        if a.len <= 56 {
            if let Some(n) = Self::to_dec(arena, a, &mut buf)? {
                return Ok(n);
            }
        }
        // Guaranteed > MAX_REDUCED_DIGITS
        Ok(MAX_REDUCED_DIGITS + 1)
    }

    pub fn add(arena: &mut BumpArena<'_>, a: Self, b: Self) -> Result<Self, ErrorKind> {
        if a.is_zero() {
            return b.clone_scratch(arena);
        }
        if b.is_zero() {
            return a.clone_scratch(arena);
        }
        let n = if a.len >= b.len { a.len } else { b.len };
        let cap = n.checked_add(1).ok_or(ErrorKind::ArenaOom)?;
        let off = arena.alloc_scratch(cap)?;
        let mut carry: u64 = 0;
        let mut i = 0u32;
        while i < n {
            let la = if i < a.len { arena.get(a.off + i)? as u64 } else { 0 };
            let lb = if i < b.len { arena.get(b.off + i)? as u64 } else { 0 };
            let s = la + lb + carry;
            arena.set(off + i, s as u32)?;
            carry = s >> 32;
            i += 1;
        }
        let len = if carry > 0 {
            arena.set(off + n, carry as u32)?;
            n + 1
        } else {
            n
        };
        Self::normalize(arena, off, len)
    }

    pub fn add_u32(arena: &mut BumpArena<'_>, a: Self, k: u32) -> Result<Self, ErrorKind> {
        if k == 0 {
            return a.clone_scratch(arena);
        }
        if a.is_zero() {
            return Self::from_u64(arena, k as u64);
        }
        let cap = a.len.checked_add(1).ok_or(ErrorKind::ArenaOom)?;
        let off = arena.alloc_scratch(cap)?;
        let mut carry = k as u64;
        let mut i = 0u32;
        while i < a.len {
            let s = (arena.get(a.off + i)? as u64) + carry;
            arena.set(off + i, s as u32)?;
            carry = s >> 32;
            i += 1;
        }
        let len = if carry > 0 {
            arena.set(off + a.len, carry as u32)?;
            a.len + 1
        } else {
            a.len
        };
        Self::normalize(arena, off, len)
    }

    /// Saturating subtraction (`a - b`, returning `0` if `a <= b`).
    pub fn sub(arena: &mut BumpArena<'_>, a: Self, b: Self) -> Result<Self, ErrorKind> {
        if Self::cmp(arena, a, b)? != Ordering::Greater {
            return Ok(Self::zero());
        }
        let off = arena.alloc_scratch(a.len)?;
        let mut borrow: u64 = 0;
        let mut i = 0u32;
        while i < a.len {
            let la = arena.get(a.off + i)? as u64;
            let lb = if i < b.len { arena.get(b.off + i)? as u64 } else { 0 };
            let sub = lb + borrow;
            if la >= sub {
                arena.set(off + i, (la - sub) as u32)?;
                borrow = 0;
            } else {
                arena.set(off + i, ((1u64 << 32) + la - sub) as u32)?;
                borrow = 1;
            }
            i += 1;
        }
        Self::normalize(arena, off, a.len)
    }

    pub fn pred(arena: &mut BumpArena<'_>, a: Self) -> Result<Option<Self>, ErrorKind> {
        if a.is_zero() {
            return Ok(None);
        }
        let off = arena.alloc_scratch(a.len)?;
        let mut borrow: u64 = 1;
        let mut i = 0u32;
        while i < a.len {
            let la = arena.get(a.off + i)? as u64;
            if la >= borrow {
                arena.set(off + i, (la - borrow) as u32)?;
                borrow = 0;
            } else {
                arena.set(off + i, ((1u64 << 32) + la - borrow) as u32)?;
                borrow = 1;
            }
            i += 1;
        }
        Ok(Some(Self::normalize(arena, off, a.len)?))
    }

    pub fn mul(arena: &mut BumpArena<'_>, a: Self, b: Self) -> Result<Self, ErrorKind> {
        if a.is_zero() || b.is_zero() {
            return Ok(Self::zero());
        }
        let total = a.len.checked_add(b.len).ok_or(ErrorKind::ArenaOom)?;
        let off = arena.alloc_scratch_zeroed(total)?;
        let mut i = 0u32;
        while i < a.len {
            let a64 = arena.get(a.off + i)? as u64;
            let mut carry: u64 = 0;
            let mut j = 0u32;
            while j < b.len {
                let b64 = arena.get(b.off + j)? as u64;
                let cur = (arena.get(off + i + j)? as u64) + a64 * b64 + carry;
                arena.set(off + i + j, cur as u32)?;
                carry = cur >> 32;
                j += 1;
            }
            let mut k = i + b.len;
            while carry > 0 {
                let cur = (arena.get(off + k)? as u64) + carry;
                arena.set(off + k, cur as u32)?;
                carry = cur >> 32;
                k += 1;
            }
            i += 1;
        }
        Self::normalize(arena, off, total)
    }

    /// Exact Euclidean division and remainder (`n / 0 = 0`, `n % 0 = n`).
    #[cold]
    #[inline(never)]
    pub fn div_rem(arena: &mut BumpArena<'_>, a: Self, b: Self) -> Result<(Self, Self), ErrorKind> {
        if b.is_zero() || Self::cmp(arena, a, b)? == Ordering::Less {
            let r = a.clone_scratch(arena)?;
            return Ok((Self::zero(), r));
        }
        if b.len == 1 {
            let d = arena.get(b.off)? as u64;
            if d == 0 {
                let r = a.clone_scratch(arena)?;
                return Ok((Self::zero(), r));
            }
            let q_off = arena.alloc_scratch_zeroed(a.len)?;
            let mut rem: u64 = 0;
            let mut i = a.len;
            while i > 0 {
                i -= 1;
                let cur = (rem << 32) | (arena.get(a.off + i)? as u64);
                arena.set(q_off + i, (cur / d) as u32)?;
                rem = cur % d;
            }
            let q = Self::normalize(arena, q_off, a.len)?;
            let r = Self::from_u64(arena, rem)?;
            return Ok((q, r));
        }

        // Exact bit-by-bit binary long division in base-2^32 (zero overflow, O(a.len + b.len) scratch).
        let q_off = arena.alloc_scratch_zeroed(a.len)?;
        let r_cap = b.len.checked_add(1).ok_or(ErrorKind::ArenaOom)?;
        let r_off = arena.alloc_scratch_zeroed(r_cap)?;
        let mut r_len = 0u32;

        let top_limb = arena.get(a.off + a.len - 1)?;
        let top_bits = 32 - top_limb.leading_zeros();
        let total_bits = (a.len - 1)
            .checked_mul(32)
            .and_then(|v| v.checked_add(top_bits))
            .ok_or(ErrorKind::ArenaOom)?;

        let mut bit = total_bits;
        while bit > 0 {
            bit -= 1;
            let limb_idx = bit >> 5;
            let bit_in_limb = bit & 31;
            let in_bit = (arena.get(a.off + limb_idx)? >> bit_in_limb) & 1;

            // rem = (rem << 1) | in_bit
            let mut carry = in_bit;
            let mut k = 0u32;
            while k < r_len {
                let w = arena.get(r_off + k)?;
                let next_carry = w >> 31;
                arena.set(r_off + k, (w << 1) | carry)?;
                carry = next_carry;
                k += 1;
            }
            if carry != 0 {
                if r_len >= r_cap {
                    return Err(ErrorKind::ArenaOom);
                }
                arena.set(r_off + r_len, carry)?;
                r_len += 1;
            }

            // Compare rem >= b
            let rem_slice = Self {
                off: r_off,
                len: r_len,
            };
            if Self::cmp(arena, rem_slice, b)? != Ordering::Less {
                // rem -= b in-place
                let mut borrow: u64 = 0;
                let mut j = 0u32;
                while j < r_len {
                    let la = arena.get(r_off + j)? as u64;
                    let lb = if j < b.len { arena.get(b.off + j)? as u64 } else { 0 };
                    let sub = lb + borrow;
                    if la >= sub {
                        arena.set(r_off + j, (la - sub) as u32)?;
                        borrow = 0;
                    } else {
                        arena.set(r_off + j, ((1u64 << 32) + la - sub) as u32)?;
                        borrow = 1;
                    }
                    j += 1;
                }
                while r_len > 0 && arena.get(r_off + r_len - 1)? == 0 {
                    r_len -= 1;
                }
                let q_old = arena.get(q_off + limb_idx)?;
                arena.set(q_off + limb_idx, q_old | (1u32 << bit_in_limb))?;
            }
        }
        let q = Self::normalize(arena, q_off, a.len)?;
        let r = Self::normalize(arena, r_off, r_len)?;
        Ok((q, r))
    }

    #[cold]
    #[inline(never)]
    pub fn pow_checked(
        arena: &mut BumpArena<'_>,
        base_in: Self,
        exp: Self,
    ) -> Result<Option<Self>, ErrorKind> {
        if exp.is_zero() {
            return Ok(Some(Self::from_u64(arena, 1)?));
        }
        if base_in.is_zero() {
            return Ok(Some(Self::zero()));
        }
        if base_in.is_one(arena)? {
            return Ok(Some(Self::from_u64(arena, 1)?));
        }
        let Some(mut e) = exp.to_u64(arena)? else {
            return Ok(None);
        };
        if e > 2048 {
            return Ok(None);
        }
        if Self::dec_digits(arena, base_in)? > MAX_REDUCED_DIGITS {
            return Ok(None);
        }
        // Keep base and acc in two fixed 64-limb scratch buffers so loop uses O(1) scratch!
        const BUF_LIMBS: u32 = 64;
        let acc_off = arena.alloc_scratch_zeroed(BUF_LIMBS)?;
        let base_off = arena.alloc_scratch_zeroed(BUF_LIMBS)?;
        if base_in.len > BUF_LIMBS {
            return Ok(None);
        }
        arena.set(acc_off, 1)?;
        let mut acc_len = 1u32;
        arena.copy_within_words(base_in.off, base_off, base_in.len)?;
        let mut base_len = base_in.len;

        while e > 0 {
            if (e & 1) == 1 {
                let m = arena.mark();
                let prod = Self::mul(
                    arena,
                    Self {
                        off: acc_off,
                        len: acc_len,
                    },
                    Self {
                        off: base_off,
                        len: base_len,
                    },
                )?;
                if prod.len > BUF_LIMBS || Self::dec_digits(arena, prod)? > MAX_REDUCED_DIGITS {
                    arena.reset(m);
                    return Ok(None);
                }
                arena.copy_within_words(prod.off, acc_off, prod.len)?;
                acc_len = prod.len;
                arena.reset(m);
            }
            e >>= 1;
            if e > 0 {
                let m = arena.mark();
                let sq = Self::mul(
                    arena,
                    Self {
                        off: base_off,
                        len: base_len,
                    },
                    Self {
                        off: base_off,
                        len: base_len,
                    },
                )?;
                if sq.len > BUF_LIMBS || Self::dec_digits(arena, sq)? > MAX_REDUCED_DIGITS {
                    arena.reset(m);
                    return Ok(None);
                }
                arena.copy_within_words(sq.off, base_off, sq.len)?;
                base_len = sq.len;
                arena.reset(m);
            }
        }
        Ok(Some(Self::normalize(arena, acc_off, acc_len)?))
    }
}

fn intern_packed_words(
    arena: &mut BumpArena<'_>,
    pool: &mut InternPool,
    packed_off: u32,
    byte_len: u32,
) -> Result<u32, ErrorKind> {
    let n_words = byte_len.checked_add(3).ok_or(ErrorKind::ArenaOom)? / 4;
    let mut h: u32 = 0x811c_9dc5 ^ byte_len;
    let mut i = 0u32;
    while i < n_words {
        h = hash_combine(h, arena.get(packed_off + i)?);
        i += 1;
    }
    h = hash_u32(h);
    let b_idx = pool.str_buckets_off + (h & pool.str_buckets_mask);
    let mut cur = arena.get(b_idx)?;
    while cur != SENTINEL {
        if arena.get(cur + 1)? == h && arena.get(cur)? == byte_len {
            let mut eq = true;
            let mut j = 0u32;
            while j < n_words {
                if arena.get(cur + STR_HDR_WORDS + j)? != arena.get(packed_off + j)? {
                    eq = false;
                    break;
                }
                j += 1;
            }
            if eq {
                return Ok(cur);
            }
        }
        cur = arena.get(cur + 2)?;
    }
    let total = STR_HDR_WORDS
        .checked_add(n_words)
        .ok_or(ErrorKind::ArenaOom)?;
    let off = arena.alloc_perm(total)?;
    let prev = arena.get(b_idx)?;
    arena.set(off, byte_len)?;
    arena.set(off + 1, h)?;
    arena.set(off + 2, prev)?;
    arena.copy_within_words(packed_off, off + STR_HDR_WORDS, n_words)?;
    arena.set(b_idx, off)?;
    Ok(off)
}
