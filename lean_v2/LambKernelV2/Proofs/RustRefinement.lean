import LambKernelV2.Specs.Spec
import LambKernelV2.Specs.RustLayout
import LambKernelV2.Proofs.Closures

/-!
# Proofs 4: Bit-Exact Refinement for `crates/lamb-kernel-fast`

Pure `Nat.testBit` / `UInt32` / `UInt64` proofs (zero `sorryAx`, zero `native_decide`,
zero `bv_decide`, strictly `propext`/`Quot.sound`/`Classical.choice`).
-/

namespace LambKernelV2.Proofs

open LambKernelV2.Specs

/-! ## Core `UInt32` / `UInt64` <-> `Nat.testBit` helpers -/

private theorem ui32_eq_of_testBit {a b : UInt32}
    (h : ∀ i : Nat, a.toNat.testBit i = b.toNat.testBit i) : a = b :=
  UInt32.toNat_inj.mp (Nat.eq_of_testBit_eq h)

private theorem ui64_eq_of_testBit {a b : UInt64}
    (h : ∀ i : Nat, a.toNat.testBit i = b.toNat.testBit i) : a = b :=
  UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq h)

private theorem ui8_eq_of_testBit {a b : UInt8}
    (h : ∀ i : Nat, a.toNat.testBit i = b.toNat.testBit i) : a = b :=
  UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq h)

private theorem ui64_testBit_not (x : UInt64) (i : Nat) :
    (~~~x).toNat.testBit i = (decide (i < 64) && !x.toNat.testBit i) := by
  have h := congrArg (fun bv : BitVec 64 => bv.getLsbD i) (UInt64.toBitVec_not (a := x))
  simp only [BitVec.getLsbD_not] at h
  change (~~~x).toNat.testBit i = (decide (i < 64) && !x.toNat.testBit i) at h
  exact h

private theorem ui64_testBit_shl (x s : UInt64) (n i : Nat) (hsn : s.toNat % 64 = n) :
    (x <<< s).toNat.testBit i = (decide (n ≤ i ∧ i < 64) && x.toNat.testBit (i - n)) := by
  rw [UInt64.toNat_shiftLeft, hsn, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hlt : i < 64 <;> by_cases hge : n ≤ i <;> simp [hlt, hge]

private theorem ui64_testBit_shr (x s : UInt64) (n i : Nat) (hsn : s.toNat % 64 = n) :
    (x >>> s).toNat.testBit i = x.toNat.testBit (n + i) := by
  rw [UInt64.toNat_shiftRight, hsn, Nat.testBit_shiftRight]

private theorem ui32_testBit_shl (x s : UInt32) (n i : Nat) (hsn : s.toNat % 32 = n) :
    (x <<< s).toNat.testBit i = (decide (n ≤ i ∧ i < 32) && x.toNat.testBit (i - n)) := by
  rw [UInt32.toNat_shiftLeft, hsn, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hlt : i < 32 <;> by_cases hge : n ≤ i <;> simp [hlt, hge]

private theorem ui32_testBit_shr (x s : UInt32) (n i : Nat) (hsn : s.toNat % 32 = n) :
    (x >>> s).toNat.testBit i = x.toNat.testBit (n + i) := by
  rw [UInt32.toNat_shiftRight, hsn, Nat.testBit_shiftRight]

private theorem testBit_pow_two_u32 (k : UInt32) (n : Nat) (hkn : k.toNat % 32 = n) (hn : n < 32) (i : Nat) :
    ((1 : UInt32) <<< k).toNat.testBit i = decide (i = n) := by
  rw [ui32_testBit_shl 1 k n i hkn]
  by_cases he : i = n
  · subst he; simp [hn]
  · have h1 : (1 : Nat).testBit (i - n) = decide (i - n = 0) := by
      rw [show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]; simp [eq_comm]
    by_cases hge : n ≤ i
    · simp [hge, he, h1, show i - n ≠ 0 by omega]
    · simp [hge, he]

private theorem testBit_pow_two_u64 (k : UInt64) (n : Nat) (hkn : k.toNat % 64 = n) (hn : n < 64) (i : Nat) :
    ((1 : UInt64) <<< k).toNat.testBit i = decide (i = n) := by
  rw [ui64_testBit_shl 1 k n i hkn]
  by_cases he : i = n
  · subst he; simp [hn]
  · have h1 : (1 : Nat).testBit (i - n) = decide (i - n = 0) := by
      rw [show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]; simp [eq_comm]
    by_cases hge : n ≤ i
    · simp [hge, he, h1, show i - n ≠ 0 by omega]
    · simp [hge, he]

private theorem testBit_lt_pow {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

private theorem testBit_bits (t : PackedTerm) (i : Nat) :
    t.bits.toNat.testBit i =
      if i < 32 then t.code.toNat.testBit i
      else if i < 48 then t.ctx.toNat.testBit (i - 32)
      else if i < 64 then t.ctx.toNat.testBit (i - 32)
      else false := by
  unfold PackedTerm.bits
  rw [UInt64.toNat_or, Nat.testBit_or, ui64_testBit_shl t.ctx.toUInt64 32 32 i rfl]
  simp only [UInt32.toNat_toUInt64]
  by_cases h32 : i < 32
  · have : ¬ (32 ≤ i) := by omega
    simp [h32, this]
  · have hc : t.code.toNat.testBit i = false :=
      testBit_lt_pow t.code.toNat_lt (by omega : 32 ≤ i)
    by_cases h64 : i < 64
    · have hge : 32 ≤ i := by omega
      by_cases h48 : i < 48 <;> simp [h32, h48, h64, hge, hc]
    · have hn48 : ¬ (i < 48) := by omega
      simp [h32, hn48, h64, hc]

private theorem bits_lt_pow48 (t : PackedTerm) (hctx : t.ctx.toNat < 65536) :
    t.bits.toNat < 2 ^ 48 := by
  unfold PackedTerm.bits
  rw [UInt64.toNat_or]
  apply Nat.or_lt_two_pow
  · simp only [UInt32.toNat_toUInt64]
    exact Nat.lt_trans t.code.toNat_lt (by decide)
  · rw [UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 by decide]
    simp only [UInt32.toNat_toUInt64]
    rw [Nat.shiftLeft_eq]
    have hmul : t.ctx.toNat * 2 ^ 32 < 2 ^ 48 := by omega
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hmul (by decide))]
    exact hmul

private theorem nat_le_or_left (x y : Nat) : x ≤ x ||| y := by
  have heq : x = x &&& (x ||| y) := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_or]
    cases x.testBit k <;> simp
  calc x = x &&& (x ||| y) := heq
       _ ≤ x ||| y := Nat.and_le_right

private theorem ctx_or_lt_65536 (a b : PackedTerm) (h : (a.ctx ||| b.ctx) < ctxLimit64) :
    a.ctx.toNat < 65536 ∧ b.ctx.toNat < 65536 := by
  have hlt : (a.ctx ||| b.ctx).toNat < 65536 := by
    have : (a.ctx ||| b.ctx).toNat < ctxLimit64.toNat := h
    simpa [show ctxLimit64.toNat = 65536 by decide] using this
  rw [UInt32.toNat_or] at hlt
  exact ⟨Nat.lt_of_le_of_lt (nat_le_or_left _ _) hlt,
         Nat.lt_of_le_of_lt (by rw [Nat.or_comm]; exact nat_le_or_left _ _) hlt⟩

/-! ## 1. `PackedTerm` (`term.rs`) bit-level proofs -/

theorem term_operand_strips_high16 (t : PackedTerm) (hi : UInt64) (hctx : t.ctx.toNat < 65536) :
    PackedTerm.operand (t.bits ||| (hi <<< 48)) = t := by
  cases t with | mk code ctx =>
  unfold PackedTerm.operand
  congr 1
  · apply ui32_eq_of_testBit; intro i
    rw [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow]
    by_cases h32 : i < 32
    · rw [UInt64.toNat_or, Nat.testBit_or, ui64_testBit_shl hi 48 48 i rfl, testBit_bits]
      simp [h32, show ¬ (48 ≤ i) by omega]
    · simp [h32, testBit_lt_pow code.toNat_lt (by omega : 32 ≤ i)]
  · apply ui32_eq_of_testBit; intro i
    rw [UInt16.toNat_toUInt32, UInt64.toNat_toUInt16, Nat.testBit_mod_two_pow]
    by_cases h16 : i < 16
    · rw [ui64_testBit_shr _ 32 32 i rfl, UInt64.toNat_or, Nat.testBit_or,
        ui64_testBit_shl hi 48 48 (32 + i) rfl, testBit_bits]
      simp [h16, show ¬ (32 + i < 32) by omega, show 32 + i < 48 by omega,
        show ¬ (48 ≤ 32 + i) by omega, show 32 + i - 32 = i by omega]
    · simp [h16, testBit_lt_pow (show ctx.toNat < 2 ^ 16 from hctx) (by omega : 16 ≤ i)]

theorem term_bits_operand_roundtrip (t : PackedTerm) (hctx : t.ctx.toNat < 65536) :
    PackedTerm.operand t.bits = t := by
  have h := term_operand_strips_high16 t 0 hctx
  simpa using h

theorem term_bits_injective (t1 t2 : PackedTerm) (h : t1.bits = t2.bits) : t1 = t2 := by
  cases t1 with | mk c1 x1 =>
  cases t2 with | mk c2 x2 =>
  congr 1
  · apply ui32_eq_of_testBit; intro i
    by_cases h32 : i < 32
    · have hb := congrArg (fun u : UInt64 => u.toNat.testBit i) h
      simp only [testBit_bits, h32, ↓reduceIte] at hb
      exact hb
    · rw [testBit_lt_pow c1.toNat_lt (by omega), testBit_lt_pow c2.toNat_lt (by omega)]
  · apply ui32_eq_of_testBit; intro i
    by_cases h32 : i < 32
    · have hb := congrArg (fun u : UInt64 => u.toNat.testBit (32 + i)) h
      simp only [testBit_bits, show ¬ (32 + i < 32) by omega,
        show 32 + i < 64 by omega, ↓reduceIte, show 32 + i - 32 = i by omega] at hb
      by_cases h48 : 32 + i < 48 <;> simp [h48] at hb <;> exact hb
    · rw [testBit_lt_pow x1.toNat_lt (by omega), testBit_lt_pow x2.toNat_lt (by omega)]

theorem term_masks_disjoint :
    (termDynamic &&& termKindMask) = 0 ∧
    (termDynamic &&& termOpen) = 0 ∧
    (termDynamic &&& termUlev) = 0 ∧
    (termDynamic &&& termMask) = 0 ∧
    (termKindMask &&& termOpen) = 0 ∧
    (termKindMask &&& termUlev) = 0 ∧
    (termKindMask &&& termMask) = 0 ∧
    (termOpen &&& termUlev) = 0 ∧
    (termOpen &&& termMask) = 0 ∧
    (termUlev &&& termMask) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem testBit_termMask (i : Nat) : termMask.toNat.testBit i = decide (i < 25) := by
  rw [show termMask.toNat = 2 ^ 25 - 1 by decide]
  exact Nat.testBit_two_pow_sub_one 25 i

private theorem testBit_15 (i : Nat) : (15 : Nat).testBit i = decide (i < 4) := by
  rw [show (15 : Nat) = 2 ^ 4 - 1 by decide]
  exact Nat.testBit_two_pow_sub_one 4 i

theorem term_value_roundtrip (k : UInt8) (idx ctx : UInt32)
    (hk : k.toNat < 16) (hidx : idx.toNat < 2 ^ 25) :
    let t := PackedTerm.value k idx ctx
    t.dynamic = true ∧ t.kind = k ∧ t.index = idx ∧ t.ctx = ctx ∧
    t.isOpen = false ∧ t.hasUlev = false := by
  dsimp only [PackedTerm.value]
  have hcode : ∀ i, (termDynamic ||| (k.toUInt32 <<< termShift) ||| idx).toNat.testBit i =
      (decide (i = 31) || (decide (27 ≤ i ∧ i < 31) && k.toNat.testBit (i - 27)) ||
        idx.toNat.testBit i) := by
    intro i
    simp only [UInt32.toNat_or, Nat.testBit_or, termDynamic, termShift]
    rw [testBit_pow_two_u32 31 31 rfl (by decide), ui32_testBit_shl k.toUInt32 27 27 i rfl]
    simp only [UInt8.toNat_toUInt32]
    by_cases h31 : i = 31
    · subst h31; simp
    · by_cases hlt32 : i < 32
      · have hlt31 : i < 31 := by omega
        simp [h31, hlt31, hlt32]
      · have hn27 : ¬ (27 ≤ i ∧ i < 31) := by omega
        simp [h31, hlt32, hn27]
  have hbit_nz : ∀ (x : UInt32) (m : Nat), x.toNat.testBit m = true → (x != 0) = true := by
    intro x m ht
    apply bne_iff_ne.mpr
    intro hz; subst hz; simp at ht
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · unfold PackedTerm.dynamic
    apply hbit_nz _ 31
    rw [UInt32.toNat_and, Nat.testBit_and, hcode 31, termDynamic, testBit_pow_two_u32 31 31 rfl (by decide)]
    simp
  · unfold PackedTerm.kind
    apply ui8_eq_of_testBit; intro i
    rw [UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]
    by_cases h8 : i < 8
    · rw [UInt32.toNat_and, Nat.testBit_and, show (15 : UInt32).toNat = 15 from rfl, testBit_15 i,
        ui32_testBit_shr _ termShift 27 i rfl, hcode]
      by_cases h4 : i < 4
      · simp [h8, h4, show 27 + i ≠ 31 by omega, show 27 ≤ 27 + i by omega,
          show 27 + i < 31 by omega, show 27 + i - 27 = i by omega,
          testBit_lt_pow hidx (by omega : 25 ≤ 27 + i)]
      · simp [h8, h4, testBit_lt_pow hk (by omega : 4 ≤ i)]
    · simp [h8, testBit_lt_pow hk (by omega : 4 ≤ i)]
  · unfold PackedTerm.index
    apply ui32_eq_of_testBit; intro i
    rw [UInt32.toNat_and, Nat.testBit_and, hcode i, testBit_termMask i]
    by_cases h25 : i < 25
    · simp [h25, show i ≠ 31 by omega, show ¬ (27 ≤ i) by omega]
    · simp [h25, testBit_lt_pow hidx (by omega : 25 ≤ i)]
  · unfold PackedTerm.isOpen
    have hz : ((termDynamic ||| (k.toUInt32 <<< termShift) ||| idx) &&& termOpen) = 0 := by
      apply ui32_eq_of_testBit; intro i
      rw [UInt32.toNat_and, Nat.testBit_and, hcode i, termOpen, testBit_pow_two_u32 26 26 rfl (by decide)]
      by_cases h26 : i = 26
      · subst h26; simp [testBit_lt_pow hidx (by omega : 25 ≤ 26)]
      · simp [h26]
    simp [hz]
  · unfold PackedTerm.hasUlev
    have hz : ((termDynamic ||| (k.toUInt32 <<< termShift) ||| idx) &&& termUlev) = 0 := by
      apply ui32_eq_of_testBit; intro i
      rw [UInt32.toNat_and, Nat.testBit_and, hcode i, termUlev, testBit_pow_two_u32 25 25 rfl (by decide)]
      by_cases h25 : i = 25
      · subst h25; simp [testBit_lt_pow hidx (by omega : 25 ≤ 25)]
      · simp [h25]
    simp [hz]

theorem term_index_lt_pow25 (t : PackedTerm) : t.index.toNat < 2 ^ 25 := by
  unfold PackedTerm.index
  rw [UInt32.toNat_and, show termMask.toNat = 2 ^ 25 - 1 by decide]
  have := Nat.and_le_right (n := t.code.toNat) (m := 2 ^ 25 - 1)
  omega

theorem term_inferred_pi_spec (t : PackedTerm) (_hlam : t.kind = nodeLam) :
    let p := t.inferredPi
    p.dynamic = true ∧ p.kind = nodePi ∧ p.index = t.index ∧ p.ctx = t.ctx ∧
    p.isOpen = false ∧ p.hasUlev = false :=
  term_value_roundtrip nodePi t.index t.ctx (by decide) (term_index_lt_pow25 t)

theorem term_mkStatic_roundtrip (k : UInt8) (idx ctx : UInt32) (op ul : Bool)
    (hk : k.toNat < 16) :
    let t := PackedTerm.mkStatic k idx ctx op ul
    t.dynamic = false ∧ t.kind = k ∧ t.index = (idx &&& termMask) ∧
    t.isOpen = op ∧ t.hasUlev = ul ∧ t.ctx = ctx := by
  dsimp only [PackedTerm.mkStatic]
  have hcode : ∀ i,
      ((k.toUInt32 <<< termShift) ||| (if op then termOpen else 0) |||
        (if ul then termUlev else 0) ||| (idx &&& termMask)).toNat.testBit i =
      ((decide (27 ≤ i ∧ i < 31) && k.toNat.testBit (i - 27)) ||
        (op && decide (i = 26)) ||
        (ul && decide (i = 25)) ||
        (idx.toNat.testBit i && decide (i < 25))) := by
    intro i
    simp only [UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
      testBit_termMask i, termShift]
    rw [ui32_testBit_shl k.toUInt32 27 27 i rfl, UInt8.toNat_toUInt32]
    have hki : (i = 31) → k.toNat.testBit (i - 27) = false := by
      intro h31; subst h31; exact testBit_lt_pow hk (by decide : 4 ≤ 31 - 27)
    have hopen : (if op then termOpen else 0).toNat.testBit i = (op && decide (i = 26)) := by
      cases op
      · simp
      · change termOpen.toNat.testBit i = decide (i = 26)
        exact testBit_pow_two_u32 26 26 rfl (by decide) i
    have hulev : (if ul then termUlev else 0).toNat.testBit i = (ul && decide (i = 25)) := by
      cases ul
      · simp
      · change termUlev.toNat.testBit i = decide (i = 25)
        exact testBit_pow_two_u32 25 25 rfl (by decide) i
    rw [hopen, hulev]
    by_cases h31 : i = 31
    · subst h31; simp [hki rfl]
    · by_cases hlt32 : i < 32
      · have hlt31 : i < 31 := by omega
        simp [hlt31, hlt32]
      · have hn27 : ¬ (27 ≤ i ∧ i < 31) := by omega
        simp [hlt32, hn27]
  have hflag_bool : ∀ (b : Bool) (mask : UInt32) (bit : Nat)
      (hmask : ∀ i, mask.toNat.testBit i = decide (i = bit))
      (heq : ((k.toUInt32 <<< termShift) ||| (if op then termOpen else 0) |||
          (if ul then termUlev else 0) ||| (idx &&& termMask)).toNat.testBit bit = b),
      ((((k.toUInt32 <<< termShift) ||| (if op then termOpen else 0) |||
        (if ul then termUlev else 0) ||| (idx &&& termMask)) &&& mask) != 0) = b := by
    intro b mask bit hmask heq
    cases b
    · have hz : (((k.toUInt32 <<< termShift) ||| (if op then termOpen else 0) |||
          (if ul then termUlev else 0) ||| (idx &&& termMask)) &&& mask) = 0 := by
        apply ui32_eq_of_testBit; intro i
        rw [UInt32.toNat_and, Nat.testBit_and, hmask i]
        by_cases hi : i = bit
        · subst hi; rw [heq]; simp
        · simp [hi]
      simp [hz]
    · apply bne_iff_ne.mpr
      intro hz
      have hb := congrArg (fun u : UInt32 => u.toNat.testBit bit) hz
      rw [UInt32.toNat_and, Nat.testBit_and, hmask bit, heq] at hb
      simp at hb
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · unfold PackedTerm.dynamic
    exact hflag_bool false termDynamic 31 (testBit_pow_two_u32 31 31 rfl (by decide)) (by rw [hcode 31]; simp)
  · unfold PackedTerm.kind
    apply ui8_eq_of_testBit; intro i
    rw [UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]
    by_cases h8 : i < 8
    · rw [UInt32.toNat_and, Nat.testBit_and, show (15 : UInt32).toNat = 15 from rfl, testBit_15 i,
        ui32_testBit_shr _ termShift 27 i rfl, hcode]
      by_cases h4 : i < 4
      · simp [h8, h4, show 27 ≤ 27 + i by omega, show 27 + i < 31 by omega,
          show 27 + i - 27 = i by omega, show 27 + i ≠ 26 by omega,
          show 27 + i ≠ 25 by omega, show ¬ (27 + i < 25) by omega]
      · simp [h8, h4, testBit_lt_pow hk (by omega : 4 ≤ i)]
    · simp [h8, testBit_lt_pow hk (by omega : 4 ≤ i)]
  · unfold PackedTerm.index
    apply ui32_eq_of_testBit; intro i
    dsimp only
    rw [UInt32.toNat_and, Nat.testBit_and, hcode i, testBit_termMask i]
    rw [UInt32.toNat_and, Nat.testBit_and, testBit_termMask i]
    by_cases h25 : i < 25
    · simp [h25, show ¬ (27 ≤ i) by omega, show i ≠ 26 by omega, show i ≠ 25 by omega]
    · simp [h25]
  · unfold PackedTerm.isOpen
    exact hflag_bool op termOpen 26 (testBit_pow_two_u32 26 26 rfl (by decide)) (by rw [hcode 26]; simp)
  · unfold PackedTerm.hasUlev
    exact hflag_bool ul termUlev 25 (testBit_pow_two_u32 25 25 rfl (by decide)) (by rw [hcode 25]; simp)

/-! ## 2. `UnaryBucket` (`cache.rs`) bit-packing, `put_infer`, `reset`, `retain` -/

private theorem getBit_unaryEpoch (epoch : UInt64) (he : unaryEpochValid epoch = true)
    {i : Nat} (hi : i < 49) : epoch.toNat.testBit i = false := by
  unfold unaryEpochValid at he
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he
  have h := congrArg (fun u : UInt64 => u.toNat.testBit i) he.2
  rw [UInt64.toNat_and, Nat.testBit_and, show (unaryNext - 1).toNat = 2 ^ 49 - 1 from rfl,
    Nat.testBit_two_pow_sub_one] at h
  simp [hi] at h
  exact h

theorem unary_address_injective (e1 e2 : UInt64) (t1 t2 : PackedTerm) (m1 m2 : Bool)
    (h1 : t1.ctx.toNat < 65536) (h2 : t2.ctx.toNat < 65536)
    (he1 : unaryEpochValid e1 = true) (he2 : unaryEpochValid e2 = true)
    (heq : unaryAddress e1 t1 m1 = unaryAddress e2 t2 m2) :
    e1 = e2 ∧ t1 = t2 ∧ m1 = m2 := by
  have haddr : ∀ e t m i, unaryEpochValid e = true → t.ctx.toNat < 65536 →
      (unaryAddress e t m).toNat.testBit i =
        (t.bits.toNat.testBit i || (m && decide (i = 48)) || e.toNat.testBit i) := by
    intro e t m i _ _
    unfold unaryAddress
    simp only [UInt64.toNat_or, Nat.testBit_or]
    cases m
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      have hm : unaryMode.toNat.testBit i = decide (i = 48) :=
        testBit_pow_two_u64 48 48 rfl (by decide) i
      rw [hm]
  have hbits : t1.bits = t2.bits := by
    apply ui64_eq_of_testBit; intro i
    by_cases h48 : i < 48
    · have hb := congrArg (fun u : UInt64 => u.toNat.testBit i) heq
      rw [haddr e1 t1 m1 i he1 h1, haddr e2 t2 m2 i he2 h2] at hb
      simp [show i ≠ 48 by omega, getBit_unaryEpoch e1 he1 (show i < 49 by omega),
        getBit_unaryEpoch e2 he2 (show i < 49 by omega)] at hb
      exact hb
    · rw [testBit_lt_pow (bits_lt_pow48 t1 h1) (show 48 ≤ i by omega),
        testBit_lt_pow (bits_lt_pow48 t2 h2) (show 48 ≤ i by omega)]
  refine ⟨?_, term_bits_injective t1 t2 hbits, ?_⟩
  · apply ui64_eq_of_testBit; intro i
    by_cases h49 : i < 49
    · rw [getBit_unaryEpoch e1 he1 h49, getBit_unaryEpoch e2 he2 h49]
    · have hb := congrArg (fun u : UInt64 => u.toNat.testBit i) heq
      rw [haddr e1 t1 m1 i he1 h1, haddr e2 t2 m2 i he2 h2] at hb
      simp [show i ≠ 48 by omega,
        testBit_lt_pow (bits_lt_pow48 t1 h1) (show 48 ≤ i by omega),
        testBit_lt_pow (bits_lt_pow48 t2 h2) (show 48 ≤ i by omega)] at hb
      exact hb
  · have hb := congrArg (fun u : UInt64 => u.toNat.testBit 48) heq
    rw [haddr e1 t1 m1 48 he1 h1, haddr e2 t2 m2 48 he2 h2] at hb
    simp [testBit_lt_pow (bits_lt_pow48 t1 h1) (show 48 ≤ 48 by decide),
      testBit_lt_pow (bits_lt_pow48 t2 h2) (show 48 ≤ 48 by decide),
      getBit_unaryEpoch e1 he1 (show 48 < 49 by decide),
      getBit_unaryEpoch e2 he2 (show 48 < 49 by decide)] at hb
    exact hb

private theorem unary_getInfer_eq_find (epoch : UInt64) (b : UnaryBucket) (t : PackedTerm)
    (req : Bool) (hctx : t.ctx < ctxLimit64) :
    b.getInfer epoch t req =
      match b.findInfer epoch t with
      | none => none
      | some i =>
        let e := b.getAt i
        if !req || (e.key &&& unaryMode) != 0 then some e.result else none := by
  unfold UnaryBucket.getInfer UnaryBucket.findInfer
  rw [ite_eq_left hctx]
  by_cases h0 : (b.e0.key &&& ~~~unaryMode) == unaryKeyBase epoch t
  · simp [h0, UnaryBucket.getAt]
  · by_cases h1 : (b.e1.key &&& ~~~unaryMode) == unaryKeyBase epoch t
    · simp [h0, h1, UnaryBucket.getAt]
    · by_cases h2 : (b.e2.key &&& ~~~unaryMode) == unaryKeyBase epoch t
      · simp [h0, h1, h2, UnaryBucket.getAt]
      · by_cases h3 : (b.e3.key &&& ~~~unaryMode) == unaryKeyBase epoch t
        · simp [h0, h1, h2, h3, UnaryBucket.getAt]
        · simp [h0, h1, h2, h3]

theorem unary_put_infer_preserves_checked (epoch : UInt64) (b : UnaryBucket)
    (w : Fin 4) (t : PackedTerm) (res res2 : PackedTerm)
    (_he : unaryEpochValid epoch = true) (hctx : t.ctx.toNat < 65536)
    (_hu : b.uniqueInfer epoch)
    (hhit : b.getInfer epoch t true = some res) :
    (b.putInfer epoch w t false res2).getInfer epoch t true = some res := by
  have hlt : t.ctx < ctxLimit64 := by
    show t.ctx.toNat < ctxLimit64.toNat
    rw [show ctxLimit64.toNat = 65536 by decide]; exact hctx
  rw [unary_getInfer_eq_find epoch b t true hlt] at hhit
  cases hf : b.findInfer epoch t with
  | none => rw [hf] at hhit; cases hhit
  | some i =>
    rw [hf] at hhit; dsimp only at hhit
    have hmode_nz : ((b.getAt i).key &&& unaryMode) ≠ 0 := by
      cases hm : ((b.getAt i).key &&& unaryMode) != 0
      · simp [hm] at hhit
      · exact bne_iff_ne.mp hm
    unfold UnaryBucket.putInfer
    have hnotge : ¬ (t.ctx ≥ ctxLimit64) := fun hge => Nat.not_le_of_gt hlt hge
    rw [ite_eq_right hnotge, hf]
    simp [beq_false_of_ne hmode_nz]
    rw [unary_getInfer_eq_find epoch b t true hlt, hf]
    exact hhit

theorem packed_unary_large_ctx_bypass (epoch : UInt64) (b : UnaryBucket) (t : PackedTerm)
    (hctx : t.ctx.toNat ≥ 65536) :
    b.getInfer epoch t false = none ∧ b.getInfer epoch t true = none := by
  have hnot : ¬ (t.ctx < ctxLimit64) := by
    show ¬ (t.ctx.toNat < ctxLimit64.toNat)
    rw [show ctxLimit64.toNat = 65536 by decide]; omega
  constructor <;> (unfold UnaryBucket.getInfer; rw [ite_eq_right hnot])

private theorem ui64_ne_zero {x : UInt64} (h : x.toNat ≠ 0) : x ≠ 0 :=
  fun hz => h (by subst hz; rfl)

private theorem unaryEpochValid_next : unaryEpochValid unaryNext = true := by
  unfold unaryEpochValid
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨ui64_ne_zero (by change 2 ^ 49 ≠ 0; omega), ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (unaryNext - 1).toNat = 2 ^ 49 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show unaryNext.toNat = 2 ^ 49 from rfl, Nat.mod_self]
  rfl

private theorem add_step_ne_self (x step bound : Nat) (hx : x < bound)
    (hs : 0 < step) (hsb : step < bound) : (x + step) % bound ≠ x := by
  intro heq
  by_cases hlt : x + step < bound
  · rw [Nat.mod_eq_of_lt hlt] at heq; omega
  · have hge : bound ≤ x + step := Nat.le_of_not_lt hlt
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at heq
    omega

private theorem ui64_add_align_zero (epoch step : UInt64) (p : Nat) (hp : p ≤ 64)
    (hstep : step.toNat = 2 ^ p) (hmask : (step - 1).toNat = 2 ^ p - 1)
    (hhe : (epoch &&& (step - 1)) = 0) :
    ((epoch + step) &&& (step - 1)) = 0 := by
  have hmod_e : epoch.toNat % 2 ^ p = 0 := by
    have := congrArg UInt64.toNat hhe
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  have hmod_n : (epoch + step).toNat % 2 ^ p = 0 := by
    rw [UInt64.toNat_add, hstep, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hp),
        Nat.add_mod, hmod_e]
    simp
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hmod_n]
  rfl

private theorem unaryNext_toNat : unaryNext.toNat = 2 ^ 49 := rfl
private theorem unaryNext_mask_toNat : (unaryNext - 1).toNat = 2 ^ 49 - 1 := rfl
private theorem eqNext_toNat : eqNext.toNat = 2 ^ 48 := rfl
private theorem eqHandleMask_toNat : eqHandleMask.toNat = 2 ^ 48 - 1 := rfl

private theorem ui64_add_ne_self (epoch step : UInt64)
    (hs0 : 0 < step.toNat) : epoch + step ≠ epoch := by
  intro heq
  have hval := congrArg UInt64.toNat heq
  rw [UInt64.toNat_add] at hval
  exact add_step_ne_self epoch.toNat step.toNat (2 ^ 64) epoch.toNat_lt hs0 step.toNat_lt hval

theorem unary_epoch_reset_valid (epoch : UInt64) (b : UnaryBucket)
    (he : unaryEpochValid epoch = true) :
    unaryEpochValid (b.reset epoch).1 = true ∧ ((b.reset epoch).1 ≠ epoch ∨ (b.reset epoch).2 = .empty) := by
  by_cases h : (epoch + unaryNext == 0) = true
  · have hr : b.reset epoch = (unaryNext, .empty) := by
      unfold UnaryBucket.reset; dsimp only; exact ite_eq_left h
    rw [hr]; exact ⟨unaryEpochValid_next, Or.inr rfl⟩
  · have hr : b.reset epoch = (epoch + unaryNext, b) := by
      unfold UnaryBucket.reset; dsimp only; exact ite_eq_right h
    rw [hr]; dsimp only
    unfold unaryEpochValid at he ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he ⊢
    exact ⟨⟨fun h0 => h (beq_iff_eq.mpr h0),
            ui64_add_align_zero epoch unaryNext 49 (by decide)
              unaryNext_toNat unaryNext_mask_toNat he.2⟩,
           Or.inl (ui64_add_ne_self epoch unaryNext
              (by rw [unaryNext_toNat]; exact Nat.pow_pos (by decide)))⟩

theorem unary_retain_clears (epoch : UInt64) (keep : PackedTerm → Bool)
    (b : UnaryBucket) (i : Fin 4)
    (hlive : (b.getAt i).key ≥ epoch)
    (hdead : !(keep (PackedTerm.operand (b.getAt i).key) && keep (b.getAt i).result)) :
    ((b.retain epoch keep).getAt i).key = 0 := by
  unfold UnaryBucket.retain UnaryBucket.retainEntry
  match i with
  | ⟨0, _⟩ => simp only [UnaryBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]
  | ⟨1, _⟩ => simp only [UnaryBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]
  | ⟨2, _⟩ => simp only [UnaryBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]
  | ⟨3, _⟩ => simp only [UnaryBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]

/-! ## 3. `EqBucket` (`cache.rs`): `canon`, `r ||| flags`, uniqueness, `wf`, `reset`, `retain` -/

private theorem ui64_and_or_distrib_right (a b c : UInt64) :
    ((a ||| b) &&& c) = ((a &&& c) ||| (b &&& c)) := by
  apply ui64_eq_of_testBit; intro i
  simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases c.toNat.testBit i <;> rfl

theorem eq_canon_symm (a b : PackedTerm) : eqCanonPair a b = eqCanonPair b a := by
  unfold eqCanonPair
  by_cases hab : a.bits ≤ b.bits <;> by_cases hba : b.bits ≤ a.bits
  · have := term_bits_injective a b (UInt64.le_antisymm hab hba)
    subst this; rfl
  · rw [ite_eq_left hab, ite_eq_right hba]
  · rw [ite_eq_right hab, ite_eq_left hba]
  · exact absurd (show b.bits.toNat ≤ a.bits.toNat from Nat.le_of_lt (Nat.lt_of_not_ge hab)) hba

theorem eq_canon_ordered (a b : PackedTerm) : (eqCanonPair a b).1.bits ≤ (eqCanonPair a b).2.bits := by
  unfold eqCanonPair
  by_cases h : a.bits ≤ b.bits
  · simp [h]
  · simp [h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem eq_flags_disjoint_handle (p v : Bool) : (eqFlags p v &&& eqHandleMask) = 0 := by
  cases p <;> cases v <;> rfl

theorem eq_flags_within_mask (p v : Bool) : (eqFlags p v &&& eqUpperMask) = 0 := by
  cases p <;> cases v <;> rfl

theorem eq_or_flags_preserves_handle (r : UInt64) (p v : Bool) :
    ((r ||| eqFlags p v) &&& eqHandleMask) = (r &&& eqHandleMask) := by
  rw [ui64_and_or_distrib_right, eq_flags_disjoint_handle, UInt64.or_zero]

theorem eq_or_flags_monotone_bits (r mask : UInt64) (p v : Bool)
    (h : (r &&& mask) ≠ 0) : ((r ||| eqFlags p v) &&& mask) ≠ 0 := by
  intro hz
  rw [ui64_and_or_distrib_right] at hz
  apply h
  apply ui64_eq_of_testBit; intro i
  have hb := congrArg (fun u : UInt64 => u.toNat.testBit i) hz
  rw [UInt64.toNat_or, Nat.testBit_or] at hb
  cases hx : (r &&& mask).toNat.testBit i
  · simp
  · rw [hx] at hb; simp at hb

private theorem eq_or_bit_test (r f m : UInt64) (hfm : (f &&& m) = 0) :
    ((r ||| f) &&& m) = (r &&& m) := by
  rw [ui64_and_or_distrib_right, hfm, UInt64.or_zero]

private theorem eq_or_bit_set (r f m : UInt64) (hfm : (f &&& m) = m) (hm : m ≠ 0) :
    ((r ||| f) &&& m) ≠ 0 := by
  rw [ui64_and_or_distrib_right, hfm]
  intro hz
  apply hm
  apply ui64_eq_of_testBit; intro i
  have hb := congrArg (fun u : UInt64 => u.toNat.testBit i) hz
  rw [UInt64.toNat_or, Nat.testBit_or] at hb
  cases hx : m.toNat.testBit i
  · simp
  · rw [hx] at hb; simp at hb

private theorem eq_strictKnown_ne : eqStrictKnown ≠ 0 := ui64_ne_zero (by change 2 ^ 48 ≠ 0; omega)
private theorem eq_strictVal_ne : eqStrictVal ≠ 0 := ui64_ne_zero (by change 2 ^ 49 ≠ 0; omega)
private theorem eq_proofKnown_ne : eqProofKnown ≠ 0 := ui64_ne_zero (by change 2 ^ 50 ≠ 0; omega)
private theorem eq_proofVal_ne : eqProofVal ≠ 0 := ui64_ne_zero (by change 2 ^ 51 ≠ 0; omega)

private theorem eq_wf_update_false (r bb f : UInt64) (s p : Bool)
    (hmono : s = true → p = true) (hhand : (r &&& eqHandleMask) = bb)
    (hup : (r &&& eqUpperMask) = 0)
    (hsvk : (r &&& eqStrictVal) ≠ 0 → (r &&& eqStrictKnown) ≠ 0)
    (hpvk : (r &&& eqProofVal) ≠ 0 → (r &&& eqProofKnown) ≠ 0)
    (hsk : (r &&& eqStrictKnown) ≠ 0 → ((r &&& eqStrictVal) ≠ 0 ↔ s = true))
    (hpk : (r &&& eqProofKnown) ≠ 0 → ((r &&& eqProofVal) ≠ 0 ↔ p = true))
    (hsf : s = false) (hf_h : (f &&& eqHandleMask) = 0) (hf_u : (f &&& eqUpperMask) = 0)
    (hf_sk : (f &&& eqStrictKnown) = eqStrictKnown) (hf_sv : (f &&& eqStrictVal) = 0)
    (hf_pv : (f &&& eqProofVal) = 0)
    (hf_p : (f &&& eqProofKnown) = 0 ∨ (f &&& eqProofKnown) = eqProofKnown ∧ p = false) :
    eqWordWf (s, p) (r ||| f) bb := by
  refine ⟨hmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_or_bit_test r f eqHandleMask hf_h, hhand]
  · rw [eq_or_bit_test r f eqUpperMask hf_u, hup]
  · rw [eq_or_bit_test r f eqStrictVal hf_sv]
    intro _; exact eq_or_bit_set r f eqStrictKnown hf_sk eq_strictKnown_ne
  · rw [eq_or_bit_test r f eqProofVal hf_pv]
    cases hf_p with
    | inl h0 => rw [eq_or_bit_test r f eqProofKnown h0]; exact hpvk
    | inr hpair => intro _; exact eq_or_bit_set r f eqProofKnown hpair.1 eq_proofKnown_ne
  · rw [eq_or_bit_test r f eqStrictVal hf_sv]; intro _
    exact ⟨fun h => absurd (hsk (hsvk h) |>.mp h) (by simp [hsf]), fun h => by simp [hsf] at h⟩
  · rw [eq_or_bit_test r f eqProofVal hf_pv]
    cases hf_p with
    | inl h0 => rw [eq_or_bit_test r f eqProofKnown h0]; exact hpk
    | inr hpair =>
      intro _
      exact ⟨fun h => absurd (hpk (hpvk h) |>.mp h) (by simp [hpair.2]), fun h => by simp [hpair.2] at h⟩

theorem eq_or_flags_preserves_wf (sp : Bool × Bool) (r bb : UInt64) (proof res : Bool)
    (hres : res = (if proof then sp.2 else sp.1)) (hwf : eqWordWf sp r bb) :
    eqWordWf sp (r ||| eqFlags proof res) bb := by
  rcases hwf with ⟨hmono, hhand, hup, hsvk, hpvk, hsk, hpk⟩
  rcases sp with ⟨s, p⟩
  subst hres
  cases proof <;> cases s <;> cases p
  · exact eq_wf_update_false r bb _ false false hmono hhand hup hsvk hpvk hsk hpk rfl
      rfl rfl rfl rfl rfl (Or.inl rfl)
  · exact eq_wf_update_false r bb _ false true hmono hhand hup hsvk hpvk hsk hpk rfl
      rfl rfl rfl rfl rfl (Or.inl rfl)
  · exact absurd (hmono rfl) Bool.noConfusion
  · refine ⟨hmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eq_or_flags_preserves_handle, hhand]
    · rw [eq_or_bit_test r _ eqUpperMask rfl, hup]
    · intro _; exact eq_or_bit_set r _ eqStrictKnown rfl eq_strictKnown_ne
    · intro _; exact eq_or_bit_set r _ eqProofKnown rfl eq_proofKnown_ne
    · intro _; exact ⟨fun _ => rfl, fun _ => eq_or_bit_set r _ eqStrictVal rfl eq_strictVal_ne⟩
    · intro _; exact ⟨fun _ => rfl, fun _ => eq_or_bit_set r _ eqProofVal rfl eq_proofVal_ne⟩
  · exact eq_wf_update_false r bb _ false false hmono hhand hup hsvk hpvk hsk hpk rfl
      rfl rfl rfl rfl rfl (Or.inr ⟨rfl, rfl⟩)
  · refine ⟨hmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eq_or_flags_preserves_handle, hhand]
    · rw [eq_or_bit_test r _ eqUpperMask rfl, hup]
    · rw [eq_or_bit_test r _ eqStrictVal rfl, eq_or_bit_test r _ eqStrictKnown rfl]
      exact hsvk
    · intro _; exact eq_or_bit_set r _ eqProofKnown rfl eq_proofKnown_ne
    · rw [eq_or_bit_test r _ eqStrictVal rfl, eq_or_bit_test r _ eqStrictKnown rfl]
      exact hsk
    · intro _; exact ⟨fun _ => rfl, fun _ => eq_or_bit_set r _ eqProofVal rfl eq_proofVal_ne⟩
  · exact absurd (hmono rfl) Bool.noConfusion
  · refine ⟨hmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eq_or_flags_preserves_handle, hhand]
    · rw [eq_or_bit_test r _ eqUpperMask rfl, hup]
    · rw [eq_or_bit_test r _ eqStrictVal rfl, eq_or_bit_test r _ eqStrictKnown rfl]
      exact hsvk
    · intro _; exact eq_or_bit_set r _ eqProofKnown rfl eq_proofKnown_ne
    · rw [eq_or_bit_test r _ eqStrictVal rfl, eq_or_bit_test r _ eqStrictKnown rfl]
      exact hsk
    · intro _; exact ⟨fun _ => rfl, fun _ => eq_or_bit_set r _ eqProofVal rfl eq_proofVal_ne⟩

/-- Documents *why* valid kernel monotonicity is necessary for `r ||| flags`:
    inserting `(strict=true)` onto `(proof=false)` via `r ||| flags` flips
    `PROOF_VAL` from `0` to `1` while setting `STRICT_VAL=1`, silently
    overwriting a previously recorded `proof=false` verdict. -/
theorem eq_contradictory_insert_breaks_consistency :
    let r := eqFlags true false ||| eqFlags false true
    (r &&& eqStrictKnown) ≠ 0 ∧ (r &&& eqStrictVal) ≠ 0 ∧
    (r &&& eqProofKnown) ≠ 0 ∧ (r &&& eqProofVal) ≠ 0 :=
  ⟨eq_or_bit_set (eqFlags true false) (eqFlags false true) eqStrictKnown rfl eq_strictKnown_ne,
   eq_or_bit_set (eqFlags true false) (eqFlags false true) eqStrictVal rfl eq_strictVal_ne,
   eq_or_bit_set (eqFlags true false) (eqFlags false true) eqProofKnown rfl eq_proofKnown_ne,
   eq_or_bit_set (eqFlags true false) (eqFlags false true) eqProofVal rfl eq_proofVal_ne⟩

private theorem eq_findPair_spec (b : EqBucket) (key bb : UInt64) :
    match b.findPair key bb with
    | some i => (b.getAt i).l = key ∧ ((b.getAt i).r &&& eqHandleMask) = bb
    | none => ∀ j : Fin 4, ¬ ((b.getAt j).l = key ∧ ((b.getAt j).r &&& eqHandleMask) = bb) := by
  unfold EqBucket.findPair
  by_cases h0 : (b.p0.l == key && (b.p0.r &&& eqHandleMask) == bb) = true
  · simp only [h0, ↓reduceIte, EqBucket.getAt]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0; exact h0
  · by_cases h1 : (b.p1.l == key && (b.p1.r &&& eqHandleMask) == bb) = true
    · simp only [h0, h1, ↓reduceIte, EqBucket.getAt]
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1
    · by_cases h2 : (b.p2.l == key && (b.p2.r &&& eqHandleMask) == bb) = true
      · simp only [h0, h1, h2, ↓reduceIte, EqBucket.getAt]
        simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2
      · by_cases h3 : (b.p3.l == key && (b.p3.r &&& eqHandleMask) == bb) = true
        · simp only [h0, h1, h2, h3, ↓reduceIte, EqBucket.getAt]
          simp only [Bool.and_eq_true, beq_iff_eq] at h3; exact h3
        · simp only [h0, h1, h2, h3]
          intro j
          match j with
          | ⟨0, _⟩ => simp only [EqBucket.getAt]; rintro ⟨hl, hr⟩; exact h0 (by simp [hl, hr])
          | ⟨1, _⟩ => simp only [EqBucket.getAt]; rintro ⟨hl, hr⟩; exact h1 (by simp [hl, hr])
          | ⟨2, _⟩ => simp only [EqBucket.getAt]; rintro ⟨hl, hr⟩; exact h2 (by simp [hl, hr])
          | ⟨3, _⟩ => simp only [EqBucket.getAt]; rintro ⟨hl, hr⟩; exact h3 (by simp [hl, hr])

private theorem eq_setAt_getAt_self (b : EqBucket) (i : Fin 4) (e : PackedEqEntry) :
    (b.setAt i e).getAt i = e := by
  match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem eq_setAt_getAt_ne (b : EqBucket) (i j : Fin 4) (e : PackedEqEntry)
    (hne : j ≠ i) : (b.setAt i e).getAt j = b.getAt j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact absurd rfl hne
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => rfl

theorem eq_bucket_put_preserves_unique (epoch : UInt64) (b : EqBucket)
    (w : Fin 4) (a b' : PackedTerm) (p v : Bool)
    (_he : eqEpochValid epoch = true) (hu : b.unique epoch) :
    (b.putMode epoch w a b' p v).unique epoch := by
  unfold EqBucket.putMode
  by_cases hge : (a.ctx ||| b'.ctx) ≥ ctxLimit64
  · rw [ite_eq_left hge]; exact hu
  · rw [ite_eq_right hge]
    have hctx : (a.ctx ||| b'.ctx) < ctxLimit64 := Nat.lt_of_not_ge hge
    have ⟨hca_lt, hcb_lt⟩ := ctx_or_lt_65536 a b' hctx
    have hpair_lt : (eqCanonPair a b').2.ctx.toNat < 65536 := by
      unfold eqCanonPair
      by_cases h : a.bits ≤ b'.bits <;> simp [h, hca_lt, hcb_lt]
    generalize eqCanonPair a b' = c at hpair_lt ⊢
    rcases c with ⟨ca, cb⟩
    dsimp only at hpair_lt ⊢
    have hcb_mask : (cb.bits &&& eqHandleMask) = cb.bits := by
      apply ui64_eq_of_testBit; intro i
      rw [UInt64.toNat_and, Nat.testBit_and,
          show eqHandleMask.toNat = 2 ^ 48 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      by_cases h48 : i < 48
      · simp [h48]
      · simp [h48, testBit_lt_pow (bits_lt_pow48 cb hpair_lt) (show 48 ≤ i by omega)]
    have hf := eq_findPair_spec b (ca.bits ||| epoch) cb.bits
    cases hfp : b.findPair (ca.bits ||| epoch) cb.bits with
    | some idx =>
      rw [hfp] at hf; dsimp only at hf ⊢
      intro i j hne hi hj ⟨hl, hr⟩
      by_cases hiw : i = idx
      · subst hiw
        rw [eq_setAt_getAt_self, eq_setAt_getAt_ne _ _ _ _ hne.symm] at hl hr
        rw [eq_setAt_getAt_ne _ _ _ _ hne.symm] at hj
        rw [eq_setAt_getAt_self] at hi
        rw [eq_or_flags_preserves_handle] at hr
        exact hu i j hne (by simpa [hf.1] using hi) hj ⟨hl, hr⟩
      · by_cases hjw : j = idx
        · subst hjw
          rw [eq_setAt_getAt_self, eq_setAt_getAt_ne _ _ _ _ hiw] at hl hr
          rw [eq_setAt_getAt_ne _ _ _ _ hiw] at hi
          rw [eq_setAt_getAt_self] at hj
          rw [eq_or_flags_preserves_handle] at hr
          exact hu i j hne hi (by simpa [hf.1] using hj) ⟨hl, hr⟩
        · rw [eq_setAt_getAt_ne _ _ _ _ hiw] at hi hl hr
          rw [eq_setAt_getAt_ne _ _ _ _ hjw] at hj hl hr
          exact hu i j hne hi hj ⟨hl, hr⟩
    | none =>
      rw [hfp] at hf; dsimp only at hf ⊢
      intro i j hne hi hj ⟨hl, hr⟩
      let way := (b.firstFree epoch).getD w
      by_cases hiw : i = way
      · subst hiw
        rw [eq_setAt_getAt_self, eq_setAt_getAt_ne _ _ _ _ hne.symm] at hl hr
        rw [eq_or_flags_preserves_handle, hcb_mask] at hr
        exact hf j ⟨hl.symm, hr.symm⟩
      · by_cases hjw : j = way
        · subst hjw
          rw [eq_setAt_getAt_self, eq_setAt_getAt_ne _ _ _ _ hiw] at hl hr
          rw [eq_or_flags_preserves_handle, hcb_mask] at hr
          exact hf i ⟨hl, hr⟩
        · rw [eq_setAt_getAt_ne _ _ _ _ hiw] at hi hl hr
          rw [eq_setAt_getAt_ne _ _ _ _ hjw] at hj hl hr
          exact hu i j hne hi hj ⟨hl, hr⟩

private theorem testBit_eqHandleMask (i : Nat) : eqHandleMask.toNat.testBit i = decide (i < 48) := by
  rw [show eqHandleMask.toNat = 2 ^ 48 - 1 from rfl]
  exact Nat.testBit_two_pow_sub_one 48 i

private theorem eq_bits_split_epoch (epoch bits : UInt64) (he : eqEpochValid epoch = true)
    (hb : bits.toNat < 2 ^ 48) :
    ((bits ||| epoch) &&& eqHandleMask) = bits ∧
    ((bits ||| epoch) &&& ~~~eqHandleMask) = epoch := by
  have he_lo : ∀ i < 48, epoch.toNat.testBit i = false := by
    intro i hi
    unfold eqEpochValid at he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he
    have h := congrArg (fun u : UInt64 => u.toNat.testBit i) he.2
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_eqHandleMask i] at h
    simp [hi] at h
    exact h
  constructor
  · apply ui64_eq_of_testBit; intro i
    rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_or, Nat.testBit_or, testBit_eqHandleMask i]
    by_cases h48 : i < 48
    · simp [h48, he_lo i h48]
    · simp [h48, testBit_lt_pow hb (show 48 ≤ i by omega)]
  · apply ui64_eq_of_testBit; intro i
    rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_or, Nat.testBit_or,
      ui64_testBit_not eqHandleMask i, testBit_eqHandleMask i]
    by_cases h48 : i < 48
    · simp [h48, he_lo i h48]
    · by_cases h64 : i < 64
      · simp [h48, h64, testBit_lt_pow hb (show 48 ≤ i by omega)]
      · simp [h48, h64, testBit_lt_pow epoch.toNat_lt (show 64 ≤ i by omega)]

private theorem eq_word_wf_empty (sp : Bool × Bool) (bb : UInt64)
    (hmono : sp.1 = true → sp.2 = true) (hbb : bb.toNat < 2 ^ 48) :
    eqWordWf sp bb bb := by
  have hm : (bb &&& eqHandleMask) = bb := by
    apply ui64_eq_of_testBit; intro i
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_eqHandleMask i]
    by_cases h48 : i < 48
    · simp [h48]
    · simp [h48, testBit_lt_pow hbb (show 48 ≤ i by omega)]
  have hzero : ∀ m : UInt64, (∀ i < 48, m.toNat.testBit i = false) → (bb &&& m) = 0 := by
    intro m hm0
    apply ui64_eq_of_testBit; intro i
    rw [UInt64.toNat_and, Nat.testBit_and]
    by_cases h48 : i < 48
    · simp [hm0 i h48]
    · simp [testBit_lt_pow hbb (show 48 ≤ i by omega)]
  have hu0 : (bb &&& eqUpperMask) = 0 := hzero _ (fun i hi => by
    unfold eqUpperMask
    rw [ui64_testBit_not, UInt64.toNat_or, Nat.testBit_or, testBit_eqHandleMask i]
    simp [hi])
  have hsk0 : (bb &&& eqStrictKnown) = 0 := hzero _ (fun i hi => by
    unfold eqStrictKnown; rw [testBit_pow_two_u64 48 48 rfl (by decide)]; simp [show i ≠ 48 by omega])
  have hsv0 : (bb &&& eqStrictVal) = 0 := hzero _ (fun i hi => by
    unfold eqStrictVal; rw [testBit_pow_two_u64 49 49 rfl (by decide)]; simp [show i ≠ 49 by omega])
  have hpk0 : (bb &&& eqProofKnown) = 0 := hzero _ (fun i hi => by
    unfold eqProofKnown; rw [testBit_pow_two_u64 50 50 rfl (by decide)]; simp [show i ≠ 50 by omega])
  have hpv0 : (bb &&& eqProofVal) = 0 := hzero _ (fun i hi => by
    unfold eqProofVal; rw [testBit_pow_two_u64 51 51 rfl (by decide)]; simp [show i ≠ 51 by omega])
  exact ⟨hmono, hm, hu0, fun h => absurd hsv0 h, fun h => absurd hpv0 h,
    fun h => absurd hsk0 h, fun h => absurd hpk0 h⟩

theorem eq_bucket_put_preserves_wf (epoch : UInt64) (sem : UInt64 → UInt64 → Bool × Bool)
    (b : EqBucket) (w : Fin 4) (a b' : PackedTerm) (p v : Bool)
    (he : eqEpochValid epoch = true) (hctx : (a.ctx ||| b'.ctx) < ctxLimit64)
    (hmono : ∀ x y, (sem x y).1 = true → (sem x y).2 = true)
    (hv : v = (let c := eqCanonPair a b'; if p then (sem c.1.bits c.2.bits).2 else (sem c.1.bits c.2.bits).1))
    (_hu : b.unique epoch) (hwf : b.wf epoch sem) :
    (b.putMode epoch w a b' p v).wf epoch sem := by
  have ⟨hca_lt, hcb_lt⟩ := ctx_or_lt_65536 a b' hctx
  unfold EqBucket.putMode
  have hnotge : ¬ ((a.ctx ||| b'.ctx) ≥ ctxLimit64) := fun hge => Nat.not_le_of_gt hctx hge
  rw [ite_eq_right hnotge]
  have hpair_lt : (eqCanonPair a b').1.ctx.toNat < 65536 ∧ (eqCanonPair a b').2.ctx.toNat < 65536 := by
    unfold eqCanonPair
    by_cases h : a.bits ≤ b'.bits
    · simp [h, hca_lt, hcb_lt]
    · simp [h, hca_lt, hcb_lt]
  generalize eqCanonPair a b' = c at hv hpair_lt ⊢
  rcases c with ⟨ca, cb⟩
  dsimp only at hv hpair_lt ⊢
  have hab := bits_lt_pow48 ca hpair_lt.1
  have hbb := bits_lt_pow48 cb hpair_lt.2
  have ⟨hsplit_h, hsplit_e⟩ := eq_bits_split_epoch epoch ca.bits he hab
  have hf := eq_findPair_spec b (ca.bits ||| epoch) cb.bits
  cases hfp : b.findPair (ca.bits ||| epoch) cb.bits with
  | some idx =>
    rw [hfp] at hf; dsimp only at hf ⊢
    intro i; dsimp only; intro hi hmask
    by_cases hiw : i = idx
    · subst hiw
      rw [eq_setAt_getAt_self] at hi hmask ⊢
      have hold := hwf i (by simpa [hf.1] using hi) (by rw [hf.1, hsplit_e])
      rw [hf.1, hsplit_h, hf.2] at hold
      rw [eq_or_flags_preserves_handle, hf.2, hf.1, hsplit_h]
      exact eq_or_flags_preserves_wf (sem ca.bits cb.bits) (b.getAt i).r cb.bits p v hv hold
    · rw [eq_setAt_getAt_ne _ _ _ _ hiw] at hi hmask ⊢
      exact hwf i hi hmask
  | none =>
    rw [hfp] at hf; dsimp only at hf ⊢
    intro i; dsimp only; intro hi hmask
    let way := (b.firstFree epoch).getD w
    by_cases hiw : i = way
    · subst hiw
      rw [eq_setAt_getAt_self] at hi hmask ⊢
      rw [eq_or_flags_preserves_handle, hsplit_h]
      have hcbm : (cb.bits &&& eqHandleMask) = cb.bits :=
        (eq_word_wf_empty (sem ca.bits cb.bits) cb.bits (hmono _ _) hbb).2.1
      rw [hcbm]
      exact eq_or_flags_preserves_wf (sem ca.bits cb.bits) cb.bits cb.bits p v hv
        (eq_word_wf_empty (sem ca.bits cb.bits) cb.bits (hmono _ _) hbb)
    · rw [eq_setAt_getAt_ne _ _ _ _ hiw] at hi hmask ⊢
      exact hwf i hi hmask

private theorem eqEpochValid_next : eqEpochValid eqNext = true := by
  unfold eqEpochValid
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨ui64_ne_zero (by change 2 ^ 48 ≠ 0; omega), ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show eqHandleMask.toNat = 2 ^ 48 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show eqNext.toNat = 2 ^ 48 from rfl, Nat.mod_self]
  rfl

theorem eq_epoch_reset_valid (epoch : UInt64) (b : EqBucket)
    (he : eqEpochValid epoch = true) :
    eqEpochValid (b.reset epoch).1 = true ∧ ((b.reset epoch).1 ≠ epoch ∨ (b.reset epoch).2 = .empty) := by
  by_cases h : (epoch + eqNext == 0) = true
  · have hr : b.reset epoch = (eqNext, .empty) := by
      unfold EqBucket.reset; dsimp only; exact ite_eq_left h
    rw [hr]; exact ⟨eqEpochValid_next, Or.inr rfl⟩
  · have hr : b.reset epoch = (epoch + eqNext, b) := by
      unfold EqBucket.reset; dsimp only; exact ite_eq_right h
    rw [hr]; dsimp only
    unfold eqEpochValid at he ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he ⊢
    exact ⟨⟨fun h0 => h (beq_iff_eq.mpr h0),
            ui64_add_align_zero epoch eqNext 48 (by decide)
              eqNext_toNat eqHandleMask_toNat he.2⟩,
           Or.inl (ui64_add_ne_self epoch eqNext
              (by rw [eqNext_toNat]; exact Nat.pow_pos (by decide)))⟩

theorem eq_retain_clears (epoch : UInt64) (keep : PackedTerm → Bool)
    (b : EqBucket) (i : Fin 4)
    (hlive : (b.getAt i).l ≥ epoch)
    (hdead : !(keep (PackedTerm.operand (b.getAt i).l) && keep (PackedTerm.operand (b.getAt i).r))) :
    ((b.retain epoch keep).getAt i).l = 0 := by
  unfold EqBucket.retain EqBucket.retainEntry
  match i with
  | ⟨0, _⟩ => simp only [EqBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]
  | ⟨1, _⟩ => simp only [EqBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]
  | ⟨2, _⟩ => simp only [EqBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]
  | ⟨3, _⟩ => simp only [EqBucket.getAt] at hlive hdead ⊢; simp [hlive, hdead]

/-! ## 4. `dedupProbeGuard` & Executable Packed Checker Soundness -/

theorem dedup_guard_implies_eligible (h : Bool) (c1 c2 : DedupEntry)
    (hok : dedupProbeGuard h c1 c2 = true) :
    dedupEligible c1.canonCert c2.canonCert ∧
    c1.depsCanon = c2.depsCanon ∧
    c1.builtinsCanon = c2.builtinsCanon ∧
    c1.subsCost < c2.subLimit := by
  unfold dedupProbeGuard at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨_, hsub⟩, hcert⟩, hdeps⟩, hbu⟩, hcost⟩
  exact ⟨⟨hcert, hsub⟩, hdeps, hbu, hcost⟩

theorem dedup_hash_collision_rejected (hHi hLo : UInt64) (c1 c2 : DedupEntry)
    (_h1 : c1.hashHi = hHi) (_h2 : c2.hashHi = hHi)
    (_h3 : c1.hashLo = hLo) (_h4 : c2.hashLo = hLo)
    (hne : c1.canonCert ≠ c2.canonCert) :
    dedupProbeGuard true c1 c2 = false := by
  unfold dedupProbeGuard
  simp [hne]

theorem inferPackedStep_sound (env : Nat → Option EnvEntry) (st : PackedCacheState)
    (Γ : List Expr) (keyTerm : PackedTerm) (e T : Expr) (nextId : UInt32)
    (hsound : st.soundFor env Γ keyTerm e)
    (hres : (inferPackedStep env st Γ keyTerm e nextId).1 = some T) :
    HasType env Γ e T := by
  unfold inferPackedStep at hres
  cases hg : st.unary.getInfer st.unaryEpoch keyTerm true with
  | some cachedT =>
    simp only [hg] at hres
    cases hf : st.exprTable.find? (fun p => p.1 == cachedT) with
    | some pair =>
      simp only [hf] at hres
      cases hres
      have hmem := List.mem_of_find?_eq_some hf
      have hbeq := List.find?_some hf
      have heq : pair.1 = cachedT := eq_of_beq (by simpa using hbeq)
      subst heq
      exact hsound pair.1 pair.2 hg hmem
    | none =>
      simp only [hf] at hres
      exact inferExpr_sound env Γ e T hres
  | none =>
    simp only [hg] at hres
    cases hi : inferExpr env Γ e with
    | none => simp only [hi] at hres; cases hres
    | some ty =>
      simp only [hi] at hres
      cases hres
      exact inferExpr_sound env Γ e T hi

theorem checkPackedExpr_sound (env : Nat → Option EnvEntry) (st : PackedCacheState)
    (Γ : List Expr) (keyTerm : PackedTerm) (e T : Expr) (nextId : UInt32)
    (hsound : st.soundFor env Γ keyTerm e)
    (hres : (checkPackedExpr env st Γ keyTerm e T nextId).1 = true) :
    HasType env Γ e T := by
  unfold checkPackedExpr at hres
  cases hi : inferPackedStep env st Γ keyTerm e nextId with
  | mk opt st' =>
    rw [hi] at hres
    cases opt with
    | none => cases hres
    | some T' =>
      dsimp only at hres
      by_cases heq : T' == T
      · have hTT : T' = T := eq_of_beq heq
        subst hTT
        exact inferPackedStep_sound env st Γ keyTerm e T' nextId hsound (by rw [hi])
      · simp [heq] at hres

/-! ## Exported Combined Refinement Proof -/

theorem proved_rust_bit_layout : RustBitLayoutSpec :=
  ⟨term_bits_operand_roundtrip, term_bits_injective, term_operand_strips_high16,
   term_value_roundtrip, term_inferred_pi_spec, term_mkStatic_roundtrip⟩

theorem proved_rust_unary_cache : RustUnaryCacheSpec :=
  ⟨unary_address_injective, unary_put_infer_preserves_checked, packed_unary_large_ctx_bypass,
   unary_epoch_reset_valid, unary_retain_clears⟩

theorem proved_rust_eq_cache : RustEqCacheSpec :=
  ⟨eq_canon_symm, eq_canon_ordered, eq_or_flags_preserves_handle, eq_or_flags_preserves_wf,
   eq_bucket_put_preserves_unique, eq_bucket_put_preserves_wf, eq_epoch_reset_valid,
   eq_retain_clears⟩

theorem proved_rust_dedup_and_exec : RustDedupAndExecSpec :=
  ⟨dedup_guard_implies_eligible, dedup_hash_collision_rejected,
   inferPackedStep_sound, checkPackedExpr_sound⟩

theorem proved_rust_refinement_v2 : RustRefinementV2Spec :=
  ⟨proved_rust_bit_layout, proved_rust_unary_cache, proved_rust_eq_cache,
   proved_rust_dedup_and_exec⟩

end LambKernelV2.Proofs
