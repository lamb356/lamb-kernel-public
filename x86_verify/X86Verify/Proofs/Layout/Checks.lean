import X86Verify.Machine.Scalar

/-! Reduce the release binary's flag and byte expressions to the source's predicates.
In particular a byte write preserves irrelevant high bits, and masking the OR of two
truncated pointers tests both full pointers for four-byte alignment. -/
namespace X86Verify.Layout.Checks
open X86 X86.User X86.Insn Machine

theorem lowByte (old : U64) (v : Byte) : Bits.zext 8 (regValue old v) = v := by
  change Bits.zext 8 (Bits.splice old 0 v) = v
  simp only [Bits.splice, Bits.slice, Bits.zext, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
    BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_eq, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem lowDword (v : Bits 32) : Bits.zext 32 (Bits.zext 64 v) = v := by
  simp [Bits.zext]

theorem boolOr (p q : Bool) :
    (Bits.ofBool 8 p ||| Bits.ofBool 8 q) = Bits.ofBool 8 (p || q) := by
  cases p <;> cases q <;> rfl

theorem boolAnd (p q : Bool) :
    (Bits.ofBool 8 p &&& Bits.ofBool 8 q) = Bits.ofBool 8 (p && q) := by
  cases p <;> cases q <;> rfl

theorem boolZero (p : Bool) : (Bits.ofBool 8 p == 0#8) = !p := by
  cases p <;> rfl

theorem nonnull (input arena out : U64) :
    ((out == 0#64) || ((arena == 0#64) || (input == 0#64))) = false ↔
      input.toNat ≠ 0 ∧ arena.toNat ≠ 0 ∧ out.toNat ≠ 0 := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj,
    BitVec.toNat_zero, Bits.toNat]
  exact ⟨fun ⟨o, a, i⟩ => ⟨i, a, o⟩, fun ⟨i, a, o⟩ => ⟨o, a, i⟩⟩

theorem alignment (arena out : U64) :
    ((Bits.zext 8 (Bits.zext 64 (Bits.zext 32 out ||| Bits.zext 32 arena)) &&& 3#8) == 0#8) = true ↔
      arena.toNat % 4 = 0 ∧ out.toNat % 4 = 0 := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_zero]
  change _ &&& (2 ^ 2 - 1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_or, Bits.toNat]
  have erase (x : Nat) : x % 2 ^ 64 % 2 ^ 8 % 2 ^ 2 = x % 2 ^ 2 := by omega
  rw [erase, Nat.or_mod_two_pow, Nat.or_eq_zero_iff]
  omega

theorem sizes (len words : U64) :
    ((!(words >>> 61 == 0#64)) || Bits.msb len) = false ↔
      len.toNat < 2 ^ 63 ∧ words.toNat < 2 ^ 61 := by
  have msb : Bits.msb len = BitVec.msb len := (BitVec.msb_eq_getLsbD_last len).symm
  rw [Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow, msb,
    BitVec.msb_eq_false_iff_two_mul_lt]
  unfold Bits.toNat
  omega

theorem wordsBytes (words : U64) (small : words.toNat < 2 ^ 61) :
    Bits.toNat (words <<< 2) = words.toNat * 4 := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem endNat (x y : U64) (fits : y.toNat + x.toNat < 2 ^ 64) :
    (x + y).toNat = y.toNat + x.toNat := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, Nat.add_comm, Nat.mod_eq_of_lt fits]

theorem separate (stopA startB stopB startA : Nat) :
    (decide (startB < stopA) && decide (startA < stopB)) = false ↔
      stopA ≤ startB ∨ stopB ≤ startA := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]

theorem result {P : Prop} [Decidable P] (x y : Prop) [Decidable x] [Decidable y]
    (h : P ↔ x ∨ y) :
    Bits.ofBool 8 (decide y || decide x) = if P then 1#8 else 0#8 := by
  by_cases hx : x <;> by_cases hy : y <;> simp [h, hx, hy, Bits.ofBool]

end X86Verify.Layout.Checks
