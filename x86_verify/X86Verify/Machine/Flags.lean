import X86Verify.Machine.Exec

/-! Relate Rattle's bitwise carry and borrow formulas to ordinary unsigned arithmetic.
The results are width-polymorphic. No assumptions on incoming arithmetic flags are needed. -/
namespace X86Verify.Machine
open X86 X86.Insn

variable {n : Nat} (x y : Bits n) (f : Flags)

private theorem modelMsb (v : Bits n) : Bits.msb v = BitVec.msb v :=
  (BitVec.msb_eq_getLsbD_last v).symm

@[simp] theorem carry_add :
    (addFlags x y (x + y) f).cf = decide (2 ^ n ≤ x.toNat + y.toNat) := by
  change Bits.msb ((x &&& y) ||| ((x ||| y) &&& ~~~(x + y))) = _
  rw [modelMsb]
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    BitVec.msb_eq_false_iff_two_mul_lt, BitVec.msb_eq_true_iff_two_mul_ge]
  have hx := x.isLt
  have hy := y.isLt
  unfold Bits.toNat
  rw [BitVec.toNat_add]
  by_cases over : 2 ^ n ≤ BitVec.toNat x + BitVec.toNat y
  · rw [Nat.mod_eq_sub_mod over, Nat.mod_eq_of_lt (by omega)]
    cases n <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

@[simp] theorem borrow_sub :
    (subFlags x y (x - y) f).cf = decide (x.toNat < y.toNat) := by
  change Bits.msb ((~~~x &&& y) ||| ((~~~x ||| y) &&& (x - y))) = _
  rw [modelMsb]
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    BitVec.msb_eq_false_iff_two_mul_lt, BitVec.msb_eq_true_iff_two_mul_ge]
  have hx := x.isLt
  have hy := y.isLt
  unfold Bits.toNat
  rw [BitVec.toNat_sub]
  by_cases under : BitVec.toNat x < BitVec.toNat y
  · rw [Nat.mod_eq_of_lt (by omega)]
    cases n <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

@[simp] theorem zero_sub : (subFlags x y (x - y) f).zf = decide (x.toNat = y.toNat) := by
  change (x - y == 0#n) = _
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq, decide_eq_true_eq, Bits.toNat, Bits.toNat, BitVec.toNat_inj]
  constructor
  · intro eq
    rw [← BitVec.sub_add_cancel x y, eq, BitVec.zero_add]
  · rintro rfl
    exact BitVec.sub_self x

theorem below_compare :
    Cond.below.holds (compareFlags x y f) = decide (x.toNat < y.toNat) :=
  borrow_sub x y f

theorem above_compare :
    Cond.above.holds (compareFlags x y f) = decide (y.toNat < x.toNat) := by
  apply Bool.eq_iff_iff.2
  simp [Cond.holds, compareFlags]
  omega

theorem belowOrEqual_compare :
    Cond.belowOrEqual.holds (compareFlags x y f) = decide (x.toNat ≤ y.toNat) := by
  apply Bool.eq_iff_iff.2
  simp [Cond.holds, compareFlags]
  omega

theorem notEqual_compare :
    Cond.notEqual.holds (compareFlags x y f) = decide (x.toNat ≠ y.toNat) := by
  simp [Cond.holds, compareFlags]

end X86Verify.Machine
