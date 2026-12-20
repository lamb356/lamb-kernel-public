import X86Verify.Specs.Header
import X86Verify.Proofs.Header.TotalCode
import X86Verify.Proofs.Header.Rules

/-! The linked routine groups equal strides and uses two signed immediate products.
Only their low halves enter the result. We prove this regrouping in Nat and then
show that the result fits without any condition on the counts. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User Machine Code

theorem Counts.bounds (s : Counts) :
    64 ≤ s.total ∧ s.total ≤ 64 + 149 * (2 ^ 32 - 1) ∧ s.total < 2 ^ 64 := by
  have := s.strings.isLt
  have := s.names.isLt
  have := s.levels.isLt
  have := s.levelLists.isLt
  have := s.nameLists.isLt
  have := s.exprs.isLt
  have := s.decls.isLt
  have := s.indTypes.isLt
  have := s.indCtors.isLt
  have := s.mutDefs.isLt
  unfold Counts.total Bits.toNat
  omega

private def wide (x : Word) := Bits.zext 64 x

private def grouped (s : Counts) : U64 :=
  ((wide s.decls + wide s.mutDefs) <<< 5) + (wide s.indCtors <<< 3) +
    wide s.exprs * 24#64 + wide s.levels * 12#64 +
    ((wide s.nameLists + wide s.levelLists) <<< 2) + wide s.strings +
    ((wide s.names + wide s.indTypes) <<< 4) + 64#64

private theorem wide_eq (x : Word) : wide x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [wide, Bits.zext, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat]
  have := x.isLt
  unfold Bits.toNat
  omega

private theorem shiftNat (n k : Nat) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mul_mod]

private theorem grouped_eq (s : Counts) : (grouped s).toNat = s.total := by
  have eq : grouped s = BitVec.ofNat 64 s.total := by
    unfold grouped
    simp only [wide_eq, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, shiftNat]
    congr 1
    unfold Counts.total
    omega
  rw [eq, Bits.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.bounds.2.2]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem totalBytes_correct : TotalCorrect := by
  rintro c a m p dst sp ret s _ _ ⟨rfl, rfl, h⟩
  obtain ⟨_, tag⟩ := h.tag
  obtain ⟨_, value⟩ := h.result
  have next : (dst + 8#64).toNat = dst.toNat + 8 := by
    have := tag.low
    unfold Bits.toNat at *
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have separate : Separate dst 8 (dst + 8#64) 64 := by
    rw [Separate, next]
    omega
  have apart := h.apart
  have above : Separate sp 64 (dst + 8#64) 64 := by rw [Separate, next]; omega
  have below : Separate sp 64 dst 8 := by unfold Separate; omega
  have code := h.code
  have input := h.counts
  refine .mov i40f821 code h.rip ?_
  refine .load i40f824 code rfl ?_ input.mutDefs ?_
  · rw [addr_base]; exact congrArg (· + 44#64) h.rsi
  refine .load i40f827 code rfl ?_ input.decls ?_
  · rw [addr_base]; exact congrArg (· + 32#64) h.rsi
  refine .sum .add i40f82a code rfl ?_
  refine Rule.shl i40f82d code rfl fun f₁ df₁ => ?_
  refine .load i40f831 code rfl ?_ input.indTypes ?_
  · rw [addr_base]; exact congrArg (· + 36#64) h.rsi
  refine .load i40f834 code rfl ?_ input.indCtors ?_
  · rw [addr_base]; exact congrArg (· + 40#64) h.rsi
  refine .load i40f837 code rfl ?_ input.exprs ?_
  · rw [addr_base]; exact congrArg (· + 28#64) h.rsi
  refine Rule.imul i40f83b code rfl fun f₂ df₂ => ?_
  refine .load i40f83f code rfl ?_ input.levelLists ?_
  · rw [addr_base]; exact congrArg (· + 20#64) h.rsi
  refine .load i40f843 code rfl ?_ input.nameLists ?_
  · rw [addr_base]; exact congrArg (· + 24#64) h.rsi
  refine .sum .add i40f847 code rfl ?_
  refine .load i40f84a code rfl ?_ input.levels ?_
  · rw [addr_base]; exact congrArg (· + 16#64) h.rsi
  refine Rule.imul i40f84e code rfl fun f₃ df₃ => ?_
  refine .load i40f852 code rfl ?_ input.strings ?_
  · rw [addr_base]; exact congrArg (· + 8#64) h.rsi
  refine .load i40f856 code rfl ?_ input.names ?_
  · rw [addr_base]; exact congrArg (· + 12#64) h.rsi
  refine .sum .add i40f859 code rfl ?_
  refine Rule.shl i40f85c code rfl fun f₄ df₄ => ?_
  refine .lea i40f860 code rfl ?_
  refine .sum .add i40f864 code rfl ?_
  refine .sum .add i40f867 code rfl ?_
  refine .lea i40f86a code rfl ?_
  refine .sum .add i40f86e code rfl ?_
  refine .sum .add i40f871 code rfl ?_
  refine .sumImm .add i40f874 code rfl ?_
  refine .store (v := grouped s) i40f878 code rfl ?_ value ?_ ?_
  · rw [addr_base]; exact congrArg (· + 8#64) h.rdi
  · change (((wide s.decls + wide s.mutDefs) <<< 5) + (wide s.indCtors <<< 3) + 0#64 +
        wide s.exprs * 24#64 + wide s.levels * 12#64 +
        ((wide s.nameLists + wide s.levelLists) <<< 2)) + 0#64 + wide s.strings +
        ((wide s.names + wide s.indTypes) <<< 4) + 64#64 = grouped s
    rw [BitVec.add_zero, BitVec.add_zero]
    rfl
  have code₁ := value.loaded code (grouped s)
  have tag₁ := tag.keep (u := grouped s) separate
  refine .storeImm i40f87c code₁ rfl ?_ tag₁ ?_
  · rw [addr_base, BitVec.add_zero]; exact h.rdi
  have code₂ := tag₁.loaded code₁ 0xff#8
  have ra := (h.stack.ra.keep (u := grouped s) above).keep (u := 0xff#8) below
  refine .ret i40f87f code₂ rfl h.rsp ra h.stack.low (.done ?_)
  refine ⟨⟨rfl, rfl, h.rdi, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, code₂, ?_⟩,
    tag₁.put _, ⟨_, (value.put (grouped s)).keep separate.symm, grouped_eq s⟩, s.bounds⟩
  · exact df₄.trans (df₃.trans (df₂.trans df₁))
  · exact (Outside.single.weaken (fun _ h => Or.inr h)).trans
      (Outside.single.weaken (fun _ h => Or.inl h))

end X86Verify.Header
