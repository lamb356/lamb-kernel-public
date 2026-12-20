import LambKernel.Proofs.NatWitness

namespace LambKernel.Proofs.NatModel
open LambKernel.IR LambKernel.Kernel LambKernel.Calculus

set_option maxRecDepth 4096
set_option maxHeartbeats 800000 in
theorem checked :
    actual.1.accepted = true ∧ actual.1.declsChecked = 1 ∧
    actual.1.usedAxioms = [] ∧ actual.2 = env := by
  unfold actual checkLkirWithEnv
  split
  · rename_i err h
    have bad : none = some err := Eq.trans (by decide +kernel) h
    cases bad
  · rw [validated]
    dsimp only
    have hp := prelude_valid
    unfold raw at hp
    rw [ite_eq_left hp]
    decide +kernel

private theorem model_of_check (tower : HasInaccessible) (b : ByteArray) (cap : Nat)
    (c : CheckConfig) :
    let r := checkLkirWithEnv b (Array.replicate cap 0) c
    r.1.accepted = true → r.1.usedAxioms = [] → SupportsInductives r.2 →
    HasSetModel r.2 ∧ ¬ ∃ e, WellTyped r.2 [] e falseTy := by
  intro r accept axioms support
  have standard : ∀ ax, ax ∈ r.1.usedAxioms → IsStandardLeanAxiom ax := by
    simp only [axioms, List.not_mem_nil, false_implies, implies_true]
  obtain ⟨_, E, _, _, _, he, _, model, proof⟩ :=
    verified_lamb_kernel_consistent tower b cap c r.1 rfl accept standard support
  exact he ▸ And.intro model proof

theorem checked_consistent (tower : HasInaccessible) :
    HasSetModel actual.2 ∧ ¬ ∃ e, WellTyped actual.2 [] e falseTy := by
  obtain ⟨accept, _, axioms, result⟩ := checked
  have support : SupportsInductives actual.2 := result.symm ▸ supports
  exact model_of_check tower natLkir 4096 { memoPow2 := 0 } accept axioms support

/-- Every numeral has its expected type. The two recursor rules suffice
to reconstruct it, and this reconstruction converts to no other literal. -/
theorem checked_rebuild (tower : HasInaccessible) (n : Nat) :
    WellTyped actual.2 [] (rebuild (.litNat n)) N ∧
    ∀ m, DefEq actual.2 [] (rebuild (.litNat n)) (.litNat m) ↔ n = m := by
  have separate := (literal_separation (checked_consistent tower).1).1
  rw [checked.2.2.2] at separate ⊢
  refine ⟨rebuild_typed (literals n).1, ?_⟩
  intro m
  refine ⟨fun h => (separate n m).mp ((rebuild_literal n).symm.trans h), ?_⟩
  rintro rfl
  exact rebuild_literal n

end LambKernel.Proofs.NatModel
