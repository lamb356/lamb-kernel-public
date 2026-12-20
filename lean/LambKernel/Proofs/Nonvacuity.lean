import LambKernel.Guarantee

/-! An LKIR theorem using no library constants, axioms or inductives.
The wire file defines `id : ∀ P : Prop, P → P := fun P h => h`.
The kernel checks both acceptance and the hypotheses needed by the
relative consistency theorem except for existence of the tower itself. -/
namespace LambKernel.Proofs
open LambKernel.Kernel LambKernel.Calculus

theorem supports_without_inductives {E : KEnv}
    (absent : ∀ n ps ty, KDecl.indDecl n ps ty ∉ E.decls) : SupportsInductives E := by
  intro E₀ spec _ suffix _ wf
  obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil wf.1
  apply False.elim
  apply absent t.name spec.lparams t.ty
  apply suffix.1.subset
  simp [KEnv.addInduct, KIndSpec.toDecls, ht]

def identityLkir : ByteArray := ⟨#[
  76, 75, 76, 73, 82, 48, 48, 49, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0,
  2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 100, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
  0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]⟩

def identityRun := checkLkirWithEnv identityLkir (Array.replicate 1024 0) { memoPow2 := 0 }

def isTheorem : KDecl → Bool
  | .thmDecl .. => true
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem identity_checked :
    identityRun.1.accepted = true ∧ identityRun.1.declsChecked = 1 ∧
    identityRun.1.usedAxioms = [] ∧ identityRun.2.decls.all isTheorem = true := by
  decide +kernel

theorem identity_support : SupportsInductives identityRun.2 := by
  apply supports_without_inductives
  intro n ps ty hm
  have bad := List.all_eq_true.mp identity_checked.2.2.2 _ hm
  cases bad

theorem identity_consistent (tower : HasInaccessible) :
    HasSetModel identityRun.2 ∧ ¬ ∃ e, WellTyped identityRun.2 [] e falseTy := by
  have std : ∀ ax, ax ∈ identityRun.1.usedAxioms → IsStandardLeanAxiom ax := by
    simp only [identity_checked.2.2.1, List.not_mem_nil, false_implies, implies_true]
  obtain ⟨_, E, _, _, _, he, _, model, consistent⟩ :=
    verified_lamb_kernel_consistent tower identityLkir 1024 { memoPow2 := 0 }
      identityRun.1 rfl identity_checked.1 std identity_support
  change E = identityRun.2 at he
  exact he ▸ And.intro model consistent

end LambKernel.Proofs
