import LambKernel.Specs.Spec
import LambKernel.Theorem

/-!
Spec-pin bridge connecting `LambKernel.Specs` to the proved theorems in
`LambKernel.Theorem` via definitional `rfl` type pins.
-/

namespace LambKernel.Proofs

open LambKernel.IR
open LambKernel.Calculus
open LambKernel.Kernel
open LambKernel.Specs

/-- Recover the proposition of an independently stated theorem before
checking definitional equality with the frozen specification. -/
def statement {P : Prop} (_proof : P) : Prop := P

theorem soundness_bridge : SoundnessSpec = statement (@lamb_kernel_sound) := rfl

theorem consistency_bridge : ConsistencySpec = statement (@lamb_kernel_consistent) := rfl

/-- Proved soundness satisfying `SoundnessSpec`. -/
theorem proved_soundness : SoundnessSpec :=
  lamb_kernel_sound

/-- Proved relative consistency satisfying `ConsistencySpec`. -/
theorem proved_consistency : ConsistencySpec :=
  lamb_kernel_consistent

end LambKernel.Proofs
