import LambKernel.Specs.Spec
import LambKernel.Specs.Guarantee
import LambKernel.Proofs.Bridge

/-!
Top-level verified guarantee export (`LambKernel/Guarantee.lean`).
Connects frozen `LambKernel.Specs` to `LambKernel.Proofs.Bridge` via `rfl` pins.
-/

namespace LambKernel

open LambKernel.Specs
open LambKernel.Proofs

/-- The two independently inferred theorem statements must coincide
definitionally with the frozen conjunction. -/
theorem guarantee_pin : CombinedKernelSpec =
    (statement (@lamb_kernel_sound) ∧ statement (@lamb_kernel_consistent)) := rfl

/-- Exported verified soundness theorem. -/
theorem verified_lamb_kernel_sound : SoundnessSpec :=
  proved_soundness

/-- Exported verified relative consistency theorem. -/
theorem verified_lamb_kernel_consistent : ConsistencySpec :=
  proved_consistency

/-- Exported combined soundness + relative consistency guarantee. -/
theorem verified_lamb_kernel_guarantee : CombinedKernelSpec :=
  And.intro proved_soundness proved_consistency

end LambKernel
