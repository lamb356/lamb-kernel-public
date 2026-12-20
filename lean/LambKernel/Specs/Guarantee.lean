import LambKernel.Specs.Spec

/-!
Stage 2 frozen specification boundary (`LambKernel/Specs/`).
`LambKernel/Proofs/` may import `Specs/`, never the reverse.
-/

namespace LambKernel.Specs

/-- Combined top-level soundness and relative consistency specification. -/
def CombinedKernelSpec : Prop :=
  SoundnessSpec /\ ConsistencySpec

end LambKernel.Specs
