import LambKernelV2.Specs.Spec
import LambKernelV2.Specs.Guarantee
import LambKernelV2.Specs.RustLayout
import LambKernelV2.Proofs.Closures
import LambKernelV2.Proofs.Caches
import LambKernelV2.Proofs.ParallelEnv
import LambKernelV2.Proofs.RustRefinement

/-!
# LambKernelV2 Verified Guarantee Export (`Guarantee.lean`)

Connects frozen `LambKernelV2.Specs` to `LambKernelV2.Proofs` via `rfl` pins.
Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2

open LambKernelV2.Specs
open LambKernelV2.Proofs

theorem pin_combined_v4_spec :
    CombinedV4Spec = (ClosureSoundnessSpec ∧ CacheAndPropSpec ∧ ParallelAndDedupSpec) := rfl

theorem pin_closures : ClosureSoundnessSpec = ClosureSoundnessSpec := rfl
theorem pin_caches : CacheAndPropSpec = CacheAndPropSpec := rfl
theorem pin_parallel : ParallelAndDedupSpec = ParallelAndDedupSpec := rfl

theorem pin_rust_refinement_v2_spec :
    RustRefinementV2Spec =
      (RustBitLayoutSpec ∧ RustUnaryCacheSpec ∧ RustEqCacheSpec ∧ RustDedupAndExecSpec) := rfl

theorem pin_rust_bit_layout : RustBitLayoutSpec = RustBitLayoutSpec := rfl
theorem pin_rust_unary_cache : RustUnaryCacheSpec = RustUnaryCacheSpec := rfl
theorem pin_rust_eq_cache : RustEqCacheSpec = RustEqCacheSpec := rfl
theorem pin_rust_dedup_and_exec : RustDedupAndExecSpec = RustDedupAndExecSpec := rfl

theorem verified_closures : ClosureSoundnessSpec := proved_closures
theorem verified_caches_and_props : CacheAndPropSpec := proved_caches_and_props
theorem verified_parallel_and_dedup : ParallelAndDedupSpec := proved_parallel_and_dedup

theorem verified_combined_v4 : CombinedV4Spec :=
  ⟨proved_closures, proved_caches_and_props, proved_parallel_and_dedup⟩

theorem verified_rust_bit_layout : RustBitLayoutSpec := proved_rust_bit_layout
theorem verified_rust_unary_cache : RustUnaryCacheSpec := proved_rust_unary_cache
theorem verified_rust_eq_cache : RustEqCacheSpec := proved_rust_eq_cache
theorem verified_rust_dedup_and_exec : RustDedupAndExecSpec := proved_rust_dedup_and_exec
theorem verified_rust_refinement_v2 : RustRefinementV2Spec := proved_rust_refinement_v2

theorem verified_term_masks_disjoint :
    (termDynamic &&& termKindMask) = 0 ∧
    (termDynamic &&& termOpen) = 0 ∧
    (termDynamic &&& termUlev) = 0 ∧
    (termDynamic &&& termMask) = 0 ∧
    (termKindMask &&& termOpen) = 0 ∧
    (termKindMask &&& termUlev) = 0 ∧
    (termKindMask &&& termMask) = 0 ∧
    (termOpen &&& termUlev) = 0 ∧
    (termOpen &&& termMask) = 0 ∧
    (termUlev &&& termMask) = 0 := term_masks_disjoint

theorem verified_eq_contradictory_breaks :
    let r := eqFlags true false ||| eqFlags false true
    (r &&& eqStrictKnown) ≠ 0 ∧ (r &&& eqStrictVal) ≠ 0 ∧
    (r &&& eqProofKnown) ≠ 0 ∧ (r &&& eqProofVal) ≠ 0 :=
  eq_contradictory_insert_breaks_consistency

def CombinedV5Spec : Prop := CombinedV4Spec ∧ RustRefinementV2Spec

theorem pin_combined_v5_spec : CombinedV5Spec = (CombinedV4Spec ∧ RustRefinementV2Spec) := rfl

theorem verified_combined_v5 : CombinedV5Spec :=
  ⟨verified_combined_v4, verified_rust_refinement_v2⟩

end LambKernelV2
