import LambKernelV2.Specs.V6Specs
import LambKernelV2.Proofs.V6Proofs
import LambKernelV2.CertKernel
import LambKernelV2.CertProofs

/-!
# LambKernelV2 V6 Verified Guarantee Export (`V6Guarantee.lean`)

Connects `LambKernelV2.Specs.V6Specs` to `LambKernelV2.Proofs.V6Proofs` and
`LambKernelV2.Cert.checkCert_sound` via `rfl` pins.
Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2

open LambKernelV2.Specs
open LambKernelV2.Proofs
open LambKernelV2.Cert

theorem pin_combined_v6_spec :
    CombinedV6Spec =
      (MerkleCacheSpec ∧ ArenaIsoSpec ∧ WorkStealSpec ∧ Subst0ReconciliationSpec) := rfl

theorem pin_merkle_cache : MerkleCacheSpec = MerkleCacheSpec := rfl
theorem pin_arena_iso : ArenaIsoSpec = ArenaIsoSpec := rfl
theorem pin_worksteal : WorkStealSpec = WorkStealSpec := rfl
theorem pin_subst0_reconciliation : Subst0ReconciliationSpec = Subst0ReconciliationSpec := rfl

theorem verified_merkle_cache : MerkleCacheSpec := proved_merkle_cache
theorem verified_arena_iso : ArenaIsoSpec := proved_arena_iso
theorem verified_worksteal : WorkStealSpec := proved_worksteal
theorem verified_subst0_reconciliation : Subst0ReconciliationSpec := proved_subst0_reconciliation
theorem verified_combined_v6 : CombinedV6Spec := proved_combined_v6

theorem verified_cert_check_sound (ap : Bool) (c : Cert) (hok : checkCert ap c = true) :
    ap = false → ∃ out, ValidPureEnv (fun _ => none) out ∧ out.length = c.decls.size :=
  checkCert_sound ap c hok

end LambKernelV2
