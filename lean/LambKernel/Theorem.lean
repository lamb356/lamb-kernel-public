import LambKernel.Kernel.CheckDecl
import LambKernel.Calculus.SetModel

/-!
Top-level verified soundness and consistency theorems for `lamb-kernel`:
- `lamb_kernel_sound`: every accepted `.lkir` decodes to a well-formed `KEnv`
  realizing all safe declarations and tracking all safe axioms in `usedAxioms`.
- `lamb_kernel_consistent`: assuming `HasInaccessible`, if all tracked axioms
  are standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`)
  and each inductive extension has semantic support, the environment
  admits a set-theoretic model and cannot prove `falseTy`.
-/

namespace LambKernel

open LambKernel.IR
open LambKernel.Calculus
open LambKernel.Kernel

/-- End-to-end soundness of `checkLkirInArena` over a flat zero-initialized arena. -/
theorem lamb_kernel_sound
    (lkir : ByteArray) (arenaCap : Nat) (cfg : CheckConfig)
    (out : CheckOutcome)
    (hCheck : checkLkirInArena lkir (Array.replicate arenaCap 0) cfg = out)
    (hAcc : out.accepted = true) :
    Exists fun (rawEnv : RawEnv) => Exists fun (E : KEnv) =>
      decodeLkir lkir = some rawEnv /\
      RealizesSafeDecls rawEnv E /\
      EnvWF E ∧
      (forall ax, Membership.mem (safeAxioms rawEnv) ax -> Membership.mem out.usedAxioms ax) ∧
      (forall ax, IsAxiomIn E ax -> Membership.mem out.usedAxioms ax) ∧
      E = (checkLkirWithEnv lkir (Array.replicate arenaCap 0) cfg).2 ∧
      validPrelude rawEnv = true :=
  checkLkirInArena_sound hCheck hAcc

/-- End-to-end relative consistency of `checkLkirInArena` assuming `HasInaccessible`. -/
theorem lamb_kernel_consistent
    (hInacc : HasInaccessible)
    (lkir : ByteArray) (arenaCap : Nat) (cfg : CheckConfig)
    (out : CheckOutcome)
    (hCheck : checkLkirInArena lkir (Array.replicate arenaCap 0) cfg = out)
    (hAcc : out.accepted = true)
    (hStdAx : forall ax, Membership.mem out.usedAxioms ax -> IsStandardLeanAxiom ax)
    (hInd : SupportsInductives (checkLkirWithEnv lkir (Array.replicate arenaCap 0) cfg).2) :
    Exists fun (rawEnv : RawEnv) => Exists fun (E : KEnv) =>
      decodeLkir lkir = some rawEnv /\
      RealizesSafeDecls rawEnv E /\
      EnvWF E /\
      E = (checkLkirWithEnv lkir (Array.replicate arenaCap 0) cfg).2 ∧
      validPrelude rawEnv = true ∧
      HasSetModel E /\
      Not (Exists fun e => WellTyped E [] e falseTy) := by
  have (.intro rawEnv (.intro E (.intro hDec (.intro hReal (.intro hWF (.intro _ ⟨hAxTr, hEnv, hPrep⟩)))))) :=
    checkLkirInArena_sound hCheck hAcc
  have hModel : HasSetModel E :=
    env_wf_has_set_model hInacc hWF (fun ax hAx => hStdAx ax (hAxTr ax hAx)) (hEnv.symm ▸ hInd)
  exact .intro rawEnv (.intro E (.intro hDec (.intro hReal (.intro hWF
    ⟨hEnv, hPrep, hModel, set_model_consistent hModel⟩))))

end LambKernel
