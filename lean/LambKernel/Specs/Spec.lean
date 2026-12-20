import LambKernel.Kernel.CheckDecl
import LambKernel.Calculus.SetModel

/-!
Frozen top-level specification boundary (`LambKernel/Specs/`).
ZERO imports from `LambKernel/Proofs/`.
-/

namespace LambKernel.Specs

open LambKernel.IR
open LambKernel.Calculus
open LambKernel.Kernel

/-- Frozen specification of `lamb_kernel_sound`. -/
def SoundnessSpec : Prop :=
  forall (lkir : ByteArray) (arenaCap : Nat) (cfg : CheckConfig) (out : CheckOutcome),
    checkLkirInArena lkir (Array.replicate arenaCap 0) cfg = out ->
    out.accepted = true ->
    Exists fun (rawEnv : RawEnv) => Exists fun (E : KEnv) =>
      decodeLkir lkir = some rawEnv /\
      RealizesSafeDecls rawEnv E /\
      EnvWF E /\
      (forall ax, Membership.mem (safeAxioms rawEnv) ax -> Membership.mem out.usedAxioms ax) ∧
      (forall ax, IsAxiomIn E ax -> Membership.mem out.usedAxioms ax) ∧
      E = (checkLkirWithEnv lkir (Array.replicate arenaCap 0) cfg).2 ∧
      validPrelude rawEnv = true

/-- Frozen specification of `lamb_kernel_consistent`. -/
def ConsistencySpec : Prop :=
  HasInaccessible ->
    forall (lkir : ByteArray) (arenaCap : Nat) (cfg : CheckConfig) (out : CheckOutcome),
    checkLkirInArena lkir (Array.replicate arenaCap 0) cfg = out ->
    out.accepted = true ->
    (forall ax, Membership.mem out.usedAxioms ax -> IsStandardLeanAxiom ax) ->
    SupportsInductives (checkLkirWithEnv lkir (Array.replicate arenaCap 0) cfg).2 ->
    Exists fun (rawEnv : RawEnv) => Exists fun (E : KEnv) =>
      decodeLkir lkir = some rawEnv /\
      RealizesSafeDecls rawEnv E /\
      EnvWF E /\
      E = (checkLkirWithEnv lkir (Array.replicate arenaCap 0) cfg).2 ∧
      validPrelude rawEnv = true ∧
      HasSetModel E /\
      Not (Exists fun e => WellTyped E [] e falseTy)

end LambKernel.Specs
