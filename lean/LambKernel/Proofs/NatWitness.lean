import LambKernel.Proofs.PrimitiveBoundary
import LambKernel.Proofs.NatIota
import LambKernel.Proofs.NatModel

namespace LambKernel.Proofs.NatModel
open LambKernel.IR LambKernel.Kernel LambKernel.Calculus

/-- Single-block Nat file from the LKIR builder. -/
def natLkir : ByteArray := ⟨#[
  76, 75, 76, 73, 82, 48, 48, 49, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 4, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 97, 116, 122, 101, 114, 111, 115,
  117, 99, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 4,
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0,
  0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2,
  0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩

def header : IrHeader := ⟨1, 0, 11, 4, 2, 0, 0, 3, 1, 1, 2, 0⟩
def raw := materializeEnv natLkir header #[0, 0, 0]
def actual := checkLkirWithEnv natLkir (Array.replicate 4096 0) { memoPow2 := 0 }
set_option maxRecDepth 4096 in
theorem validated :
    validateLkirWithLbrs natLkir = .ok (header, #[0, 0, 0]) := by
  have ok : (validateLkirWithLbrs natLkir).toOption = some (header, #[0, 0, 0]) := by
    decide +kernel
  cases hx : validateLkirWithLbrs natLkir with
  | error _ => rw [hx] at ok; cases ok
  | ok p => rw [hx] at ok; exact congrArg Except.ok (Option.some.inj ok)

theorem decodes : decodeLkir natLkir = some raw := by
  unfold decodeLkir
  rw [validated]
  rfl

/- The concrete decoded declarations also pass the complete shared
primitive policy, including the checks on both constructors. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem prelude_valid : validPrelude raw = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem underBudget : arenaExhaustion raw 4096 0 = none := by
  decide +kernel

def checkedBlock : Option (KEnv × List KName × Nat) := do
  let st ← (initArenaKernelState (Array.replicate 4096 0) { memoPow2 := 0 }).toOption
  let r ← (checkDeclsLoop (mkResolvedTables raw) raw.decls.size 0 (initCheckRunner st)).toOption
  return (r.safe.env, r.safe.usedAxioms, r.declsChecked)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem decoded : checkedBlock = some (env, [], 1) := by
  decide +kernel
end LambKernel.Proofs.NatModel
