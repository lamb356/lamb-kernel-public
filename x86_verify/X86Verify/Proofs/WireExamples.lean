import X86Verify.Proofs.Bridge
import X86Verify.Proofs.Abi.Examples

/-! The three Lean 4.34 wire examples also reach the linked
validator on Rattle. Wire-witness verification checks byte identity across
the isolated projects. The remaining two loops are exercised separately. -/
namespace X86Verify.Wire
open X86 X86.User Machine Machine.ExecutionPath Abi.Witness Dispatch

def request (bs : List Byte) : Abi.Call :=
  { call bs 4#32 with words := 65536#64 }

private theorem storage {bs : List Byte} (bound : bs.length ≤ 65536) :
    Abi.Buffers ctx (mem bs) (request bs) := by
  have old := buffers (memo := 4#32) bound
  have shrink : ∀ p, (request bs).inArena p → (call bs 4#32).inArena p := by
    intro p inside
    change 0x20000 ≤ p ∧ p < 0x20000 + 4*65536 at inside
    change 0x20000 ≤ p ∧ p < 0x20000 + 4*524288
    omega
  refine ⟨old.size, old.inputLow, by change 0x20000 + 4*65536 ≤ 2^47; decide,
    old.sysv, old.parserRoom, old.constants, ?_, old.bytes,
    fun p here => old.arena p (shrink p here), old.output, old.low, ?_⟩
  · intro p lo hi
    obtain ⟨s, a, o⟩ := old.constantsApart p lo hi
    exact ⟨s, fun h => a (shrink p h), o⟩
  · intro p lo hi
    obtain ⟨i, a, o⟩ := old.apart p lo hi
    exact ⟨i, fun h => a (shrink p h), o⟩

def Entered (bs : List Byte) : Prop :=
  Trace ctx (ValidateEntry ctx (request bs)) (entry (request bs)) (mem bs)

theorem entered (bs : List Byte) (fits : bs.length ≤ 65536)
    (valid : (request bs).valid) (good : early (request bs) = none) : Entered bs := by
  have pre : Abi.Pre ctx (request bs) (entry (request bs)) (mem bs)
      (entry (request bs)) (mem bs) :=
    ⟨rfl, rfl, loaded _, stack _, fun _ => storage fits, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact (Proofs.validator_entry ctx _ _ _ pre valid good).traced

def identityBytes : List Byte := [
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
  0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]

def unitBytes : List Byte := [
  76, 75, 76, 73, 82, 48, 48, 49, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0,
  2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85, 109, 107, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

def natBytes : List Byte := [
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
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 4096 in
theorem identity_trace : Entered identityBytes :=
  entered _ (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
theorem unit_trace : Entered unitBytes :=
  entered _ (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
theorem nat_trace : Entered natBytes :=
  entered _ (by decide) (by decide) (by decide)

end X86Verify.Wire
