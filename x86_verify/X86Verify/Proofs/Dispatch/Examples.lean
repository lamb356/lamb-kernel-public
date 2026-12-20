import X86Verify.Proofs.Abi.Examples
import X86Verify.Specs.Dispatch

/-! Concrete calls at the public interface. These run under the identity
mapping used by the ABI witnesses, with the linked text and read-only data.
The small examples use the same 2 MiB arena as the success guard witness. -/
namespace X86Verify.Dispatch.Examples
open X86 X86.User Machine Abi.Witness

/-- LKIR v1 with one name, one level, no declarations and a free n_exprs.
The body is deliberately absent. -/
def bytes (k : Abi.Word) : List Byte :=
  Header.magic.toBytes ++ Bits.toBytes 1#32 ++ List.replicate 8 0 ++
  Bits.toBytes 1#32 ++ Bits.toBytes 1#32 ++ List.replicate 8 0 ++
  k.toBytes ++ List.replicate 24 0

def Rejection (bs : List Byte) (power : Abi.Word) (e : Fin 23) : Post :=
  let x := call bs power
  let answer := Outcome.answer e
  fun b n =>
    Abi.Returned ctx x answer (entry x) (mem bs) b n ∧
    b.gpr.get .rax = 2#64 ∧ Read ctx n (x.field 1) (Bits.ofNat 32 (e.val + 1))

def Rejects (bs : List Byte) (power : Abi.Word) (e : Fin 23) : Prop :=
  Run ctx (Rejection bs power e) (entry (call bs power)) (mem bs)

theorem rejects (proved : EarlyReturn) {bs power e}
    (fits : bs.length ≤ 65536) (kind : (e : Fin 23).val < 3)
    (bad : early (call bs power) = some e) : Rejects bs power e := by
  let x := call bs power
  have ok : x.valid := valid fits
  have run := proved ctx x e (entry x) (mem bs) bad _ _ (wrapper fits)
  refine (Run.lift run).bind fun _ _ tailRun => tailRun.bind fun b n post => ?_
  refine .done ⟨post, ?_, post.fields ok 1 (by decide)⟩
  rw [post.status, if_pos ok]
  exact if_pos kind

def Cases : Prop :=
  Rejects [] 25#32 2 ∧ Rejects [] 4#32 1 ∧ Rejects (bytes 524289#32) 4#32 0

/-- A bad power takes precedence over truncation. The first size beyond
capacity returns ArenaOom before body validation. -/
theorem cases_checked (proved : EarlyReturn) : Cases :=
  ⟨rejects proved (by decide) (by decide) (by decide),
   rejects proved (by decide) (by decide) (by decide),
   rejects proved (by decide) (by decide) (by decide)⟩

/-- Equality at the capacity limit takes the body-validation path. -/
theorem at_capacity :
    (call (bytes 524288#32) 24#32).valid ∧ early (call (bytes 524288#32) 24#32) = none :=
  ⟨valid (by decide), by decide⟩

end X86Verify.Dispatch.Examples
