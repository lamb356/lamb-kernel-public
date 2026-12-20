import X86Verify.Proofs.Bridge
import X86Verify.Proofs.Dispatch.Examples
import X86Verify.Proofs.BumpExamples

/-! Trace witnesses for an invalid layout, three different guard results
and the allocator with arbitrary requested length. No loop premise is needed. -/
namespace X86Verify
open X86 X86.User Machine Machine.ExecutionPath

namespace Dispatch.Examples
open Abi.Witness

def HasTrace (bs : List Byte) (power : Abi.Word) (e : Fin 23) : Prop :=
  Trace ctx (Rejection bs power e) (entry (call bs power)) (mem bs)

theorem traces :
    HasTrace [] 25#32 2 ∧ HasTrace [] 4#32 1 ∧ HasTrace (bytes 524289#32) 4#32 0 := by
  obtain ⟨memo, short, full⟩ := cases_checked Proofs.early_return
  exact ⟨Run.traced memo, Run.traced short, Run.traced full⟩

/-- The equality case takes the non-error branch all the way to IrView::validate.
It has no premise about validation, body well-formedness or the checker. -/
theorem validate_trace :
    let bs := bytes 524288#32
    let x := call bs 24#32
    Trace ctx (ValidateEntry ctx x) (entry x) (mem bs) :=
  (Proofs.validator_entry ctx _ _ _ (wrapper (by decide)) at_capacity.1 at_capacity.2).traced

theorem layout_trace (power : Abi.Word) :
    let x := bad power
    Trace ctx (fun b n =>
      b.gpr.get .rax = 3#64 ∧ b.rip = x.ret ∧ Outside ctx (mem []) n x.inStack)
      (entry x) (mem []) := by
  intro x
  obtain ⟨fails, pre⟩ := invalid power
  have run := Abi.invalid ctx x (entry x) (mem []) fails (Outcome.answer 0) _ _ pre
  refine (run.mono ?_).traced
  intro b n post
  refine ⟨post.status.trans (if_neg fails), post.rip, ?_⟩
  have eq : Abi.writes x = x.inStack := by
    funext p
    simp only [Abi.writes, show ¬x.valid from fails, false_and, or_false]
  rw [← eq]
  exact post.outside

end Dispatch.Examples

namespace BumpArena.Examples

theorem alloc_trace (side : Side) (n : BumpArena.Word) :
    Trace ctx (AllocPost side ctx (allocator side n) mem p sp ret s n) (allocator side n) mem :=
  (runAlloc side n).traced

theorem read_trace (off : BumpArena.Word) :
    Trace ctx (ReadMutPost ctx (reader off) mem out p sp ret data 20#64 off) (reader off) mem :=
  (runRead off).traced

theorem peak_trace :
    let a := regs 0x40f58b#64 p 0#64 0#64
    Trace ctx (PeakPost ctx a mem p sp ret s) a mem :=
  runPeak.traced

end BumpArena.Examples

end X86Verify
