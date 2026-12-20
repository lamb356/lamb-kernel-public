import X86Verify.Proofs.Dispatch.Frame
import X86Verify.Proofs.Dispatch.Code
import X86Verify.Machine.Control

/-! All four paths through the Rust entry routine end in the same return
sequence. The Rust result lies above the function's own return address. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine Code

variable {c : Context} {x : Abi.Call} {a b : IntRegs} {m n : Contents} {r : Abi.Answer}

set_option maxRecDepth 4096
set_option pp.maxSteps 250
set_option pp.deepTerms false

structure Done (c : Context) (x : Abi.Call) (r : Abi.Answer) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  saved : Saved c x a m n
  rip : b.rip = 0x40e5b3#64
  rsp : b.gpr.get .rsp = slot x.sp 83
  result : Abi.RustResult c n x r

set_option maxHeartbeats 800000 in
theorem leave : Triple c (Done c x r a m) (Abi.CorePost c x r a m) := by
  intro b n h
  have code := h.saved.code
  have read := h.saved.spills
  have sp : b.gpr.get .rsp + 360#64 = slot x.sp 38 := by
    rw [h.rsp]
    exact Header.slotOffset (j := 83) (k := 45) (by decide)
  refine .mov i40e5b3 code h.rip ?_
  refine .sumImm .add i40e5b6 code rfl ?_
  refine .pop i40e5bd code rfl sp (read 6 (by decide) (by decide)) ?_
  refine .pop i40e5be code rfl (slot_next _ 37) (read 5 (by decide) (by decide)) ?_
  refine .pop i40e5c0 code rfl (slot_next _ 36) (read 4 (by decide) (by decide)) ?_
  refine .pop i40e5c2 code rfl (slot_next _ 35) (read 3 (by decide) (by decide)) ?_
  refine .pop i40e5c4 code rfl (slot_next _ 34) (read 2 (by decide) (by decide)) ?_
  refine .pop i40e5c6 code rfl (slot_next _ 33) (read 1 (by decide) (by decide)) ?_
  refine .ret i40e5c7 code rfl (slot_next _ 32) h.saved.ra (by decide) ?_
  exact .done ⟨rfl, slot_next _ 31, rfl, rfl, h.result, code, h.saved.outside⟩

end X86Verify.Dispatch
