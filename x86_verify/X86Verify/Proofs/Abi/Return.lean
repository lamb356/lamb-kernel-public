import X86Verify.Proofs.Abi.Entry

/-! The common SysV epilogue and the invalid-layout exit. The latter has no
checker, data, arena or output mapping premise. -/
namespace X86Verify.Abi
open X86 X86.User Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c : Context} {x : Call} {a b : IntRegs} {m n : Contents} {r : Answer}

structure Ready (c : Context) (x : Call) (r : Answer) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  live : Live c x a m n
  rip : b.rip = 0x40d6c0#64
  rsp : b.gpr.get .rsp = slot x.sp 29
  status : b.gpr.get .rax = if x.valid then r.status else 3#64
  fields : x.valid → ∀ i, i < 8 → Read c n (x.field i) (r.field x i)

/-- ADD, six POPs and RET restore the caller's stack and callee-saved registers. -/
theorem leave : Triple c (Ready c x r a m) (Returned c x r a m) := by
  intro b n h
  have code := h.live.code
  have saved := h.live.saved
  have sp : b.gpr.get .rsp + 184#64 = slot x.sp 6 := by rw [h.rsp, releaseStack]
  refine .sumImm .add i40d6c0 code h.rip ?_
  refine .pop i40d6c7 code rfl sp (saved 6 (by decide) (by decide)) ?_
  refine .pop i40d6c8 code rfl (slot_next _ 5) (saved 5 (by decide) (by decide)) ?_
  refine .pop i40d6ca code rfl (slot_next _ 4) (saved 4 (by decide) (by decide)) ?_
  refine .pop i40d6cc code rfl (slot_next _ 3) (saved 3 (by decide) (by decide)) ?_
  refine .pop i40d6ce code rfl (slot_next _ 2) (saved 2 (by decide) (by decide)) ?_
  refine .pop i40d6d0 code rfl (slot_next _ 1) (saved 1 (by decide) (by decide)) ?_
  refine .ret i40d6d1 code rfl ((slot_next x.sp 0).trans (slot_zero _))
    h.live.stack.ra h.live.stack.low ?_
  refine .done ⟨rfl, rfl, ?_, h.status, h.fields, h.live.frame, code⟩
  intro g member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem invalidLayout (bad : ¬ x.valid) (h : Spills c x a m 6 n)
    (rip : b.rip = 0x40d6bd#64) (rsp : b.gpr.get .rsp = slot x.sp 29) :
    Exec c (Ready c x r a m) b n := by
  have room : 30 ≤ 32 + x.depth := by omega
  obtain ⟨_, cell⟩ := h.stack.cells _ (by decide) room
  have live := (h.put (by decide : 6 < 30) room 3#64).live
  refine .pushImm i40d6bd h.code rip (rsp.trans (slot_next x.sp 29).symm) cell ?_
  refine .pop i40d6bf live.code rfl rfl (cell.put _).toRead ?_
  exact .done ⟨live, rfl, slot_next _ 29, (if_neg bad).symm, fun yes => (bad yes).elim⟩

end X86Verify.Abi
