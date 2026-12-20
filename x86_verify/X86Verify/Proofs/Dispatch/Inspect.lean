import X86Verify.Proofs.Dispatch.Arena
import X86Verify.Proofs.MemoTable.ProbeRules

/-! Match each of the eight header rejections to the linked byte check.
Only a successful parse permits a read of the expression count. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine Code

variable {c : Context} {x : Abi.Call} {a b : IntRegs} {m n : Contents}

set_option maxRecDepth 4096
set_option pp.maxSteps 250
set_option pp.deepTerms false

def Inspected (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents) : Post :=
  fun b n => (early x = some 1 ∧ Rejected c x a m 0x40e598#64 b n) ∨ LoadCount c x a m b n

private theorem rejection {why} (bad : Header.Rejection c n (Front.parser x) why) :
    ∃ tag : Byte, Read c n (Front.parser x).dst tag ∧ tag ≠ 0xff#8 := by
  cases why <;> exact ⟨_, bad.1, by decide⟩

theorem inspect (pre : Abi.CorePre c x a m) :
    Triple c (Front.Parsed c x a m) (Inspected c x a m) := by
  intro b n h
  have addrOk : addr b.gpr .rbx 0#64 = (Front.parser x).dst := by
    rw [addr_base, BitVec.add_zero, h.dst]
  have data := h.payload
  cases err : (Front.header x.data).error x.len with
  | some why =>
    rw [err] at data
    obtain ⟨tag, read, ne⟩ := rejection data
    refine MemoTable.cmpMemImm i40e593 h.code h.rip addrOk read ?_
    refine .branch (tag = 0xff#8) i40e596 h.code rfl (by decide)
      (MemoTable.compareEq ..) (fun eq => (ne eq).elim) ?_
    intro _
    refine .done (.inl ⟨?_, saved h.toFrame, rfl, h.rsp, h.result,
      h.budget, h.memo, h.forward⟩)
    simp [early, err, Nat.not_lt.mpr h.good]
  | none =>
    rw [err] at data
    have count := exprField pre (saved h.toFrame) data.2
    refine MemoTable.cmpMemImm i40e593 h.code h.rip addrOk data.1 ?_
    refine .branch (0xff#8 = 0xff#8) i40e596 h.code rfl (by decide)
      (MemoTable.compareEq ..) ?_ (fun ne => (ne rfl).elim)
    intro _
    exact .done (.inr ⟨⟨h.toFrame, h.rsp, h.budget, h.memo, h.forward⟩,
      h.good, err, rfl, count, h.words, h.len, h.input, h.arena, h.result⟩)

end X86Verify.Dispatch
