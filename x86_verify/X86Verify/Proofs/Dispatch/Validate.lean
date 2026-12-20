import X86Verify.Proofs.Dispatch.Inspect

/-! After the scratch bound the validator receives exactly n_exprs words.
Its result niche is tested in the 224-byte view area. Only the nonzero
alternative can reach the type checker. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine Code

variable {c : Context} {x : Abi.Call} {a b d : IntRegs} {m n u : Contents}
  {view : Contents → Prop} {v : Option Abi.Answer}

set_option maxRecDepth 4096
set_option pp.maxSteps 250
set_option pp.deepTerms false

structure AtValidator (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  frame : Saved c x a m n
  entry : ValidateEntry c x b n
  result : Read c n (slot x.sp 82) x.result
  rbx : b.gpr.get .rbx = viewPtr x
  arena : b.gpr.get .r12 = x.arena
  size : b.gpr.get .r13 = Bits.zext 64 (exprs x)
  words : b.gpr.get .r14 = x.words
  memo : b.gpr.get .rbp = Bits.zext 64 x.memo
  budget : b.gpr.get .r15 = Bits.zext 64 x.budget

theorem enterValidator (pre : Abi.CorePre c x a m) :
    Triple c (Accepted c x a m) (AtValidator c x a m) := by
  intro b n h
  have deep := pre.buffers.parserRoom
  have fit : 84 ≤ 32+x.depth := by omega
  obtain ⟨_, cell⟩ := h.stack.cells _ (by decide) fit
  have f := h.toFrame.put (by decide : 32+6 < 84) fit 0x40e60a#64
  have ptr : addr b.gpr .rsp 136#64 = viewPtr x := addrSp h.rsp 17 (by decide)
  refine .lea i40e5e9 h.code h.rip ?_
  refine .mov i40e5f1 h.code rfl ?_
  refine .mov i40e5f4 h.code rfl ?_
  refine .mov i40e5f7 h.code rfl ?_
  refine .load i40e5fa h.code rfl ?_ h.arena ?_
  · rw [addr_base]
    change b.gpr.get .rsp + 16#64 = _
    rw [h.rsp]
    exact Header.slotOffset (j := 83) (k := 2) (by decide)
  refine .mov i40e5ff h.code rfl ?_
  refine .mov i40e602 h.code rfl ?_
  refine .call i40e605 h.code rfl (h.rsp.trans (slot_next x.sp 83).symm) cell (by decide) ?_
  exact .done ⟨saved f, ⟨⟨f.code, f.stack, pre.valid, h.ready, rfl, rfl,
    (cell.put _).toRead, h.forward⟩, f.buffers pre, ptr, h.input, h.len, rfl, h.size⟩,
    h.result.keep (h.stack.separate (by omega) fit (by decide)), ptr, rfl, h.size,
    h.words, h.memo, h.budget⟩

structure AtBranch (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  frame : Saved c x a m n
  result : Read c n (slot x.sp 82) x.result
  ready : early x = none
  rsp : b.gpr.get .rsp = slot x.sp 83
  rbx : b.gpr.get .rbx = viewPtr x
  arena : b.gpr.get .r12 = x.arena
  size : b.gpr.get .r13 = Bits.zext 64 (exprs x)
  words : b.gpr.get .r14 = x.words
  memo : b.gpr.get .rbp = Bits.zext 64 x.memo
  budget : b.gpr.get .r15 = Bits.zext 64 x.budget
  forward : b.flags.df = false

theorem afterValidator (pre : Abi.CorePre c x a m) (h : AtValidator c x a m b n)
    (ret : Validated c x view v b n d u) : AtBranch c x a m d u := by
  have deep := pre.buffers.parserRoom
  have s := h.frame
  have room := s.stack.room
  have cut : ∀ p, validateWrites x p → allowed x p := by
    rintro p (lo | dst)
    · exact s.preserve pre lo
    · exact s.slot (by omega : 66 ≤ 32+x.depth) (by decide : 304+224 ≤ 8*66) dst
  have kept := ret.kept
  refine ⟨s.keep pre ret.outside ret.code cut, ret.outside.read h.result ?_, h.entry.ready,
    ret.rsp, kept.rbx.trans h.rbx, kept.r12.trans h.arena, kept.r13.trans h.size,
    kept.r14.trans h.words, kept.rbp.trans h.memo, kept.r15.trans h.budget,
    kept.df.trans h.entry.forward⟩
  rintro j small ((lo | ar) | dst)
  · have := lo.2
    rw [s.stack.slotNat (by omega), s.stack.slotNat (by omega)] at this
    omega
  · rw [s.stack.slotNat (by omega)] at ar
    exact (pre.buffers.apart _ (by omega) (by omega)).2.1 ar
  · rw [Region, viewPtr, s.stack.slotNat (by omega), s.stack.slotNat (by omega)] at dst
    omega

structure HasView (c : Context) (x : Abi.Call) (view : Contents → Prop)
    (a : IntRegs) (m : Contents) (d : IntRegs) (u : Contents) : Prop
    extends AtBranch c x a m d u where
  rip : d.rip = 0x40e610#64
  validated : view u

theorem branchEmpty (h : AtBranch c x a m d u) (rip : d.rip = 0x40e60a#64)
    (tag : Read c u (viewPtr x) 0#64) :
    Exec c (Rejected c x a m 0x40e65a#64) d u := by
  refine MemoTable.cmpMemImm i40e60a h.frame.code rip ?_ tag ?_
  · rw [addr_base, BitVec.add_zero, h.rbx]
  refine .branch (0#64 = 0#64) i40e60e h.frame.code rfl (by decide)
    (MemoTable.compareEq ..) ?_ (fun ne => (ne rfl).elim)
  intro _
  exact .done ⟨h.frame, rfl, h.rsp, h.result, h.budget, h.memo, h.forward⟩

theorem branchView (h : AtBranch c x a m d u) (rip : d.rip = 0x40e60a#64)
    (data : (∃ p : U64, Read c u (viewPtr x) p ∧ p ≠ 0#64) ∧ view u) :
    Exec c (HasView c x view a m) d u := by
  obtain ⟨⟨p, tag, nonzero⟩, ok⟩ := data
  refine MemoTable.cmpMemImm i40e60a h.frame.code rip ?_ tag ?_
  · rw [addr_base, BitVec.add_zero, h.rbx]
  refine .branch (p = 0#64) i40e60e h.frame.code rfl (by decide)
    (MemoTable.compareEq ..) (fun eq => (nonzero eq).elim) ?_
  intro _
  exact .done ⟨⟨h.frame, h.result, h.ready, h.rsp, h.rbx, h.arena, h.size,
    h.words, h.memo, h.budget, h.forward⟩, rfl, ok⟩

end X86Verify.Dispatch
