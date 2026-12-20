import X86Verify.Proofs.Dispatch.Validate

/-! The two outgoing slots and the exact checker argument registers.
After it returns, the compiler raises the peak to at least n_exprs and
leaves all the other observed fields alone. -/
namespace X86Verify.Dispatch
open X86 X86.User X86.Insn Machine Code

variable {c : Context} {x : Abi.Call} {a b d : IntRegs} {m n u : Contents}
  {view : Contents → Prop} {r : Abi.Answer}

set_option maxRecDepth 4096
set_option pp.maxSteps 250
set_option pp.deepTerms false

structure AtChecker (c : Context) (x : Abi.Call) (view : Contents → Prop)
    (a : IntRegs) (m : Contents) (b : IntRegs) (n : Contents) : Prop where
  frame : Saved c x a m n
  entry : CheckEntry c x view b n
  dst : b.gpr.get .rbx = x.result
  exprCount : b.gpr.get .r13 = Bits.zext 64 (exprs x)

set_option maxHeartbeats 800000 in
theorem enterChecker (pre : Abi.CorePre c x a m) :
    Triple c (HasView c x view a m) (AtChecker c x view a m) := by
  intro b n h
  have deep := pre.buffers.parserRoom
  have fit : 84 ≤ 32+x.depth := by omega
  have s := h.frame
  obtain ⟨_, len⟩ := s.stack.cells 83 (by decide) (by omega)
  have temp := s.put pre len (by omega) (by decide) 0#64
  obtain ⟨_, ra⟩ := temp.stack.cells 84 (by decide) fit
  have f := temp.put pre ra fit (by decide) 0x40e642#64
  have res := h.result.keep (u := 0#64)
    (s.stack.separate (by omega) (j := 83) (by omega) (by decide))
  have loc : addr b.gpr .rsp 136#64 = viewPtr x := addrSp h.rsp 17 (by decide)
  refine .load i40e610 s.code h.rip (addrSp h.rsp 53 (by decide)) s.count ?_
  refine .load i40e618 s.code rfl ?_ s.ptr ?_
  · exact addrSp (x := x) (by exact h.rsp) 52 (by decide)
  refine .store i40e620 s.code rfl ?_ len (v := 0#64) rfl ?_
  · rw [addr_base, BitVec.add_zero]
    exact h.rsp
  refine .lea i40e624 temp.code rfl ?_
  refine .load i40e62c temp.code rfl ?_ res ?_
  · rw [addr_base]
    change b.gpr.get .rsp + 8#64 = _
    rw [h.rsp, slot_next x.sp 82]
  refine .mov i40e631 temp.code rfl ?_
  refine .mov i40e634 temp.code rfl ?_
  refine .mov i40e637 temp.code rfl ?_
  refine .mov i40e63a temp.code rfl ?_
  refine .call i40e63d temp.code rfl (h.rsp.trans (slot_next x.sp 83).symm) ra (by decide) ?_
  refine .done ⟨f, ⟨⟨f.code, f.stack, pre.valid, h.ready, rfl, rfl,
    (ra.put _).toRead, h.forward⟩, ⟨n, h.validated, ?_⟩, rfl, ?_, h.arena, h.words, ?_, rfl,
    (len.put _).toRead.keep (temp.stack.separate (by omega) fit (by decide))⟩, rfl, h.size⟩
  · exact (Outside.single.weaken fun _ hit => Or.inl hit).trans
      (Outside.single.weaken fun _ hit => Or.inr hit)
  · exact loc
  · change Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .rbp))) = _
    rw [narrow, h.memo, narrow]

private theorem updatePeak (s : Saved c x a m n) (data : Abi.RustResult c n x r) :
    Abi.RustResult c (c.store n (x.result + 156#64) (withPeak x r).peak) x (withPeak x r) := by
  have area := Header.stackSpace s.stack 28 (by omega)
  have size : Header.Writable c x.result 224 := area
  have aligned : x.result.toNat % 8 = 0 := Header.stackAligned s.stack 28 (by omega)
  obtain ⟨_, cell⟩ := size.atOffset aligned n 156 32 (by decide) (by decide) (by decide)
  refine ⟨data.budget.keep (size.separate (a := 152) (b := 156) (by decide) (by decide)
    (by decide)), (cell.put _).toRead, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact data.decls.keep (size.separate (a := 156) (b := 160) (by decide) (by decide)
      (n := 32) (by decide)).symm
  · exact data.memo.keep (size.separate (a := 156) (b := 164) (by decide) (by decide)
      (n := 32) (by decide)).symm
  · exact data.axioms.keep (size.separate (a := 156) (b := 168) (by decide) (by decide)
      (n := 32) (by decide)).symm
  · exact data.accepted.keep (size.separate (a := 156) (b := 172) (by decide) (by decide)
      (n := 32) (by decide)).symm
  · exact data.sorryFlag.keep (size.separate (a := 156) (b := 173) (by decide) (by decide)
      (n := 32) (by decide)).symm
  · exact data.error.keep (size.separate (a := 156) (b := 174) (by decide) (by decide)
      (n := 32) (by decide)).symm

private theorem raisePeak (s : Saved c x a m n) (pre : Abi.CorePre c x a m)
    (rip : b.rip = 0x40e642#64) (rsp : b.gpr.get .rsp = slot x.sp 83)
    (dst : b.gpr.get .rbx = x.result) (size : b.gpr.get .r13 = Bits.zext 64 (exprs x))
    (data : Abi.RustResult c n x r) : Exec c (Done c x (withPeak x r) a m) b n := by
  have area : Header.Writable c x.result 224 := Header.stackSpace s.stack 28 (by omega)
  have aligned : x.result.toNat % 8 = 0 := Header.stackAligned s.stack 28 (by omega)
  obtain ⟨_, cell⟩ := area.atOffset aligned n 156 32 (by decide) (by decide) (by decide)
  have after : Saved c x a m (c.store n (x.result + 156#64) (withPeak x r).peak) := by
    refine s.keep pre Outside.single (cell.loaded s.code _) fun p hit => .inr (.inr ?_)
    have off : (x.result + 156#64).toNat = x.result.toNat + 156 :=
      area.offset (d := 156) (by decide)
    rw [Region, off] at hit
    unfold Region
    omega
  refine .load i40e642 s.code rip ?_ data.peak ?_
  · rw [addr_base, dst]
  refine .cmp i40e648 s.code rfl ?_
  refine .cmovValue (size := .b32) (withPeak x r).peak i40e64b s.code rfl ?_ ?_
  · change (if Cond.above.holds (compareFlags (Bits.zext 32 (b.gpr.get .r13))
      (Bits.zext 32 (Bits.zext 64 r.peak)) b.flags)
      then Bits.zext 32 (b.gpr.get .r13) else Bits.zext 32 (Bits.zext 64 r.peak)) = _
    rw [size, narrow, narrow, above_compare]
    simp only [decide_eq_true_eq, withPeak]
  refine .store i40e64f s.code rfl ?_ cell (v := (withPeak x r).peak) ?_ ?_
  · rw [addr_base]
    change b.gpr.get .rbx + 156#64 = x.result + 156#64
    rw [dst]
  · exact narrow (withPeak x r).peak
  refine .jmp i40e655 after.code rfl (by decide) ?_
  exact .done ⟨after, rfl, rsp, updatePeak s data⟩

theorem afterCheck (pre : Abi.CorePre c x a m) (h : AtChecker c x view a m b n)
    (ret : Checked c x r b n d u) : Exec c (Abi.CorePost c x (withPeak x r) a m) d u := by
  have s := h.frame.keep pre ret.outside ret.code (by
    rintro p (lo | dst)
    · exact h.frame.preserve pre lo
    · exact .inr (.inr dst))
  exact (raisePeak s pre ret.rip ret.rsp (ret.kept.rbx.trans h.dst)
    (ret.kept.r13.trans h.exprCount) ret.result).bind leave

end X86Verify.Dispatch
