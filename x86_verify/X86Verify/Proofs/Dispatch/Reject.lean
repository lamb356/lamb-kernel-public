import X86Verify.Proofs.Dispatch.Error

/-! Three ways to reach the malformed-input path or the invalid-memo
path. The register payload points at a real, disjoint 56-byte stack area. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine Code

variable {c : Context} {x : Abi.Call} {a b : IntRegs} {m n : Contents}

set_option maxRecDepth 4096
set_option pp.maxSteps 250
set_option pp.deepTerms false

theorem addrSp {gpr : Table Gpr U64} (rsp : gpr.get .rsp = slot x.sp 83)
    (k : Nat) (fit : k ≤ 83) :
    addr gpr .rsp (BitVec.ofNat 64 (8*k)) = slot x.sp (83-k) := by
  rw [addr_base, rsp, Header.slotOffset fit]

theorem noneCell (h : Saved c x a m n) (deep : 70 ≤ x.depth) :
    ∃ old : Byte, Cell c n (slot x.sp 73) old := by
  have rights := Header.stackSpace h.stack 73 (by omega)
  exact rights.cell n 8 (by decide) (by omega) (by decide)

theorem badMemo (pre : Abi.CorePre c x a m) (h : Front.BadMemo c x a m b n) :
    Exec c (Args c x 2 a m) b n := by
  have deep := pre.buffers.parserRoom
  have s := saved h.toFrame
  obtain ⟨_, old⟩ := noneCell s deep
  have after := s.put pre old (by omega) (by decide) 0xff#8
  obtain ⟨_, cell⟩ := after.stack.cells 84 (by decide) (by omega)
  have last := after.put pre cell (by omega) (by decide) 2#64
  have dest : addr b.gpr .rsp 80#64 = slot x.sp 73 := addrSp h.rsp 10 (by decide)
  refine .lea i40e566 s.code h.rip ?_
  refine .storeImm i40e56b s.code rfl ?_ old ?_
  · rw [addr_base, BitVec.add_zero]
    exact dest
  refine .pushImm i40e56e after.code rfl (h.rsp.trans (slot_next x.sp 83).symm) cell ?_
  refine .pop i40e570 last.code rfl rfl (cell.put _).toRead ?_
  refine .jmp i40e571 last.code rfl (by decide) ?_
  exact setup last rfl (slot_next _ 83) h.result rfl ⟨73, by decide, by decide, dest⟩
    h.budget h.memo h.forward

structure Malformed (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  saved : Saved c x a m n
  rip : b.rip = 0x40e5a0#64
  rsp : b.gpr.get .rsp = slot x.sp 83
  result : Read c n (slot x.sp 82) x.result
  tag : b.gpr.get .rsi = 1#64
  payload : ∃ i, 65 ≤ i ∧ i ≤ 80 ∧ b.gpr.get .rdx = slot x.sp i
  budget : b.gpr.get .r15 = Bits.zext 64 x.budget
  memo : b.gpr.get .rbp = Bits.zext 64 x.memo
  forward : b.flags.df = false

theorem malformed : Triple c (Malformed c x a m) (Args c x 1 a m) := by
  intro b n h
  refine .load i40e5a0 h.saved.code h.rip (addrSp h.rsp 1 (by decide)) h.result ?_
  refine setup h.saved rfl h.rsp rfl ?_ ?_ h.budget h.memo h.forward
  · change Bits.zext 8 (b.gpr.get .rsi) = _
    rw [h.tag]
    rfl
  · obtain ⟨i, lo, hi, loc⟩ := h.payload
    exact ⟨i, lo, hi, loc⟩

/-- The two malformed cases use different payload offsets. -/
structure Rejected (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents) (pc : U64)
    (b : IntRegs) (n : Contents) : Prop where
  saved : Saved c x a m n
  rip : b.rip = pc
  rsp : b.gpr.get .rsp = slot x.sp 83
  result : Read c n (slot x.sp 82) x.result
  budget : b.gpr.get .r15 = Bits.zext 64 x.budget
  memo : b.gpr.get .rbp = Bits.zext 64 x.memo
  forward : b.flags.df = false

theorem badHeader (pre : Abi.CorePre c x a m) :
    Triple c (Rejected c x a m 0x40e598#64) (Malformed c x a m) := by
  intro b n h
  have deep := pre.buffers.parserRoom
  have s := h.saved
  obtain ⟨_, cell⟩ := s.stack.cells 84 (by decide) (by omega)
  have last := s.put pre cell (by omega) (by decide) 1#64
  have result := h.result.keep (u := 1#64) (s.stack.separate (by omega) (j := 84)
    (by omega) (by decide))
  refine .pushImm i40e598 s.code h.rip (h.rsp.trans (slot_next x.sp 83).symm) cell ?_
  refine .pop i40e59a last.code rfl rfl (cell.put _).toRead ?_
  refine .lea i40e59b last.code rfl ?_
  refine .done ⟨last, rfl, slot_next _ 83, result, rfl,
    ⟨80, by decide, by decide, ?_⟩, h.budget, h.memo, h.forward⟩
  rw [addr_base]
  change slot x.sp 84 + 8#64 + 24#64 = _
  rw [slot_next x.sp 83]
  exact Header.slotOffset (j := 83) (k := 3) (by decide)

theorem badBody (pre : Abi.CorePre c x a m) :
    Triple c (Rejected c x a m 0x40e65a#64) (Malformed c x a m) := by
  intro b n h
  have deep := pre.buffers.parserRoom
  have s := h.saved
  obtain ⟨_, cell⟩ := s.stack.cells 84 (by decide) (by omega)
  have last := s.put pre cell (by omega) (by decide) 1#64
  have result := h.result.keep (u := 1#64) (s.stack.separate (by omega) (j := 84)
    (by omega) (by decide))
  refine .lea i40e65a s.code h.rip ?_
  refine .pushImm i40e662 s.code rfl (h.rsp.trans (slot_next x.sp 83).symm) cell ?_
  refine .pop i40e664 last.code rfl rfl (cell.put _).toRead ?_
  refine .jmp i40e665 last.code rfl (by decide) ?_
  exact .done ⟨last, rfl, slot_next _ 83, result, rfl,
    ⟨65, by decide, by decide, addrSp h.rsp 18 (by decide)⟩, h.budget, h.memo, h.forward⟩

end X86Verify.Dispatch
