import X86Verify.Proofs.MemoTable.Touch
import X86Verify.Proofs.MemoTable.Compare

/-! The full-table eviction path. The helper first rechecks all generations.
The preceding insertion scan supplies the proof that no early return can be
taken there, even when the metadata or counter inputs are arbitrary. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

namespace Victim
variable {c : Context} {a b d : IntRegs} {m n : Contents} {t : Call} {s : State}
    {ret : U64} {Q : Post}

private theorem treeBit (x : Word) :
    topByte x &&& 0x20#8 = if Bits.bit x 29 then 0x20#8 else 0#8 := by
  change topByte x &&& BitVec.twoPow 8 5 = _
  rw [BitVec.and_twoPow]
  have same : (topByte x).getLsbD 5 = Bits.bit x 29 := by
    simp [topByte, Bits.lane, Bits.slice, Bits.zext, Bits.bit]
  rw [same]
  rfl

private theorem leftIndex (x : Word) :
    Bits.zext 64 (Bits.zext 32 (Bits.zext 64
      (Bits.zext 32 (Bits.zext 64 x) >>> 29)) &&& 1#32) =
    Bits.ofNat 64 ((if Bits.bit x 29 then 1 else 0) : WayNo).val := by
  rw [dword, dword]
  change Bits.zext 64 ((x >>> 29) &&& BitVec.twoPow 32 0) = _
  rw [BitVec.and_twoPow, BitVec.getLsbD_ushiftRight]
  change Bits.zext 64 (if Bits.bit x 29 then _ else _) = _
  cases Bits.bit x 29 <;> rfl

private theorem rightIndex (x : Word) (old : U64) (f : Flags) :
    (let al := Bits.splice old 0 (topByte x)
     let rax := Bits.splice al 0 (Bits.zext 8 al &&& 0x20#8)
     3#64 - 0#64 - Bits.ofBool 64 (compareFlags (Bits.zext 8 rax) 1#8 f).cf) =
    Bits.ofNat 64 ((if Bits.bit x 29 then 3 else 2) : WayNo).val := by
  dsimp only
  rw [byteLow, byteLow, treeBit, compareFlags, borrow_sub]
  cases Bits.bit x 29 <;> rfl

private def Done (c : Context) (a : IntRegs) (m : Contents) (t : Call) (s : State)
    (orig : IntRegs) (ret : U64) : Post := fun d z =>
  Body c a m t s z ∧ d.rip = ret ∧ d.gpr.get .rsp = slot t.sp 9 ∧
  d.gpr.get .rax = Bits.ofNat 64 (victim s.ways).val ∧
  Preserved orig d [.rax, .rcx, .rdx, .r8, .rsp]

private theorem tree {orig : IntRegs} (h : Body c a m t s n) (active : t.active)
    (ra : Read c n (slot t.sp 10) ret) (low : ret.toNat < 2 ^ 47)
    (rip : b.rip = 0x424855#64) (rsp : b.gpr.get .rsp = slot t.sp 10)
    (data : b.gpr.get .rdi = t.ptr) (kept : Preserved orig b [.rax, .rcx, .rdx, .r8, .rsp]) :
    Exec c (Done c a m t s orig ret) b n := by
  have rows := h.heap.rows active
  have ptrLow := h.layout.ptrLow active
  refine testMemImm i424855 h.code rip ?_ (rows.highByte ptrLow 0).toRead fun f zf => ?_
  · rw [addr_base, data, tag_zero, BitVec.add_assoc]; rfl
  refine Exec.branch (Bits.bit (s.ways 0).metadata 29 = true) i424859 h.code rfl (by decide) ?_ ?_ ?_
  · change (!f.zf) = _
    rw [zf, treeBit]
    cases Bits.bit (s.ways 0).metadata 29 <;> rfl
  · intro right
    refine Exec.load i424865 h.code rfl ?_ (rows.highByte ptrLow 2).toRead ?_
    · change addr b.gpr .rdi 59#64 = _
      rw [addr_base, data, tag_two, BitVec.add_assoc]; rfl
    refine aluImm i424868 h.code rfl fun f' _ => ?_
    refine Exec.cmpImm i42486a h.code rfl ?_
    obtain ⟨_, cell⟩ := h.stack.cells 11 (by decide) (by decide)
    have after := h.putSlot (i := 11) (by decide) (by decide) 3#64
    have ra' := ra.keep (u := 3#64) (h.stack.separate (i := 10) (j := 11)
      (by decide) (by decide) (by decide))
    refine Exec.pushImm i42486c h.code rfl (rsp.trans (slot_next _ 10).symm) cell ?_
    refine Exec.pop i42486e after.code rfl rfl (cell.put 3#64).toRead ?_
    refine sbbZero i42486f after.code rfl fun _ => ?_
    refine Exec.ret i424873 after.code rfl (slot_next _ 10) ra' low ?_
    refine .done ⟨after, rfl, slot_next _ 9, ?_, ?_⟩
    · rw [victim, if_pos right]
      exact rightIndex _ (b.gpr.get .rax) f'
    · intro g ng
      have eq := kept g ng
      cases g <;> simp at ng <;> exact eq
  intro left
  refine Exec.load i42485b h.code rfl ?_ (rows 1).metadata.toRead ?_
  · change addr b.gpr .rdi 36#64 = tag t.ptr 1
    rw [addr_base, data, tag_one]
  refine shift32 .right i42485e h.code rfl fun _ => ?_
  refine aluImm i424861 h.code rfl fun _ _ => ?_
  refine Exec.ret i424864 h.code rfl rsp ra low ?_
  refine .done ⟨h, rfl, slot_next _ 9, ?_, ?_⟩
  · rw [victim, if_neg left]
    exact leftIndex _
  · intro g ng
    have eq := kept g ng
    cases g <;> simp at ng <;> exact eq

private theorem recheck {orig b : IntRegs} (h : Body c a m t s n) (active : t.active)
    (full : ∀ i, (s.ways i).live t.key = true)
    (ra : Read c n (slot t.sp 10) ret) (low : ret.toNat < 2 ^ 47)
    (i : Nat) (bound : i ≤ 4) (rip : b.rip = 0x42483b#64)
    (rsp : b.gpr.get .rsp = slot t.sp 10) (data : b.gpr.get .rdi = t.ptr)
    (epoch : Bits.zext 32 (b.gpr.get .rsi) = t.key.generation)
    (index : b.gpr.get .rax = Bits.ofNat 64 i) (ptr : b.gpr.get .rcx = cursor t.ptr i)
    (mask : Bits.zext 32 (b.gpr.get .rdx) = 0x1fffffff#32)
    (kept : Preserved orig b [.rax, .rcx, .rdx, .r8, .rsp]) :
    Exec c (Done c a m t s orig ret) b n := by
  refine Exec.cmpImm i42483b h.code rip ?_
  refine Exec.branch (i = 4) i42483f h.code rfl (by decide) ?_ ?_ ?_
  · change Cond.equal.holds (compareFlags (b.gpr.get .rax) 4#64 b.flags) = _
    rw [index]
    exact atEnd bound _
  · intro _
    exact tree h active ra low rfl rsp data (fun g ng => kept g ng)
  intro more
  have lt : i < 4 := by omega
  let j : WayNo := ⟨i, lt⟩
  have current : ((s.ways j).metadata &&& 0x1fffffff#32) = t.key.generation := by
    have live := full j
    simp only [Way.live, Bool.and_eq_true, beq_iff_eq] at live
    exact live.2
  refine Exec.load i424841 h.code rfl ?_ (h.heap.rows active j).metadata.toRead ?_
  · change addr b.gpr .rcx 0#64 = _
    rw [addr_base, BitVec.add_zero, ptr]; rfl
  refine aluReg i424844 h.code rfl fun f _ => ?_
  refine Exec.cmp i424847 h.code rfl ?_
  refine Exec.jcc i42484a h.code rfl (by decide) ?_ ?_
  · intro mismatch
    change Cond.notEqual.holds (compareFlags
      (Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 (s.ways j).metadata) &&&
        Bits.zext 32 (b.gpr.get .rdx)))) (Bits.zext 32 (b.gpr.get .rsi)) f) = true at mismatch
    simp only [compareNe, dword, mask, current, epoch, decide_eq_true_eq] at mismatch
    exact False.elim (mismatch rfl)
  intro _
  refine incReg i42484c h.code rfl fun _ => ?_
  refine Exec.sumImm .add i42484f h.code rfl ?_
  refine Exec.jmp i424853 h.code rfl (by decide) ?_
  refine recheck h active full ra low (i+1) (by omega) rfl rsp data epoch ?_ ?_ mask ?_
  · change b.gpr.get .rax + 1#64 = _
    rw [index, index_step]
  · change b.gpr.get .rcx + 20#64 = _
    rw [ptr, cursor_step]
  · intro g ng
    have eq := kept g ng
    cases g <;> simp at ng <;> exact eq
termination_by 4 - i

theorem call (h : Body c a m t s n) (active : t.active)
    (full : ∀ i, (s.ways i).live t.key = true) (rip : b.rip = 0x4236cd#64)
    (rsp : b.gpr.get .rsp = slot t.sp 9) (data : b.gpr.get .rdi = t.ptr)
    (epoch : Bits.zext 32 (b.gpr.get .rsi) = t.key.generation)
    (k : ∀ (d : IntRegs) z, Body c a m t s z → d.rip = 0x4236d2#64 →
      d.gpr.get .rsp = slot t.sp 9 → d.gpr.get .rax = Bits.ofNat 64 (victim s.ways).val →
      Preserved b d [.rax, .rcx, .rdx, .r8, .rsp] → Exec c Q d z) :
    Exec c Q b n := by
  refine Exec.bind (P := Done c a m t s b 0x4236d2#64) ?_ ?_
  · refine h.call 1 (by decide) i4236cd rip rsp (by decide) (by decide) ?_
    intro _ after stack _
    refine Exec.lea i424830 after.code rfl ?_
    refine Exec.xorSelf32 i424834 after.code rfl fun _ => ?_
    refine Exec.movImm i424836 after.code rfl ?_
    refine recheck after active full stack.ra stack.low 0 (by decide) rfl rfl data epoch rfl ?_
      (by rfl) ?_
    · change addr (b.gpr.set .rsp (slot t.sp 10)) .rdi 16#64 = _
      rw [addr_base, cursor_zero]; exact congrArg (· + 16#64) data
    · intro g ng; cases g <;> simp at ng <;> rfl
  · rintro d z ⟨after, pc, sp, index, kept⟩
    exact k d z after pc sp index kept

end Victim
end X86Verify.MemoTable
