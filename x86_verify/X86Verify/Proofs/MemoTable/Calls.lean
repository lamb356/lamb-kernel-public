import X86Verify.Proofs.MemoTable.Body
import X86Verify.Proofs.MemoTable.Hash
import X86Verify.Proofs.BumpArena

/-! The two real nested calls shared by the memo methods. The first call's
two scratch slots and the second call's return buffer are disjoint from the
saved 64-bit context hash. -/
namespace X86Verify.MemoTable
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

variable {c : Context} {a b : IntRegs} {m n z : Contents} {t : Call} {s : State} {Q : Post}
    {pc next offset : U64} {bs : List Byte}

private theorem hash_kept (h : Stack c n t.sp t.ret 12)
    (hash : Read c n (slot t.sp 9) t.hash)
    (out : Outside c n z (Region (slot t.sp 10) 8)) :
    Read c z (slot t.sp 9) t.hash := by
  have := h.room
  refine out.read hash fun i lt => ?_
  rw [Region, h.slotNat (i := 9) (by decide), h.slotNat (i := 10) (by decide)]
  omega

theorem Body.callSet (h : Body c a m t s n)
    (enc : Encoding programImage pc next (.branch (.call .b64 offset)) bs)
    (dest : next + offset = 0x423906#64) (low : next.toNat < 2 ^ 47)
    (rip : b.rip = pc) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (rdi : b.gpr.get .rdi = t.table)
    (rsi : Bits.zext 32 (b.gpr.get .rsi) = t.key.x)
    (rdx : Bits.zext 32 (b.gpr.get .rdx) = t.key.y)
    (rcx : b.gpr.get .rcx = t.key.hash) (r8 : Bits.zext 32 (b.gpr.get .r8) = t.key.epoch)
    (hash : Read c n (slot t.sp 9) t.hash)
    (k : ∀ (d : IntRegs) y, Body c a m t s y → Read c y (slot t.sp 9) t.hash →
      d.rip = next → d.gpr.get .rsp = slot t.sp 9 → d.gpr.get .rax = Bits.zext 64 t.off →
      Preserved b d [.rax, .rcx, .rdx, .rsi, .rdi, .rsp] → Exec c Q d y) :
    Exec c Q b n := by
  refine h.call 2 (by decide) enc rip rsp (by rw [dest]; decide) low ?_
  intro z h' stack out
  have keptHash := hash_kept h.stack hash out
  have room := h.stack.room
  have apart : t.table.toNat + 36 ≤ (slot t.sp 10).toNat - 16 ∨
      (slot t.sp 10).toNat + 8 ≤ t.table.toNat := by
    have sep := h.layout.tableStack
    unfold OffStack at sep
    rw [h.stack.slotNat (i := 10) (by decide)]
    omega
  let start : IntRegs := ⟨b.gpr.set .rsp (slot t.sp 10), next + offset, b.flags⟩
  refine (set_base c start z t.table (slot t.sp 10) next t.base t.mask t.key start z
    ⟨rfl, rfl, h'.code, dest, rdi, rsi, rdx, rcx, r8, rfl, stack, h.layout.table, apart,
      h'.heap.base, h'.heap.mask⟩).bind ?_
  intro d y result
  have after := h'.localUpdate result.code (result.frame.weaken (by
    intro la change
    rw [Scratch, h.stack.slotNat (i := 10) (by decide)] at change
    unfold Locals; omega))
  have read := result.frame.read keptHash (by
    intro j lt
    rw [Scratch, h.stack.slotNat (i := 9) (by decide), h.stack.slotNat (i := 10) (by decide)]
    omega)
  refine k _ _ after read result.rip (result.rsp.trans (slot_next t.sp 9)) result.rax ?_
  intro g ng
  have keep := result.kept g ng
  cases g <;> simp at ng <;> exact keep

def ReadBack (c : Context) (n : Contents) (t : Call) : Prop :=
  if t.fits then
    Cell c n (slot t.sp 8) 0#8 ∧ Cell c n (slot t.sp 7) t.ptr
  else Cell c n (slot t.sp 8) 1#8 ∧ Cell c n (slot t.sp 8 + 1#64) 0#8

private theorem bufferLayout (l : Layout t) (st : Stack c n t.sp t.ret 12) :
    BumpArena.ReadMutLayout (slot t.sp 8) t.arena (slot t.sp 10) := by
  have room := st.room
  have low := st.ra.low
  have sep := l.arenaStack
  unfold OffStack at sep
  have out := st.slotNat (i := 8) (by decide)
  have sp := st.slotNat (i := 10) (by decide)
  exact ⟨by omega, l.arena, by unfold Separate; omega, by omega, by omega⟩

private theorem bufferWrites {len : U64} {off : Word} (st : Stack c n t.sp t.ret 12) (la : Nat)
    (written : BumpArena.ReadMutWrites (slot t.sp 8) (slot t.sp 10) len off la) :
    Locals t la ∧ ¬ Region (slot t.sp 9) 8 la := by
  have room := st.room
  have o := st.slotNat (i := 8) (by decide)
  have tag := st.slotNat (i := 7) (by decide)
  have hash := st.slotNat (i := 9) (by decide)
  have sp := st.slotNat (i := 10) (by decide)
  have ptr : slot t.sp 8 + 8#64 = slot t.sp 7 := slot_next t.sp 7
  unfold BumpArena.ReadMutWrites Scratch at written
  unfold Locals Region
  split at written
  · rw [Region, ptr] at written
    omega
  · omega

private theorem tagByte (st : Stack c n t.sp t.ret 12) (j : Nat) (small : j < 8) :
    ∃ v : Byte, Cell c n (slot t.sp 8 + Bits.ofNat 64 j) v := by
  obtain ⟨_, cell⟩ := st.cells 8 (by decide) (by decide)
  have low := st.ra.low
  have room := st.room
  exact ⟨_, subByte cell j small (by rw [st.slotNat (i := 8) (by decide)]; omega)⟩

theorem Body.callRead (h : Body c a m t s n)
    (enc : Encoding programImage pc next (.branch (.call .b64 offset)) bs)
    (dest : next + offset = 0x40d80a#64) (low : next.toNat < 2 ^ 47)
    (rip : b.rip = pc) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (rdi : b.gpr.get .rdi = slot t.sp 8) (rsi : b.gpr.get .rsi = t.arena)
    (rdx : Bits.zext 32 (b.gpr.get .rdx) = t.off)
    (hash : Read c n (slot t.sp 9) t.hash)
    (k : ∀ (d : IntRegs) y, Body c a m t s y → Read c y (slot t.sp 9) t.hash →
      d.rip = next → d.gpr.get .rsp = slot t.sp 9 → ReadBack c y t →
      Preserved b d [.rsp, .rax, .rcx, .rdx, .rdi] → Exec c Q d y) :
    Exec c Q b n := by
  refine h.call 1 (by decide) enc rip rsp (by rw [dest]; decide) low ?_
  intro z h' stack out
  have keptHash := hash_kept h.stack hash out
  have tag : ∃ v : Byte, Cell c z (slot t.sp 8) v := by
    simpa using tagByte h'.stack 0 (by decide)
  have data : ∃ v : U64, Cell c z (slot t.sp 8 + 8#64) v := by
    rw [show slot t.sp 8 + 8#64 = slot t.sp 7 from slot_next t.sp 7]
    exact h'.stack.cells 7 (by decide) (by decide)
  let start : IntRegs := ⟨b.gpr.set .rsp (slot t.sp 10), next + offset, b.flags⟩
  refine (BumpArena.readMut20 c start z (slot t.sp 8) t.arena (slot t.sp 10) next t.data t.len t.off start z
    ⟨rfl, rfl, h'.code, dest, rdi, rsi, rdx, rfl, bufferLayout h.layout h'.stack, stack,
      h'.heap.data, h'.heap.len, tag, tagByte h'.stack 1 (by decide), data⟩).bind ?_
  intro d y result
  have after := h'.localUpdate result.code (result.frame.weaken (fun la wr =>
    (bufferWrites h.stack la wr).1))
  have read := result.frame.read keptHash (by
    intro j lt wr
    exact (bufferWrites h.stack _ wr).2 (by unfold Region; omega))
  refine k _ _ after read result.rip (result.rsp.trans (slot_next t.sp 9)) ?_ ?_
  · have returned := result.result
    rw [show slot t.sp 8 + 8#64 = slot t.sp 7 from slot_next t.sp 7] at returned
    exact returned
  · intro g ng
    have keep := result.kept g ng
    cases g <;> simp at ng <;> exact keep

theorem errorSlot (sp : U64) : slot sp 9 + 9#64 = slot sp 8 + 1#64 := by
  rw [← slot_next sp 8, BitVec.add_assoc]
  rfl

theorem resultSlot (sp : U64) : slot sp 9 + 16#64 = slot sp 7 := by
  rw [← slot_next sp 7, ← slot_next sp 8, BitVec.add_assoc]
  rfl

theorem boolSlot (sp : U64) : slot sp 9 + 80#64 = sp + 8#64 := by
  change sp - 72#64 + (72#64 + 8#64) = _
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]

open X86.Insn

theorem selectX (t : Call) {x y : Word} (f : Flags) (hx : x = t.lhs) (hy : y = t.rhs) :
    (if Cond.below.holds (compareFlags x y f) then x else Bits.zext 32 (Bits.zext 64 y)) =
      t.key.x := by
  rw [dword, below_compare, hx, hy]
  simp [Call.key]

theorem selectY (t : Call) {x y : Word} (f : Flags) (hx : x = t.lhs) (hy : y = t.rhs) :
    (if Cond.above.holds (compareFlags x y f) then x else y) = t.key.y := by
  rw [above_compare, hx, hy]
  simp [Call.key]

theorem selectYCopy (t : Call) {x y : Word} (f : Flags) (hx : x = t.lhs) (hy : y = t.rhs) :
    (if Cond.above.holds (compareFlags x y f) then x else Bits.zext 32 (Bits.zext 64 y)) =
      t.key.y := by
  rw [dword]
  exact selectY t f hx hy

end X86Verify.MemoTable
