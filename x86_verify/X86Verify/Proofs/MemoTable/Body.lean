import X86Verify.Proofs.MemoTable.Heap
import X86Verify.Proofs.MemoTable.Rmw
import X86Verify.Machine.Control

/-!
After the six callee-save pushes, locals are confined to slots 7–12. Slot 9
holds the context hash. A nested call pushes to slot 10, below that hash.
-/
namespace X86Verify.MemoTable
open X86 X86.User Machine

set_option pp.maxSteps 160
set_option pp.deepTerms false

def savedReg : Nat → Gpr
  | 1 => .rbp
  | 2 => .r15
  | 3 => .r14
  | 4 => .r13
  | 5 => .r12
  | _ => .rbx

def SavedSlots (c : Context) (a : IntRegs) (t : Call) (n : Contents) (count : Nat) : Prop :=
  ∀ j, 0 < j → j ≤ count → Read c n (slot t.sp j) (a.gpr.get (savedReg j))

def Locals (t : Call) (la : Nat) : Prop :=
  t.sp.toNat - 96 ≤ la ∧ la < t.sp.toNat - 48

def LocalWrites (t : Call) (la : Nat) : Prop :=
  Locals t la ∨ t.active ∧ (Region t.table 24 la ∨ Region t.ptr 80 la)

structure Body (c : Context) (a : IntRegs) (m : Contents) (t : Call) (s : State)
    (n : Contents) : Prop where
  layout : Layout t
  code : programImage.Loaded c n
  stack : Stack c n t.sp t.ret 12
  saved : SavedSlots c a t n 6
  heap : Heap c n t s
  frame : Outside c m n (Writes t)

variable {c : Context} {a b : IntRegs} {m n z : Contents} {t : Call} {s s' : State} {Q : Post}

theorem localsScratch {la : Nat} (h : Locals t la) : Scratch t.sp 12 la := by
  unfold Locals at h
  unfold Scratch
  omega

theorem localWrites {la : Nat} (h : LocalWrites t la) : Writes t la :=
  h.imp_left localsScratch

theorem Body.change (h : Body c a m t s n) (code : programImage.Loaded c z)
    (out : Outside c n z (LocalWrites t)) (heap : Heap c z t s') : Body c a m t s' z := by
  have frame := out.weaken (more := Writes t) (fun _ => localWrites)
  have old := h.stack
  have room := old.room
  refine ⟨h.layout, code, ⟨frame.read old.ra ?_, old.low, room, ?_⟩, ?_,
    heap, h.frame.trans frame⟩
  · intro i small
    exact h.layout.stackArgs (by omega) (by omega)
  · intro i pos le
    obtain ⟨_, cell⟩ := old.cells i pos le
    exact cell.refresh z
  · intro i pos le
    refine out.read (h.saved i pos le) fun j small => ?_
    rw [old.slotNat (i := i) (by omega)]
    have lo : t.sp.toNat - 96 ≤ t.sp.toNat - 8 * i + j := by omega
    have hi : t.sp.toNat - 8 * i + j < t.sp.toNat + 16 := by omega
    rintro (loc | ⟨active, tbl | data⟩)
    · unfold Locals at loc; omega
    · exact h.layout.tableStack.avoid lo hi (statsInside tbl)
    · exact (h.layout.rowStack active).avoid lo hi data

theorem Body.localUpdate (h : Body c a m t s n)
    (code : programImage.Loaded c z) (out : Outside c n z (Locals t)) :
    Body c a m t s z :=
  h.change code (out.weaken fun _ => Or.inl)
    (h.heap.scratch h.layout (out.weaken fun _ => localsScratch))

theorem Body.newRows {ways : Bucket} (h : Body c a m t s n) (active : t.active)
    (changed : Changed c n z t.ptr ways) : Body c a m t { s with ways := ways } z :=
  h.change changed.code (changed.frame.weaken fun _ inside => .inr ⟨active, .inr inside⟩)
    (h.heap.newRows h.layout active changed)

theorem Body.bump (h : Body c a m t s n) (active : t.active) (field : Counter) :
    Body c a m t { s with stats := field.bump s.stats }
      (c.store n (field.addr t.table) (field.value s.stats + 1#64)) := by
  have out := field.frame (c := c) (m := n) h.layout.table (field.value s.stats + 1#64)
  exact h.change ((h.heap.stats.get field).loaded h.code _)
    (out.weaken fun _ inside => .inr ⟨active, .inl inside⟩)
    (h.heap.newStats h.layout active out (h.heap.stats.bump h.layout.table field))

theorem Body.slotLocal (h : Body c a m t s n) {i la : Nat} (lo : 7 ≤ i) (hi : i ≤ 12)
    (inside : Region (slot t.sp i) 8 la) : Locals t la := by
  have room := h.stack.room
  rw [Region, h.stack.slotNat hi] at inside
  unfold Locals
  omega

theorem Body.putSlot (h : Body c a m t s n) {i : Nat} (lo : 7 ≤ i) (hi : i ≤ 12) (x : U64) :
    Body c a m t s (c.store n (slot t.sp i) x) := by
  obtain ⟨_, cell⟩ := h.stack.cells i (by omega) hi
  have out : Outside c n (c.store n (slot t.sp i) x) (Region (slot t.sp i) 8) := .single
  exact h.localUpdate (cell.loaded h.code x) (out.weaken fun _ => h.slotLocal lo hi)

theorem Body.value (h : Body c a m t s n) {v : Byte} (old : Read c m (t.sp + 8#64) v) :
    Read c n (t.sp + 8#64) v := by
  have low := h.stack.ra.low
  have aligned := h.stack.ra.aligned64
  refine h.frame.read old fun j small => ?_
  rw [addNat t.sp 8 (by omega)]
  exact h.layout.stackArgs (by omega) (by omega)

variable {pc next offset : U64} {bytes : List Byte} {src base : Gpr} {disp : U64}

theorem Body.increment (h : Body c a m t s n) (active : t.active) (field : Counter)
    (enc : Encoding programImage pc next (.arithmetic (.unary .inc .b64
      (.inPlace (.mem .unlocked (operand base disp))) .set)) bytes)
    (rip : b.rip = pc) (whereAt : addr b.gpr base disp = field.addr t.table)
    (k : ∀ z f, Body c a m t { s with stats := field.bump s.stats } z →
      Exec c Q ⟨b.gpr, next, f⟩ z) : Exec c Q b n := by
  refine Rmw.inc enc h.code rip whereAt (h.heap.stats.get field) fun f => ?_
  exact k _ f (h.bump active field)

theorem Body.call (h : Body c a m t s n) (slots : Nat) (room : slots ≤ 2)
    (enc : Encoding programImage pc next (.branch (.call .b64 offset)) bytes)
    (rip : b.rip = pc) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (targetLow : (next + offset).toNat < 2 ^ 47) (returnLow : next.toNat < 2 ^ 47)
    (k : ∀ z, Body c a m t s z → Stack c z (slot t.sp 10) next slots →
      Outside c n z (Region (slot t.sp 10) 8) →
      Exec c Q ⟨b.gpr.set .rsp (slot t.sp 10), next + offset, b.flags⟩ z) :
    Exec c Q b n := by
  obtain ⟨_, cell⟩ := h.stack.cells 10 (by decide) (by decide)
  refine Exec.call enc h.code rip (rsp.trans (slot_next t.sp 9).symm) cell targetLow ?_
  have after := h.putSlot (i := 10) (by decide) (by decide) next
  exact k _ after (after.stack.enter (by omega) (cell.put next).toRead returnLow) .single

theorem Body.storeHash (h : Body c a m t s n)
    (enc : Encoding programImage pc next (.move (.mov .b64
      (.mem (operand .rsp 0#64) (.reg (.low src))))) bytes)
    (rip : b.rip = pc) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (value : b.gpr.get src = t.hash)
    (k : ∀ z, Body c a m t s z → Read c z (slot t.sp 9) t.hash →
      Exec c Q { b with rip := next } z) : Exec c Q b n := by
  obtain ⟨_, cell⟩ := h.stack.cells 9 (by decide) (by decide)
  refine Exec.store (sz := .b64) (v := t.hash) enc h.code rip
    (by rw [addr_base, BitVec.add_zero, rsp]) cell ?_ ?_
  · change Bits.zext 64 (b.gpr.get src) = t.hash
    simp [Bits.zext, value]
  exact k _ (h.putSlot (by decide) (by decide) _) (cell.put t.hash).toRead

end X86Verify.MemoTable
