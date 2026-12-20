import X86Verify.Specs.BumpArena
import X86Verify.Machine.Control
import X86Verify.Machine.Arithmetic
import X86Verify.Machine.BumpCode

/-! Symbolic execution of the four linked BumpArena routines, including conditional
moves, both allocation failure exits, the nested peak update and each return. -/
namespace X86Verify.BumpArena
open X86 X86.User Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
-- Keep diagnostics small when a symbolic register state occurs in several subterms.
set_option pp.maxSteps 500
set_option pp.deepTerms false

section ArithSpec

private theorem dwordWide (v : Word) :
    Bits.zext 32 (Bits.zext 64 v) = v := by
  simp [Bits.zext]

private theorem unpack (v : Word) :
    (Bits.zext 64 v <<< 32) >>> 32 = Bits.zext 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [Bits.zext, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have lt := v.isLt
  omega

private theorem tagZero (v : U64) : Bits.zext 8 (v <<< 32) = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private def satSub (x y : Word) : Word :=
  if x.toNat < y.toNat then 0#32 else x - y

private theorem satSub_nat (x y : Word) : (satSub x y).toNat = x.toNat - y.toNat := by
  unfold satSub Bits.toNat
  split
  · rw [BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_sub_of_not_usubOverflow]
    rw [BitVec.usubOverflow_eq, decide_eq_true_eq, BitVec.lt_def]
    assumption

private theorem used_eq (s : Header) :
    (if 2 ^ 32 ≤ (satSub s.cap s.top).toNat + s.pos.toNat then 0xffffffff#32
      else satSub s.cap s.top + s.pos) = s.used := by
  unfold Header.used
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  split
  · rw [BitVec.toNat_ofNat]
    have h := satSub_nat s.cap s.top
    unfold Bits.toNat at *
    omega
  · rw [BitVec.toNat_add]
    have h := satSub_nat s.cap s.top
    unfold Bits.toNat at *
    omega

private theorem fits_perm (s : Header) (n : Word) :
    s.fits n ↔ n.toNat + s.pos.toNat < 2 ^ 32 ∧ (s.pos + n).toNat ≤ s.top.toNat := by
  unfold Header.fits Bits.toNat
  have lt := s.top.isLt
  rw [BitVec.toNat_add]
  omega

private theorem fits_scratch (s : Header) (n : Word) :
    s.fits n ↔ n.toNat ≤ s.top.toNat ∧ s.pos.toNat ≤ (s.top - n).toNat := by
  unfold Header.fits Bits.toNat
  rw [BitVec.toNat_sub]
  have hn := n.isLt
  have ht := s.top.isLt
  omega

end ArithSpec

section BumpMem

variable {c : Context} {m m' : Contents} {p sp ret : U64} {s : Header} {slots : Nat}

private theorem offsetNat (h : Fields c m p s) {k : U64} (small : k.toNat ≤ 28) :
    (p + k).toNat = p.toNat + k.toNat := by
  have low := h.low
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem Fields.afterScratch (h : Fields c m p s) (apart : Apart p sp slots)
    (outside : Outside c m m' (Scratch sp slots)) : Fields c m' p s := by
  refine ⟨h.low, outside.cell h.pos ?_, outside.cell h.top ?_, outside.read h.cap ?_,
    outside.cell h.peak ?_⟩
  all_goals
    intro i small
    rw [Scratch, offsetNat h (by decide)]
    unfold Apart at apart
    simp only [Bits.toNat, BitVec.toNat_ofNat] at *
    omega

private theorem Fields.putPeak (h : Fields c m p s) (v : Word) :
    Fields c (c.store m (p + 28#64) v) p { s with peak := v } := by
  refine ⟨h.low, h.pos.keep ?_, h.top.keep ?_, h.cap.keep ?_, h.peak.put v⟩
  all_goals
    rw [Separate, offsetNat h (by decide), offsetNat h (by decide)]
    simp only [Bits.toNat, BitVec.toNat_ofNat]
    omega

def Header.bumpValue (s : Header) (side : Side) (n : Word) : Word :=
  match side with
  | .perm => s.pos + n
  | .scratch => s.top - n

private theorem Fields.bump (h : Fields c m p s) (side : Side) (n : Word) :
    Fields c (c.store m (side.field p) (s.bumpValue side n)) p (s.bump side n) := by
  cases side
  · refine ⟨h.low, h.pos.put _, h.top.keep ?_, h.cap.keep ?_, h.peak.keep ?_⟩
    all_goals
      rw [Separate, Side.field, offsetNat h (by decide), offsetNat h (by decide)]
      simp only [Bits.toNat, BitVec.toNat_ofNat]
      omega
  · refine ⟨h.low, h.pos.keep ?_, h.top.put _, h.cap.keep ?_, h.peak.keep ?_⟩
    all_goals
      rw [Separate, Side.field, offsetNat h (by decide), offsetNat h (by decide)]
      simp only [Bits.toNat, BitVec.toNat_ofNat]
      omega

private theorem Fields.codeBump (h : Fields c m p s) (code : programImage.Loaded c m)
    (side : Side) (n : Word) :
    programImage.Loaded c (c.store m (side.field p) (s.bumpValue side n)) := by
  cases side
  · exact h.pos.loaded code _
  · exact h.top.loaded code _

private theorem Fields.disjoint (h : Fields c m p s) (apart : Apart p sp slots)
    (side : Side) (la : Nat) (left : sp.toNat - 8 * slots ≤ la) (right : la < sp.toNat + 8) :
    ¬ Region (side.field p) 4 la ∧ ¬ Region (p + 28#64) 4 la := by
  unfold Apart at apart
  cases side <;> simp only [Side.field, Region]
  all_goals
    rw [offsetNat h (by decide), offsetNat h (by decide)]
    simp only [Bits.toNat, BitVec.toNat_ofNat] at *
    omega

private theorem keepReturn (stack : Stack c m sp ret slots)
    (fields : Fields c m p s) (apart : Apart p sp slots)
    (outside : Outside c m m' (Region (p + 28#64) 4)) : Read c m' sp ret := by
  apply outside.read stack.ra
  intro i small
  exact (fields.disjoint apart .perm _ (by omega) (by omega)).2

end BumpMem

section Peak

variable {c : Context} {m : Contents} {a : IntRegs} {p sp ret : U64} {s : Header}

/-- The first CMOV in update_peak clamps a negative difference to zero. -/
private theorem chooseDiff (x y : Word) (f : Flags) :
    (if Insn.Cond.below.holds (Insn.compareFlags (Bits.zext 32 (Bits.zext 64 x)) y f)
     then Bits.zext 32 0#64
     else Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 x) - y))) = satSub x y := by
  rw [dwordWide, dwordWide, below_compare]
  simp only [decide_eq_true_eq]
  rfl

/-- The second CMOV saturates addition at the maximum word. -/
private theorem chooseUsed (s : Header) (f : Flags) :
    let x := Bits.zext 32 (Bits.zext 64 (satSub s.cap s.top))
    (if Insn.Cond.aboveOrEqual.holds (Insn.addFlags x s.pos (x + s.pos) f)
      then Bits.zext 32 (Bits.zext 64 (x + s.pos))
      else Bits.zext 32 0xffffffffffffffff#64) = s.used := by
  dsimp only
  rw [dwordWide, dwordWide, Insn.Cond.holds, carry_add]
  rw [← used_eq]
  by_cases carry : 2 ^ 32 ≤ (satSub s.cap s.top).toNat + s.pos.toNat
  · rw [decide_eq_true carry, if_pos carry]
    rfl
  · rw [decide_eq_false carry, if_neg carry]
    rfl

private theorem compareUsed (s : Header) (f : Flags) :
    Insn.Cond.belowOrEqual.holds
        (Insn.compareFlags (Bits.zext 32 (Bits.zext 64 s.used)) s.peak f) =
      decide (s.used.toNat ≤ s.peak.toNat) := by
  rw [dwordWide, belowOrEqual_compare]

private theorem peakRun (e : Entry c p sp ret s 1 a m) (rip : a.rip = 0x40f58b#64) :
    Exec c (PeakPost c a m p sp ret s) a m := by
  obtain ⟨_, tmp⟩ := e.stack.cells 1 (by decide) (by decide)
  have slot1 : slot sp 1 + 8#64 = sp := (slot_next sp 0).trans (slot_zero sp)
  have saved : a.gpr.get .rsp = slot sp 1 + 8#64 := e.rsp.trans slot1.symm
  let all := 0xffffffffffffffff#64
  have code := tmp.loaded e.code all
  have stack := e.stack.put (i := 1) (by decide) (by decide) all
  have frame := e.stack.store (i := 1) (x := all) (by decide) (by decide)
  have fields := e.fields.afterScratch e.apart frame
  have atField (off : U64) : addr a.gpr .rdi off = p + off := by rw [addr_base, e.arg]
  refine .load i40f58b e.code rip (atField _) e.fields.cap ?_
  refine .xorSelf32 i40f58e e.code rfl fun f => ?_
  refine .sumLoad .sub i40f590 e.code rfl (atField _) e.fields.top.toRead ?_
  refine .cmovValue (size := .b32) (satSub s.cap s.top) i40f593 e.code rfl ?_ ?_
  · exact chooseDiff s.cap s.top f
  refine .sumLoad .add i40f596 e.code rfl (atField _) e.fields.pos.toRead ?_
  refine .pushImm i40f599 e.code rfl saved tmp ?_
  refine .pop i40f59b code rfl rfl (tmp.put all).toRead ?_
  refine .cmovValue (size := .b32) s.used i40f59c code rfl ?_ ?_
  · exact chooseUsed s (Insn.compareFlags (Bits.zext 32 (Bits.zext 64 s.cap)) s.top f)
  refine .cmpLoad i40f59f code rfl (atField _) fields.peak.toRead ?_
  refine .branch (s.used.toNat ≤ s.peak.toNat) i40f5a2 code rfl (by decide)
    (compareUsed s _) ?_ ?_
  · intro le
    refine .ret i40f5a7 code rfl slot1 stack.ra stack.low ?_
    refine .done ⟨rfl, rfl, ?_, ?_, code, frame.weaken (fun _ h => .inl h)⟩
    · intro g absent
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      simp [sumResult, writeRegAt, Table.get_set, absent]
    · rwa [Header.update, if_pos le]
  · intro gt
    have write := fields.peak.loaded code s.used
    have changed : Outside c _ _ (Region (p + 28#64) 4) :=
      Outside.single (c := c) (m := c.store m (slot sp 1) all) (p := p + 28#64) (v := s.used)
    have ra := keepReturn stack fields e.apart changed
    refine .store i40f5a4 code rfl (atField _) fields.peak (dwordWide s.used) ?_
    refine .ret i40f5a7 write rfl slot1 ra stack.low ?_
    refine .done ⟨rfl, rfl, ?_, ?_, write,
      (frame.weaken fun _ h => .inl h).trans
        (changed.weaken fun _ h => .inr ⟨Nat.lt_of_not_ge gt, h⟩)⟩
    · intro g absent
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      simp [sumResult, writeRegAt, Table.get_set, absent]
    · rw [Header.update, if_neg gt]
      exact fields.putPeak _

theorem updatePeak (c : Context) (a : IntRegs) (m : Contents)
    (p sp ret : U64) (s : Header) :
    Triple c (PeakPre c a m p sp ret s) (PeakPost c a m p sp ret s) := by
  rintro _ _ ⟨rfl, rfl, rip, entry⟩
  exact peakRun entry rip

end Peak

section AllocCommon

private def Side.storePC : Side → U64
  | .perm => 0x40f4c4#64
  | .scratch => 0x40f5cd#64

private def Side.callPC : Side → U64
  | .perm => 0x40f4c7#64
  | .scratch => 0x40f5d0#64

private def Side.contPC : Side → U64
  | .perm => 0x40f4cc#64
  | .scratch => 0x40f5d5#64

private def Side.popPC : Side → U64
  | .perm => 0x40f4d3#64
  | .scratch => 0x40f5d8#64

private def Side.delta : Side → U64
  | .perm => 0xbf#64
  | .scratch => 0xffffffffffffffb6#64

private theorem Side.callEnc (side : Side) :
    Encoding programImage side.callPC side.contPC (.branch (.call .b64 side.delta))
      (match side with
       | .perm => [0xe8, 0xbf, 0, 0, 0]
       | .scratch => [0xe8, 0xb6, 0xff, 0xff, 0xff]) := by
  cases side
  · exact i40f4c7
  · exact i40f5d0

private theorem Side.target (side : Side) :
    side.contPC + side.delta = 0x40f58b#64 := by cases side <;> rfl

private theorem Side.popEnc (side : Side) :
    Encoding programImage side.popPC (side.popPC + 1#64)
      (.stack (.pop .b64 (.reg (.low .rbx)))) [0x5b] := by
  cases side
  · exact i40f4d3
  · exact i40f5d8

private theorem Side.retEnc (side : Side) :
    Encoding programImage (side.popPC + 1#64) (side.popPC + 2#64)
      (.branch (.ret .b64 0#16)) [0xc3] := by
  cases side
  · exact i40f4d4
  · exact i40f5d9

private def Side.returnOf (v : U64) : Side → U64
  | .perm => v <<< 32
  | .scratch => v

variable {c : Context} {a b : IntRegs} {m m' : Contents} {p sp ret : U64} {s : Header}
  {side : Side} {n : Word}

private def spill (c : Context) (a : IntRegs) (m : Contents) (sp : U64) :=
  c.store m (slot sp 1) (a.gpr.get .rbx)

private def tagged (c : Context) (a : IntRegs) (m : Contents) (sp : U64) :=
  c.store (spill c a m sp) (slot sp 2) 1#64

/-- Invariant at the allocator's first conditional branch. The temporary register
holding the error tag was popped. Its slot is available for the nested CALL. -/
private structure Ready (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64)
    (s : Header) (m' : Contents) : Prop where
  code : programImage.Loaded c m'
  fields : Fields c m' p s
  stack : Stack c m' sp ret 3
  saved : Read c m' (slot sp 1) (a.gpr.get .rbx)
  frame : Outside c m m' (Scratch sp 3)

private structure Prologue (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64)
    (s : Header) : Prop where
  rsp : a.gpr.get .rsp = slot sp 1 + 8#64
  first : ∃ x : U64, Cell c m (slot sp 1) x
  code : programImage.Loaded c (spill c a m sp)
  fields : Fields c (spill c a m sp) p s
  second : ∃ x : U64, Cell c (spill c a m sp) (slot sp 2) x
  ready : Ready c a m p sp ret s (tagged c a m sp)
  one : Read c (tagged c a m sp) (slot sp 2) 1#64

private theorem slot1 (sp : U64) : slot sp 1 + 8#64 = sp :=
  (slot_next sp 0).trans (slot_zero sp)

private theorem prepare (e : Entry c p sp ret s 3 a m) : Prologue c a m p sp ret s := by
  obtain ⟨old1, first⟩ := e.stack.cells 1 (by decide) (by decide)
  let x := a.gpr.get .rbx
  have st1 := e.stack.put (i := 1) (by decide) (by decide) x
  have frame1 := e.stack.store (i := 1) (x := x) (by decide) (by decide)
  have code1 := first.loaded e.code x
  obtain ⟨old2, second⟩ := st1.cells 2 (by decide) (by decide)
  have frame2 := st1.store (i := 2) (x := 1#64) (by decide) (by decide)
  have frame := frame1.trans frame2
  refine ⟨e.rsp.trans (slot1 sp).symm, ⟨old1, first⟩, code1,
    e.fields.afterScratch e.apart frame1, ⟨old2, second⟩, ?_, (second.put 1#64).toRead⟩
  exact ⟨second.loaded code1 _, e.fields.afterScratch e.apart frame,
    st1.put (i := 2) (by decide) (by decide) _,
    (first.put x).toRead.keep (st1.separate (by decide) (by decide) (by decide)), frame⟩

private abbrev temps : List Gpr := [.rsp, .rax, .rcx, .rsi, .rbx]

private theorem restore (rip : b.rip = side.popPC)
    (rsp : b.gpr.get .rsp = slot sp 1) (result : b.gpr.get .rax = s.result side n)
    (kept : Preserved a b temps)
    (code : programImage.Loaded c m') (saved : Read c m' (slot sp 1) (a.gpr.get .rbx))
    (ra : Read c m' sp ret) (low : ret.toNat < 2 ^ 47)
    (fields : Fields c m' p (s.allocated side n))
    (frame : Outside c m m' (AllocWrites side p sp s n)) :
    Exec c (AllocPost side c a m p sp ret s n) b m' := by
  refine .pop side.popEnc code rip rsp saved ?_
  refine .ret side.retEnc code rfl (slot1 sp) ra low ?_
  refine .done ⟨result, rfl, rfl, ?_, fields, code, frame⟩
  intro g absent
  by_cases rb : g = .rbx
  · subst g
    rfl
  have hold := kept g (by simp [temps] at *; simp_all)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
  simp [Table.get_set, absent, rb, hold]

private theorem failed (h : Ready c a m p sp ret s m') (fail : ¬s.fits n)
    (rip : b.rip = side.popPC) (rsp : b.gpr.get .rsp = slot sp 1)
    (tag : b.gpr.get .rax = 1#64) (kept : Preserved a b temps) :
    Exec c (AllocPost side c a m p sp ret s n) b m' := by
  refine restore rip rsp ?_ kept h.code h.saved h.stack.ra h.stack.low ?_
    (h.frame.weaken fun _ w => .inl w)
  · unfold Header.result
    rw [if_neg fail]
    exact tag
  · rw [Header.allocated, if_neg fail]
    exact h.fields

private theorem finish (rip : b.rip = side.contPC) (rsp : b.gpr.get .rsp = slot sp 1)
    (result : side.returnOf (b.gpr.get .rbx) = s.result side n)
    (kept : Preserved a b temps)
    (code : programImage.Loaded c m') (saved : Read c m' (slot sp 1) (a.gpr.get .rbx))
    (ra : Read c m' sp ret) (low : ret.toNat < 2 ^ 47)
    (fields : Fields c m' p (s.allocated side n))
    (frame : Outside c m m' (AllocWrites side p sp s n)) :
    Exec c (AllocPost side c a m p sp ret s n) b m' := by
  cases side
  · refine .shift64 .left i40f4cc code rip fun _ => ?_
    refine .mov i40f4d0 code rfl ?_
    refine restore rfl rsp result ?_ code saved ra low fields frame
    intro g absent
    have same := kept g absent
    simp [temps] at absent
    simp [writeRegAt, Table.get_set, absent, same]
  · refine .mov i40f5d5 code rip ?_
    refine restore rfl rsp result ?_ code saved ra low fields frame
    intro g absent
    have same := kept g absent
    simp [temps] at absent
    simp [writeRegAt, Table.get_set, absent, same]

end AllocCommon

section AllocSuccess

variable {c : Context} {a b : IntRegs} {m m' : Contents} {p sp ret : U64} {s : Header}
  {side : Side} {n : Word}

private theorem callPeak (fits : s.fits n) (apart : Apart p sp 3)
    (rip : b.rip = side.callPC) (rsp : b.gpr.get .rsp = slot sp 1) (arg : b.gpr.get .rdi = p)
    (result : side.returnOf (b.gpr.get .rbx) = s.result side n)
    (kept : Preserved a b temps)
    (code : programImage.Loaded c m') (saved : Read c m' (slot sp 1) (a.gpr.get .rbx))
    (stack : Stack c m' sp ret 3) (fields : Fields c m' p (s.bump side n))
    (frame : Outside c m m' (AllocWrites side p sp s n)) :
    Exec c (AllocPost side c a m p sp ret s n) b m' := by
  obtain ⟨_, room⟩ := stack.cells 2 (by decide) (by decide)
  have low : (side.contPC + side.delta).toNat < 2 ^ 47 := by rw [side.target]; decide
  have back : side.contPC.toNat < 2 ^ 47 := by cases side <;> decide
  have atCall : b.gpr.get .rsp = slot sp 2 + 8#64 := rsp.trans (slot_next sp 1).symm
  refine .call side.callEnc code rip atCall room low ?_
  let pushed : IntRegs := ⟨b.gpr.set .rsp (slot sp 2), side.contPC + side.delta, b.flags⟩
  have st := stack.put (i := 2) (by decide) (by decide) side.contPC
  have cell := room.put side.contPC
  have stored := stack.store (i := 2) (x := side.contPC) (by decide) (by decide)
  have entry : Entry c p (slot sp 2) side.contPC (s.bump side n) 1 pushed
      (c.store m' (slot sp 2) side.contPC) := by
    refine ⟨room.loaded code _, arg, rfl, fields.afterScratch apart stored,
      st.enter (i := 2) (by decide) cell.toRead back, ?_⟩
    rw [Apart, stack.slotNat (by decide)]
    unfold Apart at apart
    have := stack.room
    omega
  refine (peakRun entry side.target).bind ?_
  intro d mem post
  have safe (la : Nat) (left : sp.toNat - 8 ≤ la) (right : la < sp.toNat + 8) :
      ¬(Scratch (slot sp 2) 1 la ∨
        ((s.bump side n).peak.toNat < (s.bump side n).used.toNat ∧ Region (p + 28#64) 4 la)) := by
    have sep := (fields.disjoint apart side la (by omega) right).2
    rintro (stk | ⟨_, writing⟩)
    · rw [Scratch, stack.slotNat (by decide)] at stk
      have := stack.room
      omega
    · exact sep writing
  have callerSlot := saved.keep (u := side.contPC)
    (stack.separate (i := 1) (j := 2) (by decide) (by decide) (by decide))
  have old := post.frame.read callerSlot (by
    intro i small
    rw [stack.slotNat (by decide)]
    exact safe _ (by omega) (by have := stack.room; omega))
  have ra := post.frame.read st.ra (fun i small => safe _ (by omega) (by omega))
  have output : side.returnOf (d.gpr.get .rbx) = s.result side n := by
    rw [post.kept .rbx (by simp)]
    exact result
  have retained : Preserved a d temps := by
    intro g absent
    have before := kept g absent
    simp [temps] at absent
    rw [post.kept g (by simp [absent])]
    simp [pushed, Table.get_set, absent, before]
  refine finish post.rip (post.rsp.trans (slot_next sp 1)) output retained post.code old ra
    stack.low ?_ ?_
  · rw [Header.allocated, if_pos fits]
    exact post.fields
  · refine (frame.trans (stored.weaken fun _ w => .inl w)).trans (post.frame.weaken ?_)
    intro la writes
    rcases writes with stk | ⟨_, peak⟩
    · left
      rw [Scratch, stack.slotNat (by decide)] at stk
      unfold Scratch
      omega
    · exact .inr ⟨fits, .inr peak⟩

private theorem allocate (h : Ready c a m p sp ret s m') (fits : s.fits n) (apart : Apart p sp 3)
    (rip : b.rip = side.storePC) (rsp : b.gpr.get .rsp = slot sp 1) (arg : b.gpr.get .rdi = p)
    (result : side.returnOf (b.gpr.get .rbx) = s.result side n)
    (amount : Bits.zext 32 (b.gpr.get .rcx) = s.bumpValue side n)
    (kept : Preserved a b temps) :
    Exec c (AllocPost side c a m p sp ret s n) b m' := by
  let new := c.store m' (side.field p) (s.bumpValue side n)
  have written : Outside c m' new (Region (side.field p) 4) :=
    Outside.single (v := s.bumpValue side n)
  have stack := h.stack.keep written (fun la left right =>
    (h.fields.disjoint apart side la left right).1)
  have saved := written.read h.saved (by
    intro i small
    rw [h.stack.slotNat (by decide)]
    have := h.stack.room
    exact (h.fields.disjoint apart side _ (by omega) (by omega)).1)
  have frame : Outside c m new (AllocWrites side p sp s n) :=
    (h.frame.weaken fun _ w => .inl w).trans
      (written.weaken fun _ w => .inr ⟨fits, .inl w⟩)
  have continuation : Exec c (AllocPost side c a m p sp ret s n) { b with rip := side.callPC } new :=
    callPeak fits apart rfl rsp arg result kept (h.fields.codeBump h.code side n)
      saved stack (h.fields.bump side n) frame
  cases side
  · exact .store i40f4c4 h.code rip (by rw [addr_base, arg]) h.fields.pos amount continuation
  · exact .store i40f5cd h.code rip (by rw [addr_base, arg]) h.fields.top amount continuation

end AllocSuccess

section Alloc

private def checked (fails : Prop) [Decidable fails] (v : Word) : U64 :=
  if fails then 1#64 else Bits.zext 64 v <<< 32

private theorem checkedTag {fails : Prop} [Decidable fails] {v : Word} {f : Flags}
    (zf : f.zf = (Bits.zext 8 (checked fails v) == 0#8)) :
    Insn.Cond.notEqual.holds f = decide fails := by
  rw [Insn.Cond.holds, zf]
  by_cases h : fails
  · rw [checked, if_pos h, decide_eq_true h]
    rfl
  · rw [checked, if_neg h, tagZero, decide_eq_false h]
    rfl

private theorem checkedValue {fails : Prop} [Decidable fails] (fits : ¬fails) (v : Word) :
    Bits.zext 32 (checked fails v >>> 32) = v := by
  rw [checked, if_neg fits, unpack, dwordWide]

private theorem permChoice (x : U64) (pos n : Word) (arg : Bits.zext 32 x = n) (f : Flags) :
    let prev := Bits.zext 32 (Bits.zext 64 pos)
    let amount := Bits.zext 32 x
    let off := Bits.zext 32 (Bits.zext 64 pos + (x <<< 0) + 0#64)
    (if Insn.Cond.below.holds (Insn.addFlags amount prev (amount + prev) f)
      then 1#64 else (Bits.zext 64 off <<< 32)) =
      checked (2 ^ 32 ≤ n.toNat + pos.toNat) (pos + n) := by
  dsimp only
  rw [dwordWide, arg, Insn.Cond.holds, carry_add, BitVec.shiftLeft_zero, BitVec.add_zero]
  simp only [decide_eq_true_eq]
  have low : Bits.zext 32 (Bits.zext 64 pos + x) = pos + n := by
    rw [Bits.zext, BitVec.setWidth_add _ _ (by decide)]
    change Bits.zext 32 (Bits.zext 64 pos) + Bits.zext 32 x = pos + n
    rw [dwordWide, arg]
  rw [low]
  rfl

private theorem scratchChoice (x : U64) (top n : Word) (arg : Bits.zext 32 x = n) (f : Flags) :
    let prev := Bits.zext 32 (Bits.zext 64 top)
    let dest := Bits.zext 32 (Bits.zext 64 prev)
    let amount := Bits.zext 32 x
    (if Insn.Cond.below.holds (Insn.compareFlags prev amount f)
      then 1#64 else (Bits.zext 64 (dest - amount) <<< 32)) =
      checked (top.toNat < n.toNat) (top - n) := by
  dsimp only
  rw [dwordWide, dwordWide, arg, below_compare]
  simp only [decide_eq_true_eq]
  rfl

/-- Permanent allocation executes the carry check and then the top check. In the fitting
case the previous position survives the nested call in RBX. -/
theorem allocPerm (c : Context) (a : IntRegs) (m : Contents)
    (p sp ret : U64) (s : Header) (n : Word) :
    Triple c (AllocPre .perm c a m p sp ret s n) (AllocPost .perm c a m p sp ret s n) := by
  intro b mem pre
  obtain ⟨before, memory, rip, e, arg⟩ := pre
  subst b mem
  have h := prepare e
  obtain ⟨_, room1⟩ := h.first
  obtain ⟨_, room2⟩ := h.second
  have atField (off : U64) : addr a.gpr .rdi off = p + off := by rw [addr_base, e.arg]
  let fail := 2 ^ 32 ≤ n.toNat + s.pos.toNat
  let value := checked fail (s.pos + n)
  refine .push i40f4a3 e.code rip h.rsp room1 ?_
  refine .load i40f4a4 h.code rfl (atField _) h.fields.pos.toRead ?_
  refine .lea i40f4a7 h.code rfl ?_
  refine .shift64 .left i40f4aa h.code rfl fun f => ?_
  refine .sum .add i40f4ae h.code rfl ?_
  refine .pushImm i40f4b0 h.code rfl (slot_next sp 1).symm room2 ?_
  refine .pop i40f4b2 h.ready.code rfl rfl h.one ?_
  refine .cmovValue (size := .b64) value i40f4b3 h.ready.code rfl ?_ ?_
  · exact permChoice _ s.pos n arg f
  refine .testSelf i40f4b7 h.ready.code rfl fun flags zf => ?_
  refine .branch fail i40f4b9 h.ready.code rfl (by decide)
    (checkedTag (fails := fail) (v := s.pos + n) (f := flags) zf) ?_ ?_
  · intro carry
    have no : ¬s.fits n := fun fit => (Nat.not_le_of_lt ((fits_perm s n).mp fit).1) carry
    refine failed h.ready no rfl (slot_next sp 1) rfl ?_
    intro g absent
    simp [temps] at absent
    simp [writeRegAt, sumResult, Table.get_set, absent]
  · intro ok
    have untagged := checkedValue (fails := fail) ok (s.pos + n)
    refine .shift64 .right i40f4bb h.ready.code rfl fun f => ?_
    refine .cmpMem i40f4bf h.ready.code rfl (atField _) h.ready.fields.top.toRead ?_
    have check : Insn.Cond.below.holds
        (Insn.compareFlags s.top (Bits.zext 32 (value >>> 32)) f) =
        decide (s.top.toNat < (s.pos + n).toNat) := by
      rw [below_compare, show Bits.zext 32 (value >>> 32) = _ from untagged]
    refine .branch (s.top.toNat < (s.pos + n).toNat) i40f4c2 h.ready.code rfl
      (by decide) check ?_ ?_
    · intro clash
      have no : ¬s.fits n := fun fit => (Nat.not_lt_of_le ((fits_perm s n).mp fit).2) clash
      refine failed h.ready no rfl (slot_next sp 1) rfl ?_
      intro g absent
      simp [temps] at absent
      simp [writeRegAt, sumResult, Table.get_set, absent]
    · intro clear
      have fits : s.fits n :=
        (fits_perm s n).mpr ⟨Nat.lt_of_not_ge ok, Nat.le_of_not_gt clear⟩
      refine allocate h.ready fits e.apart rfl (slot_next sp 1) e.arg ?_ untagged ?_
      · rw [Header.result, if_pos fits]
        rfl
      · intro g absent
        simp [temps] at absent
        simp [writeRegAt, sumResult, Table.get_set, absent]

/-- Scratch allocation returns the new top. The first failure exit catches underflow
and the second catches overlap with permanent storage. -/
theorem allocScratch (c : Context) (a : IntRegs) (m : Contents)
    (p sp ret : U64) (s : Header) (n : Word) :
    Triple c (AllocPre .scratch c a m p sp ret s n) (AllocPost .scratch c a m p sp ret s n) := by
  intro b mem pre
  obtain ⟨before, memory, rip, e, arg⟩ := pre
  subst b mem
  have h := prepare e
  obtain ⟨_, room1⟩ := h.first
  obtain ⟨_, room2⟩ := h.second
  have atField (off : U64) : addr a.gpr .rdi off = p + off := by rw [addr_base, e.arg]
  let fail := s.top.toNat < n.toNat
  let value := checked fail (s.top - n)
  refine .push i40f5a8 e.code rip h.rsp room1 ?_
  refine .load i40f5a9 h.code rfl (atField _) h.fields.top.toRead ?_
  refine .mov i40f5ac h.code rfl ?_
  refine .sum .sub i40f5ae h.code rfl ?_
  refine .shift64 .left i40f5b0 h.code rfl fun f => ?_
  refine .cmp i40f5b4 h.code rfl ?_
  refine .pushImm i40f5b6 h.code rfl (slot_next sp 1).symm room2 ?_
  refine .pop i40f5b8 h.ready.code rfl rfl h.one ?_
  refine .cmovValue (size := .b64) value i40f5b9 h.ready.code rfl ?_ ?_
  · exact scratchChoice _ s.top n arg f
  refine .testSelf i40f5bd h.ready.code rfl fun flags zf => ?_
  refine .branch fail i40f5bf h.ready.code rfl (by decide)
    (checkedTag (fails := fail) (v := s.top - n) (f := flags) zf) ?_ ?_
  · intro borrow
    have no : ¬s.fits n := fun fit => (Nat.not_lt_of_le ((fits_scratch s n).mp fit).1) borrow
    refine failed h.ready no rfl (slot_next sp 1) rfl ?_
    intro g absent
    simp [temps] at absent
    simp [writeRegAt, sumResult, Table.get_set, absent]
  · intro ok
    have untagged := checkedValue (fails := fail) ok (s.top - n)
    refine .mov i40f5c1 h.ready.code rfl ?_
    refine .shift64 .right i40f5c4 h.ready.code rfl fun f => ?_
    refine .cmpMem i40f5c8 h.ready.code rfl (atField _) h.ready.fields.pos.toRead ?_
    have check : Insn.Cond.above.holds
        (Insn.compareFlags s.pos (Bits.zext 32 (value >>> 32)) f) =
        decide ((s.top - n).toNat < s.pos.toNat) := by
      rw [above_compare, show Bits.zext 32 (value >>> 32) = _ from untagged]
    refine .branch ((s.top - n).toNat < s.pos.toNat) i40f5cb h.ready.code rfl
      (by decide) check ?_ ?_
    · intro clash
      have no : ¬s.fits n := fun fit => (Nat.not_lt_of_le ((fits_scratch s n).mp fit).2) clash
      refine failed h.ready no rfl (slot_next sp 1) rfl ?_
      intro g absent
      simp [temps] at absent
      simp [writeRegAt, sumResult, Table.get_set, absent]
    · intro clear
      have fits : s.fits n :=
        (fits_scratch s n).mpr ⟨Nat.le_of_not_gt ok, Nat.le_of_not_gt clear⟩
      refine allocate h.ready fits e.apart rfl (slot_next sp 1) e.arg ?_ untagged ?_
      · rw [Header.result, if_pos fits]
        change value = Bits.zext 64 (s.top - n) <<< 32
        rw [show value = checked fail _ from rfl, checked, if_neg ok]
      · intro g absent
        simp [temps] at absent
        simp [writeRegAt, sumResult, Table.get_set, absent]

end Alloc

section ReadMut

variable {c : Context} {a b : IntRegs} {m m' : Contents} {out p sp ret data len : U64}
    {off : Word}

private abbrev readTemps : List Gpr := [.rsp, .rax, .rcx, .rdx, .rdi]

private theorem rdOffset {q : U64} (low : q.toNat + 16 ≤ 2 ^ 47) {d : U64}
    (small : d.toNat ≤ 8) : (q + d).toNat = q.toNat + d.toNat := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem ReadMutLayout.regions (h : ReadMutLayout out p sp) {la : Nat}
    (writes : ReadMutWrites out sp len off la) : Scratch sp 1 la ∨ Region out 16 la := by
  rcases writes with stk | tag | payload
  · exact .inl stk
  · right
    rw [Region, tag]
    omega
  · right
    unfold Region
    split at payload
    · rw [Region, rdOffset h.outLow (by decide)] at payload
      simp only [Bits.toNat, BitVec.toNat_ofNat] at *
      omega
    · omega

private theorem ReadMutLayout.keepDesc (h : ReadMutLayout out p sp)
    (frame : Outside c m m' (ReadMutWrites out sp len off))
    (ptr : Read c m p data) (length : Read c m (p + 8#64) len) :
    Read c m' p data ∧ Read c m' (p + 8#64) len := by
  have sep := h.different
  have disjoint := h.descStack
  unfold Separate at sep
  refine ⟨frame.read ptr ?_, frame.read length ?_⟩
  · intro i small writes
    have w := h.regions writes
    unfold Scratch Region at w
    omega
  · intro i small writes
    have w := h.regions writes
    rw [rdOffset h.descLow (by decide)] at w
    unfold Scratch Region at w
    simp only [Bits.toNat, BitVec.toNat_ofNat] at *
    omega

private theorem readPushed (e : ReadMutPre c a m out p sp ret data len off a m)
    {old : U64} (tmp : Cell c m (slot sp 1) old) :
    let mem := c.store m (slot sp 1) 1#64
    ReadMutPre c a mem out p sp ret data len off a mem := by
  have frame := e.stack.store (i := 1) (x := 1#64) (by decide) (by decide)
  have safe : Outside c m (c.store m (slot sp 1) 1#64) (ReadMutWrites out sp len off) :=
    frame.weaken fun _ h => .inl h
  obtain ⟨ptr, length⟩ := e.layout.keepDesc safe e.ptr e.length
  refine ⟨rfl, rfl, tmp.loaded e.code _, e.rip, e.rdi, e.rsi, e.rdx, e.rsp, e.layout,
    e.stack.put (i := 1) (by decide) (by decide) _, ptr, length, ?_, ?_, ?_⟩
  · obtain ⟨_, h⟩ := e.tag
    exact h.refresh _
  · obtain ⟨_, h⟩ := e.error
    exact h.refresh _
  · obtain ⟨_, h⟩ := e.result
    exact h.refresh _

private theorem readDone (e : ReadMutPre c a m out p sp ret data len off a m)
    (code : programImage.Loaded c m') (rip : b.rip = 0x40d829#64)
    (rsp : b.gpr.get .rsp = sp) (rax : b.gpr.get .rax = out)
    (kept : Preserved a b readTemps)
    (frame : Outside c m m' (ReadMutWrites out sp len off))
    (tag : Bits.zext 8 (b.gpr.get .rcx) = if readFits len off then 0#8 else 1#8)
    (payload : if readFits len off then Cell c m' (out + 8#64) (readPtr data off)
      else Cell c m' (out + 1#64) 0#8) :
    Exec c (ReadMutPost c a m out p sp ret data len off) b m' := by
  let flag := Bits.zext 8 (b.gpr.get .rcx)
  obtain ⟨_, old⟩ := e.tag
  obtain ⟨_, room⟩ := old.refresh m'
  have finish : Outside c m (c.store m' out flag) (ReadMutWrites out sp len off) :=
    frame.trans (.store fun i small => .inr (.inl (by omega)))
  have ra := finish.read e.stack.ra (by
    intro i small writes
    have w := e.layout.regions writes
    have d := e.layout.outStack
    unfold Scratch Region at w
    have := e.stack.room
    omega)
  obtain ⟨ptr, length⟩ := e.layout.keepDesc finish e.ptr e.length
  refine .store i40d829 code rip (by rw [addr_base, rax, BitVec.add_zero]) room
    (v := flag) rfl ?_
  refine .ret i40d82b (room.loaded code flag) rfl rsp ra e.stack.low ?_
  refine .done ⟨rfl, rfl, rax, ?_, room.loaded code flag, finish, ptr, length, ?_⟩
  · intro g absent
    have same := kept g absent
    simp at absent
    simp [Table.get_set, absent, same]
  · change flag = _ at tag
    rw [tag]
    split at payload <;> simp only [*]
    · refine ⟨room.put _, payload.keep ?_⟩
      rw [Separate, rdOffset e.layout.outLow (by decide), show Size.b8.bits = 8 from rfl]
      simp only [Bits.toNat, BitVec.toNat_ofNat]
      omega
    · refine ⟨room.put _, payload.keep ?_⟩
      rw [Separate, rdOffset e.layout.outLow (by decide), show Size.b8.bits = 8 from rfl]
      simp only [Bits.toNat, BitVec.toNat_ofNat]
      omega

private theorem lowByte (v : U64) (x : Byte) : Bits.zext 8 (regValue v x) = x := by
  change Bits.zext 8 (Bits.splice v 0 x) = x
  simp [Bits.splice, Bits.slice, Bits.zext, BitVec.setWidth_xor, ← BitVec.xor_assoc]

private theorem readError (e : ReadMutPre c a m out p sp ret data len off a m)
    (ready : ReadMutPre c a m' out p sp ret data len off a m')
    (frame : Outside c m m' (ReadMutWrites out sp len off)) (bad : ¬readFits len off)
    (rip : b.rip = 0x40d823#64) (rsp : b.gpr.get .rsp = sp) (rax : b.gpr.get .rax = out)
    (kept : Preserved a b readTemps) :
    Exec c (ReadMutPost c a m out p sp ret data len off) b m' := by
  obtain ⟨_, room⟩ := ready.error
  have code := room.loaded ready.code 0#8
  refine .storeImm i40d823 ready.code rip (by rw [addr_base, rax]) room ?_
  refine .movImm i40d827 code rfl ?_
  refine readDone e code rfl rsp rax ?_ ?_ ?_ ?_
  · intro g absent
    have same := kept g absent
    simp [readTemps] at absent
    simp [writeRegAt, Table.get_set, absent, same]
  · refine frame.trans (.store fun i small => .inr (.inr ?_))
    change i < 1 at small
    rw [if_neg bad, rdOffset e.layout.outLow (by decide)]
    simp only [Bits.toNat, BitVec.toNat_ofNat]
    omega
  · rw [if_neg bad]
    exact lowByte _ _
  · rw [if_neg bad]
    exact room.put _

private theorem pickEnd (n : Nat) (value : U64) :
    (if n < 2 ^ 32 - 20 then value else 1#64) =
      (if 2 ^ 32 ≤ n + 20 then 1#64 else value) := by
  by_cases fits : n < 2 ^ 32 - 20
  · rw [if_pos fits, if_neg (show ¬2 ^ 32 ≤ n + 20 by omega)]
  · rw [if_neg fits, if_pos (show 2 ^ 32 ≤ n + 20 by omega)]

private theorem readChoice (x : U64) (off : Word) (arg : Bits.zext 32 x = off) (f : Flags) :
    (if Insn.Cond.below.holds (Insn.compareFlags (Bits.zext 32 x) 0xffffffec#32 f)
      then Bits.zext 64 (Bits.zext 32 (x + 0#64 + 20#64)) <<< 32 else 1#64) =
      checked (2 ^ 32 ≤ off.toNat + 20) (off + 20#32) := by
  rw [arg, below_compare, BitVec.add_zero]
  simp only [decide_eq_true_eq]
  have low : Bits.zext 32 (x + 20#64) = off + 20#32 := by
    rw [Bits.zext, BitVec.setWidth_add _ _ (by decide)]
    exact congrArg (· + 20#32) arg
  rw [low, checked]
  have constant : Bits.toNat 0xffffffec#32 = 2 ^ 32 - 20 := by decide
  rw [constant]
  exact pickEnd _ _

private theorem readTag (off : Word) (f : Flags) :
    Insn.Cond.notEqual.holds
      (Insn.compareFlags (Bits.zext 8 (checked (2 ^ 32 ≤ off.toNat + 20) (off + 20#32))) 1#8 f) =
      decide (off.toNat + 20 < 2 ^ 32) := by
  rw [notEqual_compare, checked]
  split
  · rw [decide_eq_false (show ¬off.toNat + 20 < 2 ^ 32 by omega)]
    rfl
  · rw [tagZero, decide_eq_true (show off.toNat + 20 < 2 ^ 32 by omega)]
    rfl

private theorem wideNat (v : Word) : Bits.toNat (Bits.zext 64 v) = v.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

private theorem addressOfWord (x : U64) (arg : x = Bits.zext 64 off) (data : U64) :
    (x <<< 2) + data = readPtr data off := by
  rw [arg, readPtr, BitVec.add_comm]
  apply congrArg
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Bits.zext,
    BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat]
  unfold Bits.toNat
  rw [Nat.mul_comm]

private theorem readSuccess (e : ReadMutPre c a m out p sp ret data len off a m)
    (ready : ReadMutPre c a m' out p sp ret data len off a m')
    (frame : Outside c m m' (ReadMutWrites out sp len off)) (fits : readFits len off)
    (rip : b.rip = 0x40d83d#64) (rsp : b.gpr.get .rsp = sp) (rax : b.gpr.get .rax = out)
    (rcx : b.gpr.get .rcx = Bits.zext 64 (off + 20#32))
    (rdx : b.gpr.get .rdx = Bits.zext 64 off) (kept : Preserved a b readTemps) :
    Exec c (ReadMutPost c a m out p sp ret data len off) b m' := by
  have length (f : Flags) : Insn.Cond.notEqual.holds
      (Insn.compareFlags (Bits.zext 32 (Bits.zext 64
        (Bits.zext 32 (b.gpr.get .rcx) - Bits.zext 32 (b.gpr.get .rdx)))) 20#32 f) =
        decide False := by
    rw [rcx, rdx, dwordWide, dwordWide, dwordWide, BitVec.add_comm,
      BitVec.add_sub_cancel, notEqual_compare]
    rfl
  have arg : b.gpr.get .rsi = p := (kept .rsi (by simp [readTemps])).trans e.rsi
  obtain ⟨_, room⟩ := ready.result
  have code := room.loaded ready.code (readPtr data off)
  refine .sum .sub i40d83d ready.code rip ?_
  refine .cmpImm i40d83f ready.code rfl ?_
  refine .branch False i40d842 ready.code rfl (by decide) (length _) False.elim fun _ => ?_
  refine .shift64 .left i40d844 ready.code rfl fun _ => ?_
  have base : addr b.gpr .rsi 0#64 = p := by rw [addr_base, arg, BitVec.add_zero]
  refine .sumLoad .add i40d848 ready.code rfl base ready.ptr ?_
  have target : addr b.gpr .rax 8#64 = out + 8#64 := by rw [addr_base, rax]
  refine .store i40d84b ready.code rfl target room (addressOfWord _ rdx data) ?_
  refine .xorSelf32 i40d84f code rfl fun _ => ?_
  refine .jmp i40d851 code rfl (by decide) ?_
  refine readDone e code rfl rsp rax ?_ ?_ ?_ ?_
  · intro g absent
    have same := kept g absent
    simp [readTemps] at absent
    simp [writeRegAt, sumResult, Table.get_set, absent, same]
  · exact frame.trans (Outside.single.weaken fun _ w => .inr (.inr (by
      rw [if_pos fits]; exact w)))
  · rw [if_pos fits]
    rfl
  · rw [if_pos fits]
    exact room.put _

private theorem readEnd (small : off.toNat + 20 < 2 ^ 32) :
    (Bits.zext 64 (off + 20#32)).toNat = off.toNat + 20 := by
  rw [wideNat]
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem fullRead (gprs : Table Gpr U64) (g : Gpr) :
    readRegAt gprs .b64 g = gprs.get g := by
  change Bits.zext 64 (gprs.get g) = _
  simp [Bits.zext]

/-- Test the full 64-bit slice length. Only flags and RIP change on this path. -/
private theorem readLimitStep {Q : Post} (code : programImage.Loaded c m')
    (rip : b.rip = 0x40d837#64) (arg : b.gpr.get .rsi = p)
    (length : Read c m' (p + 8#64) len)
    (tooShort : ∀ f, len.toNat < (b.gpr.get .rcx).toNat →
      Exec c Q ⟨b.gpr, 0x40d823#64, f⟩ m')
    (longEnough : ∀ f, ¬len.toNat < (b.gpr.get .rcx).toNat →
      Exec c Q ⟨b.gpr, 0x40d83d#64, f⟩ m') :
    Exec c Q b m' := by
  have address : addr b.gpr .rsi 8#64 = p + 8#64 := by rw [addr_base, arg]
  refine .cmpLoad i40d837 code rip address length ?_
  refine .branch (len.toNat < (readRegAt b.gpr .b64 .rcx).toNat)
    i40d83b code rfl (by decide) (above_compare _ _ _) ?_ ?_
  · intro lt
    rw [fullRead] at lt
    rw [show 0x40d83d#64 + 0xffffffffffffffe6#64 = 0x40d823#64 by decide]
    exact tooShort _ lt
  · intro le
    rw [fullRead] at le
    exact longEnough _ le

private theorem readLimit (e : ReadMutPre c a m out p sp ret data len off a m)
    (ready : ReadMutPre c a m' out p sp ret data len off a m')
    (frame : Outside c m m' (ReadMutWrites out sp len off)) (small : off.toNat + 20 < 2 ^ 32)
    (rip : b.rip = 0x40d837#64) (rsp : b.gpr.get .rsp = sp) (rax : b.gpr.get .rax = out)
    (rcx : b.gpr.get .rcx = Bits.zext 64 (off + 20#32))
    (rdx : b.gpr.get .rdx = Bits.zext 64 off) (kept : Preserved a b readTemps) :
    Exec c (ReadMutPost c a m out p sp ret data len off) b m' := by
  have last : (b.gpr.get .rcx).toNat = off.toNat + 20 := by rw [rcx, readEnd small]
  have arg : b.gpr.get .rsi = p := (kept .rsi (by simp [readTemps])).trans e.rsi
  refine readLimitStep ready.code rip arg ready.length ?_ ?_
  · intro f gt
    rw [last] at gt
    exact readError e ready frame (fun fit => (Nat.not_le_of_lt gt) fit.2) rfl rsp rax kept
  · intro f le
    rw [last] at le
    exact readSuccess e ready frame ⟨small, Nat.le_of_not_gt le⟩ rfl rsp rax rcx rdx kept

private theorem readBounds (e : ReadMutPre c a m out p sp ret data len off a m)
    (ready : ReadMutPre c a m' out p sp ret data len off a m')
    (frame : Outside c m m' (ReadMutWrites out sp len off)) (small : off.toNat + 20 < 2 ^ 32)
    (rip : b.rip = 0x40d832#64) (rsp : b.gpr.get .rsp = sp) (rax : b.gpr.get .rax = out)
    (rcx : b.gpr.get .rcx = Bits.zext 64 (off + 20#32))
    (rdx : b.gpr.get .rdx = Bits.zext 64 off) (kept : Preserved a b readTemps) :
    Exec c (ReadMutPost c a m out p sp ret data len off) b m' := by
  have last : (b.gpr.get .rcx).toNat = off.toNat + 20 := by rw [rcx, readEnd small]
  have first : (b.gpr.get .rdx).toNat = off.toNat := by rw [rdx, wideNat]
  have ordered (f : Flags) : Insn.Cond.below.holds
      (Insn.compareFlags (readRegAt b.gpr .b64 .rcx) (readRegAt b.gpr .b64 .rdx) f) =
      decide False := by
    rw [fullRead, fullRead, below_compare, last, first, decide_eq_false (by omega)]
    rfl
  refine .cmp i40d832 ready.code rip ?_
  refine .branch False i40d835 ready.code rfl (by decide) (ordered _) False.elim fun _ => ?_
  exact readLimit e ready frame small rfl rsp rax rcx rdx kept

/-- Return a checked pointer to 20 consecutive words in the slice. This instruction sequence
constructs the result but does not access the elements themselves. The pointer expression
uses the model's 64-bit address arithmetic. -/
theorem readMut20 (c : Context) (a : IntRegs) (m : Contents)
    (out p sp ret data len : U64) (off : Word) :
    Triple c (ReadMutPre c a m out p sp ret data len off)
      (ReadMutPost c a m out p sp ret data len off) := by
  intro b mem e
  have before := e.before
  have memory := e.mem
  subst b mem
  obtain ⟨_, tmp⟩ := e.stack.cells 1 (by decide) (by decide)
  have ready := readPushed e tmp
  have frame : Outside c m (c.store m (slot sp 1) 1#64) (ReadMutWrites out sp len off) :=
    (e.stack.store (i := 1) (x := 1#64) (by decide) (by decide)).weaken fun _ w => .inl w
  let value := checked (2 ^ 32 ≤ off.toNat + 20) (off + 20#32)
  refine .mov i40d80a e.code e.rip ?_
  refine .lea i40d80d e.code rfl ?_
  refine .shift64 .left i40d810 e.code rfl fun f => ?_
  refine .cmpImm i40d814 e.code rfl ?_
  refine .pushImm i40d817 e.code rfl (e.rsp.trans (slot1 sp).symm) tmp ?_
  refine .pop i40d819 ready.code rfl rfl (tmp.put 1#64).toRead ?_
  refine .cmovValue (size := .b64) value i40d81a ready.code rfl ?_ ?_
  · exact readChoice _ _ e.rdx f
  refine .cmpImm i40d81e ready.code rfl ?_
  refine .branch (off.toNat + 20 < 2 ^ 32) i40d821 ready.code rfl (by decide) (readTag off _) ?_ ?_
  · intro small
    refine .shift64 .right i40d82c ready.code rfl fun _ => ?_
    refine .mov i40d830 ready.code rfl ?_
    refine readBounds e ready frame small rfl (slot1 sp) e.rdi ?_ ?_ ?_
    · change value >>> 32 = _
      unfold value checked
      rw [if_neg (Nat.not_le_of_lt small), unpack]
    · exact congrArg (Bits.zext 64) e.rdx
    · intro g absent
      simp [readTemps] at absent
      simp [writeRegAt, Table.get_set, absent]
  · intro overflow
    refine readError e ready frame (fun fit => overflow fit.1) rfl (slot1 sp) e.rdi ?_
    intro g absent
    simp [readTemps] at absent
    simp [writeRegAt, Table.get_set, absent]

end ReadMut

theorem correct : Correct := ⟨updatePeak, allocPerm, allocScratch, readMut20⟩

end X86Verify.BumpArena
