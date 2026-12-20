import X86Verify.Proofs.FlatStack.Code
import X86Verify.Proofs.FlatStack.Memory
import X86Verify.Proofs.FlatStack.Values

/-! Push exits before either store on all three failure paths. A successful call writes
the selected element first and increments the depth second. -/
namespace X86Verify.FlatStack
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option pp.maxSteps 500
set_option pp.deepTerms false

variable {c : Context} {a b : IntRegs} {m : Contents} {t : Layout} {s : State} {v : Word}

/-- Both capacity exhaustion and checked-add overflow return the original AL tag. -/
private theorem pushReject (e : Entry true c t s a m) (bad : ¬s.room)
    (pc : b.rip = 0x42422d#64) (rsp : b.gpr.get .rsp = t.sp)
    (result : b.gpr.get .rax = Bits.splice (a.gpr.get .rax) 0 0x15#8)
    (kept : ∀ g, g ∉ [.rsp, .rax, .rcx, .r8, .r9] → b.gpr.get g = a.gpr.get g) :
    Exec c (PushPost c a m t s v) b m := by
  have no : ¬s.canPush t := fun ok => bad ok.1
  refine .ret i42422d e.code pc rsp e.view.ra e.valid.retLow ?_
  refine .done ⟨?_, ?_, by rw [PushMemory, if_neg no], rfl, rfl, ?_, e.code,
    by rw [State.pushed, if_neg no]; exact e.view, Outside.refl⟩
  · change Bits.zext 8 (b.gpr.get .rax) = _
    rw [result, State.pushResult, if_neg bad]
    exact lowByte (a.gpr.get .rax) 0x15#8
  · rw [State.pushRegister, if_neg bad]
    exact result
  · intro g absent
    have same := kept g absent
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
    simp [Table.get_set, absent, same]

/-- The caller's arguments needed by the successful store stay live across the checks. -/
private structure PushLive (t : Layout) (s : State) (a b : IntRegs) : Prop where
  rsp : b.gpr.get .rsp = t.sp
  depth : b.gpr.get .rcx = Bits.zext 64 s.depth
  tag : b.gpr.get .rax = Bits.splice (a.gpr.get .rax) 0 0x15#8
  kept : ∀ g, g ∉ [.rsp, .rax, .rcx, .r8, .r9] → b.gpr.get g = a.gpr.get g

private theorem pushStore (e : Entry true c t s a m) (input : Bits.zext 32 (a.gpr.get .rdx) = v)
    (ok : s.canPush t) (pc : b.rip = 0x42421f#64) (live : PushLive t s a b)
    (idx : b.gpr.get .r8 = Bits.ofNat 64 s.pushIndex) :
    Exec c (PushPost c a m t s v) b m := by
  have self := (live.kept .rdi (by decide)).trans e.self
  have arena := (live.kept .rsi (by decide)).trans e.arena
  have depth : addr b.gpr .rdi 8#64 = t.depthPtr := by rw [addr_base, self]; rfl
  have value : Bits.zext 32 (b.gpr.get .rdx) = v := by rw [live.kept .rdx (by decide), input]
  have inc : Bits.zext 32 (b.gpr.get .rcx) + 1#32 = (s.pushed t v).depth := by
    rw [live.depth, narrow, pushedDepth _ _ _ ok]
  have cell : Cell c m (t.elem s.pushIndex) (s.words s.pushIndex) := e.view.data _ ok.2
  have code1 := cell.loaded e.code v
  have view1 := e.view.putElement e.valid ok.2 v
  have code2 := view1.depth.loaded code1 (s.pushed t v).depth
  have view2 := view1.putDepth e.valid (s.pushed t v).depth
  refine .load i42421f e.code pc (baseAddr arena) e.view.buf ?_
  refine .store i424222 e.code rfl ?_ cell value ?_
  · refine elemAddr t s.pushIndex ?_ ?_
    · rfl
    · exact idx
  refine unaryValue (s.pushed t v).depth i424226 code1 rfl inc fun _ => ?_
  refine .store i424228 code1 rfl depth view1.depth (narrow (s.pushed t v).depth) ?_
  refine .movImm i42422b code2 rfl ?_
  refine .ret i42422d code2 rfl live.rsp view2.ra e.valid.retLow ?_
  refine .done ⟨?_, ?_, by rw [PushMemory, if_pos ok], rfl, rfl, ?_, code2, ?_, pushFrame ok v⟩
  · rw [State.pushResult, if_pos ok.1, if_pos ok.2]
    exact lowByte t.buf 0xff#8
  · rw [State.pushRegister, if_pos ok.1, if_pos ok.2]
    rfl
  · intro g absent
    have same := live.kept g absent
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
    simp [writeRegAt, Table.get_set, absent, same]
  · rw [State.pushed, if_pos ok] at view2 ⊢
    exact view2

private theorem pushBounds (e : Entry true c t s a m) (input : Bits.zext 32 (a.gpr.get .rdx) = v)
    (room : s.room) (pc : b.rip = 0x424219#64) (live : PushLive t s a b)
    (idx : b.gpr.get .r8 = Bits.ofNat 64 s.pushIndex) :
    Exec c (PushPost c a m t s v) b m := by
  have arena := (live.kept .rsi (by decide)).trans e.arena
  have len : addr b.gpr .rsi 8#64 = t.arena + 8#64 := by rw [addr_base, arena]
  have guard : Cond.belowOrEqual.holds (compareFlags t.len (b.gpr.get .r8) b.flags) =
      decide (t.len.toNat ≤ s.pushIndex) := by
    rw [idx]
    exact outsideFlag _ _ room.2 _
  refine .cmpMem i424219 e.code pc len e.view.len ?_
  refine .branch (t.len.toNat ≤ s.pushIndex) i42421d e.code rfl (by decide) guard ?_ ?_
  · intro beyond
    have no : ¬s.canPush t := fun h => Nat.not_lt.mpr beyond h.2
    refine .xorSelf32 i42422e e.code rfl fun _ => ?_
    refine .ret i424230 e.code rfl live.rsp e.view.ra e.valid.retLow ?_
    refine .done ⟨?_, ?_, by rw [PushMemory, if_neg no], rfl, rfl, ?_, e.code,
      by rw [State.pushed, if_neg no]; exact e.view, Outside.refl⟩
    · rw [State.pushResult, if_pos room, if_neg (Nat.not_lt.mpr beyond)]
      rfl
    · rw [State.pushRegister, if_pos room, if_neg (Nat.not_lt.mpr beyond)]
      rfl
    · intro g absent
      have same := live.kept g absent
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      simp [Table.get_set, absent, same]
  · intro inside
    exact pushStore e input ⟨room, Nat.lt_of_not_ge inside⟩ rfl ⟨live.rsp, live.depth, live.tag,
      live.kept⟩ idx

private theorem pushChecked (e : Entry true c t s a m) (input : Bits.zext 32 (a.gpr.get .rdx) = v)
    (space : s.depth.toNat < s.cap.toNat) (pc : b.rip = 0x424210#64) (live : PushLive t s a b)
    (idx : b.gpr.get .r8 = packed s.base s.depth) : Exec c (PushPost c a m t s v) b m := by
  refine .testSelf i424210 e.code pc fun f test => ?_
  change f.zf = (Bits.zext 8 (b.gpr.get .r8) == 0#8) at test
  rw [idx] at test
  refine .branch (2 ^ 32 ≤ s.pushIndex) i424213 e.code rfl (by decide)
    (pushOverflow s.base s.depth f test) ?_ ?_
  · intro overflow
    have bad : ¬s.room := fun h => Nat.not_lt.mpr overflow h.2
    exact pushReject e bad rfl live.rsp live.tag live.kept
  intro noCarry
  have room : s.room := ⟨space, Nat.lt_of_not_ge noCarry⟩
  have shift : b.gpr.get .r8 >>> 32 = Bits.ofNat 64 s.pushIndex := by
    rw [idx]
    exact unpack s.base s.depth room.2
  refine shrIndex s.pushIndex i424215 e.code rfl shift fun _ => ?_
  refine pushBounds e input room rfl ⟨live.rsp, live.depth, live.tag, ?_⟩ rfl
  intro g absent
  have same := live.kept g absent
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
  simp [Table.get_set, absent, same]

private theorem pushIndex (e : Entry true c t s a m) (input : Bits.zext 32 (a.gpr.get .rdx) = v)
    (space : s.depth.toNat < s.cap.toNat) (pc : b.rip = 0x4241f8#64) (live : PushLive t s a b) :
    Exec c (PushPost c a m t s v) b m := by
  have self := (live.kept .rdi (by decide)).trans e.self
  refine .load i4241f8 e.code pc (baseAddr self) e.view.base ?_
  refine leaSum s.depth s.base i4241fb e.code rfl live.depth rfl ?_
  refine .shift64 .left i4241ff e.code rfl fun _ => ?_
  refine addWords s.base s.depth i424203 e.code rfl rfl live.depth fun fAdd cf => ?_
  refine .movImm i424206 e.code rfl ?_
  refine .cmovValue (packed s.base s.depth) i42420c e.code rfl ?_ ?_
  · apply choosePush s.base s.depth fAdd cf <;> rfl
  refine pushChecked e input space rfl ⟨live.rsp, live.depth, live.tag, ?_⟩ rfl
  intro g absent
  have same := live.kept g absent
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
  simp [writeRegAt, Table.get_set, absent, same]

private theorem pushRun (e : Entry true c t s a m) (pc : a.rip = 0x4241ee#64)
    (input : Bits.zext 32 (a.gpr.get .rdx) = v) : Exec c (PushPost c a m t s v) a m := by
  have depth : addr a.gpr .rdi 8#64 = t.depthPtr := by rw [addr_base, e.self]; rfl
  have cap : addr a.gpr .rdi 4#64 = t.self + 4#64 := by rw [addr_base, e.self]
  refine .load i4241ee e.code pc depth e.view.depth.toRead ?_
  refine .movImm i4241f1 e.code rfl ?_
  refine .cmpLoad i4241f3 e.code rfl cap e.view.cap ?_
  refine .branch (s.cap.toNat ≤ s.depth.toNat) i4241f6 e.code rfl (by decide)
    (fullFlag s.depth s.cap _) ?_ ?_
  · intro full
    have bad : ¬s.room := fun h => Nat.not_lt.mpr full h.1
    refine pushReject e bad rfl e.rsp rfl ?_
    intro g absent
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
    simp [writeRegAt, Table.get_set, absent]
  intro notFull
  refine pushIndex e input (Nat.lt_of_not_ge notFull) rfl ⟨e.rsp, rfl, rfl, ?_⟩
  intro g absent
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
  simp [writeRegAt, Table.get_set, absent]

theorem push : PushCorrect := by
  rintro c a m t s v _ _ ⟨rfl, rfl, pc, entry, input⟩
  exact pushRun entry pc input

end X86Verify.FlatStack
