import X86Verify.Proofs.FlatStack.Code
import X86Verify.Proofs.FlatStack.Memory
import X86Verify.Proofs.FlatStack.Values

/-! The pop path includes the early depth store and the shared return-tag block.
A failed index check after the decrement does not roll it back. -/
namespace X86Verify.FlatStack
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option pp.maxSteps 500
set_option pp.deepTerms false

variable {c : Context} {a b : IntRegs} {m : Contents} {t : Layout} {s : State}

private theorem popFrame (nonempty : s.depth.toNat ≠ 0) :
    Outside c m (c.store m t.depthPtr s.popped.depth)
      (fun la => s.depth.toNat ≠ 0 ∧ Region t.depthPtr 4 la) :=
  Outside.single.weaken fun _ h => ⟨nonempty, h⟩

private theorem popCarry (s : State) (f : Flags) :
    Cond.equal.holds (compareFlags (Bits.zext 8 (packed s.base s.popped.depth)) 1#8 f) =
      decide (2 ^ 32 ≤ s.popIndex) := by
  rw [popOverflow, poppedDepth]
  rfl

/-- Both the successful read and the bounds failure join here. The second CMP uses
the same operands as the bounds branch. SETBE writes its Boolean result into AL only. -/
private theorem popTail (e : Entry false c t s a m) (nonempty : s.depth.toNat ≠ 0)
    (fit : s.popIndex < 2 ^ 32) (pc : b.rip = 0x4241e2#64) (rsp : b.gpr.get .rsp = t.sp)
    (len : b.gpr.get .rdx = t.len) (idx : b.gpr.get .rcx = Bits.ofNat 64 s.popIndex)
    (payload : b.gpr.get .rsi = if s.popIndex < t.len.toNat
      then Bits.zext 64 (s.words s.popIndex) <<< 32 else 0#64)
    (kept : ∀ g, g ∉ [.rsp, .rax, .rcx, .rdx, .rsi] → b.gpr.get g = a.gpr.get g) :
    Exec c (PopPost c a m t s) b (c.store m t.depthPtr s.popped.depth) := by
  have code := e.view.depth.loaded e.code s.popped.depth
  have view := e.view.putDepth e.valid s.popped.depth
  refine .xorSelf32 i4241e2 code pc fun f => ?_
  refine .cmp i4241e4 code rfl ?_
  refine setcc i4241e7 code rfl ?_
  refine or64 i4241ea code rfl fun _ => ?_
  refine .ret i4241ed code rfl rsp view.ra e.valid.retLow ?_
  refine .done ⟨?_, by rw [PopMemory, if_neg nonempty], rfl, rfl, ?_, code, view, popFrame nonempty⟩
  · change regValue 0#64 (Bits.ofBool 8 (Cond.belowOrEqual.holds
      (compareFlags (b.gpr.get .rdx) (b.gpr.get .rcx) f))) ||| b.gpr.get .rsi = s.popResult t
    rw [len, idx, payload, outsideFlag _ _ fit, State.popResult,
      if_neg (not_or.mpr ⟨nonempty, Nat.not_le.mpr fit⟩)]
    by_cases ok : s.popIndex < t.len.toNat
    · simp only [if_pos ok, decide_eq_false (Nat.not_le.mpr ok)]
      exact BitVec.zero_or
    · simp only [if_neg ok, decide_eq_true (Nat.le_of_not_gt ok), BitVec.or_zero]
      rfl
  · intro g absent
    have same := kept g absent
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
    simp [writeRegAt, Table.get_set, absent, same]

/-- The registers shared by the blocks before the arena load. -/
private structure PopLive (t : Layout) (a b : IntRegs) : Prop where
  rsp : b.gpr.get .rsp = t.sp
  arena : b.gpr.get .rsi = t.arena
  kept : ∀ g, g ∉ [.rsp, .rax, .rcx, .rdx, .rsi] → b.gpr.get g = a.gpr.get g

private theorem popBounds (e : Entry false c t s a m) (nonempty : s.depth.toNat ≠ 0)
    (fit : s.popIndex < 2 ^ 32) (pc : b.rip = 0x4241c5#64) (live : PopLive t a b)
    (idx : b.gpr.get .rcx = Bits.ofNat 64 s.popIndex) :
    Exec c (PopPost c a m t s) b (c.store m t.depthPtr s.popped.depth) := by
  have code := e.view.depth.loaded e.code s.popped.depth
  have view := e.view.putDepth e.valid s.popped.depth
  have len : addr b.gpr .rsi 8#64 = t.arena + 8#64 := by rw [addr_base, live.arena]
  have guard : Cond.above.holds (compareFlags t.len (b.gpr.get .rcx) b.flags) =
      decide (s.popIndex < t.len.toNat) := by
    rw [idx]
    exact insideFlag _ _ fit _
  refine .load i4241c5 code pc len view.len ?_
  refine .cmp i4241c9 code rfl ?_
  refine .branch (s.popIndex < t.len.toNat) i4241cc code rfl (by decide) guard ?_ ?_
  · intro bound
    refine .load i4241d8 code rfl (baseAddr live.arena) view.buf ?_
    have data : Read c _ (t.elem s.popIndex) (s.words s.popIndex) := view.data _ bound
    refine .load i4241db code rfl ?_ data ?_
    · refine elemAddr t s.popIndex ?_ ?_
      · rfl
      · exact idx
    refine .shift64 .left i4241de code rfl fun _ => ?_
    refine popTail e nonempty fit rfl live.rsp rfl idx ?_ ?_
    · rw [if_pos bound]
      rfl
    · intro g absent
      have same := live.kept g absent
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      simp [writeRegAt, Table.get_set, absent, same]
  · intro beyond
    refine .xorSelf32 i4241ce code rfl fun _ => ?_
    refine .jmp i4241d0 code rfl (by decide) ?_
    refine popTail e nonempty fit rfl live.rsp rfl idx ?_ ?_
    · rw [if_neg beyond]
      rfl
    · intro g absent
      have same := live.kept g absent
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      simp [writeRegAt, Table.get_set, absent, same]

private theorem popChecked (e : Entry false c t s a m) (nonempty : s.depth.toNat ≠ 0)
    (pc : b.rip = 0x4241bc#64) (live : PopLive t a b)
    (err : b.gpr.get .rax = 0x1501#64) (idx : b.gpr.get .rcx = packed s.base s.popped.depth) :
    Exec c (PopPost c a m t s) b (c.store m t.depthPtr s.popped.depth) := by
  have code := e.view.depth.loaded e.code s.popped.depth
  have view := e.view.putDepth e.valid s.popped.depth
  have guard : Cond.equal.holds (compareFlags (Bits.zext 8 (b.gpr.get .rcx)) 1#8 b.flags) =
      decide (2 ^ 32 ≤ s.popIndex) := by
    rw [idx]
    exact popCarry s _
  refine .cmpImm i4241bc code pc ?_
  refine .branch (2 ^ 32 ≤ s.popIndex) i4241bf code rfl (by decide) guard ?_ ?_
  · intro overflow
    refine .ret i4241ed code rfl live.rsp view.ra e.valid.retLow ?_
    refine .done ⟨?_, by rw [PopMemory, if_neg nonempty], rfl, rfl, ?_, code, view,
      popFrame nonempty⟩
    · rw [State.popResult, if_pos (Or.inr overflow)]
      exact err
    · intro g absent
      have same := live.kept g absent
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      simp [Table.get_set, absent, same]
  intro noCarry
  have fit := Nat.lt_of_not_ge noCarry
  have shift : b.gpr.get .rcx >>> 32 = Bits.ofNat 64 s.popIndex := by
    rw [idx, unpack, poppedDepth]
    · rfl
    · rw [poppedDepth]
      exact fit
  refine shrIndex s.popIndex i4241c1 code rfl shift fun _ => ?_
  refine popBounds e nonempty fit rfl ⟨live.rsp, live.arena, ?_⟩ rfl
  intro g absent
  have same := live.kept g absent
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
  simp [Table.get_set, absent, same]

/-- LEA and ADD see the same two inputs. The store is unconditional on carry. -/
private theorem popIndex (e : Entry false c t s a m) (nonempty : s.depth.toNat ≠ 0)
    (pc : b.rip = 0x4241a7#64) (live : PopLive t a b)
    (ax : b.gpr.get .rax = Bits.zext 64 s.popped.depth)
    (dx : b.gpr.get .rdx = Bits.zext 64 s.base) : Exec c (PopPost c a m t s) b m := by
  have self := (live.kept .rdi (by decide)).trans e.self
  have depth : addr b.gpr .rdi 8#64 = t.depthPtr := by rw [addr_base, self]; rfl
  have value : Bits.zext 32 (b.gpr.get .rax) = s.popped.depth := by rw [ax, narrow]
  have code := e.view.depth.loaded e.code s.popped.depth
  refine leaSum s.popped.depth s.base i4241a7 e.code pc ax dx ?_
  refine .shift64 .left i4241aa e.code rfl fun _ => ?_
  refine addWords s.base s.popped.depth i4241ae e.code rfl dx ax fun fAdd cf => ?_
  refine .store i4241b0 e.code rfl depth e.view.depth value ?_
  refine .movImm i4241b3 code rfl ?_
  refine .cmovValue (packed s.base s.popped.depth) i4241b8 code rfl ?_ ?_
  · apply choosePop s.base s.popped.depth fAdd cf <;> rfl
  refine popChecked e nonempty rfl ⟨live.rsp, live.arena, ?_⟩ rfl rfl
  intro g absent
  have same := live.kept g absent
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
  simp [writeRegAt, Table.get_set, absent, same]

private theorem popRun (e : Entry false c t s a m) (pc : a.rip = 0x42419c#64) :
    Exec c (PopPost c a m t s) a m := by
  have depth : addr a.gpr .rdi 8#64 = t.depthPtr := by rw [addr_base, e.self]; rfl
  refine .load i42419c e.code pc depth e.view.depth.toRead ?_
  refine .testSelf i42419f e.code rfl fun f test => ?_
  refine .branch (s.depth.toNat = 0) i4241a1 e.code rfl (by decide)
    (emptyFlag s.depth f test) ?_ ?_
  · intro empty
    refine .movImm i4241d2 e.code rfl ?_
    refine .ret i4241d7 e.code rfl e.rsp e.view.ra e.valid.retLow ?_
    refine .done ⟨?_, by rw [PopMemory, if_pos empty], rfl, rfl, ?_, e.code,
      by rw [poppedEmpty s empty]; exact e.view, Outside.refl⟩
    · rw [State.popResult, if_pos (Or.inl empty)]
      rfl
    · intro g absent
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      simp [writeRegAt, Table.get_set, absent]
  intro nonempty
  refine unaryValue s.popped.depth i4241a3 e.code rfl ?_ fun _ => ?_
  · change Bits.zext 32 (Bits.zext 64 s.depth) - 1#32 = _
    rw [narrow, poppedNonempty _ nonempty]
  refine .load i4241a5 e.code rfl (baseAddr e.self) e.view.base ?_
  refine popIndex e nonempty rfl ⟨e.rsp, e.arena, ?_⟩ rfl rfl
  intro g absent
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
  simp [writeRegAt, Table.get_set, absent]

theorem pop : PopCorrect := by
  rintro c a m t s _ _ ⟨rfl, rfl, pc, entry⟩
  exact popRun entry pc

end X86Verify.FlatStack
