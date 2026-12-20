import X86Verify.Proofs.BumpArena

/-! Closed instances for the four triples. Only the abstract memory, stack and register
call interface is instantiated here. Processor state remains quantified in Machine.Step. -/
namespace X86Verify.BumpArena.Examples
open X86 X86.User X86Verify X86Verify.Machine X86Verify.BumpArena
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def space : AddressSpace :=
  Table.ofFn fun page =>
    if 0x401 ≤ page ∧ page ≤ 0x600 then
      some ⟨page, true, decide (0x500 ≤ page), decide (page < 0x42a), none⟩
    else none

theorem identity (k : AccessKind) (la a : Nat) (hit : space.lookup k la = some a) :
    la = a := by
  obtain ⟨m, kept, eq⟩ := Option.map_eq_some_iff.1 hit
  have found := Option.eq_some_of_filter_eq_some kept
  rw [space, Table.get_ofFn] at found
  split at found
  · cases found
    rw [← eq]
    simpa only [Nat.mul_comm pageBytes] using (Nat.div_add_mod la pageBytes).symm
  · contradiction

def ctx : Context where
  space := space
  fp := ⟨fun _ => True, fun a => 0x500000 ≤ a ∧ a < 0x601000,
    fun a => 0x401000 ≤ a ∧ a < 0x42a000⟩
  apart := fun k k' la la' a f g => (identity k la a f).trans (identity k' la' a g).symm
  valid := by
    intro a code
    change 0x401000 ≤ a ∧ a < 0x42a000 at code
    refine ⟨trivial, ?_⟩
    change ¬ (0x500000 ≤ a ∧ a < 0x601000)
    exact fun written => Nat.not_le_of_lt code.2 (Nat.le_trans (by decide : 0x42a000 ≤ 0x500000) written.1)

theorem here {k : AccessKind} {la : Nat} (lo : 0x401000 ≤ la) (hi : la < 0x601000)
    (permit : k = .read ∨ (k = .write ∧ 0x500000 ≤ la) ∨ (k = .execute ∧ la < 0x42a000)) :
    ctx.space.lookup k la = some la := by
  have mem : 0x401 ≤ la / pageBytes ∧ la / pageBytes ≤ 0x600 := by unfold pageBytes; omega
  change space.lookup k la = some la
  rw [AddressSpace.lookup, space, Table.get_ofFn, if_pos mem, Option.filter_some]
  have ok : Mapping.allows
      ⟨la / pageBytes, true, decide (0x500 ≤ la / pageBytes), decide (la / pageBytes < 0x42a), none⟩
      k = true := by
    rcases permit with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · simp only [Mapping.allows, decide_eq_true_eq, pageBytes]; omega
    · simp only [Mapping.allows, decide_eq_true_eq, pageBytes]; omega
  rw [if_pos ok, Option.map_some]
  apply congrArg
  simpa only [Nat.mul_comm pageBytes] using Nat.div_add_mod la pageBytes

-- A 20-word slice at 0x501000. Four words are permanently allocated and the top
-- starts at 7, so the peak is 17. Return address 0x40f4cc is inside the text segment.
def mem : Contents := Table.ofFn fun a =>
  if a < 0x500000 then programImage.get a else
  if a = 0x500001 then 0x10#8 else
  if a = 0x500002 then 0x50#8 else
  if a = 0x500008 then 20#8 else
  if a = 0x500010 then 4#8 else
  if a = 0x500014 then 7#8 else
  if a = 0x500018 then 20#8 else
  if a = 0x50001c then 17#8 else
  if a = 0x600008 then 0xcc#8 else
  if a = 0x600009 then 0xf4#8 else
  if a = 0x60000a then 0x40#8 else 0#8

theorem loaded : programImage.Loaded ctx mem := by
  intro pc lo hi
  change 0x401000 ≤ pc at lo
  change pc < 0x4290f7 at hi
  refine ⟨fun i b hit => ?_⟩
  cases i with
  | zero =>
    simp at hit
    subst b
    refine ⟨pc, here lo (by omega) (.inr (.inr ⟨rfl, by omega⟩)), ?_,
      show 0x401000 ≤ pc ∧ pc < 0x42a000 from ⟨lo, by omega⟩⟩
    rw [mem, Table.get_ofFn, if_pos (show pc < 0x500000 by omega)]
  | succ i => simp at hit

theorem cell {n : Nat} {p : U64} {v : Bits n} (lo : 0x500000 ≤ p.toNat)
    (hi : p.toNat + n / 8 ≤ 0x601000) (within : p.toNat % 8 + n / 8 ≤ 8)
    (data : (List.range' p.toNat (n/8)).map mem.get = v.toBytes) : Cell ctx mem p v := by
  have held {k : AccessKind} (perm : k = .read ∨ k = .write) :
      PointsTo ctx.space ctx.fp mem k p.toNat v.toBytes := by
    refine ⟨fun i b hit => ?_⟩
    have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 hit
    rw [bytes_size] at lt
    rw [← data, List.getElem?_map, List.getElem?_range' lt, Nat.one_mul] at hit
    cases hit
    refine ⟨p.toNat + i, here (by omega) (by omega) ?_, rfl, ?_⟩
    · rcases perm with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl ⟨rfl, by omega⟩)
    · rcases perm with rfl | rfl
      · trivial
      · exact ⟨trivial, show 0x500000 ≤ p.toNat + i ∧ p.toNat + i < 0x601000 by omega⟩
  exact ⟨⟨by omega, within, held (.inl rfl)⟩, held (.inr rfl)⟩

macro "concrete_cell" : tactic =>
  `(tactic| exact cell (by decide) (by decide) (by decide) (by decide +kernel))

def p := 0x500000#64
def sp := 0x600008#64
def ret := 0x40f4cc#64
def out := 0x500100#64
def data := 0x501000#64
def s : Header := ⟨4#32, 7#32, 20#32, 17#32⟩

theorem stack : Stack ctx mem sp ret 3 := by
  have ra : Cell ctx mem sp ret := by concrete_cell
  refine ⟨ra.toRead, by decide, by decide, fun i pos le => ?_⟩
  have slots : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases slots with rfl | rfl | rfl <;> refine ⟨0#64, ?_⟩ <;> concrete_cell

theorem oneSlot : Stack ctx mem sp ret 1 :=
  ⟨stack.ra, stack.low, by decide, fun i h l => stack.cells i h (by omega)⟩

theorem fields : Fields ctx mem p s := by
  have cap : Cell ctx mem (p + 24#64) s.cap := by concrete_cell
  exact ⟨by decide, by concrete_cell, by concrete_cell, cap.toRead, by concrete_cell⟩

def regs (pc rdi rsi rdx : U64) : IntRegs :=
  ⟨((((Table.const 0#64).set .rdi rdi).set .rsi rsi).set .rdx rdx).set .rsp sp,
    pc, Flags.ofBits 0#64⟩

def allocator (side : Side) (n : BumpArena.Word) := regs side.pc p (Bits.zext 64 n) 0#64

theorem runAlloc (side : Side) (n : BumpArena.Word) :
    Exec ctx (AllocPost side ctx (allocator side n) mem p sp ret s n) (allocator side n) mem := by
  have call : AllocCorrect side := by
    cases side
    · exact allocPerm
    · exact allocScratch
  refine call ctx (allocator side n) mem p sp ret s n _ _ ⟨rfl, rfl, rfl,
    ⟨loaded, rfl, rfl, fields, stack, by unfold BumpArena.Apart; decide⟩, ?_⟩
  change Bits.zext 32 (Bits.zext 64 n) = _
  simp [Bits.zext]

theorem runPeak :
    let a := regs 0x40f58b#64 p 0#64 0#64
    Exec ctx (PeakPost ctx a mem p sp ret s) a mem :=
  updatePeak ctx _ mem p sp ret s _ _ ⟨rfl, rfl, rfl,
    ⟨loaded, rfl, rfl, fields, oneSlot, by unfold BumpArena.Apart; decide⟩⟩

def reader (off : BumpArena.Word) := regs 0x40d80a#64 out p (Bits.zext 64 off)

theorem runRead (off : BumpArena.Word) :
    Exec ctx (ReadMutPost ctx (reader off) mem out p sp ret data 20#64 off) (reader off) mem := by
  have ptr : Cell ctx mem p data := by concrete_cell
  have len : Cell ctx mem (p + 8#64) 20#64 := by concrete_cell
  refine readMut20 ctx (reader off) mem out p sp ret data 20#64 off _ _ ⟨rfl, rfl, loaded,
    rfl, rfl, rfl, ?_, rfl, ⟨by decide, by decide, by unfold Separate; decide, by decide, by decide⟩,
    oneSlot, ptr.toRead, len.toRead, ⟨0#8, by concrete_cell⟩, ⟨0#8, by concrete_cell⟩,
    ⟨0#64, by concrete_cell⟩⟩
  change Bits.zext 32 (Bits.zext 64 off) = _
  simp [Bits.zext]

theorem fits_boundary : s.fits 3#32 ∧ ¬s.fits 4#32 ∧ ¬s.fits 0xffffffff#32 := by decide
theorem read_boundary : readFits 20#64 0#32 ∧ ¬readFits 20#64 1#32 ∧ ¬readFits 20#64 0xffffffff#32 := by decide

end X86Verify.BumpArena.Examples
