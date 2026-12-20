import X86Verify.Proofs.Abi.Witness
import X86Verify.Proofs.FlatStack
import X86Verify.Proofs.Realization

/-!
FlatStack calls in the identity mapping of the ABI witness, with the linked
text loaded. The input area holds a stack header, three backing words and
the aligned slice descriptor. All header and array values are arbitrary.
-/
namespace X86Verify.FlatStack.Examples
open X86 X86.User Machine Machine.ExecutionPath Abi.Witness

def layout : Layout :=
  ⟨0x10000#64, 0x10018#64, sp, ret, 0x1000c#64, 3#64⟩

theorem validLayout : layout.Valid := by
  constructor <;> first | decide | unfold Separate; decide

def payload (s : State) : List Byte :=
  s.base.toBytes ++ s.cap.toBytes ++ s.depth.toBytes ++
  (s.words 0).toBytes ++ (s.words 1).toBytes ++ (s.words 2).toBytes ++
  layout.buf.toBytes ++ layout.len.toBytes

def memory (s : State) := mem (payload s)

private theorem cell {s : State} {n : Nat} {p : U64} {v : Bits n}
    (bounds : 0x10000 ≤ p.toNat ∧ p.toNat + n / 8 ≤ 0x400000 ∧ p.toNat % 8 + n / 8 ≤ 8)
    (data : ((payload s).drop (p.toNat - 0x10000)).take (n / 8) = v.toBytes) :
    Cell ctx (memory s) p v := by
  have fits : (payload s).length ≤ 65536 := by simp [payload]
  have all : PointsTo ctx.space ctx.fp (memory s) .read 0x10000 (payload s) :=
    (buffers (memo := 0#32) fits).bytes
  have bytes := (all.drop (p.toNat - 0x10000)).take (n / 8)
  rw [Nat.add_sub_of_le bounds.1, data] at bytes
  refine ⟨⟨by omega, bounds.2.2, bytes⟩, ⟨fun i b hit => ?_⟩⟩
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [bytes_size] at lt
  obtain ⟨_, read, value, _⟩ := bytes.byte i b hit
  obtain ⟨write, allowed⟩ := dataAt (p := p.toNat + i) (by omega) .write (.inr rfl)
  cases AddressSpace.address_unique read write
  exact ⟨_, write, value, allowed⟩

theorem view (s : State) : View true ctx (memory s) layout s := by
  refine ⟨Cell.toRead ?_, Cell.toRead ?_, ?_, Cell.toRead ?_, Cell.toRead ?_, ?data,
    (stack (payload s)).ra⟩
  case data =>
    intro i bound
    change i < 3 at bound
    have slots : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases slots with rfl | rfl | rfl <;> exact cell (by decide) rfl
  all_goals exact cell (by decide) rfl

private theorem readable {m : Contents} {s : State} (h : View true ctx m layout s) :
    View false ctx m layout s :=
  ⟨h.base, h.cap, h.depth, h.buf, h.len, fun i lt => Cell.toRead (h.data i lt), h.ra⟩

def regs (pc : U64) (v : Word) : IntRegs where
  rip := pc
  flags := Flags.ofBits 0#64
  gpr := .ofFn fun
    | .rdi => layout.self
    | .rsi => layout.arena
    | .rdx => Bits.zext 64 v
    | .rsp => layout.sp
    | _ => 0

def pushRegs (v : Word) := regs 0x4241ee#64 v
def popRegs := regs 0x42419c#64 0#32

private theorem runPush (s : State) (v : Word) :
    Exec ctx (PushPost ctx (pushRegs v) (memory s) layout s v) (pushRegs v) (memory s) :=
  push ctx (pushRegs v) (memory s) layout s v _ _ ⟨rfl, rfl, rfl,
    ⟨loaded _, validLayout, view s, rfl, rfl, rfl⟩, narrow v⟩

private theorem runPop {m : Contents} {s : State} (code : programImage.Loaded ctx m)
    (h : View true ctx m layout s) : Exec ctx (PopPost ctx popRegs m layout s) popRegs m :=
  pop ctx popRegs m layout s _ _ ⟨rfl, rfl, rfl,
    ⟨code, validLayout, readable h, rfl, rfl, rfl⟩⟩

theorem push_trace (s : State) (v : Word) :
    Trace ctx (PushPost ctx (pushRegs v) (memory s) layout s v) (pushRegs v) (memory s) :=
  (runPush s v).traced

theorem pop_trace (s : State) :
    Trace ctx (PopPost ctx popRegs (memory s) layout s) popRegs (memory s) :=
  (runPop (loaded _) (view s)).traced

/-- A two-word stack at offset one. The last in-bounds slot is also the
last slot before the capacity guard fires. -/
def stackState (depth : Word) (words : Nat → Word) : State := ⟨1#32, 2#32, depth, words⟩

def PopSuccess (words : Nat → Word) (m : Contents) : Post := fun b n =>
  PopPost ctx popRegs m layout (stackState 2#32 words) b n ∧
  b.gpr.get .rax = Bits.zext 64 (words 2) <<< 32 ∧ Cell ctx n layout.depthPtr 1#32 ∧
  Read ctx n (layout.elem 2) (words 2)

private theorem popFull (words : Nat → Word) {m : Contents} (code : programImage.Loaded ctx m)
    (h : View true ctx m layout (stackState 2#32 words)) :
    Trace ctx (PopSuccess words m) popRegs m := by
  refine ((runPop code h).mono ?_).traced
  intro b n post
  have after := post.2.2.view
  exact ⟨post, post.1, after.depth, after.data 2 (by decide)⟩

/-- Pop reads an arbitrary 32-bit payload, decrements the depth and leaves
the popped word observable in the backing slice. -/
theorem pop_success_trace (words : Nat → Word) :
    let m := memory (stackState 2#32 words)
    Trace ctx (PopSuccess words m) popRegs m :=
  popFull words (loaded _) (view _)

/-- The push fills the last slot. A second call to pop starts with fresh
entry registers and exactly the memory returned by push. -/
theorem push_success_trace (words : Nat → Word) (v : Word) :
    let s := stackState 1#32 words
    Trace ctx (fun b n =>
      PushPost ctx (pushRegs v) (memory s) layout s v b n ∧
      Bits.zext 8 (b.gpr.get .rax) = 0xff#8 ∧ Cell ctx n layout.depthPtr 2#32 ∧
      Cell ctx n (layout.elem 2) v ∧
      Trace ctx (PopSuccess (fun i => if i = 2 then v else words i) n) popRegs n)
      (pushRegs v) (memory s) := by
  intro s
  refine ((runPush s v).mono ?_).traced
  intro b n post
  have returned := post.2.2.2
  exact ⟨post, post.1, returned.view.depth, returned.view.data 2 (by decide),
    popFull _ returned.code returned.view⟩

def PushFailure (s : State) (v : Word) (tag : Byte) : Prop :=
  Trace ctx (fun b n => PushPost ctx (pushRegs v) (memory s) layout s v b n ∧
    Bits.zext 8 (b.gpr.get .rax) = tag ∧ n = memory s) (pushRegs v) (memory s)

/-- Capacity alone rejects a still in-bounds index. Checked addition rejects
an index that would wrap to zero. Index three fails only the slice test. -/
theorem push_guard_traces (words : Nat → Word) (v : Word) :
    let full : State := ⟨0#32, 2#32, 2#32, words⟩
    let overflow : State := ⟨0xffffffff#32, 2#32, 1#32, words⟩
    let pastEnd : State := ⟨2#32, 2#32, 1#32, words⟩
    PushFailure full v 0x15#8 ∧ PushFailure overflow v 0x15#8 ∧ PushFailure pastEnd v 0#8 := by
  intro full overflow pastEnd
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold PushFailure
    refine ((runPush _ _).mono ?_).traced
    intro b n post
    exact ⟨post, post.1, post.2.2.1⟩

def PopFailure (s : State) (result : U64) (depth : Word) (after : Contents) : Prop :=
  Trace ctx (fun b n => PopPost ctx popRegs (memory s) layout s b n ∧
    b.gpr.get .rax = result ∧ Cell ctx n layout.depthPtr depth ∧ n = after) popRegs (memory s)

/-- Only an empty pop leaves memory alone. Both index errors return after
the depth has already been decremented. -/
theorem pop_guard_traces (words : Nat → Word) :
    let empty := stackState 0#32 words
    let overflow : State := ⟨0xffffffff#32, 2#32, 2#32, words⟩
    let pastEnd : State := ⟨2#32, 2#32, 2#32, words⟩
    PopFailure empty 0x1501#64 0#32 (memory empty) ∧
    PopFailure overflow 0x1501#64 1#32 (ctx.store (memory overflow) layout.depthPtr 1#32) ∧
    PopFailure pastEnd 1#64 1#32 (ctx.store (memory pastEnd) layout.depthPtr 1#32) := by
  intro empty overflow pastEnd
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold PopFailure
    refine ((runPop (loaded _) (view _)).mono ?_).traced
    intro b n post
    exact ⟨post, post.1, post.2.2.view.depth, post.2.1⟩

end X86Verify.FlatStack.Examples
