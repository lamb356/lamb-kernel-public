import X86Verify.Machine.Frame
import X86Verify.ProgramImage

/-!
Contracts for the linked Rust FlatStack::pop and FlatStack::push. The abstract array
describes the whole backing slice. Its elements are observable even beyond the current
stack depth. The control-flow decisions below use natural numbers. Neither a valid stack
invariant nor a successful checked addition or bounds check is assumed.
-/
namespace X86Verify.FlatStack
open X86 X86.User Machine

abbrev Word := Bits 32

/-- Rust argument pointers, the caller's stack slot, and the arena's slice descriptor. -/
structure Layout where
  self : U64
  arena : U64
  sp : U64
  ret : U64
  buf : U64
  len : U64

def Layout.depthPtr (t : Layout) : U64 := t.self + 8#64

def Layout.elem (t : Layout) (i : Nat) : U64 := t.buf + (Bits.ofNat 64 i <<< 2)

/-- Bounds and disjoint storage for the mutable descriptor, backing slice and caller.
The slice length counts 32-bit words. No executable addresses need to be excluded here,
since the machine's valid footprint already excludes writes to code. -/
structure Layout.Valid (t : Layout) : Prop where
  selfLow : t.self.toNat + 12 ≤ 2 ^ 47
  arenaLow : t.arena.toNat + 16 ≤ 2 ^ 47
  bufLow : t.buf.toNat + 4 * t.len.toNat ≤ 2 ^ 47
  retLow : t.ret.toNat < 2 ^ 47
  selfArena : Separate t.self 96 t.arena 128
  selfSp : Separate t.self 96 t.sp 64
  bufSelf : Separate t.buf (32 * t.len.toNat) t.self 96
  bufArena : Separate t.buf (32 * t.len.toNat) t.arena 128
  bufSp : Separate t.buf (32 * t.len.toNat) t.sp 64

structure State where
  base : Word
  cap : Word
  depth : Word
  words : Nat → Word

def State.popIndex (s : State) : Nat := s.base.toNat + (s.depth.toNat - 1)

def State.pushIndex (s : State) : Nat := s.base.toNat + s.depth.toNat

/-- An empty pop leaves the stack alone. Every nonempty pop decrements the depth,
including when checked addition or the subsequent arena read fails. -/
def State.popped (s : State) : State :=
  { s with depth := Bits.ofNat 32 (s.depth.toNat - 1) }

/-- The return value is the entire RAX. StackOverflow uses error code 0x15, while a
failed arena bounds check has code zero. On success the element occupies bits 63..32. -/
def State.popResult (s : State) (t : Layout) : U64 :=
  if s.depth.toNat = 0 ∨ 2 ^ 32 ≤ s.popIndex then 0x1501#64
  else if s.popIndex < t.len.toNat then Bits.zext 64 (s.words s.popIndex) <<< 32
  else 1#64

def State.room (s : State) : Prop := s.depth.toNat < s.cap.toNat ∧ s.pushIndex < 2 ^ 32

instance (s : State) : Decidable s.room := inferInstanceAs
  (Decidable (s.depth.toNat < s.cap.toNat ∧ s.pushIndex < 2 ^ 32))

def State.canPush (s : State) (t : Layout) : Prop := s.room ∧ s.pushIndex < t.len.toNat

instance (s : State) (t : Layout) : Decidable (s.canPush t) := inferInstanceAs
  (Decidable (s.room ∧ s.pushIndex < t.len.toNat))

def State.write (s : State) (i : Nat) (v : Word) : State :=
  { s with words := fun j => if j = i then v else s.words j }

def State.pushed (s : State) (t : Layout) (v : Word) : State :=
  if s.canPush t then { s.write s.pushIndex v with depth := Bits.ofNat 32 (s.depth.toNat + 1) }
  else s

/-- Result<(), ErrorKind> is returned in AL. 0xff denotes success. -/
def State.pushResult (s : State) (t : Layout) : Byte :=
  if s.room then (if s.pushIndex < t.len.toNat then 0xff#8 else 0#8) else 0x15#8

/-- The exact register left by the linked code, including bits outside the ABI result.
The bounds failure clears RAX. A successful store leaves the high bytes of the backing
pointer in RAX, while either overflow preserves the caller's high bytes. -/
def State.pushRegister (s : State) (t : Layout) (old : U64) : U64 :=
  if s.room then
    if s.pushIndex < t.len.toNat then Bits.splice t.buf 0 0xff#8 else 0#64
  else Bits.splice old 0 0x15#8

/-- Pop may use a read-only arena. Push requires writable elements. -/
def Element (mutable : Bool) (c : Context) (m : Contents) (p : U64) (v : Word) : Prop :=
  if mutable then Cell c m p v else Read c m p v

structure View (mutable : Bool) (c : Context) (m : Contents) (t : Layout) (s : State) : Prop where
  base : Read c m t.self s.base
  cap : Read c m (t.self + 4#64) s.cap
  depth : Cell c m t.depthPtr s.depth
  buf : Read c m t.arena t.buf
  len : Read c m (t.arena + 8#64) t.len
  data : ∀ i, i < t.len.toNat → Element mutable c m (t.elem i) (s.words i)
  ra : Read c m t.sp t.ret

structure Entry (mutable : Bool) (c : Context) (t : Layout) (s : State)
    (a : IntRegs) (m : Contents) : Prop where
  code : programImage.Loaded c m
  valid : t.Valid
  view : View mutable c m t s
  self : a.gpr.get .rdi = t.self
  arena : a.gpr.get .rsi = t.arena
  rsp : a.gpr.get .rsp = t.sp

structure Returned (mutable : Bool) (c : Context) (a : IntRegs) (m : Contents)
    (t : Layout) (s : State) (changed : List Gpr) (writes : Nat → Prop)
    (b : IntRegs) (m' : Contents) : Prop where
  rip : b.rip = t.ret
  rsp : b.gpr.get .rsp = t.sp + 8#64
  kept : ∀ g, g ∉ changed → b.gpr.get g = a.gpr.get g
  code : programImage.Loaded c m'
  view : View mutable c m' t s
  frame : Outside c m m' writes

def PopPre (c : Context) (a : IntRegs) (m : Contents) (t : Layout) (s : State) : Post :=
  fun b m' => b = a ∧ m' = m ∧ b.rip = 0x42419c#64 ∧ Entry false c t s b m'

def PopMemory (c : Context) (m : Contents) (t : Layout) (s : State) : Contents :=
  if s.depth.toNat = 0 then m else c.store m t.depthPtr s.popped.depth

def PopPost (c : Context) (a : IntRegs) (m : Contents) (t : Layout) (s : State) : Post :=
  fun b m' => b.gpr.get .rax = s.popResult t ∧ m' = PopMemory c m t s ∧
    Returned false c a m t s.popped [.rsp, .rax, .rcx, .rdx, .rsi]
      (fun la => s.depth.toNat ≠ 0 ∧ Region t.depthPtr 4 la) b m'

def PushPre (c : Context) (a : IntRegs) (m : Contents) (t : Layout) (s : State) (v : Word) : Post :=
  fun b m' => b = a ∧ m' = m ∧ b.rip = 0x4241ee#64 ∧ Entry true c t s b m' ∧
    Bits.zext 32 (b.gpr.get .rdx) = v

def PushMemory (c : Context) (m : Contents) (t : Layout) (s : State) (v : Word) : Contents :=
  if s.canPush t then c.store (c.store m (t.elem s.pushIndex) v) t.depthPtr (s.pushed t v).depth
  else m

def PushPost (c : Context) (a : IntRegs) (m : Contents) (t : Layout) (s : State) (v : Word) : Post :=
  fun b m' => Bits.zext 8 (b.gpr.get .rax) = s.pushResult t ∧
    b.gpr.get .rax = s.pushRegister t (a.gpr.get .rax) ∧ m' = PushMemory c m t s v ∧
    Returned true c a m t (s.pushed t v) [.rsp, .rax, .rcx, .r8, .r9]
      (fun la => s.canPush t ∧ (Region t.depthPtr 4 la ∨ Region (t.elem s.pushIndex) 4 la)) b m'

def PopCorrect : Prop :=
  ∀ c a m t s, Triple c (PopPre c a m t s) (PopPost c a m t s)

def PushCorrect : Prop :=
  ∀ c a m t s v, Triple c (PushPre c a m t s v) (PushPost c a m t s v)

def Correct : Prop := PopCorrect ∧ PushCorrect

end X86Verify.FlatStack
