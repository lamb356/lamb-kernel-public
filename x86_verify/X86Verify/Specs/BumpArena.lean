import X86Verify.Machine.Frame
import X86Verify.ProgramImage

/-!
The release binary's scalar BumpArena procedures. Inputs are ordinary Rust ABI registers,
memory cells and return stack slots. Arithmetic is specified independently with natural
numbers. In particular, neither the arena invariant nor successful allocation is assumed.
The postconditions include control transfer to the caller and a physical memory frame.
-/
namespace X86Verify.BumpArena
open X86 X86.User Machine

abbrev Word := Bits 32

structure Header where
  pos : Word
  top : Word
  cap : Word
  peak : Word

/-- `pos.saturating_add(cap.saturating_sub(top))`. -/
def Header.used (s : Header) : Word :=
  Bits.ofNat 32 (min (2 ^ 32 - 1) (s.pos.toNat + (s.cap.toNat - s.top.toNat)))

def Header.update (s : Header) : Header :=
  if s.used.toNat ≤ s.peak.toNat then s else { s with peak := s.used }

/-- Both allocation directions fit precisely when the requested interval does not overlap
the other end. This one comparison in Nat includes overflow and underflow failures. -/
def Header.fits (s : Header) (n : Word) : Prop := s.pos.toNat + n.toNat ≤ s.top.toNat

instance (s : Header) (n : Word) : Decidable (s.fits n) := inferInstanceAs
  (Decidable (s.pos.toNat + n.toNat ≤ s.top.toNat))

inductive Side | perm | scratch

def Header.bump (s : Header) (side : Side) (n : Word) : Header :=
  match side with
  | .perm => { s with pos := s.pos + n }
  | .scratch => { s with top := s.top - n }

def Header.allocated (s : Header) (side : Side) (n : Word) : Header :=
  if s.fits n then (s.bump side n).update else s

/-- The linked Rust `Result<u32, ErrorKind>` uses EAX = 0 on success, with the offset in
the upper word of RAX. The two failure exits both return the entire register equal to one. -/
def Header.result (s : Header) (side : Side) (n : Word) : U64 :=
  if s.fits n then
    let off := match side with | .perm => s.pos | .scratch => s.top - n
    Bits.zext 64 off <<< 32
  else 1#64

def Side.pc : Side → U64
  | .perm => 0x40f4a3#64
  | .scratch => 0x40f5a8#64

def Side.field (p : U64) : Side → U64
  | .perm => p + 16#64
  | .scratch => p + 20#64

/-- Actual four 32-bit fields of the descriptor at RDI. The initial slice pointer and length
are not accessed by these three procedures, so no memory assumptions on them are needed. -/
structure Fields (c : Context) (m : Contents) (p : U64) (s : Header) : Prop where
  low : p.toNat + 32 ≤ 2 ^ 47
  pos : Cell c m (p + 16#64) s.pos
  top : Cell c m (p + 20#64) s.top
  cap : Read c m (p + 24#64) s.cap
  peak : Cell c m (p + 28#64) s.peak

def Apart (p sp : U64) (slots : Nat) : Prop :=
  p.toNat + 32 ≤ sp.toNat - 8 * slots ∨ sp.toNat + 8 ≤ p.toNat

/-- Call boundary shared by peak update and both allocators. -/
structure Entry (c : Context) (p sp ret : U64) (s : Header) (slots : Nat)
    (a : IntRegs) (m : Contents) : Prop where
  code : programImage.Loaded c m
  arg : a.gpr.get .rdi = p
  rsp : a.gpr.get .rsp = sp
  fields : Fields c m p s
  stack : Stack c m sp ret slots
  apart : Apart p sp slots

/-- Every untouched register is preserved, including the SysV callee-save set. -/
def Preserved (before after : IntRegs) (changed : List Gpr) : Prop :=
  ∀ g, g ∉ changed → after.gpr.get g = before.gpr.get g

structure Returned (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64) (s : Header)
    (changed : List Gpr) (allowed : Nat → Prop) (b : IntRegs) (m' : Contents) : Prop where
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = sp + 8#64
  kept : Preserved a b changed
  fields : Fields c m' p s
  code : programImage.Loaded c m'
  frame : Outside c m m' allowed

def PeakPre (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64) (s : Header) : Post :=
  fun b m' => b = a ∧ m' = m ∧ b.rip = 0x40f58b#64 ∧ Entry c p sp ret s 1 b m'

def PeakPost (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64) (s : Header) : Post :=
  Returned c a m p sp ret s.update [.rsp, .rax, .rcx]
    (fun la => Scratch sp 1 la ∨ (s.peak.toNat < s.used.toNat ∧ Region (p + 28#64) 4 la))

def AllocPre (side : Side) (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64)
    (s : Header) (n : Word) : Post := fun b m' =>
  b = a ∧ m' = m ∧ b.rip = side.pc ∧ Entry c p sp ret s 3 b m' ∧ Bits.zext 32 (b.gpr.get .rsi) = n

def AllocWrites (side : Side) (p sp : U64) (s : Header) (n : Word) (la : Nat) : Prop :=
  Scratch sp 3 la ∨ (s.fits n ∧ (Region (side.field p) 4 la ∨ Region (p + 28#64) 4 la))

def AllocPost (side : Side) (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64)
    (s : Header) (n : Word) : Post := fun b m' =>
  b.gpr.get .rax = s.result side n ∧ Returned c a m p sp ret (s.allocated side n)
    [.rsp, .rax, .rcx, .rsi] (AllocWrites side p sp s n) b m'

/-- The slice descriptors and the sret buffer are disjoint from each other and from
the eight-byte scratch slot and the caller's return address. -/
structure ReadMutLayout (out p sp : U64) : Prop where
  outLow : out.toNat + 16 ≤ 2 ^ 47
  descLow : p.toNat + 16 ≤ 2 ^ 47
  different : Separate out 128 p 128
  outStack : out.toNat + 16 ≤ sp.toNat - 8 ∨ sp.toNat + 8 ≤ out.toNat
  descStack : p.toNat + 16 ≤ sp.toNat - 8 ∨ sp.toNat + 8 ≤ p.toNat

def readFits (len : U64) (off : Word) : Prop :=
  off.toNat + 20 < 2 ^ 32 ∧ off.toNat + 20 ≤ len.toNat

instance (len : U64) (off : Word) : Decidable (readFits len off) :=
  inferInstanceAs (Decidable (off.toNat + 20 < 2 ^ 32 ∧ off.toNat + 20 ≤ len.toNat))

def readPtr (data : U64) (off : Word) : U64 :=
  data + Bits.ofNat 64 (4 * off.toNat)

structure ReadMutPre (c : Context) (a : IntRegs) (m : Contents)
    (out p sp ret data len : U64) (off : Word) (b : IntRegs) (m' : Contents) : Prop where
  before : b = a
  mem : m' = m
  code : programImage.Loaded c m'
  rip : b.rip = 0x40d80a#64
  rdi : b.gpr.get .rdi = out
  rsi : b.gpr.get .rsi = p
  rdx : Bits.zext 32 (b.gpr.get .rdx) = off
  rsp : b.gpr.get .rsp = sp
  layout : ReadMutLayout out p sp
  stack : Stack c m' sp ret 1
  ptr : Read c m' p data
  length : Read c m' (p + 8#64) len
  tag : ∃ v : Byte, Cell c m' out v
  error : ∃ v : Byte, Cell c m' (out + 1#64) v
  result : ∃ v : U64, Cell c m' (out + 8#64) v

def ReadMutWrites (out sp len : U64) (off : Word) (la : Nat) : Prop :=
  Scratch sp 1 la ∨ la = out.toNat ∨
    (if readFits len off then Region (out + 8#64) 8 la else la = out.toNat + 1)

structure ReadMutPost (c : Context) (a : IntRegs) (m : Contents)
    (out p sp ret data len : U64) (off : Word) (b : IntRegs) (m' : Contents) : Prop where
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = sp + 8#64
  rax : b.gpr.get .rax = out
  kept : Preserved a b [.rsp, .rax, .rcx, .rdx, .rdi]
  code : programImage.Loaded c m'
  frame : Outside c m m' (ReadMutWrites out sp len off)
  ptr : Read c m' p data
  length : Read c m' (p + 8#64) len
  result : if readFits len off then
      Cell c m' out 0#8 ∧ Cell c m' (out + 8#64) (readPtr data off)
    else Cell c m' out 1#8 ∧ Cell c m' (out + 1#64) 0#8

def PeakCorrect : Prop :=
  ∀ c a m p sp ret s, Triple c (PeakPre c a m p sp ret s) (PeakPost c a m p sp ret s)

def AllocCorrect (side : Side) : Prop :=
  ∀ c a m p sp ret s n, Triple c (AllocPre side c a m p sp ret s n)
    (AllocPost side c a m p sp ret s n)

def ReadMut20Correct : Prop :=
  ∀ c a m out p sp ret data len off,
    Triple c (ReadMutPre c a m out p sp ret data len off)
      (ReadMutPost c a m out p sp ret data len off)

def Correct : Prop :=
  PeakCorrect ∧ AllocCorrect .perm ∧ AllocCorrect .scratch ∧ ReadMut20Correct

end X86Verify.BumpArena
