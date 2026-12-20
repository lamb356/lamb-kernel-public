import X86Verify.Machine.Frame
import X86Verify.Specs.Layout
import X86Verify.Specs.Execution

/-!
The SysV ABI around the linked scalar checker. All quantities are virtual
machine addresses or values. The checker call has its own explicitly named
contract. The wrapper proof must establish its precondition and must derive
the eight public fields and the C status from the Rust return record.

The instruction-level theorems in this package are under the standard
Rattle user-mode, memory-permission and restart conditions of Machine.Exec.
-/
namespace X86Verify.Abi
open X86 X86.User Machine

abbrev Word := Bits 32

structure Call where
  input : U64
  len : U64
  arena : U64
  words : U64
  memo : Word
  out : U64
  sp : U64
  ret : U64
  /-- Additional writable slots available below the checker call. -/
  depth : Nat
  data : List Byte

def Call.valid (x : Call) : Prop := Layout.Valid x.input x.len x.arena x.words x.out
instance (x : Call) : Decidable x.valid := inferInstanceAs
  (Decidable (Layout.Valid x.input x.len x.arena x.words x.out))

def Call.budget (x : Call) : Word := Bits.ofNat 32 (min x.words.toNat (2^32 - 1))
def Call.result (x : Call) : U64 := slot x.sp 28
def Call.field (x : Call) (i : Nat) := x.out + Bits.ofNat 64 (4 * i)
def Call.inArena (x : Call) := Region x.arena (4 * x.words.toNat)
def Call.inOutput (x : Call) := Region x.out 32
def Call.inStack (x : Call) := Scratch x.sp (32 + x.depth)

/-- Rust encodes None as 255 and Some(error) as a zero-based discriminant.
The public C ABI reserves zero for success and numbers the 23 errors from one. -/
structure Answer where
  error : Option (Fin 23)
  decls : Word
  hasSorry : Bool
  axioms : Word
  peak : Word

abbrev Reference := List Byte → Nat → Word → Answer

def Answer.tag (r : Answer) : Byte :=
  match r.error with
  | none => 255#8
  | some e => Bits.ofNat 8 e.val

def Answer.errorCode (r : Answer) : Word :=
  match r.error with
  | none => 0#32
  | some e => Bits.ofNat 32 (e.val + 1)

def Answer.status (r : Answer) : U64 :=
  match r.error with
  | none => 0#64
  | some e => if e.val < 3 then 2#64 else 1#64

def flag (b : Bool) : Byte := if b then 1#8 else 0#8

def Answer.field (r : Answer) (x : Call) : Nat → Word
  | 0 => Bits.zext 32 (flag r.error.isNone)
  | 1 => r.errorCode
  | 2 => r.decls
  | 3 => Bits.zext 32 (flag r.hasSorry)
  | 4 => r.axioms
  | 5 => r.peak
  | 6 => x.budget
  | _ => x.memo

/-- Storage obligations become relevant only when the entry validation succeeds.
The caller's data, arena and output must be separate from the local stack. -/
structure Buffers (c : Context) (m : Contents) (x : Call) : Prop where
  size : x.len.toNat = x.data.length
  inputLow : x.input.toNat + x.len.toNat ≤ 2^47
  arenaLow : x.arena.toNat + 4 * x.words.toNat ≤ 2^47
  sysv : x.sp.toNat % 16 = 8
  /-- Six saves, 360 local bytes, a return address and the parser's 18 slots.
  Deeper recursion remains the responsibility of the checker-loop contract. -/
  parserRoom : 70 ≤ x.depth
  constants : ∀ p, rodataImage.base ≤ p → p < rodataImage.stop →
    PointsTo c.space c.fp m .read p [rodataImage.get p]
  constantsApart : ∀ p, rodataImage.base ≤ p → p < rodataImage.stop →
    ¬x.inStack p ∧ ¬x.inArena p ∧ ¬x.inOutput p
  bytes : PointsTo c.space c.fp m .read x.input.toNat x.data
  arena : ∀ p, x.inArena p → ∃ w : Byte,
    PointsTo c.space c.fp m .read p [w] ∧ PointsTo c.space c.fp m .write p [w]
  output : ∀ i, i < 8 → ∃ w : Word, Cell c m (x.field i) w
  low : x.out.toNat + 32 ≤ 2^47
  apart : ∀ p, x.sp.toNat - 8 * (32 + x.depth) ≤ p → p < x.sp.toNat + 8 →
    ¬ Region x.input x.data.length p ∧ ¬ x.inArena p ∧ ¬ x.inOutput p

/-- Exact callee entry using the compiler's Rust ABI, including the hidden
return pointer and the empty slice passed in the two outgoing stack slots. -/
structure CorePre (c : Context) (x : Call) (a : IntRegs) (m : Contents) : Prop where
  valid : x.valid
  buffers : Buffers c m x
  stack : Stack c m x.sp x.ret (32 + x.depth)
  code : programImage.Loaded c m
  rip : a.rip = 0x40e53c#64
  rsp : a.gpr.get .rsp = slot x.sp 32
  ra : Read c m (slot x.sp 32) 0x40d651#64
  rdi : a.gpr.get .rdi = x.result
  rsi : a.gpr.get .rsi = x.input
  rdx : a.gpr.get .rdx = x.len
  rcx : a.gpr.get .rcx = x.arena
  r8 : a.gpr.get .r8 = x.words
  r9 : Bits.zext 32 (a.gpr.get .r9) = x.memo
  ptr : Read c m (slot x.sp 31) 4#64
  count : Read c m (slot x.sp 30) 0#64
  forward : a.flags.df = false

/-- The 176-byte Rust result is private stack storage. Only its eight
subfields read by the assembly wrapper are constrained. -/
structure RustResult (c : Context) (m : Contents) (x : Call) (r : Answer) : Prop where
  budget : Read c m (x.result + 152#64) x.budget
  peak : Read c m (x.result + 156#64) r.peak
  decls : Read c m (x.result + 160#64) r.decls
  memo : Read c m (x.result + 164#64) x.memo
  axioms : Read c m (x.result + 168#64) r.axioms
  accepted : Read c m (x.result + 172#64) (flag r.error.isNone)
  sorryFlag : Read c m (x.result + 173#64) (flag r.hasSorry)
  error : Read c m (x.result + 174#64) r.tag

def coreWrites (x : Call) (la : Nat) : Prop :=
  (x.inStack la ∧ la < x.sp.toNat - 48) ∨ x.inArena la

structure CorePost (c : Context) (x : Call) (r : Answer) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  rip : b.rip = 0x40d651#64
  rsp : b.gpr.get .rsp = slot x.sp 31
  rbx : b.gpr.get .rbx = a.gpr.get .rbx
  rbp : b.gpr.get .rbp = a.gpr.get .rbp
  result : RustResult c n x r
  code : programImage.Loaded c n
  outside : Outside c m n (coreWrites x)

/-- The open checker-loop obligation starts at the CALL target. It says
nothing about the output buffer or the return value of the C wrapper. -/
def CoreRefines (c : Context) (x : Call) (r : Answer) : Prop :=
  ∀ a m, CorePre c x a m → Run c (CorePost c x r a m) a m

structure Pre (c : Context) (x : Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  regs : b = a
  mem : n = m
  code : programImage.Loaded c m
  stack : Stack c m x.sp x.ret (32 + x.depth)
  storage : x.valid → Buffers c m x
  rip : a.rip = 0x40d5fe#64
  rsp : a.gpr.get .rsp = x.sp
  rdi : a.gpr.get .rdi = x.input
  rsi : a.gpr.get .rsi = x.len
  rdx : a.gpr.get .rdx = x.arena
  rcx : a.gpr.get .rcx = x.words
  r8 : Bits.zext 32 (a.gpr.get .r8) = x.memo
  r9 : a.gpr.get .r9 = x.out
  forward : a.flags.df = false

def writes (x : Call) (p : Nat) : Prop :=
  x.inStack p ∨ (x.valid ∧ (x.inArena p ∨ x.inOutput p))

structure Returned (c : Context) (x : Call) (r : Answer) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  rip : b.rip = x.ret
  rsp : b.gpr.get .rsp = x.sp + 8#64
  kept : ∀ g : Gpr, g ∈ [.rbp,.r15,.r14,.r13,.r12,.rbx] → b.gpr.get g = a.gpr.get g
  status : b.gpr.get .rax = if x.valid then r.status else 3#64
  fields : x.valid → ∀ i, i < 8 → Read c n (x.field i) (r.field x i)
  outside : Outside c m n (writes x)
  code : programImage.Loaded c n

/-- Rejected layouts need no checker premise. Otherwise a result at the
Rust call boundary suffices to obtain the public C result, frame and return. -/
def Correct : Prop :=
  ∀ (ref : Reference) (c : Context) (x : Call) (a : IntRegs) (m : Contents),
    let r := ref x.data x.words.toNat x.memo
    (x.valid → CoreRefines c x r) →
    Triple c (Pre c x a m) (Run c (Returned c x r a m))

end X86Verify.Abi
