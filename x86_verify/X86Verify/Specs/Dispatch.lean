import X86Verify.Specs.Front
import X86Verify.Specs.Outcome

/-!
The two remaining calls in check_lkir_in_arena. Body validation either
rejects the file or leaves a view descriptor for the checker. The two
contracts share a predicate on the validator's return memory. The code
between them must preserve that memory outside two outgoing argument slots.

The early errors and their order follow the public Rust entry point. No
correspondence hypothesis is needed for either loop on those paths.
-/
namespace X86Verify.Dispatch
open X86 X86.User Machine

def exprs (x : Abi.Call) := (Front.header x.data).counts.exprs

def early (x : Abi.Call) : Option (Fin 23) :=
  if 24 < x.memo.toNat then some 2
  else if ((Front.header x.data).error x.len).isSome then some 1
  else if x.words.toNat < (exprs x).toNat then some 0
  else none

def withPeak (x : Abi.Call) (r : Abi.Answer) : Abi.Answer :=
  { r with peak := if r.peak.toNat < (exprs x).toNat then exprs x else r.peak }

/-- A missing view indicates an error validating the body. -/
def afterValidation (x : Abi.Call) : Option Abi.Answer → Abi.Answer
  | none => Outcome.answer 1
  | some r => withPeak x r

def response (x : Abi.Call) (v : Option Abi.Answer) : Abi.Answer :=
  match early x with
  | some e => Outcome.answer e
  | none => afterValidation x v

/-- The view occupies 224 bytes, just below the six saved registers. -/
def viewPtr (x : Abi.Call) := slot x.sp 66

def localWrites (x : Abi.Call) (p : Nat) :=
  (x.inStack p ∧ p < (slot x.sp 84).toNat) ∨ x.inArena p

def validateWrites (x : Abi.Call) (p : Nat) :=
  localWrites x p ∨ Region (viewPtr x) 224 p

def checkWrites (x : Abi.Call) (p : Nat) :=
  localWrites x p ∨ Region x.result 176 p

def outgoing (x : Abi.Call) (p : Nat) :=
  Region (slot x.sp 83) 8 p ∨ Region (slot x.sp 84) 8 p

structure Enter (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (pc ret : U64) : Prop where
  code : programImage.Loaded c m
  stack : Stack c m x.sp x.ret (32 + x.depth)
  valid : x.valid
  ready : early x = none
  rip : a.rip = pc
  rsp : a.gpr.get .rsp = slot x.sp 84
  retAddr : Read c m (slot x.sp 84) ret
  forward : a.flags.df = false

/-- Arguments of IrView::validate(bytes, scratch) after CALL. -/
structure ValidateEntry (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents) : Prop
    extends Enter c x a m 0x4219db#64 0x40e60a#64 where
  buffers : Abi.Buffers c m x
  dst : a.gpr.get .rdi = viewPtr x
  input : a.gpr.get .rsi = x.input
  len : a.gpr.get .rdx = x.len
  scratch : a.gpr.get .rcx = x.arena
  count : a.gpr.get .r8 = Bits.zext 64 (exprs x)

structure Back (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (pc : U64) (allowed : Nat → Prop) (b : IntRegs) (n : Contents) : Prop where
  code : programImage.Loaded c n
  rip : b.rip = pc
  rsp : b.gpr.get .rsp = slot x.sp 83
  kept : Header.Kept a b
  outside : Outside c m n allowed

structure Validated (c : Context) (x : Abi.Call) (view : Contents → Prop)
    (v : Option Abi.Answer) (a : IntRegs) (m : Contents) (b : IntRegs) (n : Contents) : Prop
    extends Back c x a m 0x40e60a#64 (validateWrites x) b n where
  tag : match v with
    | none => Read c n (viewPtr x) 0#64
    | some _ => (∃ p : U64, Read c n (viewPtr x) p ∧ p ≠ 0#64) ∧ view n

/-- Arguments of check_ir_view_in_arena(view, arena, config, empty_names).
The untrusted predicate describes the state after successful validation.
Only the empty slice length and return address are subsequently written. -/
structure CheckEntry (c : Context) (x : Abi.Call) (view : Contents → Prop)
    (a : IntRegs) (m : Contents) : Prop
    extends Enter c x a m 0x40e66a#64 0x40e642#64 where
  validated : ∃ n, view n ∧ Outside c n m (outgoing x)
  dst : a.gpr.get .rdi = x.result
  viewAddr : a.gpr.get .rsi = viewPtr x
  arena : a.gpr.get .rdx = x.arena
  count : a.gpr.get .rcx = x.words
  memo : Bits.zext 32 (a.gpr.get .r8) = x.memo
  ptr : a.gpr.get .r9 = 4#64
  len : Read c m (slot x.sp 83) 0#64

structure Checked (c : Context) (x : Abi.Call) (r : Abi.Answer)
    (a : IntRegs) (m : Contents) (b : IntRegs) (n : Contents) : Prop
    extends Back c x a m 0x40e642#64 (checkWrites x) b n where
  result : Abi.RustResult c n x r

/-- Only the two calls below remain open. The common continuation and
the public result fields are derived by the surrounding machine proof. -/
def Loops (c : Context) (x : Abi.Call) (v : Option Abi.Answer) : Prop :=
  ∃ view : Contents → Prop,
    (∀ a m, ValidateEntry c x a m → Run c (Validated c x view v a m) a m) ∧
    (∀ r, v = some r → ∀ a m, CheckEntry c x view a m → Run c (Checked c x r a m) a m)

def Correct : Prop :=
  ∀ c x v, (early x = none → Loops c x v) → Abi.CoreRefines c x (response x v)

abbrev Body := List Byte → Nat → Abi.Word → Option Abi.Answer

def Linked : Prop :=
  ∀ (body : Body) c (x : Abi.Call) a m,
    let v := body x.data x.words.toNat x.memo
    (x.valid → early x = none → Loops c x v) →
    Triple c (Abi.Pre c x a m) (Run c (Abi.Returned c x (response x v) a m))

/-- Valid buffers whose entry checks fail reach the caller with status 2
and all eight fields. Layout errors still take priority and return 3. -/
def EarlyReturn : Prop :=
  ∀ c x e a m, early x = some e →
    Triple c (Abi.Pre c x a m) (Run c (Abi.Returned c x (Outcome.answer e) a m))

end X86Verify.Dispatch
