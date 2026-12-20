import X86Verify.Specs.Abi

/-! The linked CheckOutcome::error, from the Rust call to its return in
check_lkir_in_arena. Only the low byte of the error register is live. -/
namespace X86Verify.Outcome
open X86 X86.User Machine

def answer (e : Fin 23) : Abi.Answer :=
  { error := some e, decls := 0#32, hasSorry := false, axioms := 0#32, peak := 0#32 }

structure Entry (c : Context) (x : Abi.Call) (e : Fin 23) (src : U64)
    (a : IntRegs) (m : Contents) : Prop where
  code : programImage.Loaded c m
  rip : a.rip = 0x41d5e3#64
  forward : a.flags.df = false
  rdi : a.gpr.get .rdi = x.result
  rsi : Bits.zext 8 (a.gpr.get .rsi) = Bits.ofNat 8 e.val
  rdx : a.gpr.get .rdx = src
  rcx : Bits.zext 32 (a.gpr.get .rcx) = x.budget
  r8 : Bits.zext 32 (a.gpr.get .r8) = x.memo
  rsp : a.gpr.get .rsp = slot x.sp 84
  stack : Stack c m (slot x.sp 84) 0x40e5b3#64 1
  source : Header.Writable c src 56
  output : Header.Writable c x.result 176
  aligned : x.result.toNat % 8 = 0
  above : (slot x.sp 84).toNat + 8 ≤ src.toNat
  below : src.toNat + 56 ≤ x.result.toNat

def writes (x : Abi.Call) (p : Nat) : Prop :=
  Scratch (slot x.sp 84) 1 p ∨ Region x.result 176 p

structure Returned (c : Context) (x : Abi.Call) (e : Fin 23) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  result : Abi.RustResult c n x (answer e)
  code : programImage.Loaded c n
  kept : Header.Kept a b
  rip : b.rip = 0x40e5b3#64
  rsp : b.gpr.get .rsp = slot x.sp 83
  outside : Outside c m n (writes x)

def Correct : Prop :=
  ∀ c x e src a m, Entry c x e src a m → Run c (Returned c x e a m) a m

end X86Verify.Outcome
