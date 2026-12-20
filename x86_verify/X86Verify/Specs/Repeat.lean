import X86Verify.Specs.Execution

/-! The two forward REP instructions in CheckOutcome.error. Each region
may contain arbitrary bytes. The caller needs the bounds on writes and
the registers that remain live across these instructions. -/
namespace X86Verify.Repeat
open X86 X86.User Machine

structure Result (c : Context) (a : IntRegs) (m : Contents) (dst : U64)
    (count : Nat) (next : U64) (b : IntRegs) (n : Contents) : Prop where
  rip : b.rip = next
  kept : Header.Kept a b
  rsp : b.gpr.get .rsp = a.gpr.get .rsp
  rax : b.gpr.get .rax = a.gpr.get .rax
  r8 : b.gpr.get .r8 = a.gpr.get .r8
  r9 : b.gpr.get .r9 = a.gpr.get .r9
  code : programImage.Loaded c n
  frame : Outside c m n (Region dst count)

def MoveCorrect : Prop :=
  ∀ (c : Context) (a : IntRegs) (m : Contents) (src dst : U64),
    programImage.Loaded c m → a.rip = 0x41d612#64 → a.flags.df = false →
    a.gpr.get .rcx = 56#64 → a.gpr.get .rsi = src → a.gpr.get .rdi = dst →
    Header.Writable c src 56 → Header.Writable c dst 56 → src.toNat + 56 ≤ dst.toNat →
    Run c (Result c a m dst 56 0x41d614#64) a m

def StoreCorrect : Prop :=
  ∀ (c : Context) (a : IntRegs) (m : Contents) (dst : U64),
    programImage.Loaded c m → a.rip = 0x41d63f#64 → a.flags.df = false →
    a.gpr.get .rcx = 72#64 → Bits.zext 8 (a.gpr.get .rax) = 0#8 → a.gpr.get .rdi = dst →
    Header.Writable c dst 72 →
    Run c (Result c a m dst 72 0x41d641#64) a m

def Correct : Prop := MoveCorrect ∧ StoreCorrect

end X86Verify.Repeat
