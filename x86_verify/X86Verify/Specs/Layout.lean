import X86Verify.Machine.Memory
import X86Verify.ProgramImage

/-! Contract for the linked Rust `valid_layout` procedure. The five arguments are arbitrary
machine words. The check requires no mapping or ownership of any of the three buffers. -/
namespace X86Verify.Layout
open X86 X86.User Machine

/-- The address checks made before constructing references. All arithmetic here is in ℕ.
The length limits are `isize::MAX` bytes and `isize::MAX / 4` words. The arena and output
pointers must be four-byte aligned and all three end addresses must fit in usize. The
separation tests apply unchanged when the input or arena has length zero. -/
def Valid (input len arena words out : U64) : Prop :=
  input.toNat ≠ 0 ∧ arena.toNat ≠ 0 ∧ out.toNat ≠ 0 ∧
  arena.toNat % 4 = 0 ∧ out.toNat % 4 = 0 ∧
  len.toNat < 2 ^ 63 ∧ words.toNat < 2 ^ 61 ∧
  input.toNat + len.toNat < 2 ^ 64 ∧
  arena.toNat + words.toNat * 4 < 2 ^ 64 ∧
  out.toNat + 32 < 2 ^ 64 ∧
  (input.toNat + len.toNat ≤ arena.toNat ∨ arena.toNat + words.toNat * 4 ≤ input.toNat) ∧
  (input.toNat + len.toNat ≤ out.toNat ∨ out.toNat + 32 ≤ input.toNat) ∧
  (arena.toNat + words.toNat * 4 ≤ out.toNat ∨ out.toNat + 32 ≤ arena.toNat)

instance (input len arena words out : U64) : Decidable (Valid input len arena words out) := by
  unfold Valid
  infer_instance

/-- Machine state immediately after CALL. The return slot is the only required data read. -/
structure Pre (c : Context) (a : IntRegs) (m : Contents) (sp ret input len arena words out : U64)
    (b : IntRegs) (m' : Contents) : Prop where
  regs : b = a
  mem : m' = m
  rip : b.rip = 0x40d575#64
  code : programImage.Loaded c m'
  rsp : b.gpr.get .rsp = sp
  ra : Read c m' sp ret
  low : ret.toNat < 2 ^ 47
  rdi : b.gpr.get .rdi = input
  rsi : b.gpr.get .rsi = len
  rdx : b.gpr.get .rdx = arena
  rcx : b.gpr.get .rcx = words
  r8 : b.gpr.get .r8 = out

/-- AL is exactly a Rust bool. Every register outside the actual write set is preserved,
as is the direction flag, whichever value the caller supplied. -/
structure Returned (a : IntRegs) (m : Contents) (sp ret input len arena words out : U64)
    (b : IntRegs) (m' : Contents) : Prop where
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = sp + 8#64
  mem : m' = m
  al : Bits.zext 8 (b.gpr.get .rax) = if Valid input len arena words out then 1#8 else 0#8
  kept : ∀ g : Gpr, g ∉ [.rsp, .rax, .rcx, .rdi, .rsi, .r9] → b.gpr.get g = a.gpr.get g
  df : b.flags.df = a.flags.df

def Correct : Prop :=
  ∀ c a m sp ret input len arena words out,
    Triple c (Pre c a m sp ret input len arena words out)
      (Returned a m sp ret input len arena words out)

end X86Verify.Layout
