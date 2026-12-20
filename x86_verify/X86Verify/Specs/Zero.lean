import X86Verify.Specs.Execution
import X86Verify.Machine.Access

/-! The unaligned peak/declaration doubleword spans two aligned words.
The operand is writable for its full length, without an atomicity premise. -/
namespace X86Verify.Zero
open X86 X86.User Machine

def Correct : Prop :=
  ∀ {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {pc next : U64}
    {bs : List Byte} {base : Gpr} {disp p : U64} {sz : Size},
    (sz = .b32 ∨ sz = .b64) →
    Encoding programImage pc next
      (.arithmetic (.alu .and sz
        (.inPlace (.mem .unlocked (operand base disp) (.imm (0#sz.bits)))) .set)) bs →
    programImage.Loaded c m → a.rip = pc → addr a.gpr base disp = p →
    Header.Writable c p (sz.bits / 8) → p.toNat % 4 = 0 →
    (∀ f : Flags, f.df = a.flags.df →
      Run c Q ⟨a.gpr, next, f⟩ (c.store m p (0#sz.bits))) →
    Run c Q a m

end X86Verify.Zero
