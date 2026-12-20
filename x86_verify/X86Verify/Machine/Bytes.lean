import X86Verify.Machine.Exec
import X86.Proofs.Encode.Portable
import X86.Proofs.Encode.Forms.General
import X86.Proofs.Encode.Forms.Arithmetic

/-!
Check candidate bytes against the executable image, then instantiate Rattle's portable
encoding proof for just the instruction families in use. The assembler may choose any
portable spelling of an instruction, including a longer displacement than strictly needed.
-/
namespace X86Verify.Machine
open X86 X86.User

def IntegerFamily : Instr → Prop
  | .move _ | .stack _ | .branch _ | .string _ | .arithmetic _ | .shift _ | .bitOps _ => True
  | _ => False

private theorem integerForms {i : Instr} (family : IntegerFamily i) :
    Encode.Good i (Encode.forms i) := by
  cases i
  case move x => exact Encode.decodes.move x
  case stack x => exact Encode.decodes.stack x
  case branch x => exact Encode.decodes.branch x
  case string x => exact Encode.decodes.string x
  case arithmetic x => exact Encode.decodes.arithmetic x
  case shift x => exact Encode.decodes.shift x
  case bitOps x => exact Encode.decodes.bitOps x
  all_goals exact False.elim family

theorem Encoding.portable {image : Image} {pc next : U64} {i : Instr} {bytes : List Byte}
    (first : image.base ≤ pc.toNat)
    (last : pc.toNat + bytes.length ≤ image.stop)
    (low : pc.toNat + bytes.length ≤ 2 ^ 47)
    (pin : (List.range' pc.toNat bytes.length).map image.get = bytes)
    (after : pc + Bits.ofNat 64 bytes.length = next)
    (family : IntegerFamily i)
    (portable : bytes ∈ portableEncodings (Encode.baseline .long64 [.cmov]) i) :
    Encoding image pc next i bytes := by
  refine ⟨first, last, low, pin, after, fun cpu supported apx => ?_⟩
  let d : Decode.Dialect := ⟨cpu, .long64, apx, false⟩
  have ext : d.Extends (Encode.baseline .long64 [.cmov]) :=
    Encode.extends_baseline (by simp [d, supported])
  have encoded := Encode.encodings_of_portable ext portable
  obtain ⟨n, _, member⟩ := List.mem_flatMap.1 encoded
  obtain ⟨form, ok, fits⟩ := List.mem_filterMap.1 member
  exact (integerForms family).all form ok n d bytes fits

macro "pin_instruction" : tactic =>
  `(tactic| exact X86Verify.Machine.Encoding.portable (by decide) (by decide)
    (by decide) (by decide +kernel) rfl True.intro (by decide +kernel))

end X86Verify.Machine
