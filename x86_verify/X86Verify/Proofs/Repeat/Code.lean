import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! The two REP encodings in the linked CheckOutcome.error routine. -/
namespace X86Verify.Repeat.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i41d612 : Encoding programImage 0x41d612#64 0x41d614#64
    (.string ⟨.movs .ds .counted, .b8, .b64⟩)
    [0xf3, 0xa4] := by pin_instruction

theorem i41d63f : Encoding programImage 0x41d63f#64 0x41d641#64
    (.string ⟨.stos .counted, .b8, .b64⟩)
    [0xf3, 0xaa] := by pin_instruction

end X86Verify.Repeat.Code
