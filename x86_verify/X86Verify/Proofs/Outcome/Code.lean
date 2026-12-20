import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! Scalar instruction certificates for CheckOutcome::error. The two REP
instructions are certified with their respective execution rules. -/
namespace X86Verify.Outcome.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i41d5e3 : Encoding programImage 0x41d5e3#64 0x41d5e6#64
    (.move (.mov .b64 (.reg (.low .r9) (.reg (.low .rdi)))))
    [0x49, 0x89, 0xf9] := by pin_instruction

theorem i41d5e6 : Encoding programImage 0x41d5e6#64 0x41d5e8#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i41d5e8 : Encoding programImage 0x41d5e8#64 0x41d5ee#64
    (.move (.mov .b8 (.mem (operand .rdi 0xac#64) (.reg (.low .rax)))))
    [0x88, 0x87, 0xac, 0x00, 0x00, 0x00] := by pin_instruction

theorem i41d5ee : Encoding programImage 0x41d5ee#64 0x41d5f4#64
    (.move (.mov .b32 (.mem (operand .rdi 0x98#64) (.reg (.low .rcx)))))
    [0x89, 0x8f, 0x98, 0x00, 0x00, 0x00] := by pin_instruction

theorem i41d5f4 : Encoding programImage 0x41d5f4#64 0x41d5fc#64
    (.arithmetic (.alu .and .b64
      (.inPlace (.mem .unlocked (operand .rdi 0x9c#64) (.imm 0#64))) .set))
    [0x48, 0x83, 0xa7, 0x9c, 0x00, 0x00, 0x00, 0x00] := by pin_instruction

theorem i41d5fc : Encoding programImage 0x41d5fc#64 0x41d601#64
    (.arithmetic (.alu .and .b64
      (.inPlace (.mem .unlocked (operand .rdi 0x48#64) (.imm 0#64))) .set))
    [0x48, 0x83, 0x67, 0x48, 0x00] := by pin_instruction

theorem i41d601 : Encoding programImage 0x41d601#64 0x41d608#64
    (.move (.mov .b8 (.mem (operand .rdi 0xae#64) (.reg (.low .rsi)))))
    [0x40, 0x88, 0xb7, 0xae, 0x00, 0x00, 0x00] := by pin_instruction

theorem i41d608 : Encoding programImage 0x41d608#64 0x41d60c#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rdi) (.imm 0x10#64))) .set))
    [0x48, 0x83, 0xc7, 0x10] := by pin_instruction

theorem i41d60c : Encoding programImage 0x41d60c#64 0x41d60e#64
    (.stack (.push .b64 (.imm 0x38#64)))
    [0x6a, 0x38] := by pin_instruction

theorem i41d60e : Encoding programImage 0x41d60e#64 0x41d60f#64
    (.stack (.pop .b64 (.reg (.low .rcx))))
    [0x59] := by pin_instruction

theorem i41d60f : Encoding programImage 0x41d60f#64 0x41d612#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .rdx)))))
    [0x48, 0x89, 0xd6] := by pin_instruction

theorem i41d614 : Encoding programImage 0x41d614#64 0x41d618#64
    (.arithmetic (.alu .and .b32
      (.inPlace (.mem .unlocked (operand .r9 0x0#64) (.imm 0#32))) .set))
    [0x41, 0x83, 0x21, 0x00] := by pin_instruction

theorem i41d618 : Encoding programImage 0x41d618#64 0x41d61d#64
    (.arithmetic (.alu .and .b32
      (.inPlace (.mem .unlocked (operand .r9 0x8#64) (.imm 0#32))) .set))
    [0x41, 0x83, 0x61, 0x08, 0x00] := by pin_instruction

theorem i41d61d : Encoding programImage 0x41d61d#64 0x41d624#64
    (.move (.mov .b8 (.mem (operand .r9 0xad#64) (.reg (.low .rax)))))
    [0x41, 0x88, 0x81, 0xad, 0x00, 0x00, 0x00] := by pin_instruction

theorem i41d624 : Encoding programImage 0x41d624#64 0x41d62b#64
    (.move (.mov .b32 (.mem (operand .r9 0xa4#64) (.reg (.low .r8)))))
    [0x45, 0x89, 0x81, 0xa4, 0x00, 0x00, 0x00] := by pin_instruction

theorem i41d62b : Encoding programImage 0x41d62b#64 0x41d633#64
    (.arithmetic (.alu .and .b32
      (.inPlace (.mem .unlocked (operand .r9 0xa8#64) (.imm 0#32))) .set))
    [0x41, 0x83, 0xa1, 0xa8, 0x00, 0x00, 0x00, 0x00] := by pin_instruction

theorem i41d633 : Encoding programImage 0x41d633#64 0x41d636#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .r9)))))
    [0x4c, 0x89, 0xcf] := by pin_instruction

theorem i41d636 : Encoding programImage 0x41d636#64 0x41d63a#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rdi) (.imm 0x50#64))) .set))
    [0x48, 0x83, 0xc7, 0x50] := by pin_instruction

theorem i41d63a : Encoding programImage 0x41d63a#64 0x41d63c#64
    (.stack (.push .b64 (.imm 0x48#64)))
    [0x6a, 0x48] := by pin_instruction

theorem i41d63c : Encoding programImage 0x41d63c#64 0x41d63d#64
    (.stack (.pop .b64 (.reg (.low .rcx))))
    [0x59] := by pin_instruction

theorem i41d63d : Encoding programImage 0x41d63d#64 0x41d63f#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i41d641 : Encoding programImage 0x41d641#64 0x41d644#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .r9)))))
    [0x4c, 0x89, 0xc8] := by pin_instruction

theorem i41d644 : Encoding programImage 0x41d644#64 0x41d645#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.Outcome.Code
