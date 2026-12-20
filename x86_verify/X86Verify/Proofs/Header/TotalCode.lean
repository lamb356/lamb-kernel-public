import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! The complete linked IrHeader.total_bytes body. Each certificate checks the loaded bytes and the hardware decoder. -/
namespace X86Verify.Header.Code
open X86 X86.User Machine

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem i40f821 : Encoding programImage 0x40f821#64 0x40f824#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rdi)))))
    [0x48, 0x89, 0xf8] := by pin_instruction

theorem i40f824 : Encoding programImage 0x40f824#64 0x40f827#64
    (.move (.mov .b32 (.reg (.low .rcx) (.mem (operand .rsi 0x2c#64)))))
    [0x8b, 0x4e, 0x2c] := by pin_instruction

theorem i40f827 : Encoding programImage 0x40f827#64 0x40f82a#64
    (.move (.mov .b32 (.reg (.low .rdx) (.mem (operand .rsi 0x20#64)))))
    [0x8b, 0x56, 0x20] := by pin_instruction

theorem i40f82a : Encoding programImage 0x40f82a#64 0x40f82d#64
    (alu .add .b64 .rdx .rcx)
    [0x48, 0x01, 0xca] := by pin_instruction

theorem i40f82d : Encoding programImage 0x40f82d#64 0x40f831#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rdx))) (.imm 0x5#8) .set))
    [0x48, 0xc1, 0xe2, 0x05] := by pin_instruction

theorem i40f831 : Encoding programImage 0x40f831#64 0x40f834#64
    (.move (.mov .b32 (.reg (.low .rcx) (.mem (operand .rsi 0x24#64)))))
    [0x8b, 0x4e, 0x24] := by pin_instruction

theorem i40f834 : Encoding programImage 0x40f834#64 0x40f837#64
    (.move (.mov .b32 (.reg (.low .rdi) (.mem (operand .rsi 0x28#64)))))
    [0x8b, 0x7e, 0x28] := by pin_instruction

theorem i40f837 : Encoding programImage 0x40f837#64 0x40f83b#64
    (.move (.mov .b32 (.reg (.low .r8) (.mem (operand .rsi 0x1c#64)))))
    [0x44, 0x8b, 0x46, 0x1c] := by pin_instruction

theorem i40f83b : Encoding programImage 0x40f83b#64 0x40f83f#64
    (.arithmetic (.imulImm .b64 .r8 (.reg (.low .r8)) 0x18#64 .set))
    [0x4d, 0x6b, 0xc0, 0x18] := by pin_instruction

theorem i40f83f : Encoding programImage 0x40f83f#64 0x40f843#64
    (.move (.mov .b32 (.reg (.low .r9) (.mem (operand .rsi 0x14#64)))))
    [0x44, 0x8b, 0x4e, 0x14] := by pin_instruction

theorem i40f843 : Encoding programImage 0x40f843#64 0x40f847#64
    (.move (.mov .b32 (.reg (.low .r10) (.mem (operand .rsi 0x18#64)))))
    [0x44, 0x8b, 0x56, 0x18] := by pin_instruction

theorem i40f847 : Encoding programImage 0x40f847#64 0x40f84a#64
    (alu .add .b64 .r10 .r9)
    [0x4d, 0x01, 0xca] := by pin_instruction

theorem i40f84a : Encoding programImage 0x40f84a#64 0x40f84e#64
    (.move (.mov .b32 (.reg (.low .r9) (.mem (operand .rsi 0x10#64)))))
    [0x44, 0x8b, 0x4e, 0x10] := by pin_instruction

theorem i40f84e : Encoding programImage 0x40f84e#64 0x40f852#64
    (.arithmetic (.imulImm .b64 .r9 (.reg (.low .r9)) 0xc#64 .set))
    [0x4d, 0x6b, 0xc9, 0x0c] := by pin_instruction

theorem i40f852 : Encoding programImage 0x40f852#64 0x40f856#64
    (.move (.mov .b32 (.reg (.low .r11) (.mem (operand .rsi 0x8#64)))))
    [0x44, 0x8b, 0x5e, 0x08] := by pin_instruction

theorem i40f856 : Encoding programImage 0x40f856#64 0x40f859#64
    (.move (.mov .b32 (.reg (.low .rsi) (.mem (operand .rsi 0xc#64)))))
    [0x8b, 0x76, 0x0c] := by pin_instruction

theorem i40f859 : Encoding programImage 0x40f859#64 0x40f85c#64
    (alu .add .b64 .rsi .rcx)
    [0x48, 0x01, 0xce] := by pin_instruction

theorem i40f85c : Encoding programImage 0x40f85c#64 0x40f860#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rsi))) (.imm 0x4#8) .set))
    [0x48, 0xc1, 0xe6, 0x04] := by pin_instruction

theorem i40f860 : Encoding programImage 0x40f860#64 0x40f864#64
    (.move (.lea .b64 .rcx (operand .rdx 0x0#64 (some ⟨.rdi, .x8⟩))))
    [0x48, 0x8d, 0x0c, 0xfa] := by pin_instruction

theorem i40f864 : Encoding programImage 0x40f864#64 0x40f867#64
    (alu .add .b64 .rcx .r8)
    [0x4c, 0x01, 0xc1] := by pin_instruction

theorem i40f867 : Encoding programImage 0x40f867#64 0x40f86a#64
    (alu .add .b64 .rcx .r9)
    [0x4c, 0x01, 0xc9] := by pin_instruction

theorem i40f86a : Encoding programImage 0x40f86a#64 0x40f86e#64
    (.move (.lea .b64 .rcx (operand .rcx 0x0#64 (some ⟨.r10, .x4⟩))))
    [0x4a, 0x8d, 0x0c, 0x91] := by pin_instruction

theorem i40f86e : Encoding programImage 0x40f86e#64 0x40f871#64
    (alu .add .b64 .rcx .r11)
    [0x4c, 0x01, 0xd9] := by pin_instruction

theorem i40f871 : Encoding programImage 0x40f871#64 0x40f874#64
    (alu .add .b64 .rcx .rsi)
    [0x48, 0x01, 0xf1] := by pin_instruction

theorem i40f874 : Encoding programImage 0x40f874#64 0x40f878#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rcx) (.imm 0x40#64))) .set))
    [0x48, 0x83, 0xc1, 0x40] := by pin_instruction

theorem i40f878 : Encoding programImage 0x40f878#64 0x40f87c#64
    (.move (.mov .b64 (.mem (operand .rax 0x8#64) (.reg (.low .rcx)))))
    [0x48, 0x89, 0x48, 0x08] := by pin_instruction

theorem i40f87c : Encoding programImage 0x40f87c#64 0x40f87f#64
    (.move (.mov .b8 (.mem (operand .rax 0x0#64) (.imm 0xff#8))))
    [0xc6, 0x00, 0xff] := by pin_instruction

theorem i40f87f : Encoding programImage 0x40f87f#64 0x40f880#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.Header.Code
