import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! The compiled checker's prologue, memo bound, and call to parse_header.
The invalid memo arm starts at 0x40e566. The parser returns to 0x40e593. -/
namespace X86Verify.Front.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i40e53c : Encoding programImage 0x40e53c#64 0x40e53d#64
    (.stack (.push .b64 (.reg (.low .rbp))))
    [0x55] := by pin_instruction

theorem i40e53d : Encoding programImage 0x40e53d#64 0x40e53f#64
    (.stack (.push .b64 (.reg (.low .r15))))
    [0x41, 0x57] := by pin_instruction

theorem i40e53f : Encoding programImage 0x40e53f#64 0x40e541#64
    (.stack (.push .b64 (.reg (.low .r14))))
    [0x41, 0x56] := by pin_instruction

theorem i40e541 : Encoding programImage 0x40e541#64 0x40e543#64
    (.stack (.push .b64 (.reg (.low .r13))))
    [0x41, 0x55] := by pin_instruction

theorem i40e543 : Encoding programImage 0x40e543#64 0x40e545#64
    (.stack (.push .b64 (.reg (.low .r12))))
    [0x41, 0x54] := by pin_instruction

theorem i40e545 : Encoding programImage 0x40e545#64 0x40e546#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i40e546 : Encoding programImage 0x40e546#64 0x40e54d#64
    (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low .rsp) (.imm 0x168#64))) .set))
    [0x48, 0x81, 0xec, 0x68, 0x01, 0x00, 0x00] := by pin_instruction

theorem i40e54d : Encoding programImage 0x40e54d#64 0x40e550#64
    (.move (.mov .b32 (.reg (.low .rbp) (.reg (.low .r9)))))
    [0x44, 0x89, 0xcd] := by pin_instruction

theorem i40e550 : Encoding programImage 0x40e550#64 0x40e553#64
    (.move (.mov .b64 (.reg (.low .rbx) (.reg (.low .rdi)))))
    [0x48, 0x89, 0xfb] := by pin_instruction

theorem i40e553 : Encoding programImage 0x40e553#64 0x40e559#64
    (.move (.mov .b32 (.reg (.low .r15) (.imm 0xffffffff#32))))
    [0x41, 0xbf, 0xff, 0xff, 0xff, 0xff] := by pin_instruction

theorem i40e559 : Encoding programImage 0x40e559#64 0x40e55c#64
    (.arithmetic (.cmp .b64 (.reg (.low .r8) (.reg (.low .r15)))))
    [0x4d, 0x39, 0xf8] := by pin_instruction

theorem i40e55c : Encoding programImage 0x40e55c#64 0x40e560#64
    (.move (.cmovcc .below .b64 (.inPlace .r15) (.reg (.low .r8))))
    [0x4d, 0x0f, 0x42, 0xf8] := by pin_instruction

theorem i40e560 : Encoding programImage 0x40e560#64 0x40e564#64
    (.arithmetic (.cmp .b32 (.reg (.low .r9) (.imm 0x18#32))))
    [0x41, 0x83, 0xf9, 0x18] := by pin_instruction

theorem i40e564 : Encoding programImage 0x40e564#64 0x40e566#64
    (.branch (.jcc .belowOrEqual .b64 0xd#64))
    [0x76, 0x0d] := by pin_instruction

theorem i40e573 : Encoding programImage 0x40e573#64 0x40e576#64
    (.move (.mov .b64 (.reg (.low .r14) (.reg (.low .r8)))))
    [0x4d, 0x89, 0xc6] := by pin_instruction

theorem i40e576 : Encoding programImage 0x40e576#64 0x40e579#64
    (.move (.mov .b64 (.reg (.low .r13) (.reg (.low .rdx)))))
    [0x49, 0x89, 0xd5] := by pin_instruction

theorem i40e579 : Encoding programImage 0x40e579#64 0x40e57c#64
    (.move (.mov .b64 (.reg (.low .r12) (.reg (.low .rsi)))))
    [0x49, 0x89, 0xf4] := by pin_instruction

theorem i40e57c : Encoding programImage 0x40e57c#64 0x40e581#64
    (.move (.mov .b64 (.mem (operand .rsp 0x10#64) (.reg (.low .rcx)))))
    [0x48, 0x89, 0x4c, 0x24, 0x10] := by pin_instruction

theorem i40e581 : Encoding programImage 0x40e581#64 0x40e586#64
    (.move (.mov .b64 (.mem (operand .rsp 0x8#64) (.reg (.low .rbx)))))
    [0x48, 0x89, 0x5c, 0x24, 0x08] := by pin_instruction

theorem i40e586 : Encoding programImage 0x40e586#64 0x40e58b#64
    (.move (.lea .b64 .rbx (operand .rsp 0x18#64)))
    [0x48, 0x8d, 0x5c, 0x24, 0x18] := by pin_instruction

theorem i40e58b : Encoding programImage 0x40e58b#64 0x40e58e#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i40e58e : Encoding programImage 0x40e58e#64 0x40e593#64
    (.branch (.call .b64 0x12da2#64))
    [0xe8, 0xa2, 0x2d, 0x01, 0x00] := by pin_instruction

end X86Verify.Front.Code
