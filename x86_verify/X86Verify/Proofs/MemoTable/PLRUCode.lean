import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! Instruction certificates for the release implementations of plru4_touch and plru4_victim. -/
namespace X86Verify.MemoTable.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i4247ed : Encoding programImage 0x4247ed#64 0x4247f0#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .rdi 0x10#64)))))
    [0x8b, 0x47, 0x10] := by pin_instruction

theorem i4247f0 : Encoding programImage 0x4247f0#64 0x4247f3#64
    (.arithmetic (.test .b64 (.reg (.low .rsi)) (.reg (.low .rsi))))
    [0x48, 0x85, 0xf6] := by pin_instruction

theorem i4247f3 : Encoding programImage 0x4247f3#64 0x4247f5#64
    (.branch (.jcc .equal .b64 0x26#64))
    [0x74, 0x26] := by pin_instruction

theorem i4247f5 : Encoding programImage 0x4247f5#64 0x4247f9#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.imm 0x1#64))))
    [0x48, 0x83, 0xfe, 0x01] := by pin_instruction

theorem i4247f9 : Encoding programImage 0x4247f9#64 0x4247fb#64
    (.branch (.jcc .equal .b64 0x13#64))
    [0x74, 0x13] := by pin_instruction

theorem i4247fb : Encoding programImage 0x4247fb#64 0x424800#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rax) (.imm 0xdfffffff#32))) .set))
    [0x25, 0xff, 0xff, 0xff, 0xdf] := by pin_instruction

theorem i424800 : Encoding programImage 0x424800#64 0x424804#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.imm 0x2#64))))
    [0x48, 0x83, 0xfe, 0x02] := by pin_instruction

theorem i424804 : Encoding programImage 0x424804#64 0x424806#64
    (.branch (.jcc .notEqual .b64 0x22#64))
    [0x75, 0x22] := by pin_instruction

theorem i424806 : Encoding programImage 0x424806#64 0x424809#64
    (.move (.mov .b32 (.mem (operand .rdi 0x10#64) (.reg (.low .rax)))))
    [0x89, 0x47, 0x10] := by pin_instruction

theorem i424809 : Encoding programImage 0x424809#64 0x42480d#64
    (.arithmetic (.alu .or .b8 (.inPlace (.mem .unlocked (operand .rdi 0x3b#64) (.imm 0x20#8))) .set))
    [0x80, 0x4f, 0x3b, 0x20] := by pin_instruction

theorem i42480d : Encoding programImage 0x42480d#64 0x42480e#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i42480e : Encoding programImage 0x42480e#64 0x424813#64
    (.arithmetic (.alu .or .b32 (.inPlace (.reg (.low .rax) (.imm 0x20000000#32))) .set))
    [0x0d, 0x00, 0x00, 0x00, 0x20] := by pin_instruction

theorem i424813 : Encoding programImage 0x424813#64 0x424816#64
    (.move (.mov .b32 (.mem (operand .rdi 0x10#64) (.reg (.low .rax)))))
    [0x89, 0x47, 0x10] := by pin_instruction

theorem i424816 : Encoding programImage 0x424816#64 0x42481a#64
    (.arithmetic (.alu .and .b8 (.inPlace (.mem .unlocked (operand .rdi 0x27#64) (.imm 0xdf#8))) .set))
    [0x80, 0x67, 0x27, 0xdf] := by pin_instruction

theorem i42481a : Encoding programImage 0x42481a#64 0x42481b#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i42481b : Encoding programImage 0x42481b#64 0x424820#64
    (.arithmetic (.alu .or .b32 (.inPlace (.reg (.low .rax) (.imm 0x20000000#32))) .set))
    [0x0d, 0x00, 0x00, 0x00, 0x20] := by pin_instruction

theorem i424820 : Encoding programImage 0x424820#64 0x424823#64
    (.move (.mov .b32 (.mem (operand .rdi 0x10#64) (.reg (.low .rax)))))
    [0x89, 0x47, 0x10] := by pin_instruction

theorem i424823 : Encoding programImage 0x424823#64 0x424827#64
    (.arithmetic (.alu .or .b8 (.inPlace (.mem .unlocked (operand .rdi 0x27#64) (.imm 0x20#8))) .set))
    [0x80, 0x4f, 0x27, 0x20] := by pin_instruction

theorem i424827 : Encoding programImage 0x424827#64 0x424828#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i424828 : Encoding programImage 0x424828#64 0x42482b#64
    (.move (.mov .b32 (.mem (operand .rdi 0x10#64) (.reg (.low .rax)))))
    [0x89, 0x47, 0x10] := by pin_instruction

theorem i42482b : Encoding programImage 0x42482b#64 0x42482f#64
    (.arithmetic (.alu .and .b8 (.inPlace (.mem .unlocked (operand .rdi 0x3b#64) (.imm 0xdf#8))) .set))
    [0x80, 0x67, 0x3b, 0xdf] := by pin_instruction

theorem i42482f : Encoding programImage 0x42482f#64 0x424830#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i424830 : Encoding programImage 0x424830#64 0x424834#64
    (.move (.lea .b64 .rcx (operand .rdi 0x10#64)))
    [0x48, 0x8d, 0x4f, 0x10] := by pin_instruction

theorem i424834 : Encoding programImage 0x424834#64 0x424836#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i424836 : Encoding programImage 0x424836#64 0x42483b#64
    (.move (.mov .b32 (.reg (.low .rdx) (.imm 0x1fffffff#32))))
    [0xba, 0xff, 0xff, 0xff, 0x1f] := by pin_instruction

theorem i42483b : Encoding programImage 0x42483b#64 0x42483f#64
    (.arithmetic (.cmp .b64 (.reg (.low .rax) (.imm 0x4#64))))
    [0x48, 0x83, 0xf8, 0x04] := by pin_instruction

theorem i42483f : Encoding programImage 0x42483f#64 0x424841#64
    (.branch (.jcc .equal .b64 0x14#64))
    [0x74, 0x14] := by pin_instruction

theorem i424841 : Encoding programImage 0x424841#64 0x424844#64
    (.move (.mov .b32 (.reg (.low .r8) (.mem (operand .rcx 0x0#64)))))
    [0x44, 0x8b, 0x01] := by pin_instruction

theorem i424844 : Encoding programImage 0x424844#64 0x424847#64
    (alu .and .b32 .r8 .rdx)
    [0x41, 0x21, 0xd0] := by pin_instruction

theorem i424847 : Encoding programImage 0x424847#64 0x42484a#64
    (.arithmetic (.cmp .b32 (.reg (.low .r8) (.reg (.low .rsi)))))
    [0x41, 0x39, 0xf0] := by pin_instruction

theorem i42484a : Encoding programImage 0x42484a#64 0x42484c#64
    (.branch (.jcc .notEqual .b64 0x27#64))
    [0x75, 0x27] := by pin_instruction

theorem i42484c : Encoding programImage 0x42484c#64 0x42484f#64
    (.arithmetic (.unary .inc .b64 (.inPlace (.reg (.low .rax))) .set))
    [0x48, 0xff, 0xc0] := by pin_instruction

theorem i42484f : Encoding programImage 0x42484f#64 0x424853#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rcx) (.imm 0x14#64))) .set))
    [0x48, 0x83, 0xc1, 0x14] := by pin_instruction

theorem i424853 : Encoding programImage 0x424853#64 0x424855#64
    (.branch (.jmp .b64 0xffffffffffffffe6#64))
    [0xeb, 0xe6] := by pin_instruction

theorem i424855 : Encoding programImage 0x424855#64 0x424859#64
    (.arithmetic (.test .b8 (.mem (operand .rdi 0x13#64)) (.imm 0x20#8)))
    [0xf6, 0x47, 0x13, 0x20] := by pin_instruction

theorem i424859 : Encoding programImage 0x424859#64 0x42485b#64
    (.branch (.jcc .notEqual .b64 0xa#64))
    [0x75, 0x0a] := by pin_instruction

theorem i42485b : Encoding programImage 0x42485b#64 0x42485e#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .rdi 0x24#64)))))
    [0x8b, 0x47, 0x24] := by pin_instruction

theorem i42485e : Encoding programImage 0x42485e#64 0x424861#64
    (.shift (.shift .shr .b32 (.inPlace (.reg (.low .rax))) (.imm 0x1d#8) .set))
    [0xc1, 0xe8, 0x1d] := by pin_instruction

theorem i424861 : Encoding programImage 0x424861#64 0x424864#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rax) (.imm 0x1#32))) .set))
    [0x83, 0xe0, 0x01] := by pin_instruction

theorem i424864 : Encoding programImage 0x424864#64 0x424865#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i424865 : Encoding programImage 0x424865#64 0x424868#64
    (.move (.mov .b8 (.reg (.low .rax) (.mem (operand .rdi 0x3b#64)))))
    [0x8a, 0x47, 0x3b] := by pin_instruction

theorem i424868 : Encoding programImage 0x424868#64 0x42486a#64
    (.arithmetic (.alu .and .b8 (.inPlace (.reg (.low .rax) (.imm 0x20#8))) .set))
    [0x24, 0x20] := by pin_instruction

theorem i42486a : Encoding programImage 0x42486a#64 0x42486c#64
    (.arithmetic (.cmp .b8 (.reg (.low .rax) (.imm 0x1#8))))
    [0x3c, 0x01] := by pin_instruction

theorem i42486c : Encoding programImage 0x42486c#64 0x42486e#64
    (.stack (.push .b64 (.imm 0x3#64)))
    [0x6a, 0x03] := by pin_instruction

theorem i42486e : Encoding programImage 0x42486e#64 0x42486f#64
    (.stack (.pop .b64 (.reg (.low .rax))))
    [0x58] := by pin_instruction

theorem i42486f : Encoding programImage 0x42486f#64 0x424873#64
    (.arithmetic (.withCarry .sbb .b64 (.inPlace (.reg (.low .rax) (.imm 0x0#64)))))
    [0x48, 0x83, 0xd8, 0x00] := by pin_instruction

theorem i424873 : Encoding programImage 0x424873#64 0x424874#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.MemoTable.Code
