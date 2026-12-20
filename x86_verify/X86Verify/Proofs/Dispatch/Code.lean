import X86Verify.Machine.Arithmetic
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! The rest of check_lkir_in_arena, including its three interior CALL
targets and all paths to the common return sequence. -/
namespace X86Verify.Dispatch.Code
open X86 X86.User X86.Insn Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i40e566 : Encoding programImage 0x40e566#64 0x40e56b#64
    (.move (.lea .b64 .rdx (operand .rsp 0x50#64)))
    [0x48, 0x8d, 0x54, 0x24, 0x50] := by pin_instruction

theorem i40e56b : Encoding programImage 0x40e56b#64 0x40e56e#64
    (.move (.mov .b8 (.mem (operand .rdx 0x0#64) (.imm 0xff#8))))
    [0xc6, 0x02, 0xff] := by pin_instruction

theorem i40e56e : Encoding programImage 0x40e56e#64 0x40e570#64
    (.stack (.push .b64 (.imm 0x2#64)))
    [0x6a, 0x02] := by pin_instruction

theorem i40e570 : Encoding programImage 0x40e570#64 0x40e571#64
    (.stack (.pop .b64 (.reg (.low .rsi))))
    [0x5e] := by pin_instruction

theorem i40e571 : Encoding programImage 0x40e571#64 0x40e573#64
    (.branch (.jmp .b64 0x32#64))
    [0xeb, 0x32] := by pin_instruction

theorem i40e593 : Encoding programImage 0x40e593#64 0x40e596#64
    (.arithmetic (.cmp .b8 (.mem (operand .rbx 0x0#64) (.imm 0xff#8))))
    [0x80, 0x3b, 0xff] := by pin_instruction

theorem i40e596 : Encoding programImage 0x40e596#64 0x40e598#64
    (.branch (.jcc .equal .b64 0x30#64))
    [0x74, 0x30] := by pin_instruction

theorem i40e598 : Encoding programImage 0x40e598#64 0x40e59a#64
    (.stack (.push .b64 (.imm 0x1#64)))
    [0x6a, 0x01] := by pin_instruction

theorem i40e59a : Encoding programImage 0x40e59a#64 0x40e59b#64
    (.stack (.pop .b64 (.reg (.low .rsi))))
    [0x5e] := by pin_instruction

theorem i40e59b : Encoding programImage 0x40e59b#64 0x40e5a0#64
    (.move (.lea .b64 .rdx (operand .rsp 0x18#64)))
    [0x48, 0x8d, 0x54, 0x24, 0x18] := by pin_instruction

theorem i40e5a0 : Encoding programImage 0x40e5a0#64 0x40e5a5#64
    (.move (.mov .b64 (.reg (.low .rbx) (.mem (operand .rsp 0x8#64)))))
    [0x48, 0x8b, 0x5c, 0x24, 0x08] := by pin_instruction

theorem i40e5a5 : Encoding programImage 0x40e5a5#64 0x40e5a8#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i40e5a8 : Encoding programImage 0x40e5a8#64 0x40e5ab#64
    (.move (.mov .b32 (.reg (.low .rcx) (.reg (.low .r15)))))
    [0x44, 0x89, 0xf9] := by pin_instruction

theorem i40e5ab : Encoding programImage 0x40e5ab#64 0x40e5ae#64
    (.move (.mov .b32 (.reg (.low .r8) (.reg (.low .rbp)))))
    [0x41, 0x89, 0xe8] := by pin_instruction

theorem i40e5ae : Encoding programImage 0x40e5ae#64 0x40e5b3#64
    (.branch (.call .b64 0xf030#64))
    [0xe8, 0x30, 0xf0, 0x00, 0x00] := by pin_instruction

theorem i40e5b3 : Encoding programImage 0x40e5b3#64 0x40e5b6#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xd8] := by pin_instruction

theorem i40e5b6 : Encoding programImage 0x40e5b6#64 0x40e5bd#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rsp) (.imm 0x168#64))) .set))
    [0x48, 0x81, 0xc4, 0x68, 0x01, 0x00, 0x00] := by pin_instruction

theorem i40e5bd : Encoding programImage 0x40e5bd#64 0x40e5be#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i40e5be : Encoding programImage 0x40e5be#64 0x40e5c0#64
    (.stack (.pop .b64 (.reg (.low .r12))))
    [0x41, 0x5c] := by pin_instruction

theorem i40e5c0 : Encoding programImage 0x40e5c0#64 0x40e5c2#64
    (.stack (.pop .b64 (.reg (.low .r13))))
    [0x41, 0x5d] := by pin_instruction

theorem i40e5c2 : Encoding programImage 0x40e5c2#64 0x40e5c4#64
    (.stack (.pop .b64 (.reg (.low .r14))))
    [0x41, 0x5e] := by pin_instruction

theorem i40e5c4 : Encoding programImage 0x40e5c4#64 0x40e5c6#64
    (.stack (.pop .b64 (.reg (.low .r15))))
    [0x41, 0x5f] := by pin_instruction

theorem i40e5c6 : Encoding programImage 0x40e5c6#64 0x40e5c7#64
    (.stack (.pop .b64 (.reg (.low .rbp))))
    [0x5d] := by pin_instruction

theorem i40e5c7 : Encoding programImage 0x40e5c7#64 0x40e5c8#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i40e5c8 : Encoding programImage 0x40e5c8#64 0x40e5cd#64
    (.move (.mov .b32 (.reg (.low .r8) (.mem (operand .rsp 0x38#64)))))
    [0x44, 0x8b, 0x44, 0x24, 0x38] := by pin_instruction

theorem i40e5cd : Encoding programImage 0x40e5cd#64 0x40e5d0#64
    (.arithmetic (.cmp .b64 (.reg (.low .r14) (.reg (.low .r8)))))
    [0x4d, 0x39, 0xc6] := by pin_instruction

theorem i40e5d0 : Encoding programImage 0x40e5d0#64 0x40e5d2#64
    (.branch (.jcc .aboveOrEqual .b64 0x17#64))
    [0x73, 0x17] := by pin_instruction

theorem i40e5d2 : Encoding programImage 0x40e5d2#64 0x40e5d7#64
    (.move (.lea .b64 .rdx (operand .rsp 0x50#64)))
    [0x48, 0x8d, 0x54, 0x24, 0x50] := by pin_instruction

theorem i40e5d7 : Encoding programImage 0x40e5d7#64 0x40e5da#64
    (.move (.mov .b8 (.mem (operand .rdx 0x0#64) (.imm 0xff#8))))
    [0xc6, 0x02, 0xff] := by pin_instruction

theorem i40e5da : Encoding programImage 0x40e5da#64 0x40e5df#64
    (.move (.mov .b64 (.reg (.low .rbx) (.mem (operand .rsp 0x8#64)))))
    [0x48, 0x8b, 0x5c, 0x24, 0x08] := by pin_instruction

theorem i40e5df : Encoding programImage 0x40e5df#64 0x40e5e2#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i40e5e2 : Encoding programImage 0x40e5e2#64 0x40e5e4#64
    (.arithmetic (.alu .xor .b32 (.inPlace (.reg (.low .rsi) (.reg (.low .rsi)))) .set))
    [0x31, 0xf6] := by pin_instruction

theorem i40e5e4 : Encoding programImage 0x40e5e4#64 0x40e5e7#64
    (.move (.mov .b32 (.reg (.low .rcx) (.reg (.low .r14)))))
    [0x44, 0x89, 0xf1] := by pin_instruction

theorem i40e5e7 : Encoding programImage 0x40e5e7#64 0x40e5e9#64
    (.branch (.jmp .b64 0xffffffffffffffc2#64))
    [0xeb, 0xc2] := by pin_instruction

theorem i40e5e9 : Encoding programImage 0x40e5e9#64 0x40e5f1#64
    (.move (.lea .b64 .rbx (operand .rsp 0x88#64)))
    [0x48, 0x8d, 0x9c, 0x24, 0x88, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40e5f1 : Encoding programImage 0x40e5f1#64 0x40e5f4#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i40e5f4 : Encoding programImage 0x40e5f4#64 0x40e5f7#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .r12)))))
    [0x4c, 0x89, 0xe6] := by pin_instruction

theorem i40e5f7 : Encoding programImage 0x40e5f7#64 0x40e5fa#64
    (.move (.mov .b64 (.reg (.low .rdx) (.reg (.low .r13)))))
    [0x4c, 0x89, 0xea] := by pin_instruction

theorem i40e5fa : Encoding programImage 0x40e5fa#64 0x40e5ff#64
    (.move (.mov .b64 (.reg (.low .r12) (.mem (operand .rsp 0x10#64)))))
    [0x4c, 0x8b, 0x64, 0x24, 0x10] := by pin_instruction

theorem i40e5ff : Encoding programImage 0x40e5ff#64 0x40e602#64
    (.move (.mov .b64 (.reg (.low .rcx) (.reg (.low .r12)))))
    [0x4c, 0x89, 0xe1] := by pin_instruction

theorem i40e602 : Encoding programImage 0x40e602#64 0x40e605#64
    (.move (.mov .b64 (.reg (.low .r13) (.reg (.low .r8)))))
    [0x4d, 0x89, 0xc5] := by pin_instruction

theorem i40e605 : Encoding programImage 0x40e605#64 0x40e60a#64
    (.branch (.call .b64 0x133d1#64))
    [0xe8, 0xd1, 0x33, 0x01, 0x00] := by pin_instruction

theorem i40e60a : Encoding programImage 0x40e60a#64 0x40e60e#64
    (.arithmetic (.cmp .b64 (.mem (operand .rbx 0x0#64) (.imm 0x0#64))))
    [0x48, 0x83, 0x3b, 0x00] := by pin_instruction

theorem i40e60e : Encoding programImage 0x40e60e#64 0x40e610#64
    (.branch (.jcc .equal .b64 0x4a#64))
    [0x74, 0x4a] := by pin_instruction

theorem i40e610 : Encoding programImage 0x40e610#64 0x40e618#64
    (.move (.mov .b64 (.reg (.low .rax) (.mem (operand .rsp 0x1a8#64)))))
    [0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00] := by pin_instruction

theorem i40e618 : Encoding programImage 0x40e618#64 0x40e620#64
    (.move (.mov .b64 (.reg (.low .r9) (.mem (operand .rsp 0x1a0#64)))))
    [0x4c, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00] := by pin_instruction

theorem i40e620 : Encoding programImage 0x40e620#64 0x40e624#64
    (.move (.mov .b64 (.mem (operand .rsp 0x0#64) (.reg (.low .rax)))))
    [0x48, 0x89, 0x04, 0x24] := by pin_instruction

theorem i40e624 : Encoding programImage 0x40e624#64 0x40e62c#64
    (.move (.lea .b64 .rsi (operand .rsp 0x88#64)))
    [0x48, 0x8d, 0xb4, 0x24, 0x88, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40e62c : Encoding programImage 0x40e62c#64 0x40e631#64
    (.move (.mov .b64 (.reg (.low .rbx) (.mem (operand .rsp 0x8#64)))))
    [0x48, 0x8b, 0x5c, 0x24, 0x08] := by pin_instruction

theorem i40e631 : Encoding programImage 0x40e631#64 0x40e634#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i40e634 : Encoding programImage 0x40e634#64 0x40e637#64
    (.move (.mov .b64 (.reg (.low .rdx) (.reg (.low .r12)))))
    [0x4c, 0x89, 0xe2] := by pin_instruction

theorem i40e637 : Encoding programImage 0x40e637#64 0x40e63a#64
    (.move (.mov .b64 (.reg (.low .rcx) (.reg (.low .r14)))))
    [0x4c, 0x89, 0xf1] := by pin_instruction

theorem i40e63a : Encoding programImage 0x40e63a#64 0x40e63d#64
    (.move (.mov .b32 (.reg (.low .r8) (.reg (.low .rbp)))))
    [0x41, 0x89, 0xe8] := by pin_instruction

theorem i40e63d : Encoding programImage 0x40e63d#64 0x40e642#64
    (.branch (.call .b64 0x28#64))
    [0xe8, 0x28, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40e642 : Encoding programImage 0x40e642#64 0x40e648#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .rbx 0x9c#64)))))
    [0x8b, 0x83, 0x9c, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40e648 : Encoding programImage 0x40e648#64 0x40e64b#64
    (.arithmetic (.cmp .b32 (.reg (.low .r13) (.reg (.low .rax)))))
    [0x41, 0x39, 0xc5] := by pin_instruction

theorem i40e64b : Encoding programImage 0x40e64b#64 0x40e64f#64
    (.move (.cmovcc .above .b32 (.inPlace .rax) (.reg (.low .r13))))
    [0x41, 0x0f, 0x47, 0xc5] := by pin_instruction

theorem i40e64f : Encoding programImage 0x40e64f#64 0x40e655#64
    (.move (.mov .b32 (.mem (operand .rbx 0x9c#64) (.reg (.low .rax)))))
    [0x89, 0x83, 0x9c, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40e655 : Encoding programImage 0x40e655#64 0x40e65a#64
    (.branch (.jmp .b64 0xffffffffffffff59#64))
    [0xe9, 0x59, 0xff, 0xff, 0xff] := by pin_instruction

theorem i40e65a : Encoding programImage 0x40e65a#64 0x40e662#64
    (.move (.lea .b64 .rdx (operand .rsp 0x90#64)))
    [0x48, 0x8d, 0x94, 0x24, 0x90, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40e662 : Encoding programImage 0x40e662#64 0x40e664#64
    (.stack (.push .b64 (.imm 0x1#64)))
    [0x6a, 0x01] := by pin_instruction

theorem i40e664 : Encoding programImage 0x40e664#64 0x40e665#64
    (.stack (.pop .b64 (.reg (.low .rsi))))
    [0x5e] := by pin_instruction

theorem i40e665 : Encoding programImage 0x40e665#64 0x40e66a#64
    (.branch (.jmp .b64 0xffffffffffffff36#64))
    [0xe9, 0x36, 0xff, 0xff, 0xff] := by pin_instruction

end X86Verify.Dispatch.Code
