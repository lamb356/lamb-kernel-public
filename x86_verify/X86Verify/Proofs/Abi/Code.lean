import X86Verify.Machine.Bytes
import X86Verify.Machine.Access
import X86Verify.ProgramImage

/-! Complete byte and decode certificates for lamb_check_lkir_abi. -/
namespace X86Verify.Abi.Code
open X86 X86.User X86.User.WpEnv X86.Insn Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i40d5fe : Encoding programImage 0x40d5fe#64 0x40d5ff#64
    (.stack (.push .b64 (.reg (.low .rbp))))
    [0x55] := by pin_instruction

theorem i40d5ff : Encoding programImage 0x40d5ff#64 0x40d601#64
    (.stack (.push .b64 (.reg (.low .r15))))
    [0x41, 0x57] := by pin_instruction

theorem i40d601 : Encoding programImage 0x40d601#64 0x40d603#64
    (.stack (.push .b64 (.reg (.low .r14))))
    [0x41, 0x56] := by pin_instruction

theorem i40d603 : Encoding programImage 0x40d603#64 0x40d605#64
    (.stack (.push .b64 (.reg (.low .r13))))
    [0x41, 0x55] := by pin_instruction

theorem i40d605 : Encoding programImage 0x40d605#64 0x40d607#64
    (.stack (.push .b64 (.reg (.low .r12))))
    [0x41, 0x54] := by pin_instruction

theorem i40d607 : Encoding programImage 0x40d607#64 0x40d608#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i40d608 : Encoding programImage 0x40d608#64 0x40d60f#64
    (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low .rsp) (.imm 0xb8#64))) .set))
    [0x48, 0x81, 0xec, 0xb8, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d60f : Encoding programImage 0x40d60f#64 0x40d612#64
    (.move (.mov .b64 (.reg (.low .rbx) (.reg (.low .r9)))))
    [0x4c, 0x89, 0xcb] := by pin_instruction

theorem i40d612 : Encoding programImage 0x40d612#64 0x40d615#64
    (.move (.mov .b32 (.reg (.low .rbp) (.reg (.low .r8)))))
    [0x44, 0x89, 0xc5] := by pin_instruction

theorem i40d615 : Encoding programImage 0x40d615#64 0x40d618#64
    (.move (.mov .b64 (.reg (.low .r14) (.reg (.low .rcx)))))
    [0x49, 0x89, 0xce] := by pin_instruction

theorem i40d618 : Encoding programImage 0x40d618#64 0x40d61b#64
    (.move (.mov .b64 (.reg (.low .r15) (.reg (.low .rdx)))))
    [0x49, 0x89, 0xd7] := by pin_instruction

theorem i40d61b : Encoding programImage 0x40d61b#64 0x40d61e#64
    (.move (.mov .b64 (.reg (.low .r12) (.reg (.low .rsi)))))
    [0x49, 0x89, 0xf4] := by pin_instruction

theorem i40d61e : Encoding programImage 0x40d61e#64 0x40d621#64
    (.move (.mov .b64 (.reg (.low .r13) (.reg (.low .rdi)))))
    [0x49, 0x89, 0xfd] := by pin_instruction

theorem i40d621 : Encoding programImage 0x40d621#64 0x40d624#64
    (.move (.mov .b64 (.reg (.low .r8) (.reg (.low .r9)))))
    [0x4d, 0x89, 0xc8] := by pin_instruction

theorem i40d624 : Encoding programImage 0x40d624#64 0x40d629#64
    (.branch (.call .b64 0xffffffffffffff4c#64))
    [0xe8, 0x4c, 0xff, 0xff, 0xff] := by pin_instruction

theorem i40d629 : Encoding programImage 0x40d629#64 0x40d62b#64
    (.arithmetic (.test .b8 (.reg (.low .rax)) (.reg (.low .rax))))
    [0x84, 0xc0] := by pin_instruction

theorem i40d62b : Encoding programImage 0x40d62b#64 0x40d631#64
    (.branch (.jcc .equal .b64 0x8c#64))
    [0x0f, 0x84, 0x8c, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d631 : Encoding programImage 0x40d631#64 0x40d634#64
    (.move (.mov .b32 (.reg (.low .r9) (.reg (.low .rbp)))))
    [0x41, 0x89, 0xe9] := by pin_instruction

theorem i40d634 : Encoding programImage 0x40d634#64 0x40d639#64
    (.move (.lea .b64 .rbp (operand .rsp 0x8#64)))
    [0x48, 0x8d, 0x6c, 0x24, 0x08] := by pin_instruction

theorem i40d639 : Encoding programImage 0x40d639#64 0x40d63c#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbp)))))
    [0x48, 0x89, 0xef] := by pin_instruction

theorem i40d63c : Encoding programImage 0x40d63c#64 0x40d63f#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .r13)))))
    [0x4c, 0x89, 0xee] := by pin_instruction

theorem i40d63f : Encoding programImage 0x40d63f#64 0x40d642#64
    (.move (.mov .b64 (.reg (.low .rdx) (.reg (.low .r12)))))
    [0x4c, 0x89, 0xe2] := by pin_instruction

theorem i40d642 : Encoding programImage 0x40d642#64 0x40d645#64
    (.move (.mov .b64 (.reg (.low .rcx) (.reg (.low .r15)))))
    [0x4c, 0x89, 0xf9] := by pin_instruction

theorem i40d645 : Encoding programImage 0x40d645#64 0x40d648#64
    (.move (.mov .b64 (.reg (.low .r8) (.reg (.low .r14)))))
    [0x4d, 0x89, 0xf0] := by pin_instruction

theorem i40d648 : Encoding programImage 0x40d648#64 0x40d64a#64
    (.stack (.push .b64 (.imm 0x0#64)))
    [0x6a, 0x00] := by pin_instruction

theorem i40d64a : Encoding programImage 0x40d64a#64 0x40d64c#64
    (.stack (.push .b64 (.imm 0x4#64)))
    [0x6a, 0x04] := by pin_instruction

theorem i40d64c : Encoding programImage 0x40d64c#64 0x40d651#64
    (.branch (.call .b64 0xeeb#64))
    [0xe8, 0xeb, 0x0e, 0x00, 0x00] := by pin_instruction

theorem i40d651 : Encoding programImage 0x40d651#64 0x40d652#64
    (.stack (.pop .b64 (.reg (.low .rax))))
    [0x58] := by pin_instruction

theorem i40d652 : Encoding programImage 0x40d652#64 0x40d653#64
    (.stack (.pop .b64 (.reg (.low .rcx))))
    [0x59] := by pin_instruction

theorem i40d653 : Encoding programImage 0x40d653#64 0x40d65a#64
    (.move (.extend .unsigned .b32 .rcx .b8 (.mem (operand .rbp 0xac#64))))
    [0x0f, 0xb6, 0x8d, 0xac, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d65a : Encoding programImage 0x40d65a#64 0x40d660#64
    (.move (.mov .b8 (.reg (.low .rax) (.mem (operand .rbp 0xae#64)))))
    [0x8a, 0x85, 0xae, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d660 : Encoding programImage 0x40d660#64 0x40d663#64
    (.move (.lea .b32 .rdx (operand .rax 0x1#64)))
    [0x8d, 0x50, 0x01] := by pin_instruction

theorem i40d663 : Encoding programImage 0x40d663#64 0x40d666#64
    (.move (.extend .unsigned .b32 .rdx .b8 (.reg (.low .rdx))))
    [0x0f, 0xb6, 0xd2] := by pin_instruction

theorem i40d666 : Encoding programImage 0x40d666#64 0x40d66c#64
    (.move (.mov .b32 (.reg (.low .rsi) (.mem (operand .rbp 0xa0#64)))))
    [0x8b, 0xb5, 0xa0, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d66c : Encoding programImage 0x40d66c#64 0x40d673#64
    (.move (.extend .unsigned .b32 .rdi .b8 (.mem (operand .rbp 0xad#64))))
    [0x0f, 0xb6, 0xbd, 0xad, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d673 : Encoding programImage 0x40d673#64 0x40d67a#64
    (.move (.mov .b32 (.reg (.low .r8) (.mem (operand .rbp 0xa8#64)))))
    [0x44, 0x8b, 0x85, 0xa8, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d67a : Encoding programImage 0x40d67a#64 0x40d681#64
    (.move (.mov .b32 (.reg (.low .r9) (.mem (operand .rbp 0x98#64)))))
    [0x44, 0x8b, 0x8d, 0x98, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d681 : Encoding programImage 0x40d681#64 0x40d688#64
    (.move (.mov .b32 (.reg (.low .r10) (.mem (operand .rbp 0x9c#64)))))
    [0x44, 0x8b, 0x95, 0x9c, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d688 : Encoding programImage 0x40d688#64 0x40d68f#64
    (.move (.mov .b32 (.reg (.low .r11) (.mem (operand .rbp 0xa4#64)))))
    [0x44, 0x8b, 0x9d, 0xa4, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d68f : Encoding programImage 0x40d68f#64 0x40d691#64
    (.move (.mov .b32 (.mem (operand .rbx 0x0#64) (.reg (.low .rcx)))))
    [0x89, 0x0b] := by pin_instruction

theorem i40d691 : Encoding programImage 0x40d691#64 0x40d694#64
    (.move (.mov .b32 (.mem (operand .rbx 0x4#64) (.reg (.low .rdx)))))
    [0x89, 0x53, 0x04] := by pin_instruction

theorem i40d694 : Encoding programImage 0x40d694#64 0x40d697#64
    (.move (.mov .b32 (.mem (operand .rbx 0x8#64) (.reg (.low .rsi)))))
    [0x89, 0x73, 0x08] := by pin_instruction

theorem i40d697 : Encoding programImage 0x40d697#64 0x40d69a#64
    (.move (.mov .b32 (.mem (operand .rbx 0xc#64) (.reg (.low .rdi)))))
    [0x89, 0x7b, 0x0c] := by pin_instruction

theorem i40d69a : Encoding programImage 0x40d69a#64 0x40d69e#64
    (.move (.mov .b32 (.mem (operand .rbx 0x10#64) (.reg (.low .r8)))))
    [0x44, 0x89, 0x43, 0x10] := by pin_instruction

theorem i40d69e : Encoding programImage 0x40d69e#64 0x40d6a2#64
    (.move (.mov .b32 (.mem (operand .rbx 0x14#64) (.reg (.low .r10)))))
    [0x44, 0x89, 0x53, 0x14] := by pin_instruction

theorem i40d6a2 : Encoding programImage 0x40d6a2#64 0x40d6a6#64
    (.move (.mov .b32 (.mem (operand .rbx 0x18#64) (.reg (.low .r9)))))
    [0x44, 0x89, 0x4b, 0x18] := by pin_instruction

theorem i40d6a6 : Encoding programImage 0x40d6a6#64 0x40d6a8#64
    (alu .xor .b32 .rdx .rdx)
    [0x31, 0xd2] := by pin_instruction

theorem i40d6a8 : Encoding programImage 0x40d6a8#64 0x40d6aa#64
    (.arithmetic (.cmp .b8 (.reg (.low .rax) (.imm 0x3#8))))
    [0x3c, 0x03] := by pin_instruction

theorem i40d6aa : Encoding programImage 0x40d6aa#64 0x40d6af#64
    (.move (.mov .b32 (.reg (.low .rax) (.imm 0x0#32))))
    [0xb8, 0x00, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d6af : Encoding programImage 0x40d6af#64 0x40d6b2#64
    (.arithmetic (.withCarry .adc .b32 (.inPlace (.reg (.low .rax) (.imm 0x1#32)))))
    [0x83, 0xd0, 0x01] := by pin_instruction

theorem i40d6b2 : Encoding programImage 0x40d6b2#64 0x40d6b6#64
    (.move (.mov .b32 (.mem (operand .rbx 0x1c#64) (.reg (.low .r11)))))
    [0x44, 0x89, 0x5b, 0x1c] := by pin_instruction

theorem i40d6b6 : Encoding programImage 0x40d6b6#64 0x40d6b8#64
    (.arithmetic (.test .b32 (.reg (.low .rcx)) (.reg (.low .rcx))))
    [0x85, 0xc9] := by pin_instruction

theorem i40d6b8 : Encoding programImage 0x40d6b8#64 0x40d6bb#64
    (.move (.cmovcc .notEqual .b32 (.inPlace .rax) (.reg (.low .rdx))))
    [0x0f, 0x45, 0xc2] := by pin_instruction

theorem i40d6bb : Encoding programImage 0x40d6bb#64 0x40d6bd#64
    (.branch (.jmp .b64 0x3#64))
    [0xeb, 0x03] := by pin_instruction

theorem i40d6bd : Encoding programImage 0x40d6bd#64 0x40d6bf#64
    (.stack (.push .b64 (.imm 0x3#64)))
    [0x6a, 0x03] := by pin_instruction

theorem i40d6bf : Encoding programImage 0x40d6bf#64 0x40d6c0#64
    (.stack (.pop .b64 (.reg (.low .rax))))
    [0x58] := by pin_instruction

theorem i40d6c0 : Encoding programImage 0x40d6c0#64 0x40d6c7#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rsp) (.imm 0xb8#64))) .set))
    [0x48, 0x81, 0xc4, 0xb8, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40d6c7 : Encoding programImage 0x40d6c7#64 0x40d6c8#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i40d6c8 : Encoding programImage 0x40d6c8#64 0x40d6ca#64
    (.stack (.pop .b64 (.reg (.low .r12))))
    [0x41, 0x5c] := by pin_instruction

theorem i40d6ca : Encoding programImage 0x40d6ca#64 0x40d6cc#64
    (.stack (.pop .b64 (.reg (.low .r13))))
    [0x41, 0x5d] := by pin_instruction

theorem i40d6cc : Encoding programImage 0x40d6cc#64 0x40d6ce#64
    (.stack (.pop .b64 (.reg (.low .r14))))
    [0x41, 0x5e] := by pin_instruction

theorem i40d6ce : Encoding programImage 0x40d6ce#64 0x40d6d0#64
    (.stack (.pop .b64 (.reg (.low .r15))))
    [0x41, 0x5f] := by pin_instruction

theorem i40d6d0 : Encoding programImage 0x40d6d0#64 0x40d6d1#64
    (.stack (.pop .b64 (.reg (.low .rbp))))
    [0x5d] := by pin_instruction

theorem i40d6d1 : Encoding programImage 0x40d6d1#64 0x40d6d2#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.Abi.Code
