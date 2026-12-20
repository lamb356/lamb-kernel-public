import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! Instruction certificates for the release implementations of insert_defeq. -/
namespace X86Verify.MemoTable.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i4235cd : Encoding programImage 0x4235cd#64 0x4235cf#64
    (.move (.mov .b8 (.reg (.low .rax) (.imm 0xff#8))))
    [0xb0, 0xff] := by pin_instruction

theorem i4235cf : Encoding programImage 0x4235cf#64 0x4235d3#64
    (.arithmetic (.cmp .b32 (.mem (operand .rdi 0x1c#64) (.imm 0x2#32))))
    [0x83, 0x7f, 0x1c, 0x02] := by pin_instruction

theorem i4235d3 : Encoding programImage 0x4235d3#64 0x4235d9#64
    (.branch (.jcc .below .b64 0x140#64))
    [0x0f, 0x82, 0x40, 0x01, 0x00, 0x00] := by pin_instruction

theorem i4235d9 : Encoding programImage 0x4235d9#64 0x4235da#64
    (.stack (.push .b64 (.reg (.low .rbp))))
    [0x55] := by pin_instruction

theorem i4235da : Encoding programImage 0x4235da#64 0x4235dc#64
    (.stack (.push .b64 (.reg (.low .r15))))
    [0x41, 0x57] := by pin_instruction

theorem i4235dc : Encoding programImage 0x4235dc#64 0x4235de#64
    (.stack (.push .b64 (.reg (.low .r14))))
    [0x41, 0x56] := by pin_instruction

theorem i4235de : Encoding programImage 0x4235de#64 0x4235e0#64
    (.stack (.push .b64 (.reg (.low .r13))))
    [0x41, 0x55] := by pin_instruction

theorem i4235e0 : Encoding programImage 0x4235e0#64 0x4235e2#64
    (.stack (.push .b64 (.reg (.low .r12))))
    [0x41, 0x54] := by pin_instruction

theorem i4235e2 : Encoding programImage 0x4235e2#64 0x4235e3#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i4235e3 : Encoding programImage 0x4235e3#64 0x4235e7#64
    (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low .rsp) (.imm 0x18#64))) .set))
    [0x48, 0x83, 0xec, 0x18] := by pin_instruction

theorem i4235e7 : Encoding programImage 0x4235e7#64 0x4235ea#64
    (.move (.mov .b32 (.reg (.low .r12) (.reg (.low .r9)))))
    [0x45, 0x89, 0xcc] := by pin_instruction

theorem i4235ea : Encoding programImage 0x4235ea#64 0x4235ed#64
    (.move (.mov .b64 (.reg (.low .r9) (.reg (.low .r8)))))
    [0x4d, 0x89, 0xc1] := by pin_instruction

theorem i4235ed : Encoding programImage 0x4235ed#64 0x4235ef#64
    (.move (.mov .b32 (.reg (.low .rbp) (.reg (.low .rcx)))))
    [0x89, 0xcd] := by pin_instruction

theorem i4235ef : Encoding programImage 0x4235ef#64 0x4235f2#64
    (.move (.mov .b64 (.reg (.low .rbx) (.reg (.low .rsi)))))
    [0x48, 0x89, 0xf3] := by pin_instruction

theorem i4235f2 : Encoding programImage 0x4235f2#64 0x4235f5#64
    (.move (.mov .b64 (.reg (.low .r13) (.reg (.low .rdi)))))
    [0x49, 0x89, 0xfd] := by pin_instruction

theorem i4235f5 : Encoding programImage 0x4235f5#64 0x4235f7#64
    (.arithmetic (.cmp .b32 (.reg (.low .rdx) (.reg (.low .rcx)))))
    [0x39, 0xca] := by pin_instruction

theorem i4235f7 : Encoding programImage 0x4235f7#64 0x4235fa#64
    (.move (.mov .b32 (.reg (.low .r15) (.reg (.low .rcx)))))
    [0x41, 0x89, 0xcf] := by pin_instruction

theorem i4235fa : Encoding programImage 0x4235fa#64 0x4235fe#64
    (.move (.cmovcc .below .b32 (.inPlace .r15) (.reg (.low .rdx))))
    [0x44, 0x0f, 0x42, 0xfa] := by pin_instruction

theorem i4235fe : Encoding programImage 0x4235fe#64 0x423601#64
    (.move (.cmovcc .above .b32 (.inPlace .rbp) (.reg (.low .rdx))))
    [0x0f, 0x47, 0xea] := by pin_instruction

theorem i423601 : Encoding programImage 0x423601#64 0x423604#64
    (.move (.mov .b32 (.reg (.low .rsi) (.reg (.low .r15)))))
    [0x44, 0x89, 0xfe] := by pin_instruction

theorem i423604 : Encoding programImage 0x423604#64 0x423606#64
    (.move (.mov .b32 (.reg (.low .rdx) (.reg (.low .rbp)))))
    [0x89, 0xea] := by pin_instruction

theorem i423606 : Encoding programImage 0x423606#64 0x423609#64
    (.move (.mov .b64 (.reg (.low .rcx) (.reg (.low .r8)))))
    [0x4c, 0x89, 0xc1] := by pin_instruction

theorem i423609 : Encoding programImage 0x423609#64 0x42360c#64
    (.move (.mov .b32 (.reg (.low .r8) (.reg (.low .r12)))))
    [0x45, 0x89, 0xe0] := by pin_instruction

theorem i42360c : Encoding programImage 0x42360c#64 0x423610#64
    (.move (.mov .b64 (.mem (operand .rsp 0x0#64) (.reg (.low .r9)))))
    [0x4c, 0x89, 0x0c, 0x24] := by pin_instruction

theorem i423610 : Encoding programImage 0x423610#64 0x423615#64
    (.branch (.call .b64 0x2f1#64))
    [0xe8, 0xf1, 0x02, 0x00, 0x00] := by pin_instruction

theorem i423615 : Encoding programImage 0x423615#64 0x42361a#64
    (.move (.lea .b64 .r14 (operand .rsp 0x8#64)))
    [0x4c, 0x8d, 0x74, 0x24, 0x08] := by pin_instruction

theorem i42361a : Encoding programImage 0x42361a#64 0x42361d#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .r14)))))
    [0x4c, 0x89, 0xf7] := by pin_instruction

theorem i42361d : Encoding programImage 0x42361d#64 0x423620#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xde] := by pin_instruction

theorem i423620 : Encoding programImage 0x423620#64 0x423622#64
    (.move (.mov .b32 (.reg (.low .rdx) (.reg (.low .rax)))))
    [0x89, 0xc2] := by pin_instruction

theorem i423622 : Encoding programImage 0x423622#64 0x423627#64
    (.branch (.call .b64 0xfffffffffffea1e3#64))
    [0xe8, 0xe3, 0xa1, 0xfe, 0xff] := by pin_instruction

theorem i423627 : Encoding programImage 0x423627#64 0x42362b#64
    (.arithmetic (.cmp .b8 (.mem (operand .r14 0x0#64) (.imm 0x1#8))))
    [0x41, 0x80, 0x3e, 0x01] := by pin_instruction

theorem i42362b : Encoding programImage 0x42362b#64 0x42362d#64
    (.branch (.jcc .notEqual .b64 0x9#64))
    [0x75, 0x09] := by pin_instruction

theorem i42362d : Encoding programImage 0x42362d#64 0x423631#64
    (.move (.mov .b8 (.reg (.low .rax) (.mem (operand .rsp 0x9#64)))))
    [0x8a, 0x44, 0x24, 0x09] := by pin_instruction

theorem i423631 : Encoding programImage 0x423631#64 0x423636#64
    (.branch (.jmp .b64 0xd5#64))
    [0xe9, 0xd5, 0x00, 0x00, 0x00] := by pin_instruction

theorem i423636 : Encoding programImage 0x423636#64 0x42363a#64
    (.move (.mov .b64 (.reg (.low .r9) (.mem (operand .rsp 0x0#64)))))
    [0x4c, 0x8b, 0x0c, 0x24] := by pin_instruction

theorem i42363a : Encoding programImage 0x42363a#64 0x42363d#64
    (.move (.mov .b64 (.reg (.low .r14) (.reg (.low .r9)))))
    [0x4d, 0x89, 0xce] := by pin_instruction

theorem i42363d : Encoding programImage 0x42363d#64 0x423641#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .r14))) (.imm 0x20#8) .set))
    [0x49, 0xc1, 0xee, 0x20] := by pin_instruction

theorem i423641 : Encoding programImage 0x423641#64 0x423648#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .r12) (.imm 0x1fffffff#32))) .set))
    [0x41, 0x81, 0xe4, 0xff, 0xff, 0xff, 0x1f] := by pin_instruction

theorem i423648 : Encoding programImage 0x423648#64 0x42364d#64
    (.move (.extend .unsigned .b32 .rax .b8 (.mem (operand .rsp 0x50#64))))
    [0x0f, 0xb6, 0x44, 0x24, 0x50] := by pin_instruction

theorem i42364d : Encoding programImage 0x42364d#64 0x423650#64
    (.shift (.shift .shl .b32 (.inPlace (.reg (.low .rax))) (.imm 0x1e#8) .set))
    [0xc1, 0xe0, 0x1e] := by pin_instruction

theorem i423650 : Encoding programImage 0x423650#64 0x423654#64
    (.move (.lea .b32 .r10 (operand .rax 0x0#64 (some ⟨.r12, .x1⟩))))
    [0x46, 0x8d, 0x14, 0x20] := by pin_instruction

theorem i423654 : Encoding programImage 0x423654#64 0x42365b#64
    (.arithmetic (.alu .add .b32 (.inPlace (.reg (.low .r10) (.imm 0x80000000#32))) .set))
    [0x41, 0x81, 0xc2, 0x00, 0x00, 0x00, 0x80] := by pin_instruction

theorem i42365b : Encoding programImage 0x42365b#64 0x423660#64
    (.move (.mov .b64 (.reg (.low .rbx) (.mem (operand .rsp 0x10#64)))))
    [0x48, 0x8b, 0x5c, 0x24, 0x10] := by pin_instruction

theorem i423660 : Encoding programImage 0x423660#64 0x423664#64
    (.move (.lea .b64 .rcx (operand .rbx 0x10#64)))
    [0x48, 0x8d, 0x4b, 0x10] := by pin_instruction

theorem i423664 : Encoding programImage 0x423664#64 0x423666#64
    (.stack (.push .b64 (.imm 0x4#64)))
    [0x6a, 0x04] := by pin_instruction

theorem i423666 : Encoding programImage 0x423666#64 0x423667#64
    (.stack (.pop .b64 (.reg (.low .rsi))))
    [0x5e] := by pin_instruction

theorem i423667 : Encoding programImage 0x423667#64 0x423669#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i423669 : Encoding programImage 0x423669#64 0x42366d#64
    (.arithmetic (.cmp .b64 (.reg (.low .rax) (.imm 0x4#64))))
    [0x48, 0x83, 0xf8, 0x04] := by pin_instruction

theorem i42366d : Encoding programImage 0x42366d#64 0x42366f#64
    (.branch (.jcc .equal .b64 0x48#64))
    [0x74, 0x48] := by pin_instruction

theorem i42366f : Encoding programImage 0x42366f#64 0x423671#64
    (.move (.mov .b32 (.reg (.low .rdx) (.mem (operand .rcx 0x0#64)))))
    [0x8b, 0x11] := by pin_instruction

theorem i423671 : Encoding programImage 0x423671#64 0x423673#64
    (.arithmetic (.test .b32 (.reg (.low .rdx)) (.reg (.low .rdx))))
    [0x85, 0xd2] := by pin_instruction

theorem i423673 : Encoding programImage 0x423673#64 0x423677#64
    (.bitOps (.setcc .nonNegative (.reg (.low .rdi))))
    [0x40, 0x0f, 0x99, 0xc7] := by pin_instruction

theorem i423677 : Encoding programImage 0x423677#64 0x42367a#64
    (.move (.mov .b32 (.reg (.low .r8) (.reg (.low .rdx)))))
    [0x41, 0x89, 0xd0] := by pin_instruction

theorem i42367a : Encoding programImage 0x42367a#64 0x423681#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .r8) (.imm 0x1fffffff#32))) .set))
    [0x41, 0x81, 0xe0, 0xff, 0xff, 0xff, 0x1f] := by pin_instruction

theorem i423681 : Encoding programImage 0x423681#64 0x423684#64
    (.arithmetic (.cmp .b32 (.reg (.low .r8) (.reg (.low .r12)))))
    [0x45, 0x39, 0xe0] := by pin_instruction

theorem i423684 : Encoding programImage 0x423684#64 0x423688#64
    (.bitOps (.setcc .notEqual (.reg (.low .r8))))
    [0x41, 0x0f, 0x95, 0xc0] := by pin_instruction

theorem i423688 : Encoding programImage 0x423688#64 0x42368b#64
    (alu .or .b8 .r8 .rdi)
    [0x41, 0x08, 0xf8] := by pin_instruction

theorem i42368b : Encoding programImage 0x42368b#64 0x42368d#64
    (.branch (.jcc .equal .b64 0xa#64))
    [0x74, 0x0a] := by pin_instruction

theorem i42368d : Encoding programImage 0x42368d#64 0x423691#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.imm 0x4#64))))
    [0x48, 0x83, 0xfe, 0x04] := by pin_instruction

theorem i423691 : Encoding programImage 0x423691#64 0x423695#64
    (.move (.cmovcc .equal .b64 (.inPlace .rsi) (.reg (.low .rax))))
    [0x48, 0x0f, 0x44, 0xf0] := by pin_instruction

theorem i423695 : Encoding programImage 0x423695#64 0x423697#64
    (.branch (.jmp .b64 0x17#64))
    [0xeb, 0x17] := by pin_instruction

theorem i423697 : Encoding programImage 0x423697#64 0x42369b#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffff0#64) (.reg (.low .r15)))))
    [0x44, 0x39, 0x79, 0xf0] := by pin_instruction

theorem i42369b : Encoding programImage 0x42369b#64 0x42369d#64
    (.branch (.jcc .notEqual .b64 0x11#64))
    [0x75, 0x11] := by pin_instruction

theorem i42369d : Encoding programImage 0x42369d#64 0x4236a0#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffff4#64) (.reg (.low .rbp)))))
    [0x39, 0x69, 0xf4] := by pin_instruction

theorem i4236a0 : Encoding programImage 0x4236a0#64 0x4236a2#64
    (.branch (.jcc .notEqual .b64 0xc#64))
    [0x75, 0x0c] := by pin_instruction

theorem i4236a2 : Encoding programImage 0x4236a2#64 0x4236a6#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffff8#64) (.reg (.low .r9)))))
    [0x44, 0x39, 0x49, 0xf8] := by pin_instruction

theorem i4236a6 : Encoding programImage 0x4236a6#64 0x4236a8#64
    (.branch (.jcc .notEqual .b64 0x6#64))
    [0x75, 0x06] := by pin_instruction

theorem i4236a8 : Encoding programImage 0x4236a8#64 0x4236ac#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffffc#64) (.reg (.low .r14)))))
    [0x44, 0x39, 0x71, 0xfc] := by pin_instruction

theorem i4236ac : Encoding programImage 0x4236ac#64 0x4236ae#64
    (.branch (.jcc .equal .b64 0x6c#64))
    [0x74, 0x6c] := by pin_instruction

theorem i4236ae : Encoding programImage 0x4236ae#64 0x4236b1#64
    (.arithmetic (.unary .inc .b64 (.inPlace (.reg (.low .rax))) .set))
    [0x48, 0xff, 0xc0] := by pin_instruction

theorem i4236b1 : Encoding programImage 0x4236b1#64 0x4236b5#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rcx) (.imm 0x14#64))) .set))
    [0x48, 0x83, 0xc1, 0x14] := by pin_instruction

theorem i4236b5 : Encoding programImage 0x4236b5#64 0x4236b7#64
    (.branch (.jmp .b64 0xffffffffffffffb2#64))
    [0xeb, 0xb2] := by pin_instruction

theorem i4236b7 : Encoding programImage 0x4236b7#64 0x4236bb#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.imm 0x4#64))))
    [0x48, 0x83, 0xfe, 0x04] := by pin_instruction

theorem i4236bb : Encoding programImage 0x4236bb#64 0x4236bd#64
    (.branch (.jcc .below .b64 0x1e#64))
    [0x72, 0x1e] := by pin_instruction

theorem i4236bd : Encoding programImage 0x4236bd#64 0x4236c1#64
    (.arithmetic (.unary .inc .b64 (.inPlace (.mem .unlocked (operand .r13 0x10#64))) .set))
    [0x49, 0xff, 0x45, 0x10] := by pin_instruction

theorem i4236c1 : Encoding programImage 0x4236c1#64 0x4236c4#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i4236c4 : Encoding programImage 0x4236c4#64 0x4236c7#64
    (.move (.mov .b32 (.reg (.low .rsi) (.reg (.low .r12)))))
    [0x44, 0x89, 0xe6] := by pin_instruction

theorem i4236c7 : Encoding programImage 0x4236c7#64 0x4236ca#64
    (.move (.mov .b64 (.reg (.low .r12) (.reg (.low .r9)))))
    [0x4d, 0x89, 0xcc] := by pin_instruction

theorem i4236ca : Encoding programImage 0x4236ca#64 0x4236cd#64
    (.move (.mov .b32 (.reg (.low .r13) (.reg (.low .r10)))))
    [0x45, 0x89, 0xd5] := by pin_instruction

theorem i4236cd : Encoding programImage 0x4236cd#64 0x4236d2#64
    (.branch (.call .b64 0x115e#64))
    [0xe8, 0x5e, 0x11, 0x00, 0x00] := by pin_instruction

theorem i4236d2 : Encoding programImage 0x4236d2#64 0x4236d5#64
    (.move (.mov .b32 (.reg (.low .r10) (.reg (.low .r13)))))
    [0x45, 0x89, 0xea] := by pin_instruction

theorem i4236d5 : Encoding programImage 0x4236d5#64 0x4236d8#64
    (.move (.mov .b64 (.reg (.low .r9) (.reg (.low .r12)))))
    [0x4d, 0x89, 0xe1] := by pin_instruction

theorem i4236d8 : Encoding programImage 0x4236d8#64 0x4236db#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .rax)))))
    [0x48, 0x89, 0xc6] := by pin_instruction

theorem i4236db : Encoding programImage 0x4236db#64 0x4236df#64
    (.arithmetic (.imulImm .b64 .rax (.reg (.low .rsi)) 0x14#64 .set))
    [0x48, 0x6b, 0xc6, 0x14] := by pin_instruction

theorem i4236df : Encoding programImage 0x4236df#64 0x4236e4#64
    (.move (.mov .b32 (.reg (.low .rcx) (.imm 0x20000000#32))))
    [0xb9, 0x00, 0x00, 0x00, 0x20] := by pin_instruction

theorem i4236e4 : Encoding programImage 0x4236e4#64 0x4236e8#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rcx) (.mem (operand .rbx 0x10#64 (some ⟨.rax, .x1⟩))))) .set))
    [0x23, 0x4c, 0x03, 0x10] := by pin_instruction

theorem i4236e8 : Encoding programImage 0x4236e8#64 0x4236ec#64
    (.move (.mov .b32 (.mem (operand .rbx 0x0#64 (some ⟨.rax, .x1⟩)) (.reg (.low .r15)))))
    [0x44, 0x89, 0x3c, 0x03] := by pin_instruction

theorem i4236ec : Encoding programImage 0x4236ec#64 0x4236f0#64
    (.move (.mov .b32 (.mem (operand .rbx 0x4#64 (some ⟨.rax, .x1⟩)) (.reg (.low .rbp)))))
    [0x89, 0x6c, 0x03, 0x04] := by pin_instruction

theorem i4236f0 : Encoding programImage 0x4236f0#64 0x4236f5#64
    (.move (.mov .b32 (.mem (operand .rbx 0x8#64 (some ⟨.rax, .x1⟩)) (.reg (.low .r9)))))
    [0x44, 0x89, 0x4c, 0x03, 0x08] := by pin_instruction

theorem i4236f5 : Encoding programImage 0x4236f5#64 0x4236fa#64
    (.move (.mov .b32 (.mem (operand .rbx 0xc#64 (some ⟨.rax, .x1⟩)) (.reg (.low .r14)))))
    [0x44, 0x89, 0x74, 0x03, 0x0c] := by pin_instruction

theorem i4236fa : Encoding programImage 0x4236fa#64 0x4236fd#64
    (alu .or .b32 .rcx .r10)
    [0x44, 0x09, 0xd1] := by pin_instruction

theorem i4236fd : Encoding programImage 0x4236fd#64 0x423701#64
    (.move (.mov .b32 (.mem (operand .rbx 0x10#64 (some ⟨.rax, .x1⟩)) (.reg (.low .rcx)))))
    [0x89, 0x4c, 0x03, 0x10] := by pin_instruction

theorem i423701 : Encoding programImage 0x423701#64 0x423704#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i423704 : Encoding programImage 0x423704#64 0x423709#64
    (.branch (.call .b64 0x10e4#64))
    [0xe8, 0xe4, 0x10, 0x00, 0x00] := by pin_instruction

theorem i423709 : Encoding programImage 0x423709#64 0x42370b#64
    (.move (.mov .b8 (.reg (.low .rax) (.imm 0xff#8))))
    [0xb0, 0xff] := by pin_instruction

theorem i42370b : Encoding programImage 0x42370b#64 0x42370f#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rsp) (.imm 0x18#64))) .set))
    [0x48, 0x83, 0xc4, 0x18] := by pin_instruction

theorem i42370f : Encoding programImage 0x42370f#64 0x423710#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i423710 : Encoding programImage 0x423710#64 0x423712#64
    (.stack (.pop .b64 (.reg (.low .r12))))
    [0x41, 0x5c] := by pin_instruction

theorem i423712 : Encoding programImage 0x423712#64 0x423714#64
    (.stack (.pop .b64 (.reg (.low .r13))))
    [0x41, 0x5d] := by pin_instruction

theorem i423714 : Encoding programImage 0x423714#64 0x423716#64
    (.stack (.pop .b64 (.reg (.low .r14))))
    [0x41, 0x5e] := by pin_instruction

theorem i423716 : Encoding programImage 0x423716#64 0x423718#64
    (.stack (.pop .b64 (.reg (.low .r15))))
    [0x41, 0x5f] := by pin_instruction

theorem i423718 : Encoding programImage 0x423718#64 0x423719#64
    (.stack (.pop .b64 (.reg (.low .rbp))))
    [0x5d] := by pin_instruction

theorem i423719 : Encoding programImage 0x423719#64 0x42371a#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i42371a : Encoding programImage 0x42371a#64 0x423720#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rdx) (.imm 0x20000000#32))) .set))
    [0x81, 0xe2, 0x00, 0x00, 0x00, 0x20] := by pin_instruction

theorem i423720 : Encoding programImage 0x423720#64 0x423723#64
    (alu .or .b32 .rdx .r10)
    [0x44, 0x09, 0xd2] := by pin_instruction

theorem i423723 : Encoding programImage 0x423723#64 0x423725#64
    (.move (.mov .b32 (.mem (operand .rcx 0x0#64) (.reg (.low .rdx)))))
    [0x89, 0x11] := by pin_instruction

theorem i423725 : Encoding programImage 0x423725#64 0x423728#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xdf] := by pin_instruction

theorem i423728 : Encoding programImage 0x423728#64 0x42372b#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .rax)))))
    [0x48, 0x89, 0xc6] := by pin_instruction

theorem i42372b : Encoding programImage 0x42372b#64 0x42372d#64
    (.branch (.jmp .b64 0xffffffffffffffd7#64))
    [0xeb, 0xd7] := by pin_instruction

end X86Verify.MemoTable.Code
