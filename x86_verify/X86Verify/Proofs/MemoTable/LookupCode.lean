import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! Instruction certificates for the release implementations of lookup_defeq. -/
namespace X86Verify.MemoTable.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i42372d : Encoding programImage 0x42372d#64 0x42372e#64
    (.stack (.push .b64 (.reg (.low .rbp))))
    [0x55] := by pin_instruction

theorem i42372e : Encoding programImage 0x42372e#64 0x423730#64
    (.stack (.push .b64 (.reg (.low .r15))))
    [0x41, 0x57] := by pin_instruction

theorem i423730 : Encoding programImage 0x423730#64 0x423732#64
    (.stack (.push .b64 (.reg (.low .r14))))
    [0x41, 0x56] := by pin_instruction

theorem i423732 : Encoding programImage 0x423732#64 0x423734#64
    (.stack (.push .b64 (.reg (.low .r13))))
    [0x41, 0x55] := by pin_instruction

theorem i423734 : Encoding programImage 0x423734#64 0x423736#64
    (.stack (.push .b64 (.reg (.low .r12))))
    [0x41, 0x54] := by pin_instruction

theorem i423736 : Encoding programImage 0x423736#64 0x423737#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i423737 : Encoding programImage 0x423737#64 0x42373b#64
    (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low .rsp) (.imm 0x18#64))) .set))
    [0x48, 0x83, 0xec, 0x18] := by pin_instruction

theorem i42373b : Encoding programImage 0x42373b#64 0x42373e#64
    (.move (.mov .b32 (.reg (.low .r12) (.reg (.low .rcx)))))
    [0x41, 0x89, 0xcc] := by pin_instruction

theorem i42373e : Encoding programImage 0x42373e#64 0x423740#64
    (.move (.mov .b8 (.reg (.low .rcx) (.imm 0x2#8))))
    [0xb1, 0x02] := by pin_instruction

theorem i423740 : Encoding programImage 0x423740#64 0x423744#64
    (.arithmetic (.cmp .b32 (.mem (operand .rdi 0x1c#64) (.imm 0x2#32))))
    [0x83, 0x7f, 0x1c, 0x02] := by pin_instruction

theorem i423744 : Encoding programImage 0x423744#64 0x423746#64
    (.branch (.jcc .aboveOrEqual .b64 0x7#64))
    [0x73, 0x07] := by pin_instruction

theorem i423746 : Encoding programImage 0x423746#64 0x423748#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i423748 : Encoding programImage 0x423748#64 0x42374d#64
    (.branch (.jmp .b64 0xa2#64))
    [0xe9, 0xa2, 0x00, 0x00, 0x00] := by pin_instruction

theorem i42374d : Encoding programImage 0x42374d#64 0x423750#64
    (.move (.mov .b32 (.reg (.low .rbp) (.reg (.low .r9)))))
    [0x44, 0x89, 0xcd] := by pin_instruction

theorem i423750 : Encoding programImage 0x423750#64 0x423753#64
    (.move (.mov .b64 (.reg (.low .rbx) (.reg (.low .rsi)))))
    [0x48, 0x89, 0xf3] := by pin_instruction

theorem i423753 : Encoding programImage 0x423753#64 0x423756#64
    (.move (.mov .b64 (.reg (.low .r14) (.reg (.low .rdi)))))
    [0x49, 0x89, 0xfe] := by pin_instruction

theorem i423756 : Encoding programImage 0x423756#64 0x423759#64
    (.arithmetic (.cmp .b32 (.reg (.low .rdx) (.reg (.low .r12)))))
    [0x44, 0x39, 0xe2] := by pin_instruction

theorem i423759 : Encoding programImage 0x423759#64 0x42375c#64
    (.move (.mov .b32 (.reg (.low .r13) (.reg (.low .r12)))))
    [0x45, 0x89, 0xe5] := by pin_instruction

theorem i42375c : Encoding programImage 0x42375c#64 0x423760#64
    (.move (.cmovcc .below .b32 (.inPlace .r13) (.reg (.low .rdx))))
    [0x44, 0x0f, 0x42, 0xea] := by pin_instruction

theorem i423760 : Encoding programImage 0x423760#64 0x423764#64
    (.move (.cmovcc .above .b32 (.inPlace .r12) (.reg (.low .rdx))))
    [0x44, 0x0f, 0x47, 0xe2] := by pin_instruction

theorem i423764 : Encoding programImage 0x423764#64 0x423767#64
    (.move (.mov .b32 (.reg (.low .rsi) (.reg (.low .r13)))))
    [0x44, 0x89, 0xee] := by pin_instruction

theorem i423767 : Encoding programImage 0x423767#64 0x42376a#64
    (.move (.mov .b32 (.reg (.low .rdx) (.reg (.low .r12)))))
    [0x44, 0x89, 0xe2] := by pin_instruction

theorem i42376a : Encoding programImage 0x42376a#64 0x42376d#64
    (.move (.mov .b64 (.reg (.low .rcx) (.reg (.low .r8)))))
    [0x4c, 0x89, 0xc1] := by pin_instruction

theorem i42376d : Encoding programImage 0x42376d#64 0x423771#64
    (.move (.mov .b64 (.mem (operand .rsp 0x0#64) (.reg (.low .r8)))))
    [0x4c, 0x89, 0x04, 0x24] := by pin_instruction

theorem i423771 : Encoding programImage 0x423771#64 0x423774#64
    (.move (.mov .b32 (.reg (.low .r8) (.reg (.low .r9)))))
    [0x45, 0x89, 0xc8] := by pin_instruction

theorem i423774 : Encoding programImage 0x423774#64 0x423779#64
    (.branch (.call .b64 0x18d#64))
    [0xe8, 0x8d, 0x01, 0x00, 0x00] := by pin_instruction

theorem i423779 : Encoding programImage 0x423779#64 0x42377e#64
    (.move (.lea .b64 .r15 (operand .rsp 0x8#64)))
    [0x4c, 0x8d, 0x7c, 0x24, 0x08] := by pin_instruction

theorem i42377e : Encoding programImage 0x42377e#64 0x423781#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .r15)))))
    [0x4c, 0x89, 0xff] := by pin_instruction

theorem i423781 : Encoding programImage 0x423781#64 0x423784#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xde] := by pin_instruction

theorem i423784 : Encoding programImage 0x423784#64 0x423786#64
    (.move (.mov .b32 (.reg (.low .rdx) (.reg (.low .rax)))))
    [0x89, 0xc2] := by pin_instruction

theorem i423786 : Encoding programImage 0x423786#64 0x42378b#64
    (.branch (.call .b64 0xfffffffffffea07f#64))
    [0xe8, 0x7f, 0xa0, 0xfe, 0xff] := by pin_instruction

theorem i42378b : Encoding programImage 0x42378b#64 0x42378f#64
    (.arithmetic (.cmp .b8 (.mem (operand .r15 0x0#64) (.imm 0x1#8))))
    [0x41, 0x80, 0x3f, 0x01] := by pin_instruction

theorem i42378f : Encoding programImage 0x42378f#64 0x423791#64
    (.branch (.jcc .notEqual .b64 0x8#64))
    [0x75, 0x08] := by pin_instruction

theorem i423791 : Encoding programImage 0x423791#64 0x423795#64
    (.move (.mov .b8 (.reg (.low .rcx) (.mem (operand .rsp 0x9#64)))))
    [0x8a, 0x4c, 0x24, 0x09] := by pin_instruction

theorem i423795 : Encoding programImage 0x423795#64 0x423797#64
    (.move (.mov .b8 (.reg (.low .rax) (.imm 0x1#8))))
    [0xb0, 0x01] := by pin_instruction

theorem i423797 : Encoding programImage 0x423797#64 0x423799#64
    (.branch (.jmp .b64 0x56#64))
    [0xeb, 0x56] := by pin_instruction

theorem i423799 : Encoding programImage 0x423799#64 0x42379d#64
    (.move (.mov .b64 (.reg (.low .r8) (.mem (operand .rsp 0x0#64)))))
    [0x4c, 0x8b, 0x04, 0x24] := by pin_instruction

theorem i42379d : Encoding programImage 0x42379d#64 0x4237a0#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .r8)))))
    [0x4c, 0x89, 0xc0] := by pin_instruction

theorem i4237a0 : Encoding programImage 0x4237a0#64 0x4237a4#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rax))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe8, 0x20] := by pin_instruction

theorem i4237a4 : Encoding programImage 0x4237a4#64 0x4237a9#64
    (.move (.mov .b64 (.reg (.low .rdi) (.mem (operand .rsp 0x10#64)))))
    [0x48, 0x8b, 0x7c, 0x24, 0x10] := by pin_instruction

theorem i4237a9 : Encoding programImage 0x4237a9#64 0x4237ad#64
    (.move (.lea .b64 .rcx (operand .rdi 0x10#64)))
    [0x48, 0x8d, 0x4f, 0x10] := by pin_instruction

theorem i4237ad : Encoding programImage 0x4237ad#64 0x4237af#64
    (alu .xor .b32 .rsi .rsi)
    [0x31, 0xf6] := by pin_instruction

theorem i4237af : Encoding programImage 0x4237af#64 0x4237b3#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.imm 0x4#64))))
    [0x48, 0x83, 0xfe, 0x04] := by pin_instruction

theorem i4237b3 : Encoding programImage 0x4237b3#64 0x4237b5#64
    (.branch (.jcc .equal .b64 0x32#64))
    [0x74, 0x32] := by pin_instruction

theorem i4237b5 : Encoding programImage 0x4237b5#64 0x4237b7#64
    (.move (.mov .b32 (.reg (.low .rbx) (.mem (operand .rcx 0x0#64)))))
    [0x8b, 0x19] := by pin_instruction

theorem i4237b7 : Encoding programImage 0x4237b7#64 0x4237b9#64
    (.arithmetic (.test .b32 (.reg (.low .rbx)) (.reg (.low .rbx))))
    [0x85, 0xdb] := by pin_instruction

theorem i4237b9 : Encoding programImage 0x4237b9#64 0x4237bb#64
    (.branch (.jcc .nonNegative .b64 0x23#64))
    [0x79, 0x23] := by pin_instruction

theorem i4237bb : Encoding programImage 0x4237bb#64 0x4237bd#64
    (.move (.mov .b32 (.reg (.low .rdx) (.reg (.low .rbx)))))
    [0x89, 0xda] := by pin_instruction

theorem i4237bd : Encoding programImage 0x4237bd#64 0x4237bf#64
    (alu .xor .b32 .rdx .rbp)
    [0x31, 0xea] := by pin_instruction

theorem i4237bf : Encoding programImage 0x4237bf#64 0x4237c5#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rdx) (.imm 0x1fffffff#32))) .set))
    [0x81, 0xe2, 0xff, 0xff, 0xff, 0x1f] := by pin_instruction

theorem i4237c5 : Encoding programImage 0x4237c5#64 0x4237c7#64
    (.branch (.jcc .notEqual .b64 0x17#64))
    [0x75, 0x17] := by pin_instruction

theorem i4237c7 : Encoding programImage 0x4237c7#64 0x4237cb#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffff0#64) (.reg (.low .r13)))))
    [0x44, 0x39, 0x69, 0xf0] := by pin_instruction

theorem i4237cb : Encoding programImage 0x4237cb#64 0x4237cd#64
    (.branch (.jcc .notEqual .b64 0x11#64))
    [0x75, 0x11] := by pin_instruction

theorem i4237cd : Encoding programImage 0x4237cd#64 0x4237d1#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffff4#64) (.reg (.low .r12)))))
    [0x44, 0x39, 0x61, 0xf4] := by pin_instruction

theorem i4237d1 : Encoding programImage 0x4237d1#64 0x4237d3#64
    (.branch (.jcc .notEqual .b64 0xb#64))
    [0x75, 0x0b] := by pin_instruction

theorem i4237d3 : Encoding programImage 0x4237d3#64 0x4237d7#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffff8#64) (.reg (.low .r8)))))
    [0x44, 0x39, 0x41, 0xf8] := by pin_instruction

theorem i4237d7 : Encoding programImage 0x4237d7#64 0x4237d9#64
    (.branch (.jcc .notEqual .b64 0x5#64))
    [0x75, 0x05] := by pin_instruction

theorem i4237d9 : Encoding programImage 0x4237d9#64 0x4237dc#64
    (.arithmetic (.cmp .b32 (.mem (operand .rcx 0xfffffffffffffffc#64) (.reg (.low .rax)))))
    [0x39, 0x41, 0xfc] := by pin_instruction

theorem i4237dc : Encoding programImage 0x4237dc#64 0x4237de#64
    (.branch (.jcc .equal .b64 0x22#64))
    [0x74, 0x22] := by pin_instruction

theorem i4237de : Encoding programImage 0x4237de#64 0x4237e1#64
    (.arithmetic (.unary .inc .b64 (.inPlace (.reg (.low .rsi))) .set))
    [0x48, 0xff, 0xc6] := by pin_instruction

theorem i4237e1 : Encoding programImage 0x4237e1#64 0x4237e5#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rcx) (.imm 0x14#64))) .set))
    [0x48, 0x83, 0xc1, 0x14] := by pin_instruction

theorem i4237e5 : Encoding programImage 0x4237e5#64 0x4237e7#64
    (.branch (.jmp .b64 0xffffffffffffffc8#64))
    [0xeb, 0xc8] := by pin_instruction

theorem i4237e7 : Encoding programImage 0x4237e7#64 0x4237eb#64
    (.arithmetic (.unary .inc .b64 (.inPlace (.mem .unlocked (operand .r14 0x8#64))) .set))
    [0x49, 0xff, 0x46, 0x08] := by pin_instruction

theorem i4237eb : Encoding programImage 0x4237eb#64 0x4237ed#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i4237ed : Encoding programImage 0x4237ed#64 0x4237ef#64
    (.move (.mov .b8 (.reg (.low .rcx) (.imm 0x2#8))))
    [0xb1, 0x02] := by pin_instruction

theorem i4237ef : Encoding programImage 0x4237ef#64 0x4237f1#64
    (.move (.mov .b32 (.reg (.low .rdx) (.reg (.low .rcx)))))
    [0x89, 0xca] := by pin_instruction

theorem i4237f1 : Encoding programImage 0x4237f1#64 0x4237f5#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rsp) (.imm 0x18#64))) .set))
    [0x48, 0x83, 0xc4, 0x18] := by pin_instruction

theorem i4237f5 : Encoding programImage 0x4237f5#64 0x4237f6#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i4237f6 : Encoding programImage 0x4237f6#64 0x4237f8#64
    (.stack (.pop .b64 (.reg (.low .r12))))
    [0x41, 0x5c] := by pin_instruction

theorem i4237f8 : Encoding programImage 0x4237f8#64 0x4237fa#64
    (.stack (.pop .b64 (.reg (.low .r13))))
    [0x41, 0x5d] := by pin_instruction

theorem i4237fa : Encoding programImage 0x4237fa#64 0x4237fc#64
    (.stack (.pop .b64 (.reg (.low .r14))))
    [0x41, 0x5e] := by pin_instruction

theorem i4237fc : Encoding programImage 0x4237fc#64 0x4237fe#64
    (.stack (.pop .b64 (.reg (.low .r15))))
    [0x41, 0x5f] := by pin_instruction

theorem i4237fe : Encoding programImage 0x4237fe#64 0x4237ff#64
    (.stack (.pop .b64 (.reg (.low .rbp))))
    [0x5d] := by pin_instruction

theorem i4237ff : Encoding programImage 0x4237ff#64 0x423800#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i423800 : Encoding programImage 0x423800#64 0x423805#64
    (.branch (.call .b64 0xfe8#64))
    [0xe8, 0xe8, 0x0f, 0x00, 0x00] := by pin_instruction

theorem i423805 : Encoding programImage 0x423805#64 0x423808#64
    (.arithmetic (.unary .inc .b64 (.inPlace (.mem .unlocked (operand .r14 0x0#64))) .set))
    [0x49, 0xff, 0x06] := by pin_instruction

theorem i423808 : Encoding programImage 0x423808#64 0x42380b#64
    (.shift (.shift .shr .b32 (.inPlace (.reg (.low .rbx))) (.imm 0x1e#8) .set))
    [0xc1, 0xeb, 0x1e] := by pin_instruction

theorem i42380b : Encoding programImage 0x42380b#64 0x42380e#64
    (.arithmetic (.alu .and .b8 (.inPlace (.reg (.low .rbx) (.imm 0x1#8))) .set))
    [0x80, 0xe3, 0x01] := by pin_instruction

theorem i42380e : Encoding programImage 0x42380e#64 0x423810#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i423810 : Encoding programImage 0x423810#64 0x423812#64
    (.move (.mov .b32 (.reg (.low .rcx) (.reg (.low .rbx)))))
    [0x89, 0xd9] := by pin_instruction

theorem i423812 : Encoding programImage 0x423812#64 0x423814#64
    (.branch (.jmp .b64 0xffffffffffffffdb#64))
    [0xeb, 0xdb] := by pin_instruction

end X86Verify.MemoTable.Code
