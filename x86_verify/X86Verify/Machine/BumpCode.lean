import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! Exact release ELF instruction boundaries. Each goal checks the PT_LOAD bytes, next
program counter, lower-half bounds and Rattle decoding. -/
namespace X86Verify.BumpArena.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i40f58b : Encoding programImage 0x40f58b#64 0x40f58e#64
    (.move (.mov .b32 (.reg (.low .rcx) (.mem (operand .rdi 0x18#64)))))
    [0x8b, 0x4f, 0x18] := by pin_instruction

theorem i40f58e : Encoding programImage 0x40f58e#64 0x40f590#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i40f590 : Encoding programImage 0x40f590#64 0x40f593#64
    (.arithmetic (.alu .sub .b32 (.inPlace (.reg (.low .rcx) (.mem (operand .rdi 0x14#64)))) .set))
    [0x2b, 0x4f, 0x14] := by pin_instruction

theorem i40f593 : Encoding programImage 0x40f593#64 0x40f596#64
    (.move (.cmovcc .below .b32 (.inPlace .rcx) (.reg (.low .rax))))
    [0x0f, 0x42, 0xc8] := by pin_instruction

theorem i40f596 : Encoding programImage 0x40f596#64 0x40f599#64
    (.arithmetic (.alu .add .b32 (.inPlace (.reg (.low .rcx) (.mem (operand .rdi 0x10#64)))) .set))
    [0x03, 0x4f, 0x10] := by pin_instruction

theorem i40f599 : Encoding programImage 0x40f599#64 0x40f59b#64
    (.stack (.push .b64 (.imm 0xffffffffffffffff#64)))
    [0x6a, 0xff] := by pin_instruction

theorem i40f59b : Encoding programImage 0x40f59b#64 0x40f59c#64
    (.stack (.pop .b64 (.reg (.low .rax))))
    [0x58] := by pin_instruction

theorem i40f59c : Encoding programImage 0x40f59c#64 0x40f59f#64
    (.move (.cmovcc .aboveOrEqual .b32 (.inPlace .rax) (.reg (.low .rcx))))
    [0x0f, 0x43, 0xc1] := by pin_instruction

theorem i40f59f : Encoding programImage 0x40f59f#64 0x40f5a2#64
    (.arithmetic (.cmp .b32 (.reg (.low .rax) (.mem (operand .rdi 0x1c#64)))))
    [0x3b, 0x47, 0x1c] := by pin_instruction

theorem i40f5a2 : Encoding programImage 0x40f5a2#64 0x40f5a4#64
    (.branch (.jcc .belowOrEqual .b64 0x3#64))
    [0x76, 0x03] := by pin_instruction

theorem i40f5a4 : Encoding programImage 0x40f5a4#64 0x40f5a7#64
    (.move (.mov .b32 (.mem (operand .rdi 0x1c#64) (.reg (.low .rax)))))
    [0x89, 0x47, 0x1c] := by pin_instruction

theorem i40f5a7 : Encoding programImage 0x40f5a7#64 0x40f5a8#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i40f4a3 : Encoding programImage 0x40f4a3#64 0x40f4a4#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i40f4a4 : Encoding programImage 0x40f4a4#64 0x40f4a7#64
    (.move (.mov .b32 (.reg (.low .rbx) (.mem (operand .rdi 0x10#64)))))
    [0x8b, 0x5f, 0x10] := by pin_instruction

theorem i40f4a7 : Encoding programImage 0x40f4a7#64 0x40f4aa#64
    (.move (.lea .b32 .rcx (operand .rbx 0x0#64 (some ⟨.rsi, .x1⟩))))
    [0x8d, 0x0c, 0x33] := by pin_instruction

theorem i40f4aa : Encoding programImage 0x40f4aa#64 0x40f4ae#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rcx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe1, 0x20] := by pin_instruction

theorem i40f4ae : Encoding programImage 0x40f4ae#64 0x40f4b0#64
    (alu .add .b32 .rsi .rbx)
    [0x01, 0xde] := by pin_instruction

theorem i40f4b0 : Encoding programImage 0x40f4b0#64 0x40f4b2#64
    (.stack (.push .b64 (.imm 0x1#64)))
    [0x6a, 0x01] := by pin_instruction

theorem i40f4b2 : Encoding programImage 0x40f4b2#64 0x40f4b3#64
    (.stack (.pop .b64 (.reg (.low .rax))))
    [0x58] := by pin_instruction

theorem i40f4b3 : Encoding programImage 0x40f4b3#64 0x40f4b7#64
    (.move (.cmovcc .below .b64 (.inPlace .rcx) (.reg (.low .rax))))
    [0x48, 0x0f, 0x42, 0xc8] := by pin_instruction

theorem i40f4b7 : Encoding programImage 0x40f4b7#64 0x40f4b9#64
    (.arithmetic (.test .b8 (.reg (.low .rcx)) (.reg (.low .rcx))))
    [0x84, 0xc9] := by pin_instruction

theorem i40f4b9 : Encoding programImage 0x40f4b9#64 0x40f4bb#64
    (.branch (.jcc .notEqual .b64 0x18#64))
    [0x75, 0x18] := by pin_instruction

theorem i40f4bb : Encoding programImage 0x40f4bb#64 0x40f4bf#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rcx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe9, 0x20] := by pin_instruction

theorem i40f4bf : Encoding programImage 0x40f4bf#64 0x40f4c2#64
    (.arithmetic (.cmp .b32 (.mem (operand .rdi 0x14#64) (.reg (.low .rcx)))))
    [0x39, 0x4f, 0x14] := by pin_instruction

theorem i40f4c2 : Encoding programImage 0x40f4c2#64 0x40f4c4#64
    (.branch (.jcc .below .b64 0xf#64))
    [0x72, 0x0f] := by pin_instruction

theorem i40f4c4 : Encoding programImage 0x40f4c4#64 0x40f4c7#64
    (.move (.mov .b32 (.mem (operand .rdi 0x10#64) (.reg (.low .rcx)))))
    [0x89, 0x4f, 0x10] := by pin_instruction

theorem i40f4c7 : Encoding programImage 0x40f4c7#64 0x40f4cc#64
    (.branch (.call .b64 0xbf#64))
    [0xe8, 0xbf, 0x00, 0x00, 0x00] := by pin_instruction

theorem i40f4cc : Encoding programImage 0x40f4cc#64 0x40f4d0#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rbx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe3, 0x20] := by pin_instruction

theorem i40f4d0 : Encoding programImage 0x40f4d0#64 0x40f4d3#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xd8] := by pin_instruction

theorem i40f4d3 : Encoding programImage 0x40f4d3#64 0x40f4d4#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i40f4d4 : Encoding programImage 0x40f4d4#64 0x40f4d5#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i40f5a8 : Encoding programImage 0x40f5a8#64 0x40f5a9#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i40f5a9 : Encoding programImage 0x40f5a9#64 0x40f5ac#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .rdi 0x14#64)))))
    [0x8b, 0x47, 0x14] := by pin_instruction

theorem i40f5ac : Encoding programImage 0x40f5ac#64 0x40f5ae#64
    (.move (.mov .b32 (.reg (.low .rbx) (.reg (.low .rax)))))
    [0x89, 0xc3] := by pin_instruction

theorem i40f5ae : Encoding programImage 0x40f5ae#64 0x40f5b0#64
    (alu .sub .b32 .rbx .rsi)
    [0x29, 0xf3] := by pin_instruction

theorem i40f5b0 : Encoding programImage 0x40f5b0#64 0x40f5b4#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rbx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe3, 0x20] := by pin_instruction

theorem i40f5b4 : Encoding programImage 0x40f5b4#64 0x40f5b6#64
    (.arithmetic (.cmp .b32 (.reg (.low .rax) (.reg (.low .rsi)))))
    [0x39, 0xf0] := by pin_instruction

theorem i40f5b6 : Encoding programImage 0x40f5b6#64 0x40f5b8#64
    (.stack (.push .b64 (.imm 0x1#64)))
    [0x6a, 0x01] := by pin_instruction

theorem i40f5b8 : Encoding programImage 0x40f5b8#64 0x40f5b9#64
    (.stack (.pop .b64 (.reg (.low .rax))))
    [0x58] := by pin_instruction

theorem i40f5b9 : Encoding programImage 0x40f5b9#64 0x40f5bd#64
    (.move (.cmovcc .below .b64 (.inPlace .rbx) (.reg (.low .rax))))
    [0x48, 0x0f, 0x42, 0xd8] := by pin_instruction

theorem i40f5bd : Encoding programImage 0x40f5bd#64 0x40f5bf#64
    (.arithmetic (.test .b8 (.reg (.low .rbx)) (.reg (.low .rbx))))
    [0x84, 0xdb] := by pin_instruction

theorem i40f5bf : Encoding programImage 0x40f5bf#64 0x40f5c1#64
    (.branch (.jcc .notEqual .b64 0x17#64))
    [0x75, 0x17] := by pin_instruction

theorem i40f5c1 : Encoding programImage 0x40f5c1#64 0x40f5c4#64
    (.move (.mov .b64 (.reg (.low .rcx) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xd9] := by pin_instruction

theorem i40f5c4 : Encoding programImage 0x40f5c4#64 0x40f5c8#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rcx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe9, 0x20] := by pin_instruction

theorem i40f5c8 : Encoding programImage 0x40f5c8#64 0x40f5cb#64
    (.arithmetic (.cmp .b32 (.mem (operand .rdi 0x10#64) (.reg (.low .rcx)))))
    [0x39, 0x4f, 0x10] := by pin_instruction

theorem i40f5cb : Encoding programImage 0x40f5cb#64 0x40f5cd#64
    (.branch (.jcc .above .b64 0xb#64))
    [0x77, 0x0b] := by pin_instruction

theorem i40f5cd : Encoding programImage 0x40f5cd#64 0x40f5d0#64
    (.move (.mov .b32 (.mem (operand .rdi 0x14#64) (.reg (.low .rcx)))))
    [0x89, 0x4f, 0x14] := by pin_instruction

theorem i40f5d0 : Encoding programImage 0x40f5d0#64 0x40f5d5#64
    (.branch (.call .b64 0xffffffffffffffb6#64))
    [0xe8, 0xb6, 0xff, 0xff, 0xff] := by pin_instruction

theorem i40f5d5 : Encoding programImage 0x40f5d5#64 0x40f5d8#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xd8] := by pin_instruction

theorem i40f5d8 : Encoding programImage 0x40f5d8#64 0x40f5d9#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i40f5d9 : Encoding programImage 0x40f5d9#64 0x40f5da#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i40d80a : Encoding programImage 0x40d80a#64 0x40d80d#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rdi)))))
    [0x48, 0x89, 0xf8] := by pin_instruction

theorem i40d80d : Encoding programImage 0x40d80d#64 0x40d810#64
    (.move (.lea .b32 .rdi (operand .rdx 0x14#64)))
    [0x8d, 0x7a, 0x14] := by pin_instruction

theorem i40d810 : Encoding programImage 0x40d810#64 0x40d814#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rdi))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe7, 0x20] := by pin_instruction

theorem i40d814 : Encoding programImage 0x40d814#64 0x40d817#64
    (.arithmetic (.cmp .b32 (.reg (.low .rdx) (.imm 0xffffffec#32))))
    [0x83, 0xfa, 0xec] := by pin_instruction

theorem i40d817 : Encoding programImage 0x40d817#64 0x40d819#64
    (.stack (.push .b64 (.imm 0x1#64)))
    [0x6a, 0x01] := by pin_instruction

theorem i40d819 : Encoding programImage 0x40d819#64 0x40d81a#64
    (.stack (.pop .b64 (.reg (.low .rcx))))
    [0x59] := by pin_instruction

theorem i40d81a : Encoding programImage 0x40d81a#64 0x40d81e#64
    (.move (.cmovcc .below .b64 (.inPlace .rcx) (.reg (.low .rdi))))
    [0x48, 0x0f, 0x42, 0xcf] := by pin_instruction

theorem i40d81e : Encoding programImage 0x40d81e#64 0x40d821#64
    (.arithmetic (.cmp .b8 (.reg (.low .rcx) (.imm 0x1#8))))
    [0x80, 0xf9, 0x01] := by pin_instruction

theorem i40d821 : Encoding programImage 0x40d821#64 0x40d823#64
    (.branch (.jcc .notEqual .b64 0x9#64))
    [0x75, 0x09] := by pin_instruction

theorem i40d823 : Encoding programImage 0x40d823#64 0x40d827#64
    (.move (.mov .b8 (.mem (operand .rax 0x1#64) (.imm 0x0#8))))
    [0xc6, 0x40, 0x01, 0x00] := by pin_instruction

theorem i40d827 : Encoding programImage 0x40d827#64 0x40d829#64
    (.move (.mov .b8 (.reg (.low .rcx) (.imm 0x1#8))))
    [0xb1, 0x01] := by pin_instruction

theorem i40d829 : Encoding programImage 0x40d829#64 0x40d82b#64
    (.move (.mov .b8 (.mem (operand .rax 0x0#64) (.reg (.low .rcx)))))
    [0x88, 0x08] := by pin_instruction

theorem i40d82b : Encoding programImage 0x40d82b#64 0x40d82c#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i40d82c : Encoding programImage 0x40d82c#64 0x40d830#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rcx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe9, 0x20] := by pin_instruction

theorem i40d830 : Encoding programImage 0x40d830#64 0x40d832#64
    (.move (.mov .b32 (.reg (.low .rdx) (.reg (.low .rdx)))))
    [0x89, 0xd2] := by pin_instruction

theorem i40d832 : Encoding programImage 0x40d832#64 0x40d835#64
    (.arithmetic (.cmp .b64 (.reg (.low .rcx) (.reg (.low .rdx)))))
    [0x48, 0x39, 0xd1] := by pin_instruction

theorem i40d835 : Encoding programImage 0x40d835#64 0x40d837#64
    (.branch (.jcc .below .b64 0xffffffffffffffec#64))
    [0x72, 0xec] := by pin_instruction

theorem i40d837 : Encoding programImage 0x40d837#64 0x40d83b#64
    (.arithmetic (.cmp .b64 (.reg (.low .rcx) (.mem (operand .rsi 0x8#64)))))
    [0x48, 0x3b, 0x4e, 0x08] := by pin_instruction

theorem i40d83b : Encoding programImage 0x40d83b#64 0x40d83d#64
    (.branch (.jcc .above .b64 0xffffffffffffffe6#64))
    [0x77, 0xe6] := by pin_instruction

theorem i40d83d : Encoding programImage 0x40d83d#64 0x40d83f#64
    (alu .sub .b32 .rcx .rdx)
    [0x29, 0xd1] := by pin_instruction

theorem i40d83f : Encoding programImage 0x40d83f#64 0x40d842#64
    (.arithmetic (.cmp .b32 (.reg (.low .rcx) (.imm 0x14#32))))
    [0x83, 0xf9, 0x14] := by pin_instruction

theorem i40d842 : Encoding programImage 0x40d842#64 0x40d844#64
    (.branch (.jcc .notEqual .b64 0xffffffffffffffdf#64))
    [0x75, 0xdf] := by pin_instruction

theorem i40d844 : Encoding programImage 0x40d844#64 0x40d848#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rdx))) (.imm 0x2#8) .set))
    [0x48, 0xc1, 0xe2, 0x02] := by pin_instruction

theorem i40d848 : Encoding programImage 0x40d848#64 0x40d84b#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rdx) (.mem (operand .rsi 0x0#64)))) .set))
    [0x48, 0x03, 0x16] := by pin_instruction

theorem i40d84b : Encoding programImage 0x40d84b#64 0x40d84f#64
    (.move (.mov .b64 (.mem (operand .rax 0x8#64) (.reg (.low .rdx)))))
    [0x48, 0x89, 0x50, 0x08] := by pin_instruction

theorem i40d84f : Encoding programImage 0x40d84f#64 0x40d851#64
    (alu .xor .b32 .rcx .rcx)
    [0x31, 0xc9] := by pin_instruction

theorem i40d851 : Encoding programImage 0x40d851#64 0x40d853#64
    (.branch (.jmp .b64 0xffffffffffffffd6#64))
    [0xeb, 0xd6] := by pin_instruction

end X86Verify.BumpArena.Code
