import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! Checked encodings of all instructions between the entry of FlatStack::pop and the
end of FlatStack::push. Every certificate checks the actual image bytes and the decode. -/
namespace X86Verify.FlatStack.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i42419c : Encoding programImage 0x42419c#64 0x42419f#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .rdi 0x8#64)))))
    [0x8b, 0x47, 0x08] := by pin_instruction

theorem i42419f : Encoding programImage 0x42419f#64 0x4241a1#64
    (.arithmetic (.test .b32 (.reg (.low .rax)) (.reg (.low .rax))))
    [0x85, 0xc0] := by pin_instruction

theorem i4241a1 : Encoding programImage 0x4241a1#64 0x4241a3#64
    (.branch (.jcc .equal .b64 0x2f#64))
    [0x74, 0x2f] := by pin_instruction

theorem i4241a3 : Encoding programImage 0x4241a3#64 0x4241a5#64
    (.arithmetic (.unary .dec .b32 (.inPlace (.reg (.low .rax))) .set))
    [0xff, 0xc8] := by pin_instruction

theorem i4241a5 : Encoding programImage 0x4241a5#64 0x4241a7#64
    (.move (.mov .b32 (.reg (.low .rdx) (.mem (operand .rdi 0x0#64)))))
    [0x8b, 0x17] := by pin_instruction

theorem i4241a7 : Encoding programImage 0x4241a7#64 0x4241aa#64
    (.move (.lea .b32 .rcx (operand .rax 0x0#64 (some ⟨.rdx, .x1⟩))))
    [0x8d, 0x0c, 0x10] := by pin_instruction

theorem i4241aa : Encoding programImage 0x4241aa#64 0x4241ae#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rcx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe1, 0x20] := by pin_instruction

theorem i4241ae : Encoding programImage 0x4241ae#64 0x4241b0#64
    (alu .add .b32 .rdx .rax)
    [0x01, 0xc2] := by pin_instruction

theorem i4241b0 : Encoding programImage 0x4241b0#64 0x4241b3#64
    (.move (.mov .b32 (.mem (operand .rdi 0x8#64) (.reg (.low .rax)))))
    [0x89, 0x47, 0x08] := by pin_instruction

theorem i4241b3 : Encoding programImage 0x4241b3#64 0x4241b8#64
    (.move (.mov .b32 (.reg (.low .rax) (.imm 0x1501#32))))
    [0xb8, 0x01, 0x15, 0x00, 0x00] := by pin_instruction

theorem i4241b8 : Encoding programImage 0x4241b8#64 0x4241bc#64
    (.move (.cmovcc .below .b64 (.inPlace .rcx) (.reg (.low .rax))))
    [0x48, 0x0f, 0x42, 0xc8] := by pin_instruction

theorem i4241bc : Encoding programImage 0x4241bc#64 0x4241bf#64
    (.arithmetic (.cmp .b8 (.reg (.low .rcx) (.imm 0x1#8))))
    [0x80, 0xf9, 0x01] := by pin_instruction

theorem i4241bf : Encoding programImage 0x4241bf#64 0x4241c1#64
    (.branch (.jcc .equal .b64 0x2c#64))
    [0x74, 0x2c] := by pin_instruction

theorem i4241c1 : Encoding programImage 0x4241c1#64 0x4241c5#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rcx))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe9, 0x20] := by pin_instruction

theorem i4241c5 : Encoding programImage 0x4241c5#64 0x4241c9#64
    (.move (.mov .b64 (.reg (.low .rdx) (.mem (operand .rsi 0x8#64)))))
    [0x48, 0x8b, 0x56, 0x08] := by pin_instruction

theorem i4241c9 : Encoding programImage 0x4241c9#64 0x4241cc#64
    (.arithmetic (.cmp .b64 (.reg (.low .rdx) (.reg (.low .rcx)))))
    [0x48, 0x39, 0xca] := by pin_instruction

theorem i4241cc : Encoding programImage 0x4241cc#64 0x4241ce#64
    (.branch (.jcc .above .b64 0xa#64))
    [0x77, 0x0a] := by pin_instruction

theorem i4241ce : Encoding programImage 0x4241ce#64 0x4241d0#64
    (alu .xor .b32 .rsi .rsi)
    [0x31, 0xf6] := by pin_instruction

theorem i4241d0 : Encoding programImage 0x4241d0#64 0x4241d2#64
    (.branch (.jmp .b64 0x10#64))
    [0xeb, 0x10] := by pin_instruction

theorem i4241d2 : Encoding programImage 0x4241d2#64 0x4241d7#64
    (.move (.mov .b32 (.reg (.low .rax) (.imm 0x1501#32))))
    [0xb8, 0x01, 0x15, 0x00, 0x00] := by pin_instruction

theorem i4241d7 : Encoding programImage 0x4241d7#64 0x4241d8#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i4241d8 : Encoding programImage 0x4241d8#64 0x4241db#64
    (.move (.mov .b64 (.reg (.low .rax) (.mem (operand .rsi 0x0#64)))))
    [0x48, 0x8b, 0x06] := by pin_instruction

theorem i4241db : Encoding programImage 0x4241db#64 0x4241de#64
    (.move (.mov .b32 (.reg (.low .rsi) (.mem (operand .rax 0x0#64 (some ⟨.rcx, .x4⟩))))))
    [0x8b, 0x34, 0x88] := by pin_instruction

theorem i4241de : Encoding programImage 0x4241de#64 0x4241e2#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rsi))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe6, 0x20] := by pin_instruction

theorem i4241e2 : Encoding programImage 0x4241e2#64 0x4241e4#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i4241e4 : Encoding programImage 0x4241e4#64 0x4241e7#64
    (.arithmetic (.cmp .b64 (.reg (.low .rdx) (.reg (.low .rcx)))))
    [0x48, 0x39, 0xca] := by pin_instruction

theorem i4241e7 : Encoding programImage 0x4241e7#64 0x4241ea#64
    (.bitOps (.setcc .belowOrEqual (.reg (.low .rax))))
    [0x0f, 0x96, 0xc0] := by pin_instruction

theorem i4241ea : Encoding programImage 0x4241ea#64 0x4241ed#64
    (alu .or .b64 .rax .rsi)
    [0x48, 0x09, 0xf0] := by pin_instruction

theorem i4241ed : Encoding programImage 0x4241ed#64 0x4241ee#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i4241ee : Encoding programImage 0x4241ee#64 0x4241f1#64
    (.move (.mov .b32 (.reg (.low .rcx) (.mem (operand .rdi 0x8#64)))))
    [0x8b, 0x4f, 0x08] := by pin_instruction

theorem i4241f1 : Encoding programImage 0x4241f1#64 0x4241f3#64
    (.move (.mov .b8 (.reg (.low .rax) (.imm 0x15#8))))
    [0xb0, 0x15] := by pin_instruction

theorem i4241f3 : Encoding programImage 0x4241f3#64 0x4241f6#64
    (.arithmetic (.cmp .b32 (.reg (.low .rcx) (.mem (operand .rdi 0x4#64)))))
    [0x3b, 0x4f, 0x04] := by pin_instruction

theorem i4241f6 : Encoding programImage 0x4241f6#64 0x4241f8#64
    (.branch (.jcc .aboveOrEqual .b64 0x35#64))
    [0x73, 0x35] := by pin_instruction

theorem i4241f8 : Encoding programImage 0x4241f8#64 0x4241fb#64
    (.move (.mov .b32 (.reg (.low .r8) (.mem (operand .rdi 0x0#64)))))
    [0x44, 0x8b, 0x07] := by pin_instruction

theorem i4241fb : Encoding programImage 0x4241fb#64 0x4241ff#64
    (.move (.lea .b32 .r9 (operand .rcx 0x0#64 (some ⟨.r8, .x1⟩))))
    [0x46, 0x8d, 0x0c, 0x01] := by pin_instruction

theorem i4241ff : Encoding programImage 0x4241ff#64 0x424203#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .r9))) (.imm 0x20#8) .set))
    [0x49, 0xc1, 0xe1, 0x20] := by pin_instruction

theorem i424203 : Encoding programImage 0x424203#64 0x424206#64
    (alu .add .b32 .r8 .rcx)
    [0x41, 0x01, 0xc8] := by pin_instruction

theorem i424206 : Encoding programImage 0x424206#64 0x42420c#64
    (.move (.mov .b32 (.reg (.low .r8) (.imm 0x1501#32))))
    [0x41, 0xb8, 0x01, 0x15, 0x00, 0x00] := by pin_instruction

theorem i42420c : Encoding programImage 0x42420c#64 0x424210#64
    (.move (.cmovcc .aboveOrEqual .b64 (.inPlace .r8) (.reg (.low .r9))))
    [0x4d, 0x0f, 0x43, 0xc1] := by pin_instruction

theorem i424210 : Encoding programImage 0x424210#64 0x424213#64
    (.arithmetic (.test .b8 (.reg (.low .r8)) (.reg (.low .r8))))
    [0x45, 0x84, 0xc0] := by pin_instruction

theorem i424213 : Encoding programImage 0x424213#64 0x424215#64
    (.branch (.jcc .notEqual .b64 0x18#64))
    [0x75, 0x18] := by pin_instruction

theorem i424215 : Encoding programImage 0x424215#64 0x424219#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .r8))) (.imm 0x20#8) .set))
    [0x49, 0xc1, 0xe8, 0x20] := by pin_instruction

theorem i424219 : Encoding programImage 0x424219#64 0x42421d#64
    (.arithmetic (.cmp .b64 (.mem (operand .rsi 0x8#64) (.reg (.low .r8)))))
    [0x4c, 0x39, 0x46, 0x08] := by pin_instruction

theorem i42421d : Encoding programImage 0x42421d#64 0x42421f#64
    (.branch (.jcc .belowOrEqual .b64 0xf#64))
    [0x76, 0x0f] := by pin_instruction

theorem i42421f : Encoding programImage 0x42421f#64 0x424222#64
    (.move (.mov .b64 (.reg (.low .rax) (.mem (operand .rsi 0x0#64)))))
    [0x48, 0x8b, 0x06] := by pin_instruction

theorem i424222 : Encoding programImage 0x424222#64 0x424226#64
    (.move (.mov .b32 (.mem (operand .rax 0x0#64 (some ⟨.r8, .x4⟩)) (.reg (.low .rdx)))))
    [0x42, 0x89, 0x14, 0x80] := by pin_instruction

theorem i424226 : Encoding programImage 0x424226#64 0x424228#64
    (.arithmetic (.unary .inc .b32 (.inPlace (.reg (.low .rcx))) .set))
    [0xff, 0xc1] := by pin_instruction

theorem i424228 : Encoding programImage 0x424228#64 0x42422b#64
    (.move (.mov .b32 (.mem (operand .rdi 0x8#64) (.reg (.low .rcx)))))
    [0x89, 0x4f, 0x08] := by pin_instruction

theorem i42422b : Encoding programImage 0x42422b#64 0x42422d#64
    (.move (.mov .b8 (.reg (.low .rax) (.imm 0xff#8))))
    [0xb0, 0xff] := by pin_instruction

theorem i42422d : Encoding programImage 0x42422d#64 0x42422e#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i42422e : Encoding programImage 0x42422e#64 0x424230#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i424230 : Encoding programImage 0x424230#64 0x424231#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.FlatStack.Code
