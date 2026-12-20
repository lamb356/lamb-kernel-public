import X86Verify.Machine.Bytes
import X86Verify.Machine.Access
import X86Verify.ProgramImage

/-! Byte and decode certificates for every instruction from `valid_layout` to both RETs.
The two exit addresses are inside this procedure. The next symbol begins at 0x40d5fe. -/
namespace X86Verify.Layout.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i40d575 : Encoding programImage 0x40d575#64 0x40d578#64
    (.arithmetic (.test .b64 (.reg (.low .rdi)) (.reg (.low .rdi))))
    [0x48, 0x85, 0xff] := by pin_instruction

theorem i40d578 : Encoding programImage 0x40d578#64 0x40d57b#64
    (.bitOps (.setcc .equal (.reg (.low .rax))))
    [0x0f, 0x94, 0xc0] := by pin_instruction

theorem i40d57b : Encoding programImage 0x40d57b#64 0x40d57e#64
    (.arithmetic (.test .b64 (.reg (.low .rdx)) (.reg (.low .rdx))))
    [0x48, 0x85, 0xd2] := by pin_instruction

theorem i40d57e : Encoding programImage 0x40d57e#64 0x40d582#64
    (.bitOps (.setcc .equal (.reg (.low .r9))))
    [0x41, 0x0f, 0x94, 0xc1] := by pin_instruction

theorem i40d582 : Encoding programImage 0x40d582#64 0x40d585#64
    (alu .or .b8 .r9 .rax)
    [0x41, 0x08, 0xc1] := by pin_instruction

theorem i40d585 : Encoding programImage 0x40d585#64 0x40d588#64
    (.arithmetic (.test .b64 (.reg (.low .r8)) (.reg (.low .r8))))
    [0x4d, 0x85, 0xc0] := by pin_instruction

theorem i40d588 : Encoding programImage 0x40d588#64 0x40d58b#64
    (.bitOps (.setcc .equal (.reg (.low .rax))))
    [0x0f, 0x94, 0xc0] := by pin_instruction

theorem i40d58b : Encoding programImage 0x40d58b#64 0x40d58e#64
    (alu .or .b8 .rax .r9)
    [0x44, 0x08, 0xc8] := by pin_instruction

theorem i40d58e : Encoding programImage 0x40d58e#64 0x40d590#64
    (.branch (.jcc .notEqual .b64 0x6b#64))
    [0x75, 0x6b] := by pin_instruction

theorem i40d590 : Encoding programImage 0x40d590#64 0x40d593#64
    (.move (.mov .b32 (.reg (.low .rax) (.reg (.low .r8)))))
    [0x44, 0x89, 0xc0] := by pin_instruction

theorem i40d593 : Encoding programImage 0x40d593#64 0x40d595#64
    (alu .or .b32 .rax .rdx)
    [0x09, 0xd0] := by pin_instruction

theorem i40d595 : Encoding programImage 0x40d595#64 0x40d597#64
    (.arithmetic (.test .b8 (.reg (.low .rax)) (.imm 0x3#8)))
    [0xa8, 0x03] := by pin_instruction

theorem i40d597 : Encoding programImage 0x40d597#64 0x40d599#64
    (.branch (.jcc .notEqual .b64 0x62#64))
    [0x75, 0x62] := by pin_instruction

theorem i40d599 : Encoding programImage 0x40d599#64 0x40d59c#64
    (.arithmetic (.test .b64 (.reg (.low .rsi)) (.reg (.low .rsi))))
    [0x48, 0x85, 0xf6] := by pin_instruction

theorem i40d59c : Encoding programImage 0x40d59c#64 0x40d59f#64
    (.bitOps (.setcc .negative (.reg (.low .rax))))
    [0x0f, 0x98, 0xc0] := by pin_instruction

theorem i40d59f : Encoding programImage 0x40d59f#64 0x40d5a2#64
    (.move (.mov .b64 (.reg (.low .r9) (.reg (.low .rcx)))))
    [0x49, 0x89, 0xc9] := by pin_instruction

theorem i40d5a2 : Encoding programImage 0x40d5a2#64 0x40d5a6#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .r9))) (.imm 0x3d#8) .set))
    [0x49, 0xc1, 0xe9, 0x3d] := by pin_instruction

theorem i40d5a6 : Encoding programImage 0x40d5a6#64 0x40d5aa#64
    (.bitOps (.setcc .notEqual (.reg (.low .r9))))
    [0x41, 0x0f, 0x95, 0xc1] := by pin_instruction

theorem i40d5aa : Encoding programImage 0x40d5aa#64 0x40d5ad#64
    (alu .or .b8 .r9 .rax)
    [0x41, 0x08, 0xc1] := by pin_instruction

theorem i40d5ad : Encoding programImage 0x40d5ad#64 0x40d5af#64
    (.branch (.jcc .notEqual .b64 0x4c#64))
    [0x75, 0x4c] := by pin_instruction

theorem i40d5af : Encoding programImage 0x40d5af#64 0x40d5b2#64
    (alu .add .b64 .rsi .rdi)
    [0x48, 0x01, 0xfe] := by pin_instruction

theorem i40d5b2 : Encoding programImage 0x40d5b2#64 0x40d5b4#64
    (.branch (.jcc .below .b64 0x47#64))
    [0x72, 0x47] := by pin_instruction

theorem i40d5b4 : Encoding programImage 0x40d5b4#64 0x40d5b8#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rcx))) (.imm 0x2#8) .set))
    [0x48, 0xc1, 0xe1, 0x02] := by pin_instruction

theorem i40d5b8 : Encoding programImage 0x40d5b8#64 0x40d5bb#64
    (alu .add .b64 .rcx .rdx)
    [0x48, 0x01, 0xd1] := by pin_instruction

theorem i40d5bb : Encoding programImage 0x40d5bb#64 0x40d5bd#64
    (.branch (.jcc .below .b64 0x3e#64))
    [0x72, 0x3e] := by pin_instruction

theorem i40d5bd : Encoding programImage 0x40d5bd#64 0x40d5c1#64
    (.arithmetic (.cmp .b64 (.reg (.low .r8) (.imm 0xffffffffffffffdf#64))))
    [0x49, 0x83, 0xf8, 0xdf] := by pin_instruction

theorem i40d5c1 : Encoding programImage 0x40d5c1#64 0x40d5c3#64
    (.branch (.jcc .above .b64 0x38#64))
    [0x77, 0x38] := by pin_instruction

theorem i40d5c3 : Encoding programImage 0x40d5c3#64 0x40d5c6#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.reg (.low .rdx)))))
    [0x48, 0x39, 0xd6] := by pin_instruction

theorem i40d5c6 : Encoding programImage 0x40d5c6#64 0x40d5c9#64
    (.bitOps (.setcc .above (.reg (.low .rax))))
    [0x0f, 0x97, 0xc0] := by pin_instruction

theorem i40d5c9 : Encoding programImage 0x40d5c9#64 0x40d5cc#64
    (.arithmetic (.cmp .b64 (.reg (.low .rcx) (.reg (.low .rdi)))))
    [0x48, 0x39, 0xf9] := by pin_instruction

theorem i40d5cc : Encoding programImage 0x40d5cc#64 0x40d5d0#64
    (.bitOps (.setcc .above (.reg (.low .r9))))
    [0x41, 0x0f, 0x97, 0xc1] := by pin_instruction

theorem i40d5d0 : Encoding programImage 0x40d5d0#64 0x40d5d3#64
    (.arithmetic (.test .b8 (.reg (.low .rax)) (.reg (.low .r9))))
    [0x44, 0x84, 0xc8] := by pin_instruction

theorem i40d5d3 : Encoding programImage 0x40d5d3#64 0x40d5d5#64
    (.branch (.jcc .notEqual .b64 0x26#64))
    [0x75, 0x26] := by pin_instruction

theorem i40d5d5 : Encoding programImage 0x40d5d5#64 0x40d5d9#64
    (.move (.lea .b64 .rax (operand .r8 0x20#64)))
    [0x49, 0x8d, 0x40, 0x20] := by pin_instruction

theorem i40d5d9 : Encoding programImage 0x40d5d9#64 0x40d5dc#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.reg (.low .r8)))))
    [0x4c, 0x39, 0xc6] := by pin_instruction

theorem i40d5dc : Encoding programImage 0x40d5dc#64 0x40d5e0#64
    (.bitOps (.setcc .above (.reg (.low .rsi))))
    [0x40, 0x0f, 0x97, 0xc6] := by pin_instruction

theorem i40d5e0 : Encoding programImage 0x40d5e0#64 0x40d5e3#64
    (.arithmetic (.cmp .b64 (.reg (.low .rax) (.reg (.low .rdi)))))
    [0x48, 0x39, 0xf8] := by pin_instruction

theorem i40d5e3 : Encoding programImage 0x40d5e3#64 0x40d5e7#64
    (.bitOps (.setcc .above (.reg (.low .rdi))))
    [0x40, 0x0f, 0x97, 0xc7] := by pin_instruction

theorem i40d5e7 : Encoding programImage 0x40d5e7#64 0x40d5ea#64
    (.arithmetic (.test .b8 (.reg (.low .rsi)) (.reg (.low .rdi))))
    [0x40, 0x84, 0xfe] := by pin_instruction

theorem i40d5ea : Encoding programImage 0x40d5ea#64 0x40d5ec#64
    (.branch (.jcc .notEqual .b64 0xf#64))
    [0x75, 0x0f] := by pin_instruction

theorem i40d5ec : Encoding programImage 0x40d5ec#64 0x40d5ef#64
    (.arithmetic (.cmp .b64 (.reg (.low .rcx) (.reg (.low .r8)))))
    [0x4c, 0x39, 0xc1] := by pin_instruction

theorem i40d5ef : Encoding programImage 0x40d5ef#64 0x40d5f2#64
    (.bitOps (.setcc .belowOrEqual (.reg (.low .rcx))))
    [0x0f, 0x96, 0xc1] := by pin_instruction

theorem i40d5f2 : Encoding programImage 0x40d5f2#64 0x40d5f5#64
    (.arithmetic (.cmp .b64 (.reg (.low .rax) (.reg (.low .rdx)))))
    [0x48, 0x39, 0xd0] := by pin_instruction

theorem i40d5f5 : Encoding programImage 0x40d5f5#64 0x40d5f8#64
    (.bitOps (.setcc .belowOrEqual (.reg (.low .rax))))
    [0x0f, 0x96, 0xc0] := by pin_instruction

theorem i40d5f8 : Encoding programImage 0x40d5f8#64 0x40d5fa#64
    (alu .or .b8 .rax .rcx)
    [0x08, 0xc8] := by pin_instruction

theorem i40d5fa : Encoding programImage 0x40d5fa#64 0x40d5fb#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i40d5fb : Encoding programImage 0x40d5fb#64 0x40d5fd#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i40d5fd : Encoding programImage 0x40d5fd#64 0x40d5fe#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.Layout.Code
