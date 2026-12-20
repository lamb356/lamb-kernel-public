import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! Instruction certificates for the release implementations of set_base and splitmix64. -/
namespace X86Verify.MemoTable.Code
open X86 X86.User Machine

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem i423906 : Encoding programImage 0x423906#64 0x423907#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i423907 : Encoding programImage 0x423907#64 0x42390a#64
    (.move (.mov .b64 (.reg (.low .rbx) (.reg (.low .rdi)))))
    [0x48, 0x89, 0xfb] := by pin_instruction

theorem i42390a : Encoding programImage 0x42390a#64 0x42390e#64
    (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rsi))) (.imm 0x20#8) .set))
    [0x48, 0xc1, 0xe6, 0x20] := by pin_instruction

theorem i42390e : Encoding programImage 0x42390e#64 0x423910#64
    (.move (.mov .b32 (.reg (.low .rax) (.reg (.low .rdx)))))
    [0x89, 0xd0] := by pin_instruction

theorem i423910 : Encoding programImage 0x423910#64 0x423913#64
    (alu .or .b64 .rax .rsi)
    [0x48, 0x09, 0xf0] := by pin_instruction

theorem i423913 : Encoding programImage 0x423913#64 0x42391d#64
    (.move (.mov .b64 (.reg (.low .rdx) (.imm 0x9e3779b97f4a7c15#64))))
    [0x48, 0xba, 0x15, 0x7c, 0x4a, 0x7f, 0xb9, 0x79, 0x37, 0x9e] := by pin_instruction

theorem i42391d : Encoding programImage 0x42391d#64 0x423921#64
    (.arithmetic (.imul .b64 (.inPlace .rdx) (.reg (.low .rcx)) .set))
    [0x48, 0x0f, 0xaf, 0xd1] := by pin_instruction

theorem i423921 : Encoding programImage 0x423921#64 0x423924#64
    (alu .xor .b64 .rdx .rax)
    [0x48, 0x31, 0xc2] := by pin_instruction

theorem i423924 : Encoding programImage 0x423924#64 0x423927#64
    (.move (.mov .b32 (.reg (.low .rax) (.reg (.low .r8)))))
    [0x44, 0x89, 0xc0] := by pin_instruction

theorem i423927 : Encoding programImage 0x423927#64 0x423931#64
    (.move (.mov .b64 (.reg (.low .rdi) (.imm 0xbf58476d1ce4e5b9#64))))
    [0x48, 0xbf, 0xb9, 0xe5, 0xe4, 0x1c, 0x6d, 0x47, 0x58, 0xbf] := by pin_instruction

theorem i423931 : Encoding programImage 0x423931#64 0x423935#64
    (.arithmetic (.imul .b64 (.inPlace .rdi) (.reg (.low .rax)) .set))
    [0x48, 0x0f, 0xaf, 0xf8] := by pin_instruction

theorem i423935 : Encoding programImage 0x423935#64 0x423938#64
    (alu .xor .b64 .rdi .rdx)
    [0x48, 0x31, 0xd7] := by pin_instruction

theorem i423938 : Encoding programImage 0x423938#64 0x42393d#64
    (.branch (.call .b64 0xe75#64))
    [0xe8, 0x75, 0x0e, 0x00, 0x00] := by pin_instruction

theorem i42393d : Encoding programImage 0x42393d#64 0x423940#64
    (.arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rax) (.mem (operand .rbx 0x20#64)))) .set))
    [0x23, 0x43, 0x20] := by pin_instruction

theorem i423940 : Encoding programImage 0x423940#64 0x423943#64
    (.arithmetic (.imulImm .b32 .rax (.reg (.low .rax)) 0x14#32 .set))
    [0x6b, 0xc0, 0x14] := by pin_instruction

theorem i423943 : Encoding programImage 0x423943#64 0x423946#64
    (.arithmetic (.alu .add .b32 (.inPlace (.reg (.low .rax) (.mem (operand .rbx 0x18#64)))) .set))
    [0x03, 0x43, 0x18] := by pin_instruction

theorem i423946 : Encoding programImage 0x423946#64 0x423947#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i423947 : Encoding programImage 0x423947#64 0x423948#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i4247b2 : Encoding programImage 0x4247b2#64 0x4247b5#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rdi)))))
    [0x48, 0x89, 0xf8] := by pin_instruction

theorem i4247b5 : Encoding programImage 0x4247b5#64 0x4247b9#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rax))) (.imm 0x1e#8) .set))
    [0x48, 0xc1, 0xe8, 0x1e] := by pin_instruction

theorem i4247b9 : Encoding programImage 0x4247b9#64 0x4247bc#64
    (alu .xor .b64 .rax .rdi)
    [0x48, 0x31, 0xf8] := by pin_instruction

theorem i4247bc : Encoding programImage 0x4247bc#64 0x4247c6#64
    (.move (.mov .b64 (.reg (.low .rcx) (.imm 0xbf58476d1ce4e5b9#64))))
    [0x48, 0xb9, 0xb9, 0xe5, 0xe4, 0x1c, 0x6d, 0x47, 0x58, 0xbf] := by pin_instruction

theorem i4247c6 : Encoding programImage 0x4247c6#64 0x4247ca#64
    (.arithmetic (.imul .b64 (.inPlace .rcx) (.reg (.low .rax)) .set))
    [0x48, 0x0f, 0xaf, 0xc8] := by pin_instruction

theorem i4247ca : Encoding programImage 0x4247ca#64 0x4247cd#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rcx)))))
    [0x48, 0x89, 0xc8] := by pin_instruction

theorem i4247cd : Encoding programImage 0x4247cd#64 0x4247d1#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rax))) (.imm 0x1b#8) .set))
    [0x48, 0xc1, 0xe8, 0x1b] := by pin_instruction

theorem i4247d1 : Encoding programImage 0x4247d1#64 0x4247d4#64
    (alu .xor .b64 .rax .rcx)
    [0x48, 0x31, 0xc8] := by pin_instruction

theorem i4247d4 : Encoding programImage 0x4247d4#64 0x4247de#64
    (.move (.mov .b64 (.reg (.low .rcx) (.imm 0x94d049bb133111eb#64))))
    [0x48, 0xb9, 0xeb, 0x11, 0x31, 0x13, 0xbb, 0x49, 0xd0, 0x94] := by pin_instruction

theorem i4247de : Encoding programImage 0x4247de#64 0x4247e2#64
    (.arithmetic (.imul .b64 (.inPlace .rcx) (.reg (.low .rax)) .set))
    [0x48, 0x0f, 0xaf, 0xc8] := by pin_instruction

theorem i4247e2 : Encoding programImage 0x4247e2#64 0x4247e5#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rcx)))))
    [0x48, 0x89, 0xc8] := by pin_instruction

theorem i4247e5 : Encoding programImage 0x4247e5#64 0x4247e9#64
    (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rax))) (.imm 0x1f#8) .set))
    [0x48, 0xc1, 0xe8, 0x1f] := by pin_instruction

theorem i4247e9 : Encoding programImage 0x4247e9#64 0x4247ec#64
    (alu .xor .b64 .rax .rcx)
    [0x48, 0x31, 0xc8] := by pin_instruction

theorem i4247ec : Encoding programImage 0x4247ec#64 0x4247ed#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.MemoTable.Code
