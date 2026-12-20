import X86Verify.Machine.Access
import X86Verify.Machine.Bytes
import X86Verify.ProgramImage

/-! The linked parser and the eq_bytes helper. Each certificate checks the loaded bytes and the hardware decoder. -/
namespace X86Verify.Header.Code
open X86 X86.User Machine

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem i421335 : Encoding programImage 0x421335#64 0x421336#64
    (.stack (.push .b64 (.reg (.low .rbp))))
    [0x55] := by pin_instruction

theorem i421336 : Encoding programImage 0x421336#64 0x421338#64
    (.stack (.push .b64 (.reg (.low .r14))))
    [0x41, 0x56] := by pin_instruction

theorem i421338 : Encoding programImage 0x421338#64 0x421339#64
    (.stack (.push .b64 (.reg (.low .rbx))))
    [0x53] := by pin_instruction

theorem i421339 : Encoding programImage 0x421339#64 0x42133d#64
    (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low .rsp) (.imm 0x70#64))) .set))
    [0x48, 0x83, 0xec, 0x70] := by pin_instruction

theorem i42133d : Encoding programImage 0x42133d#64 0x421340#64
    (.move (.mov .b64 (.reg (.low .rbx) (.reg (.low .rdi)))))
    [0x48, 0x89, 0xfb] := by pin_instruction

theorem i421340 : Encoding programImage 0x421340#64 0x421344#64
    (.arithmetic (.cmp .b64 (.reg (.low .rdx) (.imm 0x40#64))))
    [0x48, 0x83, 0xfa, 0x40] := by pin_instruction

theorem i421344 : Encoding programImage 0x421344#64 0x421346#64
    (.branch (.jcc .aboveOrEqual .b64 0x14#64))
    [0x73, 0x14] := by pin_instruction

theorem i421346 : Encoding programImage 0x421346#64 0x421349#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x0#8))))
    [0xc6, 0x03, 0x00] := by pin_instruction

theorem i421349 : Encoding programImage 0x421349#64 0x421351#64
    (.move (.mov .b64 (.mem (operand .rbx 0x8#64) (.imm 0x40#64))))
    [0x48, 0xc7, 0x43, 0x08, 0x40, 0x00, 0x00, 0x00] := by pin_instruction

theorem i421351 : Encoding programImage 0x421351#64 0x421355#64
    (.move (.mov .b64 (.mem (operand .rbx 0x10#64) (.reg (.low .rdx)))))
    [0x48, 0x89, 0x53, 0x10] := by pin_instruction

theorem i421355 : Encoding programImage 0x421355#64 0x42135a#64
    (.branch (.jmp .b64 0x94#64))
    [0xe9, 0x94, 0x00, 0x00, 0x00] := by pin_instruction

theorem i42135a : Encoding programImage 0x42135a#64 0x42135d#64
    (.move (.mov .b64 (.reg (.low .r14) (.reg (.low .rsi)))))
    [0x49, 0x89, 0xf6] := by pin_instruction

theorem i42135d : Encoding programImage 0x42135d#64 0x421360#64
    (.move (.mov .b64 (.reg (.low .rax) (.mem (operand .rsi 0x0#64)))))
    [0x48, 0x8b, 0x06] := by pin_instruction

theorem i421360 : Encoding programImage 0x421360#64 0x421363#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .rsp)))))
    [0x48, 0x89, 0xe7] := by pin_instruction

theorem i421363 : Encoding programImage 0x421363#64 0x421366#64
    (.move (.mov .b64 (.mem (operand .rdi 0x0#64) (.reg (.low .rax)))))
    [0x48, 0x89, 0x07] := by pin_instruction

theorem i421366 : Encoding programImage 0x421366#64 0x421368#64
    (.stack (.push .b64 (.imm 0x8#64)))
    [0x6a, 0x08] := by pin_instruction

theorem i421368 : Encoding programImage 0x421368#64 0x421369#64
    (.stack (.pop .b64 (.reg (.low .rcx))))
    [0x59] := by pin_instruction

theorem i421369 : Encoding programImage 0x421369#64 0x42136e#64
    (.move (.mov .b32 (.reg (.low .rdx) (.imm 0x42afdf#32))))
    [0xba, 0xdf, 0xaf, 0x42, 0x00] := by pin_instruction

theorem i42136e : Encoding programImage 0x42136e#64 0x421371#64
    (.move (.mov .b64 (.reg (.low .rsi) (.reg (.low .rcx)))))
    [0x48, 0x89, 0xce] := by pin_instruction

theorem i421371 : Encoding programImage 0x421371#64 0x421376#64
    (.branch (.call .b64 0x35cd#64))
    [0xe8, 0xcd, 0x35, 0x00, 0x00] := by pin_instruction

theorem i421376 : Encoding programImage 0x421376#64 0x421378#64
    (.arithmetic (.test .b8 (.reg (.low .rax)) (.reg (.low .rax))))
    [0x84, 0xc0] := by pin_instruction

theorem i421378 : Encoding programImage 0x421378#64 0x42137a#64
    (.branch (.jcc .equal .b64 0x29#64))
    [0x74, 0x29] := by pin_instruction

theorem i42137a : Encoding programImage 0x42137a#64 0x42137e#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .r14 0x8#64)))))
    [0x41, 0x8b, 0x46, 0x08] := by pin_instruction

theorem i42137e : Encoding programImage 0x42137e#64 0x421381#64
    (.arithmetic (.cmp .b32 (.reg (.low .rax) (.imm 0x1#32))))
    [0x83, 0xf8, 0x01] := by pin_instruction

theorem i421381 : Encoding programImage 0x421381#64 0x421383#64
    (.branch (.jcc .notEqual .b64 0x2d#64))
    [0x75, 0x2d] := by pin_instruction

theorem i421383 : Encoding programImage 0x421383#64 0x421387#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .r14 0xc#64)))))
    [0x41, 0x8b, 0x46, 0x0c] := by pin_instruction

theorem i421387 : Encoding programImage 0x421387#64 0x421389#64
    (.arithmetic (.test .b32 (.reg (.low .rax)) (.reg (.low .rax))))
    [0x85, 0xc0] := by pin_instruction

theorem i421389 : Encoding programImage 0x421389#64 0x42138b#64
    (.branch (.jcc .equal .b64 0x2d#64))
    [0x74, 0x2d] := by pin_instruction

theorem i42138b : Encoding programImage 0x42138b#64 0x42138e#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x4#8))))
    [0xc6, 0x03, 0x04] := by pin_instruction

theorem i42138e : Encoding programImage 0x42138e#64 0x421391#64
    (.move (.mov .b32 (.mem (operand .rbx 0x4#64) (.reg (.low .rax)))))
    [0x89, 0x43, 0x04] := by pin_instruction

theorem i421391 : Encoding programImage 0x421391#64 0x421399#64
    (.move (.mov .b64 (.mem (operand .rbx 0x8#64) (.imm 0x42b014#64))))
    [0x48, 0xc7, 0x43, 0x08, 0x14, 0xb0, 0x42, 0x00] := by pin_instruction

theorem i421399 : Encoding programImage 0x421399#64 0x4213a1#64
    (.move (.mov .b64 (.mem (operand .rbx 0x10#64) (.imm 0x5#64))))
    [0x48, 0xc7, 0x43, 0x10, 0x05, 0x00, 0x00, 0x00] := by pin_instruction

theorem i4213a1 : Encoding programImage 0x4213a1#64 0x4213a3#64
    (.branch (.jmp .b64 0x4b#64))
    [0xeb, 0x4b] := by pin_instruction

theorem i4213a3 : Encoding programImage 0x4213a3#64 0x4213a7#64
    (.move (.mov .b64 (.reg (.low .rax) (.mem (operand .rsp 0x0#64)))))
    [0x48, 0x8b, 0x04, 0x24] := by pin_instruction

theorem i4213a7 : Encoding programImage 0x4213a7#64 0x4213aa#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x2#8))))
    [0xc6, 0x03, 0x02] := by pin_instruction

theorem i4213aa : Encoding programImage 0x4213aa#64 0x4213ae#64
    (.move (.mov .b64 (.mem (operand .rbx 0x1#64) (.reg (.low .rax)))))
    [0x48, 0x89, 0x43, 0x01] := by pin_instruction

theorem i4213ae : Encoding programImage 0x4213ae#64 0x4213b0#64
    (.branch (.jmp .b64 0x3e#64))
    [0xeb, 0x3e] := by pin_instruction

theorem i4213b0 : Encoding programImage 0x4213b0#64 0x4213b3#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x3#8))))
    [0xc6, 0x03, 0x03] := by pin_instruction

theorem i4213b3 : Encoding programImage 0x4213b3#64 0x4213b6#64
    (.move (.mov .b32 (.mem (operand .rbx 0x4#64) (.reg (.low .rax)))))
    [0x89, 0x43, 0x04] := by pin_instruction

theorem i4213b6 : Encoding programImage 0x4213b6#64 0x4213b8#64
    (.branch (.jmp .b64 0x36#64))
    [0xeb, 0x36] := by pin_instruction

theorem i4213b8 : Encoding programImage 0x4213b8#64 0x4213bc#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .r14 0x38#64)))))
    [0x41, 0x8b, 0x46, 0x38] := by pin_instruction

theorem i4213bc : Encoding programImage 0x4213bc#64 0x4213be#64
    (.arithmetic (.test .b32 (.reg (.low .rax)) (.reg (.low .rax))))
    [0x85, 0xc0] := by pin_instruction

theorem i4213be : Encoding programImage 0x4213be#64 0x4213c0#64
    (.branch (.jcc .equal .b64 0x10#64))
    [0x74, 0x10] := by pin_instruction

theorem i4213c0 : Encoding programImage 0x4213c0#64 0x4213c3#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x4#8))))
    [0xc6, 0x03, 0x04] := by pin_instruction

theorem i4213c3 : Encoding programImage 0x4213c3#64 0x4213c6#64
    (.move (.mov .b32 (.mem (operand .rbx 0x4#64) (.reg (.low .rax)))))
    [0x89, 0x43, 0x04] := by pin_instruction

theorem i4213c6 : Encoding programImage 0x4213c6#64 0x4213ce#64
    (.move (.mov .b64 (.mem (operand .rbx 0x8#64) (.imm 0x42b00b#64))))
    [0x48, 0xc7, 0x43, 0x08, 0x0b, 0xb0, 0x42, 0x00] := by pin_instruction

theorem i4213ce : Encoding programImage 0x4213ce#64 0x4213d0#64
    (.branch (.jmp .b64 0x16#64))
    [0xeb, 0x16] := by pin_instruction

theorem i4213d0 : Encoding programImage 0x4213d0#64 0x4213d4#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .r14 0x3c#64)))))
    [0x41, 0x8b, 0x46, 0x3c] := by pin_instruction

theorem i4213d4 : Encoding programImage 0x4213d4#64 0x4213d6#64
    (.arithmetic (.test .b32 (.reg (.low .rax)) (.reg (.low .rax))))
    [0x85, 0xc0] := by pin_instruction

theorem i4213d6 : Encoding programImage 0x4213d6#64 0x4213d8#64
    (.branch (.jcc .equal .b64 0x22#64))
    [0x74, 0x22] := by pin_instruction

theorem i4213d8 : Encoding programImage 0x4213d8#64 0x4213db#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x4#8))))
    [0xc6, 0x03, 0x04] := by pin_instruction

theorem i4213db : Encoding programImage 0x4213db#64 0x4213de#64
    (.move (.mov .b32 (.mem (operand .rbx 0x4#64) (.reg (.low .rax)))))
    [0x89, 0x43, 0x04] := by pin_instruction

theorem i4213de : Encoding programImage 0x4213de#64 0x4213e6#64
    (.move (.mov .b64 (.mem (operand .rbx 0x8#64) (.imm 0x42b002#64))))
    [0x48, 0xc7, 0x43, 0x08, 0x02, 0xb0, 0x42, 0x00] := by pin_instruction

theorem i4213e6 : Encoding programImage 0x4213e6#64 0x4213ee#64
    (.move (.mov .b64 (.mem (operand .rbx 0x10#64) (.imm 0x9#64))))
    [0x48, 0xc7, 0x43, 0x10, 0x09, 0x00, 0x00, 0x00] := by pin_instruction

theorem i4213ee : Encoding programImage 0x4213ee#64 0x4213f1#64
    (.move (.mov .b64 (.reg (.low .rax) (.reg (.low .rbx)))))
    [0x48, 0x89, 0xd8] := by pin_instruction

theorem i4213f1 : Encoding programImage 0x4213f1#64 0x4213f5#64
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rsp) (.imm 0x70#64))) .set))
    [0x48, 0x83, 0xc4, 0x70] := by pin_instruction

theorem i4213f5 : Encoding programImage 0x4213f5#64 0x4213f6#64
    (.stack (.pop .b64 (.reg (.low .rbx))))
    [0x5b] := by pin_instruction

theorem i4213f6 : Encoding programImage 0x4213f6#64 0x4213f8#64
    (.stack (.pop .b64 (.reg (.low .r14))))
    [0x41, 0x5e] := by pin_instruction

theorem i4213f8 : Encoding programImage 0x4213f8#64 0x4213f9#64
    (.stack (.pop .b64 (.reg (.low .rbp))))
    [0x5d] := by pin_instruction

theorem i4213f9 : Encoding programImage 0x4213f9#64 0x4213fa#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i4213fa : Encoding programImage 0x4213fa#64 0x4213fe#64
    (.move (.mov .b32 (.reg (.low .rax) (.mem (operand .r14 0x14#64)))))
    [0x41, 0x8b, 0x46, 0x14] := by pin_instruction

theorem i4213fe : Encoding programImage 0x4213fe#64 0x421400#64
    (.arithmetic (.test .b32 (.reg (.low .rax)) (.reg (.low .rax))))
    [0x85, 0xc0] := by pin_instruction

theorem i421400 : Encoding programImage 0x421400#64 0x421406#64
    (.branch (.jcc .equal .b64 0x98#64))
    [0x0f, 0x84, 0x98, 0x00, 0x00, 0x00] := by pin_instruction

theorem i421406 : Encoding programImage 0x421406#64 0x42140a#64
    (.move (.mov .b32 (.reg (.low .rcx) (.mem (operand .r14 0x18#64)))))
    [0x41, 0x8b, 0x4e, 0x18] := by pin_instruction

theorem i42140a : Encoding programImage 0x42140a#64 0x42140c#64
    (.arithmetic (.test .b32 (.reg (.low .rcx)) (.reg (.low .rcx))))
    [0x85, 0xc9] := by pin_instruction

theorem i42140c : Encoding programImage 0x42140c#64 0x421412#64
    (.branch (.jcc .equal .b64 0x9c#64))
    [0x0f, 0x84, 0x9c, 0x00, 0x00, 0x00] := by pin_instruction

theorem i421412 : Encoding programImage 0x421412#64 0x421416#64
    (.move (.mov .b32 (.reg (.low .rdx) (.mem (operand .r14 0x10#64)))))
    [0x41, 0x8b, 0x56, 0x10] := by pin_instruction

theorem i421416 : Encoding programImage 0x421416#64 0x42141a#64
    (.move (.mov .b32 (.reg (.low .rdi) (.mem (operand .r14 0x1c#64)))))
    [0x41, 0x8b, 0x7e, 0x1c] := by pin_instruction

theorem i42141a : Encoding programImage 0x42141a#64 0x42141e#64
    (.move (.mov .b32 (.reg (.low .r8) (.mem (operand .r14 0x20#64)))))
    [0x45, 0x8b, 0x46, 0x20] := by pin_instruction

theorem i42141e : Encoding programImage 0x42141e#64 0x421422#64
    (.move (.mov .b32 (.reg (.low .r9) (.mem (operand .r14 0x24#64)))))
    [0x45, 0x8b, 0x4e, 0x24] := by pin_instruction

theorem i421422 : Encoding programImage 0x421422#64 0x421426#64
    (.move (.mov .b32 (.reg (.low .r10) (.mem (operand .r14 0x28#64)))))
    [0x45, 0x8b, 0x56, 0x28] := by pin_instruction

theorem i421426 : Encoding programImage 0x421426#64 0x42142a#64
    (.move (.mov .b32 (.reg (.low .r11) (.mem (operand .r14 0x2c#64)))))
    [0x45, 0x8b, 0x5e, 0x2c] := by pin_instruction

theorem i42142a : Encoding programImage 0x42142a#64 0x42142e#64
    (.move (.mov .b32 (.reg (.low .rbp) (.mem (operand .r14 0x30#64)))))
    [0x41, 0x8b, 0x6e, 0x30] := by pin_instruction

theorem i42142e : Encoding programImage 0x42142e#64 0x421432#64
    (.move (.mov .b32 (.reg (.low .r14) (.mem (operand .r14 0x34#64)))))
    [0x45, 0x8b, 0x76, 0x34] := by pin_instruction

theorem i421432 : Encoding programImage 0x421432#64 0x421437#64
    (.move (.lea .b64 .rsi (operand .rsp 0x8#64)))
    [0x48, 0x8d, 0x74, 0x24, 0x08] := by pin_instruction

theorem i421437 : Encoding programImage 0x421437#64 0x42143e#64
    (.move (.mov .b64 (.mem (operand .rsi 0x0#64) (.imm 0x1#64))))
    [0x48, 0xc7, 0x06, 0x01, 0x00, 0x00, 0x00] := by pin_instruction

theorem i42143e : Encoding programImage 0x42143e#64 0x421441#64
    (.move (.mov .b32 (.mem (operand .rsi 0x8#64) (.reg (.low .rdx)))))
    [0x89, 0x56, 0x08] := by pin_instruction

theorem i421441 : Encoding programImage 0x421441#64 0x421444#64
    (.move (.mov .b32 (.mem (operand .rsi 0xc#64) (.reg (.low .rax)))))
    [0x89, 0x46, 0x0c] := by pin_instruction

theorem i421444 : Encoding programImage 0x421444#64 0x421447#64
    (.move (.mov .b32 (.mem (operand .rsi 0x10#64) (.reg (.low .rcx)))))
    [0x89, 0x4e, 0x10] := by pin_instruction

theorem i421447 : Encoding programImage 0x421447#64 0x42144a#64
    (.move (.mov .b32 (.mem (operand .rsi 0x14#64) (.reg (.low .rdi)))))
    [0x89, 0x7e, 0x14] := by pin_instruction

theorem i42144a : Encoding programImage 0x42144a#64 0x42144e#64
    (.move (.mov .b32 (.mem (operand .rsi 0x18#64) (.reg (.low .r8)))))
    [0x44, 0x89, 0x46, 0x18] := by pin_instruction

theorem i42144e : Encoding programImage 0x42144e#64 0x421452#64
    (.move (.mov .b32 (.mem (operand .rsi 0x1c#64) (.reg (.low .r9)))))
    [0x44, 0x89, 0x4e, 0x1c] := by pin_instruction

theorem i421452 : Encoding programImage 0x421452#64 0x421456#64
    (.move (.mov .b32 (.mem (operand .rsi 0x20#64) (.reg (.low .r10)))))
    [0x44, 0x89, 0x56, 0x20] := by pin_instruction

theorem i421456 : Encoding programImage 0x421456#64 0x42145a#64
    (.move (.mov .b32 (.mem (operand .rsi 0x24#64) (.reg (.low .r11)))))
    [0x44, 0x89, 0x5e, 0x24] := by pin_instruction

theorem i42145a : Encoding programImage 0x42145a#64 0x42145d#64
    (.move (.mov .b32 (.mem (operand .rsi 0x28#64) (.reg (.low .rbp)))))
    [0x89, 0x6e, 0x28] := by pin_instruction

theorem i42145d : Encoding programImage 0x42145d#64 0x421461#64
    (.move (.mov .b32 (.mem (operand .rsi 0x2c#64) (.reg (.low .r14)))))
    [0x44, 0x89, 0x76, 0x2c] := by pin_instruction

theorem i421461 : Encoding programImage 0x421461#64 0x421466#64
    (.move (.lea .b64 .r14 (operand .rsp 0x38#64)))
    [0x4c, 0x8d, 0x74, 0x24, 0x38] := by pin_instruction

theorem i421466 : Encoding programImage 0x421466#64 0x421469#64
    (.move (.mov .b64 (.reg (.low .rdi) (.reg (.low .r14)))))
    [0x4c, 0x89, 0xf7] := by pin_instruction

theorem i421469 : Encoding programImage 0x421469#64 0x42146e#64
    (.branch (.call .b64 0xfffffffffffee3b3#64))
    [0xe8, 0xb3, 0xe3, 0xfe, 0xff] := by pin_instruction

theorem i42146e : Encoding programImage 0x42146e#64 0x421471#64
    (.move (.mov .b8 (.reg (.low .rax) (.mem (operand .r14 0x0#64)))))
    [0x41, 0x8a, 0x06] := by pin_instruction

theorem i421471 : Encoding programImage 0x421471#64 0x421473#64
    (.arithmetic (.cmp .b8 (.reg (.low .rax) (.imm 0xff#8))))
    [0x3c, 0xff] := by pin_instruction

theorem i421473 : Encoding programImage 0x421473#64 0x421475#64
    (.branch (.jcc .equal .b64 0x51#64))
    [0x74, 0x51] := by pin_instruction

theorem i421475 : Encoding programImage 0x421475#64 0x42147a#64
    (.move (.lea .b64 .rsi (operand .rsp 0x48#64)))
    [0x48, 0x8d, 0x74, 0x24, 0x48] := by pin_instruction

theorem i42147a : Encoding programImage 0x42147a#64 0x42147d#64
    (.move (.mov .b32 (.reg (.low .rcx) (.mem (operand .rsi 0xfffffffffffffff1#64)))))
    [0x8b, 0x4e, 0xf1] := by pin_instruction

theorem i42147d : Encoding programImage 0x42147d#64 0x421480#64
    (.move (.mov .b32 (.reg (.low .rdx) (.mem (operand .rsi 0xfffffffffffffff4#64)))))
    [0x8b, 0x56, 0xf4] := by pin_instruction

theorem i421480 : Encoding programImage 0x421480#64 0x421483#64
    (.move (.mov .b32 (.mem (operand .rbx 0x4#64) (.reg (.low .rdx)))))
    [0x89, 0x53, 0x04] := by pin_instruction

theorem i421483 : Encoding programImage 0x421483#64 0x421486#64
    (.move (.mov .b32 (.mem (operand .rbx 0x1#64) (.reg (.low .rcx)))))
    [0x89, 0x4b, 0x01] := by pin_instruction

theorem i421486 : Encoding programImage 0x421486#64 0x42148a#64
    (.move (.mov .b64 (.reg (.low .rdx) (.mem (operand .rsi 0xfffffffffffffff8#64)))))
    [0x48, 0x8b, 0x56, 0xf8] := by pin_instruction

theorem i42148a : Encoding programImage 0x42148a#64 0x42148e#64
    (.move (.lea .b64 .rdi (operand .rbx 0x10#64)))
    [0x48, 0x8d, 0x7b, 0x10] := by pin_instruction

theorem i42148e : Encoding programImage 0x42148e#64 0x421490#64
    (.stack (.push .b64 (.imm 0x28#64)))
    [0x6a, 0x28] := by pin_instruction

theorem i421490 : Encoding programImage 0x421490#64 0x421491#64
    (.stack (.pop .b64 (.reg (.low .rcx))))
    [0x59] := by pin_instruction

theorem i421491 : Encoding programImage 0x421491#64 0x421493#64
    (.string ⟨.movs .ds .counted, .b8, .b64⟩)
    [0xf3, 0xa4] := by pin_instruction

theorem i421493 : Encoding programImage 0x421493#64 0x421495#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.reg (.low .rax)))))
    [0x88, 0x03] := by pin_instruction

theorem i421495 : Encoding programImage 0x421495#64 0x421499#64
    (.move (.mov .b64 (.mem (operand .rbx 0x8#64) (.reg (.low .rdx)))))
    [0x48, 0x89, 0x53, 0x08] := by pin_instruction

theorem i421499 : Encoding programImage 0x421499#64 0x42149e#64
    (.branch (.jmp .b64 0xffffffffffffff50#64))
    [0xe9, 0x50, 0xff, 0xff, 0xff] := by pin_instruction

theorem i42149e : Encoding programImage 0x42149e#64 0x4214a1#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x5#8))))
    [0xc6, 0x03, 0x05] := by pin_instruction

theorem i4214a1 : Encoding programImage 0x4214a1#64 0x4214a9#64
    (.move (.mov .b64 (.mem (operand .rbx 0x8#64) (.imm 0x42aff7#64))))
    [0x48, 0xc7, 0x43, 0x08, 0xf7, 0xaf, 0x42, 0x00] := by pin_instruction

theorem i4214a9 : Encoding programImage 0x4214a9#64 0x4214ae#64
    (.branch (.jmp .b64 0xfffffffffffffeeb#64))
    [0xe9, 0xeb, 0xfe, 0xff, 0xff] := by pin_instruction

theorem i4214ae : Encoding programImage 0x4214ae#64 0x4214b1#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0x5#8))))
    [0xc6, 0x03, 0x05] := by pin_instruction

theorem i4214b1 : Encoding programImage 0x4214b1#64 0x4214b9#64
    (.move (.mov .b64 (.mem (operand .rbx 0x8#64) (.imm 0x42affc#64))))
    [0x48, 0xc7, 0x43, 0x08, 0xfc, 0xaf, 0x42, 0x00] := by pin_instruction

theorem i4214b9 : Encoding programImage 0x4214b9#64 0x4214c1#64
    (.move (.mov .b64 (.mem (operand .rbx 0x10#64) (.imm 0x6#64))))
    [0x48, 0xc7, 0x43, 0x10, 0x06, 0x00, 0x00, 0x00] := by pin_instruction

theorem i4214c1 : Encoding programImage 0x4214c1#64 0x4214c6#64
    (.branch (.jmp .b64 0xffffffffffffff28#64))
    [0xe9, 0x28, 0xff, 0xff, 0xff] := by pin_instruction

theorem i4214c6 : Encoding programImage 0x4214c6#64 0x4214ca#64
    (.move (.lea .b64 .rdi (operand .rbx 0x4#64)))
    [0x48, 0x8d, 0x7b, 0x04] := by pin_instruction

theorem i4214ca : Encoding programImage 0x4214ca#64 0x4214cc#64
    (.stack (.push .b64 (.imm 0x30#64)))
    [0x6a, 0x30] := by pin_instruction

theorem i4214cc : Encoding programImage 0x4214cc#64 0x4214cd#64
    (.stack (.pop .b64 (.reg (.low .rcx))))
    [0x59] := by pin_instruction

theorem i4214cd : Encoding programImage 0x4214cd#64 0x4214d2#64
    (.move (.lea .b64 .rsi (operand .rsp 0x8#64)))
    [0x48, 0x8d, 0x74, 0x24, 0x08] := by pin_instruction

theorem i4214d2 : Encoding programImage 0x4214d2#64 0x4214d4#64
    (.string ⟨.movs .ds .counted, .b8, .b64⟩)
    [0xf3, 0xa4] := by pin_instruction

theorem i4214d4 : Encoding programImage 0x4214d4#64 0x4214d7#64
    (.move (.mov .b8 (.mem (operand .rbx 0x0#64) (.imm 0xff#8))))
    [0xc6, 0x03, 0xff] := by pin_instruction

theorem i4214d7 : Encoding programImage 0x4214d7#64 0x4214dc#64
    (.branch (.jmp .b64 0xffffffffffffff12#64))
    [0xe9, 0x12, 0xff, 0xff, 0xff] := by pin_instruction

theorem i424943 : Encoding programImage 0x424943#64 0x424946#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.reg (.low .rcx)))))
    [0x48, 0x39, 0xce] := by pin_instruction

theorem i424946 : Encoding programImage 0x424946#64 0x424948#64
    (.branch (.jcc .notEqual .b64 0x19#64))
    [0x75, 0x19] := by pin_instruction

theorem i424948 : Encoding programImage 0x424948#64 0x42494a#64
    (alu .xor .b32 .rcx .rcx)
    [0x31, 0xc9] := by pin_instruction

theorem i42494a : Encoding programImage 0x42494a#64 0x42494d#64
    (.arithmetic (.cmp .b64 (.reg (.low .rsi) (.reg (.low .rcx)))))
    [0x48, 0x39, 0xce] := by pin_instruction

theorem i42494d : Encoding programImage 0x42494d#64 0x424950#64
    (.bitOps (.setcc .equal (.reg (.low .rax))))
    [0x0f, 0x94, 0xc0] := by pin_instruction

theorem i424950 : Encoding programImage 0x424950#64 0x424952#64
    (.branch (.jcc .equal .b64 0xe#64))
    [0x74, 0x0e] := by pin_instruction

theorem i424952 : Encoding programImage 0x424952#64 0x424956#64
    (.move (.mov .b8 (.reg (.low .r8) (.mem (operand .rdi 0x0#64 (some ⟨.rcx, .x1⟩))))))
    [0x44, 0x8a, 0x04, 0x0f] := by pin_instruction

theorem i424956 : Encoding programImage 0x424956#64 0x42495a#64
    (.arithmetic (.cmp .b8 (.reg (.low .r8) (.mem (operand .rdx 0x0#64 (some ⟨.rcx, .x1⟩))))))
    [0x44, 0x3a, 0x04, 0x0a] := by pin_instruction

theorem i42495a : Encoding programImage 0x42495a#64 0x42495e#64
    (.move (.lea .b64 .rcx (operand .rcx 0x1#64)))
    [0x48, 0x8d, 0x49, 0x01] := by pin_instruction

theorem i42495e : Encoding programImage 0x42495e#64 0x424960#64
    (.branch (.jcc .equal .b64 0xffffffffffffffea#64))
    [0x74, 0xea] := by pin_instruction

theorem i424960 : Encoding programImage 0x424960#64 0x424961#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

theorem i424961 : Encoding programImage 0x424961#64 0x424963#64
    (alu .xor .b32 .rax .rax)
    [0x31, 0xc0] := by pin_instruction

theorem i424963 : Encoding programImage 0x424963#64 0x424964#64
    (.branch (.ret .b64 0#16))
    [0xc3] := by pin_instruction

end X86Verify.Header.Code
