import X86Verify.Proofs.Abi.Call

/-! Recover the eight outgoing words from the Rust result. In particular the
upper 56 bits of RAX after POP are completely unconstrained. -/
namespace X86Verify.Abi
open X86 X86.User Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c : Context} {x : Call} {a b : IntRegs} {m n : Contents} {r : Answer}

theorem low_byte (old : U64) (byte : Byte) :
    Bits.zext 8 (regValue old byte) = byte := by
  change Bits.zext 8 (Bits.splice old 0 byte) = _
  simp [Bits.splice, Bits.zext, Bits.slice, ← BitVec.xor_assoc]

/-- LEA computes one more than the full register, but MOVZX keeps just DL.
Thus 255 wraps to zero independently of the upper bits. -/
theorem extract_error (t : Table Gpr U64) (tag : Bits.zext 8 (t.get .rax) = r.tag) :
    Bits.zext 32 (Bits.zext 8 (Bits.zext 64 (Bits.zext 32 (addr t .rax 1#64)))) =
      r.errorCode := by
  rw [addr_base]
  unfold Bits.zext at *
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32),
      BitVec.setWidth_add _ _ (by decide : 8 ≤ 64), tag]
  have all : ∀ e : Fin 23,
      BitVec.setWidth 32 (Bits.ofNat 8 e.val + BitVec.setWidth 8 1#64) =
        Bits.ofNat 32 (e.val + 1) := by decide +kernel
  unfold Answer.tag Answer.errorCode
  cases r.error with
  | none => rfl
  | some e => exact all e

/-- Registers holding the eight fields of the flat, 32-byte ABI record. -/
def outputReg : Nat → Gpr
  | 0 => .rcx
  | 1 => .rdx
  | 2 => .rsi
  | 3 => .rdi
  | 4 => .r8
  | 5 => .r10
  | 6 => .r9
  | _ => .r11

structure Loaded (c : Context) (x : Call) (r : Answer) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  live : Live c x a m n
  rip : b.rip = 0x40d68f#64
  rsp : b.gpr.get .rsp = slot x.sp 29
  rbx : b.gpr.get .rbx = x.out
  al : Bits.zext 8 (b.gpr.get .rax) = r.tag
  regs : ∀ i, i < 8 → readRegAt b.gpr .b32 (outputReg i) = r.field x i

private theorem base_disp {t : Table Gpr U64} {d : U64}
    (p : t.get .rbp = x.result) : addr t .rbp d = x.result + d := by
  rw [addr_base, p]

theorem readResult : Triple c (Result c x r a m) (Loaded c x r a m) := by
  intro b n h
  have code := h.live.code
  have s := h.fields
  refine .movzxLoad i40d653 code h.rip (base_disp h.rbp) s.accepted ?_
  refine .load i40d65a code rfl (base_disp h.rbp) s.error ?_
  refine .lea i40d660 code rfl ?_
  refine .movzx i40d663 code rfl ?_
  refine .load i40d666 code rfl (base_disp h.rbp) s.decls ?_
  refine .movzxLoad i40d66c code rfl (base_disp h.rbp) s.sorryFlag ?_
  refine .load i40d673 code rfl (base_disp h.rbp) s.axioms ?_
  refine .load i40d67a code rfl (base_disp h.rbp) s.budget ?_
  refine .load i40d681 code rfl (base_disp h.rbp) s.peak ?_
  refine .load i40d688 code rfl (base_disp h.rbp) s.memo ?_
  refine .done ⟨h.live, rfl, h.rsp, h.rbx, low_byte (b.gpr.get .rax) r.tag, ?_⟩
  intro i lt
  have disj : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases disj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact word_back _
  · let u := writeRegAt b.gpr .rcx (Bits.zext 32 (flag r.error.isNone))
    let t := writeRegAt u .rax r.tag
    have tag : Bits.zext 8 (t.get .rax) = r.tag := low_byte (b.gpr.get .rax) r.tag
    exact (word_back _).trans (extract_error t tag)
  all_goals exact word_back _

end X86Verify.Abi
