import X86Verify.Proofs.Abi.WriteResult

/-! Return codes are produced by CMP, ADC and CMOVNE. Compare the discriminant
as an unsigned byte, then overwrite the error status on success. -/
namespace X86Verify.Abi
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c : Context} {x : Call} {a b : IntRegs} {m n : Contents} {r : Answer} {Q : Post}

private def adc (b : IntRegs) : IntRegs :=
  let old := readRegAt b.gpr .b32 .rax
  let v := CarryOp.adc.apply b.flags.cf old 1#32
  { b with gpr := writeRegAt b.gpr .rax v, flags := CarryOp.adc.flags old 1#32 v b.flags }

private theorem adcStep (code : programImage.Loaded c n) (rip : b.rip = 0x40d6af#64)
    (k : Exec c Q (adc { b with rip := 0x40d6b2#64 }) n) :
    Exec c Q b n := by
  refine .effect i40d6af code rip adc n k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

private def statusWord (r : Answer) : Word := Bits.zext 32 r.status

private theorem status_back (r : Answer) : Bits.zext 64 (statusWord r) = r.status := by
  unfold statusWord Answer.status
  cases r.error with
  | none => rfl
  | some e => by_cases small : e.val < 3 <;> simp only [small, ite_true, ite_false] <;> rfl

private theorem status_result (tag : Byte) (matchTag : tag = r.tag) (f f' : Flags)
    (zero : f'.zf = (r.field x 0 == 0#32)) :
    (if Cond.notEqual.holds f' then 0#32 else
      Bits.zext 32 (Bits.zext 64 (CarryOp.adc.apply (compareFlags tag 3#8 f).cf 0#32 1#32)))
      = statusWord r := by
  have cf : (compareFlags tag 3#8 f).cf = decide (tag.toNat < (3#8).toNat) :=
    borrow_sub tag 3#8 f
  change (if (!f'.zf) then _ else _) = _
  rw [zero, cf, matchTag, word_back]
  unfold statusWord Answer.status Answer.tag Answer.field
  cases r.error with
  | none => rfl
  | some e =>
    have all : ∀ i : Fin 23,
        CarryOp.adc.apply (decide ((Bits.ofNat 8 i.val).toNat < (3#8).toNat)) 0#32 1#32 =
          Bits.zext 32 (if i.val < 3 then 2#64 else 1#64) := by decide +kernel
    exact all e

/-- The last output store is interleaved with the status computation. -/
theorem finish (valid : x.valid) (storage : Buffers c m x) :
    Triple c (Writing c x r a m 7 0x40d6a6#64) (Ready c x r a m) := by
  intro b n h
  have code := h.packed.code
  have last := h.regs 7 (by decide)
  have first := h.regs 0 (by decide)
  obtain ⟨_, prior⟩ := storage.output 7 (by decide)
  obtain ⟨_, cell⟩ := prior.refresh n
  have dest : b.gpr.get .rbx + 28#64 = x.field 7 := by rw [h.rbx]; rfl
  have packed := h.packed.put valid storage (by decide)
  refine .xorSelf32 i40d6a6 code h.rip ?_
  intro f
  refine .cmpImm i40d6a8 code rfl ?_
  refine .movImm i40d6aa code rfl ?_
  refine adcStep code rfl ?_
  refine .store i40d6b2 code rfl ?_ cell last ?_
  · rw [addr_base]
    exact dest
  refine .testSelf i40d6b6 packed.code rfl ?_
  intro f' zero
  have z : f'.zf = (r.field x 0 == 0#32) := by rw [← first]; exact zero
  refine .cmovValue (size := .b32) (statusWord r) i40d6b8 packed.code rfl ?_ ?_
  · exact status_result _ h.al f f' z
  refine .jmp i40d6bb packed.code rfl (by decide) ?_
  refine .done ⟨packed.toLive, rfl, h.rsp, ?_, fun _ => packed.output⟩
  rw [if_pos valid]
  exact status_back r

theorem pack (valid : x.valid) (storage : Buffers c m x) :
    Triple c (Result c x r a m) (Ready c x r a m) :=
  readResult.seq ((writeSeven valid storage).seq (finish valid storage))

end X86Verify.Abi
