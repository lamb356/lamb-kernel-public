import X86Verify.Proofs.Header.Reject
import X86Verify.Proofs.Header.Unaligned

/-! BadMagic preserves all eight offending bytes, including the byte beyond the
first aligned output word. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User Machine Code

theorem badMagic {c : Context} {a b : IntRegs} {m n : Contents} {t : Call}
    (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x4213a3#64) (saved : Read c n (slot t.sp 17) t.raw.signature)
    (err : t.error = some .badMagic) : Exec c (ParsePost c a m t) b n := by
  let z : IntRegs := ⟨writeRegAt b.gpr .rax t.raw.signature, 0x4213a7#64, b.flags⟩
  have hz : Body c a m t z n := h.withRegs
    ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, h.fixed.df⟩
  refine .load i4213a3 h.code rip ?_ saved ?_
  · rw [addr_base, BitVec.add_zero]; exact h.fixed.rsp
  refine emitTag e hz i4213a7 rfl fun w out => ?_
  have bytes := e.output.slice (d := 1) (k := 8) (by decide)
  obtain ⟨old, len, rd, wr⟩ := bytes.points w
  have start : (t.dst + 1#64).toNat = t.dst.toNat + 1 := e.output.offset (by decide)
  have size : t.raw.signature.toBytes.length = old.length := by rw [len, bytes_size]
  have payload := rd.store wr c.apart (bytes := t.raw.signature.toBytes) (Nat.le_of_eq size)
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq size.symm), List.append_nil] at payload
  let w' := c.store w (t.dst + 1#64) t.raw.signature
  have final : Output c t n 2#8 w' := by
    refine ⟨out.code.store wr size, out.frame.trans (.store ?_), out.mark.keep ?_⟩
    · intro j lt
      rw [Region, start]
      omega
    · rw [Separate, start]
      omega
  refine Unaligned.store i4213aa out.code rfl (atDst hz.fixed _) (v := t.raw.signature) rfl
    bytes.low wr len ?_
  refine .jmp i4213ae final.code rfl (by decide) ?_
  refine rejectEnd (b := z) e hz final err ⟨final.mark, ?_⟩
  rw [← start]
  exact payload

end X86Verify.Header
