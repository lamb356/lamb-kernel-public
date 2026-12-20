import X86Verify.Proofs.Header.Zen.Cycle
import X86Verify.Proofs.Header.Zen.Ranges

/-! Whole nonempty forward REP MOVSB under the measured Zen 4 profile.
The loop invariant records the copied prefix and the exact pointer advances.
The unmodified suffix may start on a different page at the next fetch. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User Machine

variable {c : Context} {pc next : U64} {a b : IntRegs} {m w z : Contents} {k i : Nat}
  {bytes : List Byte} {P Q : Post}

private theorem encoded (a : IntRegs) : Bits.ofNat 64 (count a) = a.gpr.get .rcx := by
  apply BitVec.eq_of_toNat_eq
  have bound := (a.gpr.get .rcx).isLt
  rw [count, Bits.ofNat, Bits.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

private theorem start (a : IntRegs) : after a 0 a.rip = a := by
  rw [after, Nat.sub_zero, encoded]
  have unchanged : (pointers a.gpr 0).set .rcx (a.gpr.get .rcx) = a.gpr := by
    apply Table.ext
    intro g
    by_cases cx : g = .rcx
    · subst g
      rfl
    by_cases di : g = .rdi
    · subst g
      exact BitVec.add_zero _
    by_cases si : g = .rsi
    · subst g
      exact BitVec.add_zero _
    simp [pointers, Table.get_set, cx, di, si]
  rw [unchanged]

private theorem combined (a : IntRegs) (i k : Nat) (pc next : U64) :
    after (after a i pc) k next = after a (i + k) next := by
  have eq : (after (after a i pc) k next).gpr = (after a (i + k) next).gpr := by
    apply Table.ext
    intro g
    by_cases cx : g = .rcx
    · subst g
      change Bits.ofNat 64 (count (after a i pc) - k) = Bits.ofNat 64 (count a - (i + k))
      rw [left, Nat.sub_sub]
    by_cases di : g = .rdi
    · subst g
      change a.gpr.get .rdi + BitVec.ofNat 64 i + BitVec.ofNat 64 k = _ + BitVec.ofNat 64 (i + k)
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    by_cases si : g = .rsi
    · subst g
      change a.gpr.get .rsi + BitVec.ofNat 64 i + BitVec.ofNat 64 k = _ + BitVec.ofNat 64 (i + k)
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    simp [after, pointers, Table.get_set, cx, di, si]
  exact congrArg (fun gpr => IntRegs.mk gpr next a.flags) eq

private theorem complete (a : IntRegs) (next : U64) :
    after a (count a) next = completed a next := by
  rw [after, pointers, offset, offset, Nat.sub_self, encoded]
  rfl

private theorem suffix (h : MovePre c pc a m bytes) (prior : Copied c a m bytes i w)
    (lt : i < count a) : MovePre c pc (after a i pc) w (bytes.drop i) := by
  rw [count, h.size] at lt
  have off : ((after a i pc).gpr.get .rsi).toNat = (a.gpr.get .rsi).toNat + i :=
    addNat (by have := h.low; omega)
  have out : ((after a i pc).gpr.get .rdi).toNat = (a.gpr.get .rdi).toNat + i :=
    h.output.offset (by omega)
  have low := h.low
  have apart := h.apart
  refine ⟨prior.code, rfl, h.forward, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change count (after a i pc) = _
    rw [left, count, h.size, List.length_drop]
  · rw [List.length_drop]; omega
  · rw [off, List.length_drop]; omega
  · rw [off]
    refine prior.frame.pointsTo (h.input.drop i) fun j bound => ?_
    rw [List.length_drop] at bound
    unfold Region
    omega
  · exact h.output.slice (d := i) (by rw [List.length_drop]; omega)
  · rw [off, out, List.length_drop]
    omega

private theorem append (h : MovePre c pc a m bytes) (prior : Copied c a m bytes i w)
    (le : i ≤ bytes.length) (part : Copied c (after a i pc) w (bytes.drop i) k z) :
    Copied c a m bytes (i + k) z := by
  have out : ((after a i pc).gpr.get .rdi).toNat = (a.gpr.get .rdi).toNat + i :=
    h.output.offset le
  refine ⟨part.code, ?_, ?_⟩
  · rw [List.take_add]
    refine PointsTo.append (part.frame.pointsTo prior.output ?_) ?_
    · intro j bound
      rw [List.length_take_of_le le] at bound
      rw [Region, out]
      omega
    · rw [List.length_take_of_le le, ← out]
      exact part.output
  · refine (prior.frame.weaken ?_).trans (part.frame.weaken ?_)
    · intro la inside
      unfold Region at *
      omega
    · intro la inside
      rw [Region, out] at inside
      unfold Region
      omega

private def Busy (c : Context) (pc : U64) (a : IntRegs) (m : Contents) (bytes : List Byte) :
    Post := fun b w => ∃ i, i < count a ∧ b = after a i pc ∧ Copied c a m bytes i w

private theorem step (h : MovePre c pc a m bytes) (active : Busy c pc a m bytes b w) :
    ∃ d, Ready c.space c.fp next (Busy c pc a m bytes) (Exec c (MovePost c next a m bytes)) b w d := by
  obtain ⟨i, lt, rfl, prior⟩ := active
  have size : count a = bytes.length := h.size
  refine (suffix h prior lt).ready ?_ ?_
  · intro k z _ bound part
    rw [left] at bound
    refine ⟨i + k, by omega, combined .., append h prior (by omega) part⟩
  · intro z part
    have all := append h prior (by omega) part
    have endIndex : i + count (after a i pc) = count a := by rw [left]; omega
    rw [endIndex, size] at all
    rw [combined, endIndex, complete]
    exact .done ⟨rfl, all.code, by simpa using all.output, all.frame⟩

theorem move : MoveCorrect := by
  intro pc next encoding enc c a m bytes h
  have init : Busy c pc a m bytes a m := by
    refine ⟨0, ?_, ?_, h.code, .nil, .refl⟩
    · rw [count, h.size]
      exact h.pos
    · rw [← h.rip, start]
  refine loop enc init ?_ ?_ (fun _ _ live => step h live)
  · rintro b w ⟨i, _, rfl, _⟩
    rfl
  · rintro b w ⟨_, _, _, prior⟩
    exact prior.code

/-- Continue with an arbitrary scalar block, including the caller's epilogue. -/
theorem MoveRun.resume (run : MoveRun pc c P a m)
    (k : ∀ b w, P b w → Exec c Q b w) : MoveRun pc c Q a m := by
  induction run with
  | scalar suffix => exact .scalar (suffix.bind k)
  | copy here R first progress _ ih => exact .copy here R first progress ih

end X86Verify.Header.Zen
