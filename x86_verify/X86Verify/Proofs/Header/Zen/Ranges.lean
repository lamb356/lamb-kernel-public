import X86Verify.Proofs.Header.Zen.Iterate
import X86Verify.Proofs.Header.Memory

/-! Project a forward copy from a linear range into Rattle's physical byte moves,
then recover the precise linear output and a physical frame for the copied prefix. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User Machine StringCopy

structure Copied (c : Context) (a : IntRegs) (m : Contents) (bytes : List Byte)
    (k : Nat) (w : Contents) : Prop where
  code : programImage.Loaded c w
  output : PointsTo c.space c.fp w .read (a.gpr.get .rdi).toNat (bytes.take k)
  frame : Machine.Outside c m w (Region (a.gpr.get .rdi) k)

variable {c : Context} {pc next : U64} {a : IntRegs} {m w : Contents} {k i : Nat}
  {bytes : List Byte} {I F : Post}

private def row (c : Context) (a : IntRegs) (bytes : List Byte) : Row :=
  fun i =>
    ⟨(c.space.lookup .read ((a.gpr.get .rsi).toNat + i)).getD 0,
     (c.space.lookup .write ((a.gpr.get .rdi).toNat + i)).getD 0,
     bytes[i]?.getD 0#8⟩

private theorem source (h : MovePre c pc a m bytes) (lt : i < bytes.length) :
    let p := row c a bytes i
    c.space.lookup .read ((a.gpr.get .rsi).toNat + i) = some p.src ∧
    m.get p.src = p.val ∧ c.fp.stable p.src := by
  obtain ⟨x, rd, val, keep⟩ := h.input.byte i _ (List.getElem?_eq_getElem lt)
  dsimp only [row]
  rw [rd, List.getElem?_eq_getElem lt]
  exact ⟨rfl, val, keep⟩

private theorem dest (h : MovePre c pc a m bytes) (lt : i < bytes.length) :
    let p := row c a bytes i
    c.space.lookup .write ((a.gpr.get .rdi).toNat + i) = some p.dst ∧
    c.space.lookup .read ((a.gpr.get .rdi).toNat + i) = some p.dst ∧
    c.fp.stable p.dst ∧ c.fp.writable p.dst := by
  obtain ⟨x, rd, wr, keep, writable⟩ := h.output.access i lt
  dsimp only [row]
  rw [wr]
  exact ⟨rfl, rd, keep, writable⟩

private theorem area (h : MovePre c pc a m bytes) :
    Window c.space c.fp a.gpr m (row c a bytes) (count a) := by
  rw [count, h.size]
  have low := h.low
  have space := h.output.low
  refine ⟨fun i lt => ?_, fun i lt => ?_, fun _ lt => (source h lt).2.2,
    fun _ lt => (dest h lt).2.2.2, fun _ lt => (source h lt).2.1,
    fun i lt j bound eq => ?_, fun i lt j bound diff eq => ?_⟩
  · have off : (offset a.gpr .rsi i).toNat = (a.gpr.get .rsi).toNat + i :=
      addNat (by omega)
    exact ⟨by omega, by rw [off]; exact (source h lt).1⟩
  · have off : (offset a.gpr .rdi i).toNat = (a.gpr.get .rdi).toNat + i :=
      h.output.offset (by omega)
    exact ⟨by omega, by rw [off]; exact (dest h lt).1⟩
  · have bad := c.apart _ _ _ _ _ ((source h lt).1.trans (congrArg some eq)) (dest h bound).1
    have := h.apart
    omega
  · have bad := c.apart _ _ _ _ _ ((dest h lt).1.trans (congrArg some eq)) (dest h bound).1
    omega

private theorem copied (h : MovePre c pc a m bytes) (le : k ≤ count a)
    (done : Written (row c a bytes) k m w) : Copied c a m bytes k w := by
  rw [count, h.size] at le
  refine ⟨fun pc lo hi => ?_, ⟨fun i b found => ?_⟩, fun x keep => ?_⟩
  · refine (h.code pc lo hi).congr fun _ pa _ _ code => done.frame pa fun i lt same => ?_
    rw [same] at code
    exact (c.valid _ code).2 (dest h (Nat.lt_of_lt_of_le lt le)).2.2.2
  · have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 found
    rw [List.length_take_of_le le] at lt
    rw [List.getElem?_take_of_lt lt] at found
    have to := dest h (Nat.lt_of_lt_of_le lt le)
    refine ⟨_, to.2.1, ?_, to.2.2.1⟩
    rw [done.output i lt]
    change bytes[i]?.getD 0#8 = b
    rw [found]
    rfl
  · refine done.frame x fun i lt eq => keep ((a.gpr.get .rdi).toNat + i) ?_ ?_
    · rw [eq]
      exact (dest h (Nat.lt_of_lt_of_le lt le)).1
    · unfold Region
      omega

/-- Turn byte-level postconditions on the copied prefix and the final result into
a certificate for an iteration, including all load and store schedules. -/
theorem MovePre.ready (h : MovePre c pc a m bytes)
    (more : ∀ k w, 0 < k → k < count a → Copied c a m bytes k w → I (after a k a.rip) w)
    (done : ∀ w, Copied c a m bytes (count a) w → F (after a (count a) next) w) :
    ∃ d, Ready c.space c.fp next I F a m d := by
  refine ⟨row c a bytes, h.forward, ?_, area h, ?_, ?_⟩
  · rw [count, h.size]
    exact h.pos
  · exact fun k w pos lt writes => more k w pos lt (copied h (Nat.le_of_lt lt) writes)
  · exact fun w writes => done w (copied h (Nat.le_refl _) writes)

end X86Verify.Header.Zen
