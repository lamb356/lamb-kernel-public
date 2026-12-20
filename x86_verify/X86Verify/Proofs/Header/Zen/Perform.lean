import X86Verify.Proofs.Header.Zen.Schedule

/-! A per-byte invariant discharges the physical transfer for any legal interleaving.
Each move has either both actions pending, its byte ready to store, or its destination
already filled. Distinct destinations keep one another's results intact. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn

structure Valid (s : WpEnv) (d : Row) (m : Contents) (n : Nat) : Prop where
  read : ∀ i, i < n → ∃ p, s.space.lookup .read p = some (d i).src
  stable : ∀ i, i < n → s.footprint.stable (d i).src
  input : ∀ i, i < n → m.get (d i).src = (d i).val
  write : ∀ i, i < n → ∃ p, s.space.lookup .write p = some (d i).dst
  writable : ∀ i, i < n → s.footprint.writable (d i).dst
  apart : ∀ i, i < n → ∀ j, j < n → (d i).src ≠ (d j).dst
  unique : ∀ i, i < n → ∀ j, j < n → i ≠ j → (d i).dst ≠ (d j).dst

def Outside (d : Row) (n : Nat) (m w : Contents) : Prop :=
  ∀ a, (∀ i, i < n → a ≠ (d i).dst) → w.get a = m.get a

structure Written (d : Row) (n : Nat) (m w : Contents) : Prop where
  frame : Outside d n m w
  output : ∀ i, i < n → w.get (d i).dst = (d i).val

variable {s : WpEnv} {d : Row} {i j k n : Nat} {m w : Contents} {x : InstrState}
  {v : List Byte} {as : List MovePart} {part : MovePart}

private def State (d : Row) (i : Nat) (v written : Byte) (events : List MovePart) : Prop :=
  (events = [get d i, put d i] ∧ v = 0#8) ∨
  (events = [put d i] ∧ v = (d i).val) ∨ (events = [] ∧ written = (d i).val)

private structure Pending (d : Row) (n : Nat) (m w : Contents)
    (v : List Byte) (as : List MovePart) : Prop where
  size : v.length = n
  frame : Outside d n m w
  live : ∀ i, i < n → State d i (v.getD i 0#8) (w.get (d i).dst) (select i as)
  stop : ∀ i, n ≤ i → select i as = []

private theorem start {memory : Nat → Bool}
    (eq : ∀ i, select i as = if i < n then steps d memory i else []) :
    Pending d n m m ((moves d memory n).map (Physical.known ·.src)) as := by
  refine ⟨by simp [moves], fun _ _ => rfl, fun i bound => ?_, fun i ge => by
    rw [eq, if_neg (Nat.not_lt.mpr ge)]⟩
  rw [eq, if_pos bound, List.getD_eq_getElem?_getD, List.getElem?_map,
    moves, List.getElem?_map, List.getElem?_range' bound, Nat.one_mul, Nat.zero_add]
  cases h : memory i
  · exact Or.inr (Or.inl ⟨by simp [steps, h], by simp [op, h, Physical.known]⟩)
  · exact Or.inl ⟨by simp [steps, h], by simp [op, h, Physical.known]⟩

private theorem stop (h : Pending d n m w v []) : Written d n m w := by
  refine ⟨h.frame, fun i lt => ?_⟩
  have last := h.live i lt
  simpa [State, select] using last

private theorem member (h : Pending d n m w v (part :: as)) : part.move < n := by
  apply Nat.lt_of_not_ge
  intro miss
  have no := h.stop part.move miss
  simp [select] at no

private theorem read (h : Pending d n m w v (get d i :: as))
    (tail : select i as = [put d i]) : Pending d n m w (v.set i (d i).val) as := by
  have lt : i < n := member h
  refine ⟨by rw [List.length_set, h.size], h.frame, fun j bound => ?_, fun j ge => ?_⟩
  · rw [List.getD_eq_getElem?_getD]
    by_cases same : i = j
    · subst j
      rw [List.getElem?_set_self (by rw [h.size]; exact lt)]
      exact Or.inr (Or.inl ⟨tail, rfl⟩)
    · rw [List.getElem?_set_ne same, ← List.getD_eq_getElem?_getD]
      simpa [select, get, same] using h.live j bound
  · have diff : i ≠ j := by omega
    simpa [select, get, diff] using h.stop j ge

private theorem written (good : Valid s d m n) (h : Pending d n m w v (put d i :: as))
    (tail : select i as = []) :
    Pending d n m (w.write [((d i).dst, (d i).val)]) v as := by
  have lt : i < n := member h
  refine ⟨h.size, fun a apart => ?_, fun j bound => ?_, fun j ge => ?_⟩
  · rw [Contents.get_write, written_cons, if_neg (apart i lt)]
    exact h.frame a apart
  · by_cases same : i = j
    · subst j
      refine Or.inr (Or.inr ⟨tail, ?_⟩)
      rw [Contents.get_write, written_cons, if_pos rfl]
      rfl
    · rw [Contents.get_write, written_cons, if_neg (good.unique j bound i lt (Ne.symm same))]
      simpa [select, put, same, byteAfter] using h.live j bound
  · have diff : i ≠ j := by omega
    simpa [select, put, diff] using h.stop j ge

private theorem seenByte (good : Valid s d m n) (frame : Outside d n m w)
    {seen : Contents} (same : s.footprint.Same w seen) (lt : i < n) :
    0#8 ||| Bits.zext 8 (seen.read 8 [(d i).src]) <<< 0 = (d i).val := by
  have ok : seen.get (d i).src = (d i).val := by
    rw [same _ (good.stable i lt), frame _ (good.apart i lt), good.input i lt]
  change 0#8 ||| Bits.zext 8 (Bits.ofBytes 8 [seen.get (d i).src]) <<< 0 = _
  have packed (v : Byte) : [v] = v.toBytes := by
    change [v] = [Bits.zext 8 (v >>> 0)]
    simp [Bits.zext]
  rw [ok, packed, X86Verify.Machine.fromBytes (by unfold X86Verify.Machine.Scalar; decide)]
  simp [Bits.zext]

private theorem perform {Q} (good : Valid s d m n) (h : Pending d n m x.mem v as)
    (k : ∀ y : InstrState, y.saved = x.saved → Written d n m y.mem → Q () y) :
    s.Wp (Physical.perform .string v as) x Q := by
  induction as generalizing x v with
  | nil => exact k x rfl (stop h)
  | cons p rest ih =>
    have lt := member h
    have state := h.live p.move lt
    rw [show select p.move (p :: rest) = p :: select p.move rest by simp [select]] at state
    rcases state with ⟨ls, zero⟩ | ⟨ls, ready⟩ | ⟨bad, _⟩
    · obtain ⟨head, tail⟩ := List.cons.inj ls
      let i := p.move
      have stage : Pending d n m x.mem (v.set i (d i).val) rest := read (head ▸ h) tail
      rw [head, get, Physical.perform]
      refine ⟨trivial, Or.inl ⟨List.forall_mem_singleton.mpr (good.read _ lt), fun seen same => ?_⟩⟩
      change s.Wp (Physical.perform .string
        (v.set p.move (v.getD p.move 0#8 ||| Bits.zext 8 (seen.read 8 [(d p.move).src]) <<< 0))
        rest) x Q
      rw [zero, seenByte good h.frame same lt]
      exact ih stage k
    · obtain ⟨head, tail⟩ := List.cons.inj ls
      let i := p.move
      have stage : Pending d n m (x.write [((d i).dst, (d i).val)]).mem v rest :=
        written good (head ▸ h) tail
      rw [head, put, Physical.perform, Physical.storePiece]
      change s.Wp ((Prog.request (.store .string
        (Loc.place [(d i).dst] (v.getD i 0#8 >>> (8 * 0))))).bind
          fun _ => Physical.perform .string v rest) x Q
      have bytes : Loc.place [(d i).dst] (v.getD i 0#8 >>> (8 * 0)) =
          [((d i).dst, (d i).val)] := by
        change [((d i).dst, Bits.zext 8 ((v.getD i 0#8 >>> 0) >>> 0))] = _
        change v.getD i 0#8 = _ at ready
        rw [ready]
        simp [Bits.zext]
        rfl
      rw [bytes]
      refine ⟨List.forall_mem_singleton.mpr (good.write _ lt),
        List.forall_mem_singleton.mpr (good.writable _ lt), ?_⟩
      exact ih (x := x.write [((d i).dst, (d i).val)]) stage k
    · contradiction

theorem transfer {r : Regs} {Q} {order : MoveOrder} {memory : Nat → Bool}
    (good : Valid s d x.mem n)
    (k : ∀ y : InstrState, y.saved = x.saved → Written d n x.mem y.mem → Q () r y) :
    s.Runs (Sem.transfer .ordinary .string order (moves d memory n)) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.transfer]
  exact Wp.bind (schedule _ fun as eq => perform good (start eq) k)

end X86Verify.Header.Zen
