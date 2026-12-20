import X86Verify.Proofs.Header.StringOperands

/-! The scheduler may permute different byte moves. Project a schedule onto a single
move number. Its projection is invariant because a part never overtakes a part of the
same move. This covers all three memory orders of the processor model. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn

structure Pair where
  src : PAddr
  dst : PAddr
  val : Byte

abbrev Row := Nat → Pair

def op (d : Row) (memory : Nat → Bool) (i : Nat) : DataMove 8 :=
  ⟨if memory i then .memory [(d i).src] else .value (d i).val, [(d i).dst]⟩

def moves (d : Row) (memory : Nat → Bool) (n : Nat) :=
  (List.range' 0 n).map (op d memory)

def get (d : Row) (i : Nat) : MovePart := ⟨i, false, ⟨0, [(d i).src]⟩⟩
def put (d : Row) (i : Nat) : MovePart := ⟨i, true, ⟨0, [(d i).dst]⟩⟩

def steps (d : Row) (memory : Nat → Bool) (i : Nat) :=
  if memory i then [get d i, put d i] else [put d i]

def select (i : Nat) (xs : List MovePart) := xs.filter (·.move == i)

variable {s : WpEnv} {x : InstrState} {i j n : Nat} {d : Row} {memory : Nat → Bool}
  {a : MovePart} {xs : List MovePart} {order : MoveOrder}

theorem takePass (h : n ≤ (xs.takeWhile (Physical.passes order · a)).length) :
    select a.move (xs.take n) = [] := by
  induction xs generalizing n with
  | nil => simp [select]
  | cons b bs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      by_cases pass : Physical.passes order b a
      · rw [List.takeWhile_cons_of_pos (p := (Physical.passes order · a)) pass, List.length_cons] at h
        have diff : b.move ≠ a.move := by
          intro eq
          simp [Physical.passes, eq] at pass
        rw [select, List.take_succ_cons, List.filter_cons, if_neg (by simpa using diff)]
        exact ih (Nat.le_of_succ_le_succ h)
      · rw [List.takeWhile_cons_of_neg (p := (Physical.passes order · a)) pass, List.length_nil] at h
        omega

theorem insert (h : n ≤ (xs.takeWhile (Physical.passes order · a)).length) (i : Nat) :
    select i (xs.take n ++ a :: xs.drop n) = select i (a :: xs) := by
  have split : select i (xs.take n) ++ select i (xs.drop n) = select i xs := by
    rw [select, select, select, ← List.filter_append, List.take_append_drop]
  by_cases same : a.move = i
  · subst i
    rw [takePass h, List.nil_append] at split
    rw [select, List.filter_append, List.filter_cons, if_pos (beq_iff_eq.mpr rfl)]
    change select a.move (xs.take n) ++ a :: select a.move (xs.drop n) = _
    rw [takePass h, List.nil_append, split]
    simp [select]
  · simpa [select, same] using split

theorem upTo {k : Nat} {Q : Nat → InstrState → Prop} (h : ∀ j, j ≤ k → Q j x) :
    s.Wp (Prog.anyUpTo k) x Q := by
  cases k with
  | zero => exact h 0 (by decide)
  | succ n => exact ⟨trivial, h⟩

theorem reorder {Q : List MovePart → InstrState → Prop}
    (k : ∀ ys, (∀ i, select i ys = select i xs) → Q ys x) :
    s.Wp (Prog.reorder (Physical.passes order) xs) x Q := by
  induction xs generalizing Q with
  | nil => exact k [] fun _ => rfl
  | cons a xs ih =>
    rw [Prog.reorder]
    refine Wp.bind (ih ?_)
    intro ys eq
    refine Wp.bind (upTo fun j small => k (ys.take j ++ a :: ys.drop j) fun i => ?_)
    rw [insert small]
    simpa [select, List.filter_cons] using
      congrArg (fun zs => if a.move == i then a :: zs else zs) (eq i)

private theorem onePiece (cpu : CpuModel) (a : PAddr) (store : Bool) :
    Physical.split cpu .ordinary store ⟨0, [a]⟩ = .ret [⟨0, [a]⟩] := by
  rw [Physical.split]
  dsimp only
  rw [show ([a] : Loc).headD 0 = a from rfl, show ([a] : Loc).length = 1 from rfl,
    StringCopy.single]
  rfl

private theorem oneMove (cpu : CpuModel) (i : Nat) :
    Physical.parts cpu .ordinary (op d memory i) i = .ret (steps d memory i) := by
  cases h : memory i <;>
    simp only [op, steps, h, Bool.false_eq_true, if_false, if_true, Physical.parts,
      Physical.sourcePieces, onePiece] <;> rfl

private theorem series (cpu : CpuModel) (start n : Nat) :
    Prog.mapM (fun x : DataMove 8 × Nat => Physical.parts cpu .ordinary x.1 x.2)
      (((List.range' start n).map (op d memory)).zipIdx start) =
        .ret ((List.range' start n).map (steps d memory)) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.zipIdx_cons, Prog.mapM, List.map_cons]
    simp only [oneMove, ih]
    rfl

private theorem part (start n i : Nat) :
    select i ((List.range' start n).map (steps d memory)).flatten =
      if start ≤ i ∧ i < start + n then steps d memory i else [] := by
  induction n generalizing start with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.flatten_cons]
    change select i (steps d memory start ++ _) = _
    rw [show ∀ as bs, select i (as ++ bs) = select i as ++ select i bs from
      fun as bs => List.filter_append as bs, ih]
    by_cases same : start = i
    · subst start
      rw [if_neg (by omega), if_pos (by omega)]
      cases h : memory i <;> simp [select, steps, h, get, put]
    · have empty : select i (steps d memory start) = [] := by
        cases h : memory start <;> simp [select, steps, h, get, put, same]
      rw [empty, List.nil_append]
      simp only [show (start + 1 ≤ i ∧ i < start + 1 + n) ↔
        (start ≤ i ∧ i < start + (n + 1)) by omega]

theorem schedule {Q : List MovePart → InstrState → Prop} (cpu : CpuModel)
    (k : ∀ ys, (∀ i, select i ys = if i < n then steps d memory i else []) → Q ys x) :
    s.Wp (Physical.schedule cpu .ordinary order (moves d memory n)) x Q := by
  rw [Physical.schedule, moves, series]
  refine reorder fun ys eq => k ys fun i => ?_
  rw [eq, part]
  simp

end X86Verify.Header.Zen
