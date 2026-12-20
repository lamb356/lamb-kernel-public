import X86Verify.Proofs.Header.Exact

/-! Batches translate elements in order or interleaved. A later fault shortens
the prefix, while a fault on the first element is exposed to the restart handler. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn

variable {α β : Type} {s : WpEnv} {r : Regs} {x : InstrState}
  {f : Nat → α} {n j i : Nat}

private theorem optional {t : Prog α} {a : α} (h : Probe s (· = a) t x) :
    Probe s (fun v => v = none ∨ v = some a) t.toOption x := by
  induction t generalizing x with
  | ret b => exact Or.inr (congrArg some h)
  | exit e =>
    cases e
    case raise => exact Or.inl rfl
    all_goals exact False.elim h
  | ask q k ih =>
    refine ⟨h.1, fun y xy => (h.2 y xy).mono fun v z got =>
      ⟨got.1, ih v got.2⟩⟩

/-- Both schedules combine the same independent postconditions. -/
private def run (parallel : Bool) (trees : List (Prog α)) : Sem (List α) :=
  if parallel then Sem.lift (Prog.interleaveAll trees) else Sem.mapM Sem.lift trees

private def Keeps (s : WpEnv) (r : Regs) (x : InstrState) (t : Sem α) (P : α → Prop) :=
  Probe s (fun a => P a.1 ∧ a.2 = r) (t s.env r) x

private theorem lift {t : Prog α} {P} (h : Probe s P t x) :
    Keeps s r x (Sem.lift t) P :=
  h.bind fun _ yes => ⟨yes, rfl⟩

private theorem cons {P : α → Prop} {R : List α → Prop} {S : List α → Prop}
    {t : Prog α} {ts : List (Prog α)} (parallel : Bool)
    (first : Probe s P t x) (other : ∀ b, Keeps s r x (run b ts) R)
    (k : ∀ a l, P a → R l → S (a :: l)) :
    Keeps s r x (run parallel (t :: ts)) S := by
  cases parallel
  · rw [run, if_neg (by decide), Sem.mapM]
    have rest := other false
    rw [run, if_neg (by decide)] at rest
    refine Probe.bind (lift (r := r) first) ?_
    rintro ⟨a, u⟩ ⟨p, rfl⟩
    refine Probe.bind rest ?_
    rintro ⟨l, z⟩ ⟨q, rfl⟩
    exact ⟨k a l p q, rfl⟩
  · have rest := other true
    rw [run, if_pos rfl] at rest
    have project : Probe s R (Prog.interleaveAll ts) x := by
      have self : ((Prog.interleaveAll ts).bind fun l => .ret (l, r)).bind
          (fun t => .ret t.1) = Prog.interleaveAll ts := by
        rw [Prog.bind_assoc]
        exact Prog.bind_done _
      rw [← self]
      exact Probe.bind rest fun _ pair => pair.1
    rw [run, if_pos rfl, Prog.interleaveAll]
    refine lift (Probe.bind (Probe.interleave first project) ?_)
    intro pair yes
    exact k _ _ yes.1 yes.2

private def collected (ys : List (Option α)) :=
  (ys.takeWhile Option.isSome).filterMap fun x => x

private def Prefix (f : Nat → α) (j n : Nat) (ys : List (Option α)) : Prop :=
  ∃ k, k ≤ n ∧ collected ys = (List.range' j k).map f

private theorem later (trees : Nat → Prog α) (valid : ∀ i, j ≤ i → i < j + n →
    Probe s (· = f i) (trees i) x) (b : Bool) :
    Keeps s r x (run b (((List.range' j n).map trees).map Prog.toOption)) (Prefix f j n) := by
  induction n generalizing j b with
  | zero =>
    cases b <;> exact ⟨⟨0, Nat.le_refl 0, rfl⟩, rfl⟩
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons]
    refine cons b (optional (valid j (by omega) (by omega)))
      (ih (j := j + 1) fun i ge lt => valid i (by omega) (by omega)) ?_
    rintro a l (rfl | rfl) ⟨k, le, eq⟩
    · exact ⟨0, by omega, rfl⟩
    · refine ⟨k + 1, by omega, ?_⟩
      rw [List.range'_succ, List.map_cons, ← eq]
      rfl

def Portion (f : Nat → α) (n : Nat) (ys : List α) : Prop :=
  ∃ k, 0 < k ∧ k ≤ n ∧ ys = (List.range' 0 k).map f

private theorem allTrees (trees : Nat → Prog α) (valid : ∀ i, i ≤ n →
    Probe s (· = f i) (trees i) x) (b : Bool) :
    Keeps s r x (run b (((trees 0).bind fun a => .ret (some a)) ::
      (((List.range' 1 n).map trees).map Prog.toOption)))
        (fun ys => Portion f (n + 1) (collected ys)) := by
  have head : Probe s (· = some (f 0)) ((trees 0).bind fun a => .ret (some a)) x :=
    (valid 0 (by omega)).bind fun _ h => congrArg some h
  refine cons b head (later (j := 1) (n := n) trees fun i _ lt => valid i (by omega)) ?_
  rintro a l rfl ⟨k, le, eq⟩
  refine ⟨k + 1, by omega, by omega, ?_⟩
  rw [List.range'_succ, List.map_cons, ← eq]
  rfl

private def tree (e : Nat → Sem α) (env : Sem.Env) (r : Regs) (i : Nat) :=
  (e i env r).bind fun pair => .ret pair.1

private theorem gather (e : Nat → Sem α) (env : Sem.Env) (r : Regs) (ks : List Nat) :
    Sem.mapM (fun k => Sem.detach (e k)) ks env r = .ret (ks.map (tree e env r), r) := by
  induction ks with
  | nil => rfl
  | cons a l ih =>
    rw [Sem.mapM, List.map_cons]
    change ((Sem.mapM (fun k => Sem.detach (e k)) l env r).bind
      fun p => .ret (tree e env r a :: p.1, p.2)) = _
    rw [ih]
    rfl

theorem batch {e : Nat → Sem α} {plan : StringBatch} {Q}
    (valid : ∀ i, i ≤ plan.ahead → Exact s (e i) r x (f i))
    (k : ∀ ys y, Portion f (plan.ahead + 1) ys → Extends x y → Q ys r y) :
    s.Runs (StringInstr.batch plan e) r x Q := by
  refine .bind (.done rfl (.bind (.done (gather e s.env r _) ?_)))
  have got (b : Bool) := allTrees (r := r) (n := plan.ahead) (f := f)
    (tree e s.env r) (fun i lt => (valid i lt).detached) b
  dsimp only
  split
  · refine Runs.bind ?_
    refine Probe.wp (got false) ?_
    rintro ⟨ys, z⟩ y xy ⟨yes, rfl⟩
    exact k _ y yes xy
  · refine Runs.bind ?_
    refine Probe.wp (got true) ?_
    rintro ⟨ys, z⟩ y xy ⟨yes, rfl⟩
    exact k _ y yes xy

end X86Verify.Header.Zen
