import LambKernel.Calculus.MetaleanBridge

/-!
Stage 2 Wave B: Exact computable universe level normalization, `levelLeq`,
`levelEquiv`, and `checkLevelParams` matching `crates/lamb-kernel-core/src/level.rs`,
with complete `imax` case-splitting and soundness proofs (`levelLeq_sound`,
`levelEquiv_sound`).
-/

namespace LambKernel.Kernel

open LambKernel.Calculus

/-- Conservative syntactic test: `l` evaluates to `>= 1` under every valuation. -/
def levelIsNotZero : KLevel -> Bool
  | .zero => false
  | .succ _ => true
  | .max a b => levelIsNotZero a || levelIsNotZero b
  | .imax _ b => levelIsNotZero b
  | .param _ => false

/-- Check whether `l` contains any `.imax` node. -/
def levelHasIMax : KLevel -> Bool
  | .zero | .param _ => false
  | .succ a => levelHasIMax a
  | .max a b => levelHasIMax a || levelHasIMax b
  | .imax _ _ => true

/-- Normalized `max a b` pulling out common `succ` layers and simplifying zeroes. -/
def mkNormMax : KLevel -> KLevel -> KLevel
  | a, b =>
    if a == b then a
    else match a, b with
    | .zero, b => b
    | a, .zero => a
    | .succ a1, .succ b1 => .succ (mkNormMax a1 b1)
    | a, b => .max a b

/-- Normalized `imax a b` matching `mk_norm_imax_inner` in `level.rs`. -/
def mkNormIMax (a b : KLevel) : KLevel :=
  if b == .zero then .zero
  else if levelIsNotZero b then mkNormMax a b
  else if a == .zero then b
  else if a == b then a
  else .imax a b

/-- Recursive universe level normalization. -/
def levelNormalize : KLevel -> KLevel
  | .zero => .zero
  | .succ a => .succ (levelNormalize a)
  | .max a b => mkNormMax (levelNormalize a) (levelNormalize b)
  | .imax a b => mkNormIMax (levelNormalize a) (levelNormalize b)
  | .param n => .param n

/-- Find any universe parameter occurring in `l`. -/
def findAnyLevelParam : KLevel -> Option KName
  | .zero => none
  | .param n => some n
  | .succ a => findAnyLevelParam a
  | .max a b | .imax a b =>
    match findAnyLevelParam a with
    | some p => some p
    | none => findAnyLevelParam b

/-- Find a parameter inside the RHS of an `imax` (innermost first). -/
def findIMaxRhsParam : KLevel -> Option KName
  | .zero | .param _ => none
  | .succ a => findIMaxRhsParam a
  | .max a b =>
    match findIMaxRhsParam a with
    | some p => some p
    | none => findIMaxRhsParam b
  | .imax a b =>
    match findIMaxRhsParam b with
    | some p => some p
    | none =>
      match findAnyLevelParam b with
      | some p => some p
      | none => findIMaxRhsParam a

/-- Substitute a single parameter `p |-> rep` in `l`. -/
def substLevelOne (p : KName) (rep : KLevel) : KLevel -> KLevel
  | .zero => .zero
  | .succ a => .succ (substLevelOne p rep a)
  | .max a b => .max (substLevelOne p rep a) (substLevelOne p rep b)
  | .imax a b => .imax (substLevelOne p rep a) (substLevelOne p rep b)
  | .param n => if n == p then rep else .param n

/-- Flatten an `imax`-free level into `(Option KName, offset)` max-atoms. -/
def flattenMaxAtoms (off : Nat) : KLevel -> Option (List (Prod (Option KName) Nat))
  | .zero => some [(none, off)]
  | .param n => some [(some n, off)]
  | .succ a => flattenMaxAtoms (off + 1) a
  | .max a b =>
    match flattenMaxAtoms off a, flattenMaxAtoms off b with
    | some la, some lb => some (la ++ lb)
    | _, _ => none
  | .imax _ _ => none

/-- Check whether single LHS atom `(baseL, kL)` is dominated by some RHS atom. -/
def atomCovered (baseL : Option KName) (kL : Nat) :
    List (Prod (Option KName) Nat) -> Bool
  | [] => false
  | (baseR, kR) :: rest =>
    let ok := match baseL with
      | none => kL <= kR
      | some p => baseR == some p && kL <= kR
    ok || atomCovered baseL kL rest

/-- Check whether every LHS atom is dominated by some RHS atom. -/
def allAtomsCovered : List (Prod (Option KName) Nat) ->
    List (Prod (Option KName) Nat) -> Bool
  | [], _ => true
  | (b, k) :: rest, rhs => atomCovered b k rhs && allAtomsCovered rest rhs

/-- Exact fuel-bounded universe inequality decision procedure (`a <= b`). -/
def levelLeqFuel : Nat -> KLevel -> KLevel -> Bool
  | fuel, a0, b0 =>
    let a := levelNormalize a0
    let b := levelNormalize b0
    if a == b || a == .zero then true
    else if levelHasIMax a || levelHasIMax b then
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        match (match findIMaxRhsParam a with | some p => some p | none => findIMaxRhsParam b) with
        | none => false
        | some p =>
          levelLeqFuel fuel' (substLevelOne p .zero a) (substLevelOne p .zero b) &&
          levelLeqFuel fuel' (substLevelOne p (.succ (.param p)) a)
            (substLevelOne p (.succ (.param p)) b)
    else
      match flattenMaxAtoms 0 a, flattenMaxAtoms 0 b with
      | some la, some lb => allAtomsCovered la lb
      | _, _ => false

/-- Top-level computable `levelLeq` (split depth 16 matching `level.rs`). -/
def levelLeq (a b : KLevel) : Bool :=
  levelLeqFuel 16 a b

/-- Top-level computable `levelEquiv` (`a <= b && b <= a`). -/
def levelEquiv (a b : KLevel) : Bool :=
  a == b || (levelLeq a b && levelLeq b a)

/-- Check pointwise universe list equivalence. -/
def levelListEquiv : List KLevel -> List KLevel -> Bool
  | [], [] => true
  | u :: us, v :: vs => levelEquiv u v && levelListEquiv us vs
  | _, _ => false

/-- Check that every level parameter in `l` is declared in `lp`. -/
def checkLevelParams (lp : List KName) (l : KLevel) : Bool :=
  l.paramsIn lp

/-- Check that every level parameter in `e` is declared in `lp`. -/
def checkExprLevelParams (lp : List KName) (e : KExpr) : Bool :=
  e.levelsIn lp

/-! ### Semantic Soundness Proofs -/

theorem levelIsNotZero_sound (v : KName -> Nat) :
    forall l : KLevel, levelIsNotZero l = true -> 0 < l.eval v
  | .zero, h => by cases h
  | .succ _, _ => Nat.zero_lt_succ _
  | .max a b, h => by
    simp only [levelIsNotZero, Bool.or_eq_true] at h
    unfold KLevel.eval; simp only [Nat.max_def]
    rcases h with ha | hb
    . have := levelIsNotZero_sound v a ha; split <;> omega
    . have := levelIsNotZero_sound v b hb; split <;> omega
  | .imax a b, h => by
    have hb := levelIsNotZero_sound v b h
    unfold KLevel.eval imaxNat
    have hne : (b.eval v == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, reduceIte, Nat.max_def]; split <;> omega
  | .param _, h => by cases h

theorem mkNormMax_eval (v : KName -> Nat) :
    forall a b : KLevel, (mkNormMax a b).eval v = Nat.max (a.eval v) (b.eval v)
  | a, b => by
    unfold mkNormMax
    by_cases heq : a == b
    . simp only [heq, reduceIte]; have h := beq_iff_eq.mp heq; subst h
      simp only [Nat.max_def]; split <;> omega
    . simp only [heq, Bool.false_eq_true, reduceIte]
      match a, b with
      | .zero, b => simp [KLevel.eval]
      | .succ a1, .zero => simp [KLevel.eval]
      | .max a1 a2, .zero => simp [KLevel.eval]
      | .imax a1 a2, .zero => simp [KLevel.eval]
      | .param n, .zero => simp [KLevel.eval]
      | .succ a1, .succ b1 =>
        simp only [KLevel.eval, mkNormMax_eval v a1 b1, Nat.max_def]; split <;> split <;> omega
      | .succ _, .max _ _ | .succ _, .imax _ _ | .succ _, .param _
      | .max _ _, .succ _ | .max _ _, .max _ _ | .max _ _, .imax _ _ | .max _ _, .param _
      | .imax _ _, .succ _ | .imax _ _, .max _ _ | .imax _ _, .imax _ _ | .imax _ _, .param _
      | .param _, .succ _ | .param _, .max _ _ | .param _, .imax _ _ | .param _, .param _ =>
        rfl

theorem mkNormIMax_eval (v : KName -> Nat) (a b : KLevel) :
    (mkNormIMax a b).eval v = imaxNat (a.eval v) (b.eval v) := by
  unfold mkNormIMax imaxNat
  by_cases hb0 : b == .zero
  . simp only [hb0, reduceIte]; have h := beq_iff_eq.mp hb0; subst h; rfl
  . simp only [hb0, Bool.false_eq_true, reduceIte]
    by_cases hnz : levelIsNotZero b
    . simp only [hnz, reduceIte, mkNormMax_eval]
      have hPos := levelIsNotZero_sound v b hnz
      have hne : (b.eval v == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, reduceIte]
    . simp only [hnz, Bool.false_eq_true, reduceIte]
      by_cases ha0 : a == .zero
      . simp only [ha0, reduceIte]; have h := beq_iff_eq.mp ha0; subst h
        simp only [KLevel.eval]
        split <;> rename_i hbe
        . exact beq_iff_eq.mp hbe
        . simp only [Nat.max_def]; split <;> omega
      . simp only [ha0, Bool.false_eq_true, reduceIte]
        by_cases hab : a == b
        . simp only [hab, reduceIte]; have h := beq_iff_eq.mp hab; subst h
          split <;> rename_i hbe
          . exact beq_iff_eq.mp hbe
          . simp only [Nat.max_def]; split <;> omega
        . simp only [hab, Bool.false_eq_true, reduceIte]; rfl

theorem levelNormalize_eval (v : KName -> Nat) :
    forall l : KLevel, (levelNormalize l).eval v = l.eval v
  | .zero => rfl
  | .param _ => rfl
  | .succ a => by simp only [levelNormalize, KLevel.eval, levelNormalize_eval v a]
  | .max a b => by
    simp only [levelNormalize, mkNormMax_eval, KLevel.eval,
      levelNormalize_eval v a, levelNormalize_eval v b]
  | .imax a b => by
    simp only [levelNormalize, mkNormIMax_eval, KLevel.eval,
      levelNormalize_eval v a, levelNormalize_eval v b]

theorem substLevelOne_eval (v : KName -> Nat) (p : KName) (rep : KLevel) :
    forall l : KLevel,
      (substLevelOne p rep l).eval v = l.eval (fun k => if k == p then rep.eval v else v k)
  | .zero => rfl
  | .succ a => by simp only [substLevelOne, KLevel.eval, substLevelOne_eval v p rep a]
  | .max a b => by
    simp only [substLevelOne, KLevel.eval, substLevelOne_eval v p rep a, substLevelOne_eval v p rep b]
  | .imax a b => by
    simp only [substLevelOne, KLevel.eval, substLevelOne_eval v p rep a, substLevelOne_eval v p rep b]
  | .param n => by
    unfold substLevelOne; by_cases h : n == p <;> simp [h, KLevel.eval]

/-- Evaluate a single `(base, off)` max-atom under valuation `v`. -/
def evalAtom (v : KName -> Nat) : Prod (Option KName) Nat -> Nat
  | (none, k) => k
  | (some p, k) => v p + k

/-- Evaluate a list of max-atoms as their maximum under `v`. -/
def evalAtoms (v : KName -> Nat) : List (Prod (Option KName) Nat) -> Nat
  | [] => 0
  | x :: xs => Nat.max (evalAtom v x) (evalAtoms v xs)

private theorem evalAtoms_append (v : KName -> Nat) :
    forall xs ys, evalAtoms v (xs ++ ys) = Nat.max (evalAtoms v xs) (evalAtoms v ys)
  | [], _ => by simp [evalAtoms]
  | x :: xs, ys => by
    simp only [List.cons_append, evalAtoms, evalAtoms_append v xs ys]
    exact (Nat.max_assoc _ _ _).symm

theorem flattenMaxAtoms_eval (v : KName -> Nat) :
    forall (l : KLevel) (off : Nat) (atoms : List (Prod (Option KName) Nat)),
      flattenMaxAtoms off l = some atoms ->
      evalAtoms v atoms = l.eval v + off
  | .zero, off, atoms, h => by
    unfold flattenMaxAtoms at h; injection h with ha; subst ha
    simp [evalAtoms, evalAtom, KLevel.eval]
  | .param n, off, atoms, h => by
    unfold flattenMaxAtoms at h; injection h with ha; subst ha
    simp [evalAtoms, evalAtom, KLevel.eval]
  | .succ a, off, atoms, h => by
    unfold flattenMaxAtoms at h
    have ih := flattenMaxAtoms_eval v a (off + 1) atoms h
    simp only [KLevel.eval]; omega
  | .max a b, off, atoms, h => by
    unfold flattenMaxAtoms at h
    cases ha : flattenMaxAtoms off a with
    | none => rw [ha] at h; cases h
    | some la =>
      rw [ha] at h
      cases hb : flattenMaxAtoms off b with
      | none => rw [hb] at h; cases h
      | some lb =>
        rw [hb] at h; injection h with heq; subst heq
        rw [evalAtoms_append, flattenMaxAtoms_eval v a off la ha, flattenMaxAtoms_eval v b off lb hb]
        simp only [KLevel.eval, Nat.max_def]; split <;> split <;> omega
  | .imax _ _, _, _, h => by cases h

theorem atomCovered_sound (v : KName -> Nat) (baseL : Option KName) (kL : Nat) :
    forall rhs, atomCovered baseL kL rhs = true -> evalAtom v (baseL, kL) <= evalAtoms v rhs
  | [], h => by cases h
  | (baseR, kR) :: rest, h => by
    unfold atomCovered at h
    simp only [Bool.or_eq_true] at h
    unfold evalAtoms
    rcases h with hNow | hRest
    . apply Nat.le_trans _ (Nat.le_max_left _ _)
      cases baseL with
      | none =>
        simp only [decide_eq_true_eq] at hNow
        cases baseR <;> simp only [evalAtom] <;> omega
      | some p =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNow
        rw [hNow.1]; simp only [evalAtom]; omega
    . exact Nat.le_trans (atomCovered_sound v baseL kL rest hRest) (Nat.le_max_right _ _)

theorem allAtomsCovered_sound (v : KName -> Nat) :
    forall lhs rhs, allAtomsCovered lhs rhs = true -> evalAtoms v lhs <= evalAtoms v rhs
  | [], _, _ => Nat.zero_le _
  | (b, k) :: rest, rhs, h => by
    unfold allAtomsCovered at h; simp only [Bool.and_eq_true] at h
    have h1 := atomCovered_sound v b k rhs h.1
    have h2 := allAtomsCovered_sound v rest rhs h.2
    exact Nat.max_le.mpr (.intro h1 h2)

theorem levelLeqFuel_sound :
    forall (fuel : Nat) (a b : KLevel), levelLeqFuel fuel a b = true -> KLevel.leq a b
  | fuel, a0, b0, h => by
    intro v
    rw [<- levelNormalize_eval v a0, <- levelNormalize_eval v b0]
    unfold levelLeqFuel at h
    dsimp only at h
    generalize ha : levelNormalize a0 = a at h |-
    generalize hb : levelNormalize b0 = b at h |-
    by_cases hTriv : (a == b || a == .zero) = true
    . simp only [Bool.or_eq_true, beq_iff_eq] at hTriv
      rcases hTriv with heq | hz
      . subst heq; exact Nat.le_refl _
      . subst hz; exact Nat.zero_le _
    . simp only [hTriv, Bool.false_eq_true, reduceIte] at h
      by_cases hIm : (levelHasIMax a || levelHasIMax b) = true
      . simp only [hIm, reduceIte] at h
        cases fuel with
        | zero => cases h
        | succ fuel' =>
          cases hP : (match findIMaxRhsParam a with | some p => some p | none => findIMaxRhsParam b) with
          | none => rw [hP] at h; cases h
          | some p =>
            rw [hP] at h; simp only [Bool.and_eq_true] at h
            cases hvp : v p with
            | zero =>
              have h0 := levelLeqFuel_sound fuel' _ _ h.1 v
              rw [substLevelOne_eval, substLevelOne_eval] at h0
              have hvEq : (fun k => if k == p then KLevel.zero.eval v else v k) = v := by
                funext k; by_cases hk : k == p
                . have hkp := beq_iff_eq.mp hk; subst hkp; simp [KLevel.eval, hvp]
                . simp [hk]
              rw [hvEq] at h0; exact h0
            | succ k =>
              let v' : KName -> Nat := fun n => if n == p then k else v n
              have h1 := levelLeqFuel_sound fuel' _ _ h.2 v'
              rw [substLevelOne_eval, substLevelOne_eval] at h1
              have hvEq : (fun n => if n == p then (KLevel.succ (.param p)).eval v' else v' n) = v := by
                funext n; by_cases hn : n == p
                . have hnp := beq_iff_eq.mp hn; subst hnp
                  simp only [hn, reduceIte, KLevel.eval, v', hvp]
                . simp only [hn, Bool.false_eq_true, reduceIte, v']
              rw [hvEq] at h1; exact h1
      . simp only [hIm, Bool.false_eq_true, reduceIte] at h
        cases hfa : flattenMaxAtoms 0 a with
        | none => rw [hfa] at h; cases h
        | some la =>
          rw [hfa] at h
          cases hfb : flattenMaxAtoms 0 b with
          | none => rw [hfb] at h; cases h
          | some lb =>
            rw [hfb] at h
            have hc := allAtomsCovered_sound v la lb h
            have ea := flattenMaxAtoms_eval v a 0 la hfa
            have eb := flattenMaxAtoms_eval v b 0 lb hfb
            omega

theorem levelLeq_sound {a b : KLevel} (h : levelLeq a b = true) : KLevel.leq a b :=
  levelLeqFuel_sound 16 a b h

theorem levelEquiv_sound {a b : KLevel} (h : levelEquiv a b = true) : KLevel.equiv a b := by
  unfold levelEquiv at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with heq | ⟨h1, h2⟩
  . subst heq; intro _; rfl
  . intro v; exact Nat.le_antisymm (levelLeq_sound h1 v) (levelLeq_sound h2 v)

theorem levelListEquiv_sound :
    forall {us vs : List KLevel}, levelListEquiv us vs = true ->
      us.length = vs.length /\
      forall i, i < us.length -> (us.getD i .zero).equiv (vs.getD i .zero)
  | [], [], _ => .intro rfl (fun _ hi => by cases hi)
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | u :: us, v :: vs, h => by
    unfold levelListEquiv at h; simp only [Bool.and_eq_true] at h
    have (.intro hLen hRest) := levelListEquiv_sound h.2
    refine .intro (by simp [hLen]) (fun i hi => ?_)
    cases i with
    | zero => exact levelEquiv_sound h.1
    | succ k => exact hRest k (by simp at hi; omega)

end LambKernel.Kernel
