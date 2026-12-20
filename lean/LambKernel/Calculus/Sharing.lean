import LambKernel.Calculus.MetaleanBridge

/-!
Shared terms can have exponentially many occurrences in the printed tree.
Use Lean's proof-carrying pointer shortcut at every recursive comparison.
Unshared nodes still use full structural equality, including binder names.
The compiler replacements below are function equalities checked by Lean.
-/
namespace LambKernel.Calculus.Sharing

-- The mismatched constructors return immediately. A catch-all using the
-- derived instance here made the compiler evaluate equality eagerly before
-- dispatch, recursively traversing the entire tree at each comparison.
def decExpr (x y : KExpr) : Decidable (x = y) :=
  withPtrEqDecEq x y fun _ =>
    match x, y with
    | .app f a, .app g b =>
      letI := decExpr f g
      letI := decExpr a b
      decidable_of_decidable_of_eq (KExpr.app.injEq f a g b).symm
    | .lam n i t a, .lam m j u b =>
      letI := decExpr t u
      letI := decExpr a b
      decidable_of_decidable_of_eq (KExpr.lam.injEq n i t a m j u b).symm
    | .forallE n i t a, .forallE m j u b =>
      letI := decExpr t u
      letI := decExpr a b
      decidable_of_decidable_of_eq (KExpr.forallE.injEq n i t a m j u b).symm
    | .letE n i t v a, .letE m j u w b =>
      letI := decExpr t u
      letI := decExpr v w
      letI := decExpr a b
      decidable_of_decidable_of_eq (KExpr.letE.injEq n i t v a m j u w b).symm
    | .proj n i a, .proj m j b =>
      letI := decExpr a b
      decidable_of_decidable_of_eq (KExpr.proj.injEq n i a m j b).symm
    | .bvar .., .bvar .. => inferInstance
    | .sort .., .sort .. => inferInstance
    | .const .., .const .. => inferInstance
    | .litNat .., .litNat .. => inferInstance
    | .litStr .., .litStr .. => inferInstance
    | .bvar .., .sort .. | .bvar .., .const .. | .bvar .., .app ..
    | .bvar .., .lam .. | .bvar .., .forallE .. | .bvar .., .letE ..
    | .bvar .., .litNat .. | .bvar .., .litStr .. | .bvar .., .proj .. => isFalse (by intro e; cases e)
    | .sort .., .bvar .. | .sort .., .const .. | .sort .., .app ..
    | .sort .., .lam .. | .sort .., .forallE .. | .sort .., .letE ..
    | .sort .., .litNat .. | .sort .., .litStr .. | .sort .., .proj .. => isFalse (by intro e; cases e)
    | .const .., .bvar .. | .const .., .sort .. | .const .., .app ..
    | .const .., .lam .. | .const .., .forallE .. | .const .., .letE ..
    | .const .., .litNat .. | .const .., .litStr .. | .const .., .proj .. => isFalse (by intro e; cases e)
    | .app .., .bvar .. | .app .., .sort .. | .app .., .const ..
    | .app .., .lam .. | .app .., .forallE .. | .app .., .letE ..
    | .app .., .litNat .. | .app .., .litStr .. | .app .., .proj .. => isFalse (by intro e; cases e)
    | .lam .., .bvar .. | .lam .., .sort .. | .lam .., .const ..
    | .lam .., .app .. | .lam .., .forallE .. | .lam .., .letE ..
    | .lam .., .litNat .. | .lam .., .litStr .. | .lam .., .proj .. => isFalse (by intro e; cases e)
    | .forallE .., .bvar .. | .forallE .., .sort .. | .forallE .., .const ..
    | .forallE .., .app .. | .forallE .., .lam .. | .forallE .., .letE ..
    | .forallE .., .litNat .. | .forallE .., .litStr .. | .forallE .., .proj .. => isFalse (by intro e; cases e)
    | .letE .., .bvar .. | .letE .., .sort .. | .letE .., .const ..
    | .letE .., .app .. | .letE .., .lam .. | .letE .., .forallE ..
    | .letE .., .litNat .. | .letE .., .litStr .. | .letE .., .proj .. => isFalse (by intro e; cases e)
    | .litNat .., .bvar .. | .litNat .., .sort .. | .litNat .., .const ..
    | .litNat .., .app .. | .litNat .., .lam .. | .litNat .., .forallE ..
    | .litNat .., .letE .. | .litNat .., .litStr .. | .litNat .., .proj .. => isFalse (by intro e; cases e)
    | .litStr .., .bvar .. | .litStr .., .sort .. | .litStr .., .const ..
    | .litStr .., .app .. | .litStr .., .lam .. | .litStr .., .forallE ..
    | .litStr .., .letE .. | .litStr .., .litNat .. | .litStr .., .proj .. => isFalse (by intro e; cases e)
    | .proj .., .bvar .. | .proj .., .sort .. | .proj .., .const ..
    | .proj .., .app .. | .proj .., .lam .. | .proj .., .forallE ..
    | .proj .., .letE .. | .proj .., .litNat .. | .proj .., .litStr .. => isFalse (by intro e; cases e)

def decCtx (x y : KCtx) : Decidable (x = y) :=
  withPtrEqDecEq x y fun _ =>
    match x, y with
    | a :: as, b :: bs =>
      letI := decExpr a b
      letI := decCtx as bs
      decidable_of_decidable_of_eq (List.cons.injEq a as b bs).symm
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)

def sameExpr (a b : KExpr) := @decide (a = b) (decExpr a b)
def sameCtx (a b : KCtx) := @decide (a = b) (decCtx a b)

theorem sameExpr_eq {a b : KExpr} : sameExpr a b = true ↔ a = b :=
  @decide_eq_true_iff _ (decExpr a b)

theorem sameCtx_eq {a b : KCtx} : sameCtx a b = true ↔ a = b :=
  @decide_eq_true_iff _ (decCtx a b)

/-- Stop at the first loose variable instead of computing a maximum. -/
def closedAt : KExpr → Nat → Bool
  | .bvar i, d => i < d
  | .sort _, _ | .const .., _ | .litNat _, _ | .litStr _, _ => true
  | .app f a, d => closedAt a d && closedAt f d
  | .lam _ _ t b, d | .forallE _ _ t b, d => closedAt b (d+1) && closedAt t d
  | .letE _ _ t v b, d => closedAt b (d+1) && closedAt v d && closedAt t d
  | .proj _ _ s, d => closedAt s d

theorem closedAt_iff (e : KExpr) (d : Nat) :
    closedAt e d = true ↔ e.looseBVarRange ≤ d := by
  induction e generalizing d <;> simp [closedAt, KExpr.looseBVarRange, Nat.max_eq_max, Nat.max_le, *] <;> omega

def closed (e : KExpr) := closedAt e 0

@[csimp] theorem closed_eq : KExpr.isClosed = closed := by
  funext e
  apply Bool.eq_iff_iff.mpr
  simp [KExpr.isClosed, closed, closedAt_iff]

theorem lift_closed (e : KExpr) (n c : Nat) (h : e.looseBVarRange ≤ c) :
    e.lift n c = e := by
  induction e generalizing c <;>
    simp only [KExpr.looseBVarRange, Nat.max_eq_max, Nat.max_le] at h <;>
    simp (disch := omega) [KExpr.lift, *] <;> omega

theorem lift_zero (e : KExpr) (c : Nat) : e.lift 0 c = e := by
  induction e generalizing c <;> simp [KExpr.lift, *]

def liftArg (e : KExpr) (d : Nat) :=
  if d == 0 || closed e then e else e.lift d 0

theorem liftArg_eq (e : KExpr) (d : Nat) : liftArg e d = e.lift d 0 := by
  unfold liftArg
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, closed, closedAt_iff] at h
    rcases h with rfl | h
    · exact (lift_zero _ _).symm
    · exact (lift_closed _ _ _ h).symm
  · rfl


/-- Preserve the original argument node when instantiating a binder.
For a closed argument this applies even underneath additional binders. -/
def replaceVars (atVar : Nat → Nat → KExpr) : KExpr → Nat → KExpr
  | .bvar i, d => atVar i d
  | .app f a, d => .app (replaceVars atVar f d) (replaceVars atVar a d)
  | .lam n i t b, d => .lam n i (replaceVars atVar t d) (replaceVars atVar b (d+1))
  | .forallE n i t b, d => .forallE n i (replaceVars atVar t d) (replaceVars atVar b (d+1))
  | .letE n i t v b, d =>
    .letE n i (replaceVars atVar t d) (replaceVars atVar v d) (replaceVars atVar b (d+1))
  | .proj n i s, d => .proj n i (replaceVars atVar s d)
  | e, _ => e

def instantiate (e : KExpr) (d : Nat) (arg : KExpr) : KExpr :=
  replaceVars (fun i z =>
    if i < z then .bvar i else if i == z then liftArg arg z else .bvar (i-1)) e d

def instantiateMany (e : KExpr) (d : Nat) (args : List KExpr) : KExpr :=
  replaceVars (fun i z =>
    if i < z then .bvar i
    else if i-z < args.length then liftArg (args.getD (i-z) (.bvar 0)) z
    else .bvar (i-args.length)) e d

@[csimp] theorem subst_eq : KExpr.subst = instantiate := by
  funext e d arg
  unfold instantiate
  induction e generalizing d <;> simp only [KExpr.subst, replaceVars, liftArg_eq, *]

@[csimp] theorem substMany_eq : KExpr.substMany = instantiateMany := by
  funext e d args
  unfold instantiateMany
  induction e generalizing d <;> simp only [KExpr.substMany, replaceVars, liftArg_eq, *]

def instantiateList (args : List KExpr) (e : KExpr) := instantiateMany e 0 args

@[csimp] theorem substList_eq : KExpr.substList = instantiateList := by
  funext args e
  simp only [KExpr.substList, instantiateList, substMany_eq]

private theorem levels_nil (u : KLevel) (us : List KLevel) : u.subst [] us = u := by
  induction u <;> simp [KLevel.subst, lookupLevelParam, *]

private theorem levelList_nil (ls us : List KLevel) : ls.map (KLevel.subst [] us) = ls := by
  induction ls <;> simp [levels_nil, *]

def instantiateLevels (ps : List KName) (us : List KLevel) (e : KExpr) :=
  if ps.isEmpty then e else e.substLevels ps us

@[csimp] theorem substLevels_eq : KExpr.substLevels = instantiateLevels := by
  funext ps us e
  cases ps with
  | cons => rfl
  | nil =>
    change e.substLevels [] us = e
    induction e <;> simp only [KExpr.substLevels, levels_nil, levelList_nil, *]

end LambKernel.Calculus.Sharing
