import LambKernel.Kernel.State
import LambKernel.Kernel.LevelCheck

/-!
Shared kernel callbacks and soundness contracts, typing and conversion
guards, and the reductions for quotients, natural numbers and projections.
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.Calculus

/-- Mutual kernel operation callbacks threaded across `Whnf`, `DefEq`, `Infer`. -/
structure KernelOps where
  whnf : Bool -> ArenaKernelState -> KCtx -> KExpr ->
    Except ErrorKind (Prod KExpr ArenaKernelState)
  defEq : ArenaKernelState -> KCtx -> KExpr -> KExpr ->
    Except ErrorKind (Prod Bool ArenaKernelState)
  infer : ArenaKernelState -> KCtx -> KExpr ->
    Except ErrorKind (Prod KExpr ArenaKernelState)

/-- Soundness contract satisfied by `KernelOps` at every fuel level. -/
structure OpsSound (ops : KernelOps) : Prop where
  whnfOk : forall u st G e w st', KernelStateInv st -> ops.whnf u st G e = .ok (w, st') ->
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ DefEq st'.env G e w
  defEqOk : forall st G e1 e2 b st', KernelStateInv st -> ops.defEq st G e1 e2 = .ok (b, st') ->
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> DefEq st'.env G e1 e2)
  inferOk : forall st G e ty st', KernelStateInv st -> ops.infer st G e = .ok (ty, st') ->
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G e ty

/-! ### Helper Predicates & Spine Decomposition -/

/-- Decompose `((f a0) a1) ...` into `(head, [a0, a1, ...])`. -/
def splitAppSpineAux (acc : List KExpr) : KExpr -> Prod KExpr (List KExpr)
  | .app f a => splitAppSpineAux (a :: acc) f
  | e => (e, acc)

def splitAppSpine (e : KExpr) : Prod KExpr (List KExpr) :=
  splitAppSpineAux [] e

theorem mkApps_splitAppSpineAux :
    forall (e : KExpr) (acc : List KExpr),
      KExpr.mkApps (splitAppSpineAux acc e).1 (splitAppSpineAux acc e).2 =
      KExpr.mkApps e acc
  | .app f a, acc => mkApps_splitAppSpineAux f (a :: acc)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _ _, _ | .forallE _ _ _ _, _
  | .letE _ _ _ _ _, _ | .litNat _, _ | .litStr _, _ | .proj _ _ _, _ => rfl

theorem mkApps_splitAppSpine (e : KExpr) :
    KExpr.mkApps (splitAppSpine e).1 (splitAppSpine e).2 = e :=
  mkApps_splitAppSpineAux e []

theorem defEq_mkApps_head {E : KEnv} {G : KCtx} {h1 h2 : KExpr}
    (h : DefEq E G h1 h2) :
    forall args : List KExpr, DefEq E G (KExpr.mkApps h1 args) (KExpr.mkApps h2 args)
  | [] => h
  | _ :: as => defEq_mkApps_head (DefEq.appCongr h DefEq.refl) as

theorem defEq_mkApps_append (h : KExpr) :
    forall xs ys : List KExpr,
      KExpr.mkApps h (xs ++ ys) = KExpr.mkApps (KExpr.mkApps h xs) ys
  | [], _ => rfl
  | x :: xs, ys => defEq_mkApps_append (.app h x) xs ys

theorem defEq_mkApps_args {E : KEnv} {G : KCtx} :
    forall {xs ys : List KExpr} {h1 h2 : KExpr},
      DefEq E G h1 h2 ->
      xs.length = ys.length ->
      (forall i, i < xs.length -> DefEq E G (xs.getD i (.bvar 0)) (ys.getD i (.bvar 0))) ->
      DefEq E G (KExpr.mkApps h1 xs) (KExpr.mkApps h2 ys)
  | [], [], _, _, hH, _, _ => hH
  | _ :: _, [], _, _, _, hLen, _ => by simp at hLen
  | [], _ :: _, _, _, _, hLen, _ => by simp at hLen
  | x :: xs, y :: ys, h1, h2, hH, hLen, hPt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    have h0 := hPt 0 (Nat.zero_lt_succ _)
    simp only [List.getD_cons_zero] at h0
    exact defEq_mkApps_args (xs := xs) (ys := ys) (DefEq.appCongr hH h0) hLen
      (fun i hi => hPt (i + 1) (Nat.succ_lt_succ hi))

/-- Check whether `n` is declared as an inductive type in `st`. -/
def hasIndDeclBool (st : ArenaKernelState) (n : KName) : Bool :=
  match stLookup st n with
  | some (.indDecl m _ _) => m == n
  | _ => false

theorem hasIndDeclBool_sound {st : ArenaKernelState} (hInv : KernelStateInv st)
    {n : KName} (h : hasIndDeclBool st n = true) : HasIndDecl st.env n := by
  unfold hasIndDeclBool at h; rw [stLookup_eq hInv n] at h
  cases hl : st.env.lookup n with
  | none => rw [hl] at h; cases h
  | some d =>
    rw [hl] at h; cases d <;> try cases h
    rename_i m lp ty; have heq := beq_iff_eq.mp h; subst heq
    exact .intro lp (.intro ty hl)

/-- Check whether `Nat`, `Nat.zero`, and `Nat.succ` are declared as inductive/ctors. -/
def hasNatIndBool (st : ArenaKernelState) : Bool :=
  hasIndDeclBool st natName &&
  (match stLookup st natZeroName with
   | some (.ctorDecl c i _ _) => c == natZeroName && i == natName
   | _ => false) &&
  (match stLookup st natSuccName with
   | some (.ctorDecl c i _ _) => c == natSuccName && i == natName
   | _ => false)

theorem hasNatIndBool_sound {st : ArenaKernelState} (hInv : KernelStateInv st)
    (h : hasNatIndBool st = true) : HasNatInd st.env := by
  unfold hasNatIndBool at h; simp only [Bool.and_eq_true] at h
  have hN := hasIndDeclBool_sound hInv h.1.1
  have hZ : exists lp ty, st.env.lookup natZeroName = some (.ctorDecl natZeroName natName lp ty) := by
    have hz := h.1.2; rw [stLookup_eq hInv natZeroName] at hz
    cases hl : st.env.lookup natZeroName with
    | none => rw [hl] at hz; cases hz
    | some d =>
      rw [hl] at hz; cases d <;> try cases hz
      rename_i cn iname lp ty
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      have h1 := hz.1; have h2 := hz.2; subst h1; subst h2
      exact .intro lp (.intro ty rfl)
  have hS : exists lp ty, st.env.lookup natSuccName = some (.ctorDecl natSuccName natName lp ty) := by
    have hs := h.2; rw [stLookup_eq hInv natSuccName] at hs
    cases hl : st.env.lookup natSuccName with
    | none => rw [hl] at hs; cases hs
    | some d =>
      rw [hl] at hs; cases d <;> try cases hs
      rename_i cn iname lp ty
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      have h1 := hs.1; have h2 := hs.2; subst h1; subst h2
      exact .intro lp (.intro ty rfl)
  exact .intro hN (.intro hZ hS)

def isNatBinOpName (n : KName) : Bool :=
  n == natAddName || n == natSubName || n == natMulName || n == natPowName ||
  n == natDivName || n == natModName || n == natBeqName || n == natBleName

/-- Ensure internal `natPrimAxiomName` is declared as an axiom in `st.env`. -/
def ensureNatPrim (st : ArenaKernelState) : Except ErrorKind ArenaKernelState :=
  match stLookup st natPrimAxiomName with
  | some (.axiomDecl m _ _) =>
    if m == natPrimAxiomName then
      if st.usedNatPrim then .ok st else .ok { st with usedNatPrim := true }
    else .error .other
  | some _ => .error .other
  | none =>
    let d := KDecl.axiomDecl natPrimAxiomName [] (.sort .zero)
    .ok { st with
      env := { st.env with decls := d :: st.env.decls }
      declTable := declTableInsert st.declTable d
      usedNatPrim := true
      usedAxioms := natPrimAxiomName :: st.usedAxioms }

theorem ensureNatPrim_inv {st st' : ArenaKernelState} (hInv : KernelStateInv st)
    (hOk : ensureNatPrim st = .ok st') :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ IsAxiomIn st'.env natPrimAxiomName := by
  unfold ensureNatPrim at hOk
  rw [stLookup_eq hInv natPrimAxiomName] at hOk
  cases hl : st.env.lookup natPrimAxiomName with
  | none =>
    rw [hl] at hOk; injection hOk with hs; subst hs
    have hStd : StdAxiomHasValidType st.env natPrimAxiomName [] (.sort .zero) :=
      .intro (fun h => absurd h (by decide))
        (.intro (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    have hWF' := env_wf_cons_axiom hInv.envWF hl List.nodup_nil rfl WellTyped.sort hStd
    have hExt := env_extends_cons_fresh (d := .axiomDecl natPrimAxiomName [] (.sort .zero)) hl
    have hAx : IsAxiomIn { st.env with decls := .axiomDecl natPrimAxiomName [] (.sort .zero) :: st.env.decls }
        natPrimAxiomName := .intro [] (.intro (.sort .zero) (by simp [KEnv.lookup, KDecl.name]))
    exact .intro {
      bumpInv := hInv.bumpInv, stackInv := hInv.stackInv, internInv := hInv.internInv
      levelInv := hInv.levelInv, exprInv := hInv.exprInv, envTblInv := hInv.envTblInv
      whnfMemoInv := hInv.whnfMemoInv, whnfMemoSnd := hInv.whnfMemoSnd
      defEqMemoInv := hInv.defEqMemoInv, defEqMemoSnd := hInv.defEqMemoSnd
      inferMemoInv := hInv.inferMemoInv, inferMemoSnd := hInv.inferMemoSnd
      envWF := hWF', declTableSnd := declTable_insert_sound hInv.declTableSnd
      whnfCacheSnd := whnfCache_mono hExt hInv.whnfCacheSnd
      defEqCacheSnd := defEqCache_mono hExt hInv.defEqCacheSnd
      inferCacheSnd := inferCache_mono hExt hInv.inferCacheSnd
      natPrimOk := fun _ => hAx
      axiomsTracked := fun ax (.intro lp (.intro ty hL)) => by
        unfold KEnv.lookup at hL; dsimp only at hL
        rw [List.find?_cons] at hL; dsimp only [KDecl.name] at hL
        cases he : (natPrimAxiomName == ax) with
        | true => have heq := beq_iff_eq.mp he; subst heq; exact List.Mem.head _
        | false =>
          rw [he] at hL; dsimp only at hL
          exact List.Mem.tail _ (hInv.axiomsTracked ax (.intro lp (.intro ty hL)))
    } (.intro hExt hAx)
  | some d =>
    rw [hl] at hOk; dsimp only at hOk; cases d <;> try cases hOk
    rename_i m lp ty
    by_cases hm : (m == natPrimAxiomName) = true
    . simp only [hm, reduceIte] at hOk
      have heq := beq_iff_eq.mp hm; subst heq
      have hAx : IsAxiomIn st.env natPrimAxiomName := .intro lp (.intro ty hl)
      cases hU : st.usedNatPrim with
      | true =>
        simp only [hU, reduceIte] at hOk; injection hOk with hs; subst hs
        exact .intro hInv (.intro (env_extends_refl _) hAx)
      | false =>
        simp only [hU, Bool.false_eq_true, reduceIte] at hOk; injection hOk with hs; subst hs
        exact .intro {
          bumpInv := hInv.bumpInv, stackInv := hInv.stackInv, internInv := hInv.internInv
          levelInv := hInv.levelInv, exprInv := hInv.exprInv, envTblInv := hInv.envTblInv
          whnfMemoInv := hInv.whnfMemoInv, whnfMemoSnd := hInv.whnfMemoSnd
          defEqMemoInv := hInv.defEqMemoInv, defEqMemoSnd := hInv.defEqMemoSnd
          inferMemoInv := hInv.inferMemoInv, inferMemoSnd := hInv.inferMemoSnd
          envWF := hInv.envWF, declTableSnd := hInv.declTableSnd
          whnfCacheSnd := hInv.whnfCacheSnd, defEqCacheSnd := hInv.defEqCacheSnd
          inferCacheSnd := hInv.inferCacheSnd
          natPrimOk := fun _ => hAx, axiomsTracked := hInv.axiomsTracked
        } (.intro (env_extends_refl _) hAx)
    . simp only [hm, Bool.false_eq_true, reduceIte] at hOk; cases hOk

/-! ### Checked Typing Helper for `DefEq.beta` / `DefEq.quotLift` -/

/-- Infer `ty` of `e` and ensure `whnf ty = .sort u` (returning `u`). -/
def ensureSortOps (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (Prod KLevel ArenaKernelState) :=
  match ops.infer st G e with
  | .error err => .error err
  | .ok (ty, st1) =>
    match ty with
    | .sort u => .ok (u, st1)
    | _ =>
      match ops.whnf true st1 G ty with
      | .error err => .error err
      | .ok (.sort u, st2) => .ok (u, st2)
      | .ok (_, _) => .error .typeExpected

theorem ensureSortOps_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e : KExpr} {u : KLevel}
    (hInv : KernelStateInv st) (hOk : ensureSortOps ops st G e = .ok (u, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G e (.sort u) := by
  unfold ensureSortOps at hOk
  cases hi : ops.infer st G e with
  | error err => rw [hi] at hOk; cases hOk
  | ok p1 =>
    rw [hi] at hOk; cases p1 with | mk ty st1 =>
    have (.intro hI1 (.intro hE1 hWT1)) := hOps.inferOk st G e ty st1 hInv hi
    cases ty with
    | sort u0 =>
      injection hOk with hp; injection hp with hu hs; subst hu; subst hs
      exact .intro hI1 (.intro hE1 hWT1)
    | _ =>
      dsimp only at hOk
      cases hw : ops.whnf true st1 G _ with
      | error err => rw [hw] at hOk; cases hOk
      | ok p2 =>
        rw [hw] at hOk; cases p2 with | mk w st2 =>
        cases w with
        | sort u0 =>
          injection hOk with hp; injection hp with hu hs; subst hu; subst hs
          have (.intro hI2 (.intro hE2 hDE2)) := hOps.whnfOk true st1 G _ (.sort u0) st2 hI1 hw
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2)
            (WellTyped.conv (wellTyped_mono hE2 hWT1) hDE2 WellTyped.sort))
        | _ => cases hOk

/-- Check `WellTyped E G e targetTy` via `infer` + `defEq` + `ensureSort`. -/
def checkHasTypeOps (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (e targetTy : KExpr) :
    Except ErrorKind (Prod Bool ArenaKernelState) :=
  match ops.infer st G e with
  | .error _ => .ok (false, st)
  | .ok (eTy, st1) =>
    if eTy == targetTy then .ok (true, st1)
    else
      match ops.defEq st1 G eTy targetTy with
      | .error _ => .ok (false, st1)
      | .ok (false, st2) => .ok (false, st2)
      | .ok (true, st2) =>
        match ensureSortOps ops st2 G targetTy with
        | .error _ => .ok (false, st2)
        | .ok (_, st3) => .ok (true, st3)

theorem checkHasTypeOps_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e targetTy : KExpr} {b : Bool}
    (hInv : KernelStateInv st) (hOk : checkHasTypeOps ops st G e targetTy = .ok (b, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> WellTyped st'.env G e targetTy) := by
  unfold checkHasTypeOps at hOk
  cases hi : ops.infer st G e with
  | error _ =>
    rw [hi] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  | ok p1 =>
    rw [hi] at hOk; cases p1 with | mk eTy st1 =>
    have (.intro hI1 (.intro hE1 hWT1)) := hOps.inferOk st G e eTy st1 hInv hi
    by_cases heq : eTy == targetTy
    . simp only [heq, reduceIte] at hOk
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      rw [beq_iff_eq.mp heq] at hWT1
      exact .intro hI1 (.intro hE1 (fun _ => hWT1))
    . simp only [heq, Bool.false_eq_true, reduceIte] at hOk
      cases hd : ops.defEq st1 G eTy targetTy with
      | error _ =>
        rw [hd] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hI1 (.intro hE1 (fun h => by cases h))
      | ok p2 =>
        rw [hd] at hOk; cases p2 with | mk ok2 st2 =>
        have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 G eTy targetTy ok2 st2 hI1 hd
        cases ok2 with
        | false =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
        | true =>
          dsimp only at hOk
          cases hsrt : ensureSortOps ops st2 G targetTy with
          | error _ =>
            rw [hsrt] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
          | ok p3 =>
            rw [hsrt] at hOk; cases p3 with | mk u st3 =>
            injection hOk with hp; injection hp with hb hs; subst hb; subst hs
            have (.intro hI3 (.intro hE3 hSrt3)) := ensureSortOps_sound hOps hI2 hsrt
            exact .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3)
              (fun _ => WellTyped.conv (wellTyped_mono (env_extends_trans hE2 hE3) hWT1)
                (defEq_mono hE3 (hDE2 rfl)) hSrt3))

/-! ### Quot.lift, Nat, and Proj Reductions -/

/-- Check list of `DefEq` pairs (used for `Quot.lift` and `iota` matching). -/
def checkDefEqPairs (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) :
    List (Prod KExpr KExpr) -> Except ErrorKind (Prod Bool ArenaKernelState)
  | [] => .ok (true, st)
  | (a, b) :: rest =>
    if a == b then checkDefEqPairs ops st G rest
    else match ops.defEq st G a b with
    | .error err => .error err
    | .ok (false, st1) => .ok (false, st1)
    | .ok (true, st1) => checkDefEqPairs ops st1 G rest

theorem checkDefEqPairs_sound {ops : KernelOps} (hOps : OpsSound ops) (G : KCtx) :
    forall pairs st b st', KernelStateInv st -> checkDefEqPairs ops st G pairs = .ok (b, st') ->
      KernelStateInv st' /\ EnvExtends st.env st'.env /\
      (b = true -> forall p, Membership.mem pairs p -> DefEq st'.env G p.1 p.2)
  | [], st, b, st', hInv, hOk => by
    unfold checkDefEqPairs at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun _ _ hm => by cases hm))
  | (a, c) :: rest, st, b, st', hInv, hOk => by
    unfold checkDefEqPairs at hOk
    by_cases heq : a == c
    . simp only [heq, reduceIte] at hOk
      have (.intro hI1 (.intro hE1 hR)) := checkDefEqPairs_sound hOps G rest st b st' hInv hOk
      refine .intro hI1 (.intro hE1 (fun hb p hm => ?_))
      cases hm with
      | head => rw [beq_iff_eq.mp heq]; exact DefEq.refl
      | tail _ ht => exact hR hb p ht
    . simp only [heq, Bool.false_eq_true, reduceIte] at hOk
      cases hd : ops.defEq st G a c with
      | error err => rw [hd] at hOk; cases hOk
      | ok p1 =>
        rw [hd] at hOk; cases p1 with | mk ok1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G a c ok1 st1 hInv hd
        cases ok1 with
        | false =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hI1 (.intro hE1 (fun h => by cases h))
        | true =>
          have (.intro hI2 (.intro hE2 hR)) := checkDefEqPairs_sound hOps G rest st1 b st' hI1 hOk
          refine .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun hb p hm => ?_))
          cases hm with
          | head => exact defEq_mono hE2 (hDE1 rfl)
          | tail _ ht => exact hR hb p ht

/-- Check all typing obligations, carrying successful effects into the result. -/
def checkTypedPairs (ops : KernelOps) (G : KCtx) :
    List (KExpr × KExpr) → ArenaKernelState → Except ErrorKind (Bool × ArenaKernelState)
  | [], st => .ok (true, st)
  | (e, ty) :: rest, st =>
    match checkHasTypeOps ops st G e ty with
    | .error err => .error err
    | .ok (false, st1) => .ok (false, st1)
    | .ok (true, st1) => checkTypedPairs ops G rest st1

theorem checkTypedPairs_sound {ops : KernelOps} (hOps : OpsSound ops) (G : KCtx) :
    forall pairs st b st', KernelStateInv st → checkTypedPairs ops G pairs st = .ok (b, st') →
      KernelStateInv st' ∧ EnvExtends st.env st'.env ∧
      (b = true → forall p, p ∈ pairs → WellTyped st'.env G p.1 p.2)
  | [], st, b, st', hInv, hOk => by
    unfold checkTypedPairs at hOk; cases hOk
    exact ⟨hInv, env_extends_refl _, fun _ _ hm => by cases hm⟩
  | (e, ty) :: rest, st, b, st', hInv, hOk => by
    unfold checkTypedPairs at hOk
    cases ht : checkHasTypeOps ops st G e ty with
    | error err => rw [ht] at hOk; cases hOk
    | ok pair =>
      rw [ht] at hOk
      obtain ⟨ok1, st1⟩ := pair
      obtain ⟨hI, hE, hT⟩ := checkHasTypeOps_sound hOps hInv ht
      cases ok1 with
      | false =>
        cases hOk
        exact ⟨hI, hE, fun h => by cases h⟩
      | true =>
        obtain ⟨hI', hE', hr⟩ := checkTypedPairs_sound hOps G rest st1 b st' hI hOk
        refine ⟨hI', env_extends_trans hE hE', fun h p hp => ?_⟩
        cases hp with
        | head => exact wellTyped_mono hE' (hT rfl)
        | tail _ ht' => exact hr h p ht'

def quotChecks (u v : KLevel) (A r B f h a : KExpr) : List (KExpr × KExpr) :=
  [(a, A), (A, .sort u), (r, quotRelType A), (B, .sort v),
    (f, .forallE .anon .default A (B.lift 1 0)), (h, quotCompatType v A r B f)]

private theorem checkedQuotLift {E : KEnv} {G : KCtx} {u v : KLevel} {A r B f h a : KExpr}
    (hQ : E.hasQuot = true) (he : HasIndDecl E eqName)
    (ht : forall p, p ∈ quotChecks u v A r B f h a → WellTyped E G p.1 p.2) :
    DefEq E G (KExpr.mkApps (.const quotLiftName [u, v])
      [A, r, B, f, h, KExpr.mkApps (.const quotMkName [u]) [A, r, a]]) (.app f a) := by
  refine DefEq.quotLift hQ (ht (a, A) ?_) he (ht (A, .sort u) ?_)
    (ht (r, quotRelType A) ?_) (ht (B, .sort v) ?_)
    (ht (f, .forallE .anon .default A (B.lift 1 0)) ?_)
    (ht (h, quotCompatType v A r B f) ?_) <;> simp [quotChecks]

/-- Attempt `Quot.lift A r B f h (Quot.mk A r a) === f a` reduction. -/
def tryReduceQuotLift (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (us : List KLevel) (args : List KExpr) :
    Except ErrorKind (Prod (Option KExpr) ArenaKernelState) :=
  match us, args with
  | [u, v], A :: r :: B :: f :: h :: major :: rest =>
    if !(st.env.hasQuot && hasIndDeclBool st eqName) then .ok (none, st)
    else match ops.whnf true st G major with
    | .error err => .error err
    | .ok (majorW, st1) =>
      let (mh, margs) := splitAppSpine majorW
      match mh, margs with
      | .const mn [u'], [A', r', a] =>
        if mn == quotMkName && levelEquiv u' u then
          match checkDefEqPairs ops st1 G [(A', A), (r', r)] with
          | .error err => .error err
          | .ok (false, st2) => .ok (none, st2)
          | .ok (true, st2) =>
            match checkTypedPairs ops G (quotChecks u v A r B f h a) st2 with
            | .error err => .error err
            | .ok (false, st3) => .ok (none, st3)
            | .ok (true, st3) => .ok (some (KExpr.mkApps (.app f a) rest), st3)
        else .ok (none, st1)
      | _, _ => .ok (none, st1)
  | _, _ => .ok (none, st)

theorem tryReduceQuotLift_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {us : List KLevel} {args : List KExpr} {res : Option KExpr}
    (hInv : KernelStateInv st) (hOk : tryReduceQuotLift ops st G us args = .ok (res, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\
    (forall w, res = some w -> DefEq st'.env G (KExpr.mkApps (.const quotLiftName us) args) w) := by
  unfold tryReduceQuotLift at hOk
  match us, args with
  | [u, v], A :: r :: B :: f :: h :: major :: rest =>
    dsimp only at hOk
    by_cases hQ : (st.env.hasQuot && hasIndDeclBool st eqName) = true
    . simp only [hQ, Bool.not_true, Bool.false_eq_true, reduceIte] at hOk
      simp only [Bool.and_eq_true] at hQ
      obtain ⟨hQuot, hEq⟩ := hQ
      cases hw : ops.whnf true st G major with
      | error err => rw [hw] at hOk; cases hOk
      | ok p1 =>
        rw [hw] at hOk; dsimp only at hOk; cases p1 with | mk majorW st1 =>
        have (.intro hI1 (.intro hE1 hDEm)) := hOps.whnfOk true st G major majorW st1 hInv hw
        have hSp := mkApps_splitAppSpine majorW
        cases hSplit : splitAppSpine majorW with | mk mh margs =>
        rw [hSplit] at hOk hSp
        match mh, margs with
        | .const mn [u'], [A', r', a] =>
          dsimp only at hOk
          by_cases hCond : (mn == quotMkName && levelEquiv u' u) = true
          . simp only [hCond, reduceIte] at hOk
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            have hmn := hCond.1; subst hmn
            cases hp : checkDefEqPairs ops st1 G [(A', A), (r', r)] with
            | error err => rw [hp] at hOk; cases hOk
            | ok p2 =>
              rw [hp] at hOk; cases p2 with | mk ok2 st2 =>
              have (.intro hI2 (.intro hE2 hPairs)) := checkDefEqPairs_sound hOps G _ st1 ok2 st2 hI1 hp
              cases ok2 with
              | false =>
                injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
                exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun _ h => by cases h))
              | true =>
                dsimp only at hOk
                cases ht : checkTypedPairs ops G (quotChecks u v A r B f h a) st2 with
                | error err => rw [ht] at hOk; cases hOk
                | ok p3 =>
                  rw [ht] at hOk; cases p3 with | mk ok3 st3 =>
                  have (.intro hI3 (.intro hE3 hWT)) := checkTypedPairs_sound hOps G _ _ _ _ hI2 ht
                  cases ok3 with
                  | false =>
                    injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
                    exact .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3)
                      (fun _ h => by cases h))
                  | true =>
                    injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
                    have hExt13 := env_extends_trans hE1 (env_extends_trans hE2 hE3)
                    refine .intro hI3 (.intro hExt13 (fun w hwEq => ?_))
                    injection hwEq with hwEq'; subst hwEq'
                    have hA : DefEq st3.env G A' A := defEq_mono hE3 (hPairs rfl (A', A) (List.Mem.head _))
                    have hR : DefEq st3.env G r' r := defEq_mono hE3 (hPairs rfl (r', r) (List.Mem.tail _ (List.Mem.head _)))
                    have hC : DefEq st3.env G (.const quotMkName [u']) (.const quotMkName [u]) :=
                      DefEq.constCongr rfl (fun i hi => by
                        cases i with | zero => exact levelEquiv_sound hCond.2 | succ _ => simp at hi)
                    have hMk : DefEq st3.env G majorW (KExpr.mkApps (.const quotMkName [u]) [A, r, a]) := by
                      rw [<- hSp]; exact DefEq.appCongr (DefEq.appCongr (DefEq.appCongr hC hA) hR) DefEq.refl
                    have hMajor : DefEq st3.env G major (KExpr.mkApps (.const quotMkName [u]) [A, r, a]) :=
                      DefEq.trans (defEq_mono (env_extends_trans hE2 hE3) hDEm) hMk
                    have hHead : DefEq st3.env G
                        (KExpr.mkApps (.const quotLiftName [u, v]) [A, r, B, f, h, major]) (.app f a) :=
                      DefEq.trans (DefEq.appCongr DefEq.refl hMajor)
                        (checkedQuotLift (hExt13.2.2.2.2 hQuot)
                          (hasIndDecl_mono hExt13 (hasIndDeclBool_sound hInv hEq)) (hWT rfl))
                    exact defEq_mkApps_head hHead rest
          . simp only [hCond, Bool.false_eq_true, reduceIte] at hOk
            injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
            exact .intro hI1 (.intro hE1 (fun _ h => by cases h))
        | .bvar _, _ | .sort _, _ | .app _ _, _ | .lam _ _ _ _, _ | .forallE _ _ _ _, _
        | .letE _ _ _ _ _, _ | .litNat _, _ | .litStr _, _ | .proj _ _ _, _
        | .const _ [], _ | .const _ (_ :: _ :: _), _ | .const _ [_], []
        | .const _ [_], [_] | .const _ [_], [_, _] | .const _ [_], _ :: _ :: _ :: _ :: _ =>
          dsimp only at hOk; injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
          exact .intro hI1 (.intro hE1 (fun _ h => by cases h))
    . have hQf : (st.env.hasQuot && hasIndDeclBool st eqName) = false := Bool.eq_false_iff.mpr hQ
      simp only [hQf, Bool.not_false, reduceIte] at hOk
      injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun _ h => by cases h))
  | [], _ | [_], _ | _ :: _ :: _ :: _, _
  | [_, _], [] | [_, _], [_] | [_, _], [_, _] | [_, _], [_, _, _]
  | [_, _], [_, _, _, _] | [_, _], [_, _, _, _, _] =>
    injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun _ h => by cases h))

/-- Reduce a `Nat` expression to a literal `Nat` via WHNF (handling `Nat.zero` and `litNat`). -/
def whnfToNatLit (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (Prod (Option Nat) ArenaKernelState) :=
  match ops.whnf true st G e with
  | .error err => .error err
  | .ok (.litNat k, st1) => .ok (some k, st1)
  | .ok (.const n [], st1) =>
    if n == natZeroName && hasNatIndBool st1 then .ok (some 0, st1) else .ok (none, st1)
  | .ok (_, st1) => .ok (none, st1)

theorem whnfToNatLit_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e : KExpr} {res : Option Nat}
    (hInv : KernelStateInv st) (hOk : whnfToNatLit ops st G e = .ok (res, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\
    (forall k, res = some k -> DefEq st'.env G e (.litNat k)) := by
  unfold whnfToNatLit at hOk
  cases hw : ops.whnf true st G e with
  | error err => rw [hw] at hOk; cases hOk
  | ok p1 =>
    rw [hw] at hOk; cases p1 with | mk w st1 =>
    have (.intro hI1 (.intro hE1 hDE1)) := hOps.whnfOk true st G e w st1 hInv hw
    cases w with
    | litNat k =>
      injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
      exact .intro hI1 (.intro hE1 (fun _ hk => by injection hk with hk'; subst hk'; exact hDE1))
    | const n us =>
      cases us with
      | nil =>
        dsimp only at hOk
        by_cases hc : (n == natZeroName && hasNatIndBool st1) = true
        . simp only [hc, reduceIte] at hOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
          have hn := hc.1; subst hn
          exact .intro hI1 (.intro hE1 (fun _ hk => by
            injection hk with hk'; subst hk'
            exact DefEq.trans hDE1 (DefEq.natZero (hasNatIndBool_sound hI1 hc.2))))
        . simp only [hc, Bool.false_eq_true, reduceIte] at hOk
          injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
          exact .intro hI1 (.intro hE1 (fun _ hk => by cases hk))
      | cons _ _ =>
        injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
        exact .intro hI1 (.intro hE1 (fun _ hk => by cases hk))
    | _ =>
      injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
      exact .intro hI1 (.intro hE1 (fun _ hk => by cases hk))

/-- Attempt binary `Nat` kernel primitive reduction (`Nat.add`, ..., `Nat.ble`). -/
def tryReduceNatBinOp (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (op : KName) (a b : KExpr) : Except ErrorKind (Prod (Option KExpr) ArenaKernelState) :=
  if !isNatBinOpName op || !hasNatIndBool st then .ok (none, st)
  else match whnfToNatLit ops st G a with
  | .error err => .error err
  | .ok (none, st1) => .ok (none, st1)
  | .ok (some na, st1) =>
    match whnfToNatLit ops st1 G b with
    | .error err => .error err
    | .ok (none, st2) => .ok (none, st2)
    | .ok (some nb, st2) =>
      match evalNatBinOp op na nb with
      | none => .ok (none, st2)
      | some res =>
        match ensureNatPrim st2 with
        | .error err => .error err
        | .ok st3 => .ok (some res, st3)

theorem tryReduceNatBinOp_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {op : KName} {a b : KExpr} {res : Option KExpr}
    (hInv : KernelStateInv st) (hOk : tryReduceNatBinOp ops st G op a b = .ok (res, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\
    (forall w, res = some w -> DefEq st'.env G (.app (.app (.const op []) a) b) w) := by
  unfold tryReduceNatBinOp at hOk
  by_cases hPre : (!isNatBinOpName op || !hasNatIndBool st) = true
  . simp only [hPre, reduceIte] at hOk
    injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun _ h => by cases h))
  . simp only [hPre, Bool.false_eq_true, reduceIte] at hOk
    have hNat : HasNatInd st.env := by
      have hnb : hasNatIndBool st = true := by
        cases h1 : hasNatIndBool st <;> simp [h1] at hPre; rfl
      exact hasNatIndBool_sound hInv hnb
    cases ha : whnfToNatLit ops st G a with
    | error err => rw [ha] at hOk; cases hOk
    | ok p1 =>
      rw [ha] at hOk; cases p1 with | mk oa st1 =>
      have (.intro hI1 (.intro hE1 hDEa)) := whnfToNatLit_sound hOps hInv ha
      cases oa with
      | none =>
        injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
        exact .intro hI1 (.intro hE1 (fun _ h => by cases h))
      | some na =>
        dsimp only at hOk
        cases hb : whnfToNatLit ops st1 G b with
        | error err => rw [hb] at hOk; cases hOk
        | ok p2 =>
          rw [hb] at hOk; cases p2 with | mk ob st2 =>
          have (.intro hI2 (.intro hE2 hDEb)) := whnfToNatLit_sound hOps hI1 hb
          cases ob with
          | none =>
            injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun _ h => by cases h))
          | some nb =>
            dsimp only at hOk
            cases hev : evalNatBinOp op na nb with
            | none =>
              rw [hev] at hOk; injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
              exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun _ h => by cases h))
            | some out =>
              rw [hev] at hOk; dsimp only at hOk
              cases hp : ensureNatPrim st2 with
              | error err => rw [hp] at hOk; cases hOk
              | ok st3 =>
                rw [hp] at hOk; injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
                have (.intro hI3 (.intro hE3 hAx)) := ensureNatPrim_inv hI2 hp
                have hExt13 := env_extends_trans (env_extends_trans hE1 hE2) hE3
                refine .intro hI3 (.intro hExt13 (fun w hw => ?_))
                injection hw with hw'; subst hw'
                have hA3 := defEq_mono (env_extends_trans hE2 hE3) (hDEa na rfl)
                have hB3 := defEq_mono hE3 (hDEb nb rfl)
                exact DefEq.trans (DefEq.appCongr (DefEq.appCongr DefEq.refl hA3) hB3)
                  (DefEq.natBinOp hAx (hasNatInd_mono hExt13 hNat) hev)

/-- Find matching `KProjRule` in `rules` with proof of membership. -/
def findProjRule (tn : KName) (idx : Nat) : List KProjRule -> Option KProjRule
  | [] => none
  | p :: ps => if p.typeName == tn && p.fieldIdx == idx then some p else findProjRule tn idx ps

theorem findProjRule_mem {tn : KName} {idx : Nat} :
    forall {rules : List KProjRule} {p : KProjRule},
      findProjRule tn idx rules = some p ->
      Membership.mem rules p /\ p.typeName = tn /\ p.fieldIdx = idx
  | [], _, h => by cases h
  | r :: rs, p, h => by
    unfold findProjRule at h
    by_cases hc : (r.typeName == tn && r.fieldIdx == idx) = true
    . simp only [hc, reduceIte] at h; injection h with heq; subst heq
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact .intro (List.Mem.head _) hc
    . simp only [hc, Bool.false_eq_true, reduceIte] at h
      have (.intro hm hp) := findProjRule_mem h
      exact .intro (List.Mem.tail _ hm) hp

/-- Check the complete substitution only after matching a rule. The
obligations mention the arguments and their domains, never the redex.
Use the same infer and conversion caches as the surrounding computation. -/
def guardRuleResult (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (lp : List KName) (us : List KLevel) (args : List KExpr) (tys : KCtx) (result : KExpr) :
    Except ErrorKind (Option KExpr × ArenaKernelState) :=
  if args.length != tys.length then .ok (none, st)
  else match checkTypedPairs ops G (ruleArgChecks lp us args tys) st with
  | .error err => .error err
  | .ok (false, st1) => .ok (none, st1)
  | .ok (true, st1) => .ok (some result, st1)

theorem guardRuleResult_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {lp : List KName} {us : List KLevel}
    {args : List KExpr} {tys : KCtx} {result : KExpr} {res : Option KExpr}
    (hInv : KernelStateInv st)
    (hOk : guardRuleResult ops st G lp us args tys result = .ok (res, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧
    (∀ w, res = some w → w = result ∧ args.length = tys.length ∧
      ∀ q, q ∈ ruleArgChecks lp us args tys → WellTyped st'.env G q.1 q.2) := by
  unfold guardRuleResult at hOk
  split at hOk
  · cases hOk
    exact ⟨hInv, env_extends_refl _, fun _ h => by cases h⟩
  · rename_i hLen
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hLen
    cases ht : checkTypedPairs ops G (ruleArgChecks lp us args tys) st with
    | error _ => rw [ht] at hOk; cases hOk
    | ok pair =>
      obtain ⟨ok, st1⟩ := pair
      rw [ht] at hOk
      obtain ⟨hI, hE, hT⟩ := checkTypedPairs_sound hOps G _ _ _ _ hInv ht
      cases ok <;> cases hOk
      · exact ⟨hI, hE, fun _ h => by cases h⟩
      · exact ⟨hI, hE, fun _ h => ⟨(Option.some.inj h).symm, hLen, hT rfl⟩⟩

/-- Attempt `Proj` reduction on a structure constructor application. -/
def tryReduceProj (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (tn : KName) (idx : Nat) (s : KExpr) :
    Except ErrorKind (Prod (Option KExpr) ArenaKernelState) :=
  match findProjRule tn idx st.env.projRules with
  | none => .ok (none, st)
  | some p =>
    match ops.whnf true st G s with
    | .error err => .error err
    | .ok (sW, st1) =>
      let (sh, sargs) := splitAppSpine sW
      match sh with
      | .const cname us =>
        if cname == p.ctorName && us.length == p.lparams.length &&
            sargs.length == p.numParams + p.numFields then
          match (sargs.drop p.numParams)[p.fieldIdx]? with
          | some val => guardRuleResult ops st1 G p.lparams us sargs p.argTys val
          | none => .ok (none, st1)
        else .ok (none, st1)
      | _ => .ok (none, st1)

theorem tryReduceProj_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {tn : KName} {idx : Nat} {s : KExpr} {res : Option KExpr}
    (hInv : KernelStateInv st) (hOk : tryReduceProj ops st G tn idx s = .ok (res, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\
    (forall w, res = some w -> DefEq st'.env G (.proj tn idx s) w) := by
  unfold tryReduceProj at hOk
  cases hf : findProjRule tn idx st.env.projRules with
  | none =>
    rw [hf] at hOk; injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun _ h => by cases h))
  | some p =>
    rw [hf] at hOk
    have (.intro hpMem (.intro hpt hpi)) := findProjRule_mem hf
    cases hw : ops.whnf true st G s with
    | error err => rw [hw] at hOk; cases hOk
    | ok p1 =>
      rw [hw] at hOk; dsimp only at hOk; cases p1 with | mk sW st1 =>
      have (.intro hI1 (.intro hE1 hDEs)) := hOps.whnfOk true st G s sW st1 hInv hw
      have hSp := mkApps_splitAppSpine sW
      cases hSplit : splitAppSpine sW with | mk sh sargs =>
      rw [hSplit] at hOk hSp; dsimp only at hOk hSp
      cases sh with
      | const cname us =>
        dsimp only at hOk
        by_cases hc : (cname == p.ctorName && us.length == p.lparams.length &&
            sargs.length == p.numParams + p.numFields) = true
        . simp only [hc, reduceIte] at hOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          cases hv : (sargs.drop p.numParams)[p.fieldIdx]? with
          | none =>
            rw [hv] at hOk; injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
            exact .intro hI1 (.intro hE1 (fun _ h => by cases h))
          | some val =>
            rw [hv] at hOk
            obtain ⟨hI2, hE2, hGuard⟩ := guardRuleResult_sound hOps hI1 hOk
            have hE := env_extends_trans hE1 hE2
            refine ⟨hI2, hE, fun w hwEq => ?_⟩
            obtain ⟨hw, hLen, hT⟩ := hGuard w hwEq
            subst w
            have hTakeDrop := List.take_append_drop p.numParams sargs
            have hRed : DefEq st'.env G (.proj p.typeName p.fieldIdx sW) val := by
              rw [← hSp, ← hTakeDrop, hc.1.1]
              exact DefEq.projReduce (hE.2.2.1 p hpMem) hc.1.2
                (by simp [List.length_take]; omega)
                (by simp [List.length_drop]; omega) hv
                (by rw [hTakeDrop]; exact hLen) (by rw [hTakeDrop]; exact hT)
            rw [← hpt, ← hpi]
            exact DefEq.trans (DefEq.projCongr (defEq_mono hE2 hDEs)) hRed
        . simp only [hc, Bool.false_eq_true, reduceIte] at hOk
          injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
          exact .intro hI1 (.intro hE1 (fun _ h => by cases h))
      | _ =>
        dsimp only at hOk; injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
        exact .intro hI1 (.intro hE1 (fun _ h => by cases h))

end LambKernel.Kernel
