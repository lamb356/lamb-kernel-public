import LambKernel.Calculus.UniverseTower

/-! Interpret expressions in the set hierarchy, prove semantic soundness,
and extend models over declarations. The local obligation for inductive
blocks is explicit in `SupportsInductives`. -/
namespace LambKernel.Calculus
noncomputable section

/-- Interpretation of constants and structure projections inside `T`. -/
structure ModelEnv (T : UniverseTowerBase) where
  constVal : KName -> List Nat -> Val T
  projVal : KName -> Nat -> Val T -> Val T

/-- Update a single constant interpretation in `ModelEnv`. -/
def ModelEnv.setConst {T : UniverseTowerBase} (rho : ModelEnv T)
    (name : KName) (fn : List Nat -> Val T) : ModelEnv T :=
  { rho with constVal := fun n us => if n == name then fn us else rho.constVal n us }

/-- Left-associated semantic application in `T`. -/
def mkAppsVal (T : UniverseTowerBase) (f : Val T) : List (Val T) -> Val T
  | [] => f
  | a :: as => mkAppsVal T (T.app f a) as

/-- Semantic interpretation of `KExpr` in `T` under `(rho, lv, vals)`. -/
def evalExpr (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) : List (Val T) -> KExpr -> Val T
  | vals, .bvar i => vals.getD i T.star
  | _, .sort u => T.univ (u.eval lv)
  | _, .const n us => rho.constVal n (us.map (KLevel.eval lv))
  | vals, .app f a => T.app (evalExpr T rho lv vals f) (evalExpr T rho lv vals a)
  | vals, .lam _ _ ty body =>
    T.lam (evalExpr T rho lv vals ty) (fun x => evalExpr T rho lv (x :: vals) body)
  | vals, .forallE _ _ ty body =>
    T.pi (evalExpr T rho lv vals ty) (fun x => evalExpr T rho lv (x :: vals) body)
  | vals, .letE _ _ _ val body =>
    evalExpr T rho lv (evalExpr T rho lv vals val :: vals) body
  | _, .litNat k => T.natVal k
  | _, .litStr s => T.strVal s
  | vals, .proj tn i s => rho.projVal tn i (evalExpr T rho lv vals s)

/-! ### Evaluation Structural Lemmas -/

theorem evalExpr_mkApps (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (vals : List (Val T)) :
    forall (f : KExpr) (args : List KExpr),
      evalExpr T rho lv vals (KExpr.mkApps f args) =
      mkAppsVal T (evalExpr T rho lv vals f) (args.map (evalExpr T rho lv vals))
  | _, [] => rfl
  | f, a :: as => evalExpr_mkApps T rho lv vals (.app f a) as

private theorem lift_lift (e : KExpr) :
    forall (a b c : Nat), (e.lift a c).lift b c = e.lift (a + b) c := by
  induction e with
  | bvar k =>
    intro a b c
    by_cases hk : k < c
    . simp only [KExpr.lift, hk, reduceIte]
    . have hge : Not  (k + a < c) := by omega
      simp only [KExpr.lift, hk, hge, reduceIte, Nat.add_assoc]
  | sort _ | const _ _ | litNat _ | litStr _ => intros; rfl
  | app _ _ ihf ihx | lam _ _ _ _ ihf ihx | forallE _ _ _ _ ihf ihx =>
    intro a b c; simp only [KExpr.lift, ihf, ihx]
  | letE _ _ _ _ _ ihty ihvl ihbd => intro a b c; simp only [KExpr.lift, ihty, ihvl, ihbd]
  | proj _ _ _ ihs => intro a b c; simp only [KExpr.lift, ihs]

private theorem list_getD_append_ins {Alpha : Type} (d : Alpha) (l1 lins l2 : List Alpha) (i : Nat) :
    (l1 ++ lins ++ l2).getD (if i < l1.length then i else i + lins.length) d =
    (l1 ++ l2).getD i d := by
  induction l1 generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.not_lt_zero, reduceIte, List.nil_append,
      List.getD_eq_getElem?_getD]
    have h1 : (lins ++ l2)[i + lins.length]? = l2[i]? := by
      rw [List.getElem?_append_right (by omega)]; simp
    rw [h1]
  | cons _ _ ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff, List.cons_append]
      split
      . rename_i hlt; have h := ih k; simp only [hlt, reduceIte] at h; exact h
      . rename_i hge; have h := ih k; simp only [hge, reduceIte] at h
        rw [Nat.succ_add]; exact h

theorem evalExpr_lift (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (e : KExpr) :
    forall (vals1 valsins vals2 : List (Val T)),
      evalExpr T rho lv (vals1 ++ valsins ++ vals2) (e.lift valsins.length vals1.length) =
      evalExpr T rho lv (vals1 ++ vals2) e := by
  induction e with
  | bvar i =>
    intro vals1 valsins vals2; unfold KExpr.lift
    have h := list_getD_append_ins T.star vals1 valsins vals2 i
    split <;> rename_i hlt <;> simp only [hlt, reduceIte] at h <;> exact h
  | sort _ | const _ _ | litNat _ | litStr _ => intros; rfl
  | app _ _ ihf iha =>
    intro vals1 valsins vals2; simp only [KExpr.lift, evalExpr, ihf vals1 valsins vals2, iha vals1 valsins vals2]
  | lam _ _ _ _ ihty ihb | forallE _ _ _ _ ihty ihb =>
    intro vals1 valsins vals2; simp only [KExpr.lift, evalExpr, ihty vals1 valsins vals2]
    congr 1; funext x; exact ihb (x :: vals1) valsins vals2
  | letE _ _ _ val _ _ ihv ihb =>
    intro vals1 valsins vals2; simp only [KExpr.lift, evalExpr, ihv vals1 valsins vals2]
    exact ihb (evalExpr T rho lv (vals1 ++ vals2) val :: vals1) valsins vals2
  | proj _ _ _ ihs => intro vals1 valsins vals2; simp only [KExpr.lift, evalExpr, ihs vals1 valsins vals2]

private theorem list_getD_subst_bvar {Alpha : Type} (d v : Alpha) (vals1 vals2 : List Alpha) (i : Nat) :
    (if i < vals1.length then (vals1 ++ vals2).getD i d
     else if i == vals1.length then v
     else (vals1 ++ vals2).getD (i - 1) d) =
    (vals1 ++ v :: vals2).getD i d := by
  induction vals1 generalizing i with
  | nil => cases i <;> simp
  | cons _ xs ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff, List.cons_append]
      by_cases hlt : k < xs.length
      . have h := ih k; simp only [hlt, reduceIte] at h |-; exact h
      . have h := ih k; simp only [hlt, reduceIte] at h |-
        by_cases heq : k = xs.length
        . subst heq; simp
        . have hne1 : (k + 1 == xs.length + 1) = false := beq_false_of_ne (by omega)
          have hne2 : (k == xs.length) = false := beq_false_of_ne heq
          simp only [hne1, hne2, Bool.false_eq_true, reduceIte] at h |-
          cases k with | zero => omega | succ _ => exact h

theorem evalExpr_subst (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (arg : KExpr) (e : KExpr) :
    forall (vals1 vals2 : List (Val T)),
      evalExpr T rho lv (vals1 ++ vals2) (e.subst vals1.length arg) =
      evalExpr T rho lv (vals1 ++ evalExpr T rho lv vals2 arg :: vals2) e := by
  induction e with
  | bvar i =>
    intro vals1 vals2; unfold KExpr.subst
    have h := list_getD_subst_bvar T.star (evalExpr T rho lv vals2 arg) vals1 vals2 i
    split <;> rename_i hlt
    . simp only [hlt, reduceIte] at h; exact h
    . split <;> rename_i heq
      . simp only [hlt, heq, reduceIte] at h
        have hLift := evalExpr_lift T rho lv arg [] vals1 vals2
        simp only [List.nil_append, List.length_nil] at hLift; rw [hLift]; exact h
      . simp only [hlt, heq, reduceIte] at h; exact h
  | sort _ | const _ _ | litNat _ | litStr _ => intros; rfl
  | app _ _ ihf iha => intro vals1 vals2; simp only [KExpr.subst, evalExpr, ihf vals1 vals2, iha vals1 vals2]
  | lam _ _ _ _ ihty ihb | forallE _ _ _ _ ihty ihb =>
    intro vals1 vals2; simp only [KExpr.subst, evalExpr, ihty vals1 vals2]; congr 1; funext x; exact ihb (x :: vals1) vals2
  | letE _ _ _ val _ _ ihv ihb =>
    intro vals1 vals2; simp only [KExpr.subst, evalExpr, ihv vals1 vals2]
    exact ihb (evalExpr T rho lv (vals1 ++ evalExpr T rho lv vals2 arg :: vals2) val :: vals1) vals2
  | proj _ _ _ ihs => intro vals1 vals2; simp only [KExpr.subst, evalExpr, ihs vals1 vals2]

theorem evalExpr_subst0 (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (vals : List (Val T)) (arg e : KExpr) :
    evalExpr T rho lv vals (e.subst 0 arg) = evalExpr T rho lv (evalExpr T rho lv vals arg :: vals) e :=
  evalExpr_subst T rho lv arg e [] vals

private theorem list_getD_substMany {A : Type} (d : A) (g1 vs g2 : List A) (i : Nat) :
    (if i < g1.length then (g1 ++ g2).getD i d
     else if i - g1.length < vs.length then vs.getD (i - g1.length) d
     else (g1 ++ g2).getD (i - vs.length) d) =
    (g1 ++ vs ++ g2).getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases h1 : i < g1.length
  . simp only [h1, reduceIte]
    rw [List.getElem?_append_left h1, List.getElem?_append_left h1]
  . simp only [h1, reduceIte]
    have hR1 : (g1 ++ (vs ++ g2))[i]? = (vs ++ g2)[i - g1.length]? :=
      List.getElem?_append_right (by omega)
    rw [hR1]
    by_cases h2 : i - g1.length < vs.length
    . simp only [h2, reduceIte]; rw [List.getElem?_append_left h2]
    . simp only [h2, reduceIte]
      have hR2 : (vs ++ g2)[i - g1.length]? = g2[i - g1.length - vs.length]? :=
        List.getElem?_append_right (by omega)
      have hL1 : (g1 ++ g2)[i - vs.length]? = g2[i - vs.length - g1.length]? :=
        List.getElem?_append_right (by omega)
      rw [hR2, hL1]
      have heq : i - vs.length - g1.length = i - g1.length - vs.length := by omega
      rw [heq]

private theorem map_getD_eq {Alpha Beta : Type} (f : Alpha -> Beta) (da : Alpha) (db : Beta)
    (xs : List Alpha) (k : Nat) (hk : k < xs.length) :
    (xs.map f).getD k db = f (xs.getD k da) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : xs[k]? with
  | none => have := List.getElem?_eq_none_iff.mp h; omega
  | some _ => simp

theorem evalExpr_substMany (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (args : List KExpr) (e : KExpr) :
    forall (vals1 vals2 : List (Val T)),
      evalExpr T rho lv (vals1 ++ vals2) (e.substMany vals1.length args) =
      evalExpr T rho lv (vals1 ++ args.map (evalExpr T rho lv vals2) ++ vals2) e := by
  induction e with
  | bvar i =>
    intro vals1 vals2; unfold KExpr.substMany
    have hEq := list_getD_substMany T.star vals1 (args.map (evalExpr T rho lv vals2)) vals2 i
    simp only [List.length_map] at hEq
    split <;> rename_i h1
    . simp only [h1, reduceIte] at hEq; exact hEq
    . split <;> rename_i h2
      . simp only [h1, h2, reduceIte] at hEq
        have hLift := evalExpr_lift T rho lv (args.getD (i - vals1.length) (.bvar 0)) [] vals1 vals2
        simp only [List.nil_append, List.length_nil] at hLift
        rw [hLift, <- map_getD_eq (evalExpr T rho lv vals2) (.bvar 0) T.star args (i - vals1.length) h2]
        exact hEq
      . simp only [h1, h2, reduceIte] at hEq; exact hEq
  | sort _ | const _ _ | litNat _ | litStr _ => intros; rfl
  | app _ _ ihf iha => intro vals1 vals2; simp only [KExpr.substMany, evalExpr, ihf vals1 vals2, iha vals1 vals2]
  | lam _ _ _ _ ihty ihb | forallE _ _ _ _ ihty ihb =>
    intro vals1 vals2; simp only [KExpr.substMany, evalExpr, ihty vals1 vals2]
    congr 1; funext x; exact ihb (x :: vals1) vals2
  | letE _ _ _ val _ _ ihv ihb =>
    intro vals1 vals2; simp only [KExpr.substMany, evalExpr, ihv vals1 vals2]
    exact ihb (evalExpr T rho lv (vals1 ++ args.map (evalExpr T rho lv vals2) ++ vals2) val :: vals1) vals2
  | proj _ _ _ ihs => intro vals1 vals2; simp only [KExpr.substMany, evalExpr, ihs vals1 vals2]

theorem evalExpr_substList (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (vals : List (Val T)) (args : List KExpr) (e : KExpr) :
    evalExpr T rho lv vals (KExpr.substList args e) =
    evalExpr T rho lv (args.map (evalExpr T rho lv vals) ++ vals) e :=
  evalExpr_substMany T rho lv args e [] vals

theorem evalExpr_substLevels (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (ps : List KName) (us : List KLevel) :
    forall (vals : List (Val T)) (e : KExpr),
      evalExpr T rho lv vals (e.substLevels ps us) =
      evalExpr T rho (bindLevelVal lv ps (us.map (KLevel.eval lv))) vals e
  | _, .bvar _ | _, .litNat _ | _, .litStr _ => rfl
  | _, .sort _ => by simp only [KExpr.substLevels, evalExpr, KLevel.eval_subst]
  | _, .const _ _ => by
    simp only [KExpr.substLevels, evalExpr, List.map_map]; congr 1
    apply List.map_congr_left; intro l _; exact KLevel.eval_subst lv ps us l
  | vals, .app f a => by
    simp only [KExpr.substLevels, evalExpr, evalExpr_substLevels T rho lv ps us vals f, evalExpr_substLevels T rho lv ps us vals a]
  | vals, .lam _ _ ty body | vals, .forallE _ _ ty body => by
    simp only [KExpr.substLevels, evalExpr, evalExpr_substLevels T rho lv ps us vals ty]
    congr 1; funext x; exact evalExpr_substLevels T rho lv ps us (x :: vals) body
  | vals, .letE _ _ _ val body => by
    simp only [KExpr.substLevels, evalExpr, evalExpr_substLevels T rho lv ps us vals val]
    exact evalExpr_substLevels T rho lv ps us (evalExpr T rho (bindLevelVal lv ps (us.map (KLevel.eval lv))) vals val :: vals) body
  | vals, .proj _ _ s => by simp only [KExpr.substLevels, evalExpr, evalExpr_substLevels T rho lv ps us vals s]

theorem evalExpr_closed_prefix (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (e : KExpr) :
    forall (vals1 vals2 vals3 : List (Val T)), e.looseBVarRange <= vals1.length ->
      evalExpr T rho lv (vals1 ++ vals2) e = evalExpr T rho lv (vals1 ++ vals3) e := by
  induction e with
  | bvar _ =>
    intro vals1 vals2 vals3 h; simp only [KExpr.looseBVarRange] at h; simp only [evalExpr, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  | sort _ | const _ _ | litNat _ | litStr _ => intros; rfl
  | app _ _ ihf iha =>
    intro vals1 vals2 vals3 h; simp only [KExpr.looseBVarRange, Nat.max_le] at h
    simp only [evalExpr, ihf vals1 vals2 vals3 h.1, iha vals1 vals2 vals3 h.2]
  | lam _ _ _ _ ihty ihb | forallE _ _ _ _ ihty ihb =>
    intro vals1 vals2 vals3 h; simp only [KExpr.looseBVarRange, Nat.max_le] at h
    simp only [evalExpr, ihty vals1 vals2 vals3 h.1]; congr 1; funext x; exact ihb (x :: vals1) vals2 vals3 (by simp; omega)
  | letE _ _ _ val _ _ ihv ihb =>
    intro vals1 vals2 vals3 h; simp only [KExpr.looseBVarRange, Nat.max_le] at h
    simp only [evalExpr, ihv vals1 vals2 vals3 h.1.2]
    exact ihb (evalExpr T rho lv (vals1 ++ vals3) val :: vals1) vals2 vals3 (by simp; omega)
  | proj _ _ _ ihs => intro vals1 vals2 vals3 h; simp only [KExpr.looseBVarRange] at h; simp only [evalExpr, ihs vals1 vals2 vals3 h]

theorem evalExpr_closed (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (vals : List (Val T)) {e : KExpr} (h : e.isClosed = true) :
    evalExpr T rho lv vals e = evalExpr T rho lv [] e := by
  unfold KExpr.isClosed at h; simp only [beq_iff_eq] at h
  exact evalExpr_closed_prefix T rho lv e [] vals [] (by simp [h])

theorem evalExpr_alphaEq (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName -> Nat) (e1 : KExpr) :
    forall (vals : List (Val T)) (e2 : KExpr), e1.alphaEq e2 = true ->
      evalExpr T rho lv vals e1 = evalExpr T rho lv vals e2 := by
  induction e1 with
  | bvar i => intro vals e2 h; cases e2 <;> simp [KExpr.alphaEq] at h; rw [h]
  | sort u => intro vals e2 h; cases e2 <;> simp [KExpr.alphaEq] at h; rw [h]
  | const n1 us1 => intro vals e2 h; cases e2 <;> simp [KExpr.alphaEq] at h; rw [h.1, h.2]
  | app f1 a1 ihf iha =>
    intro vals e2 h; cases e2 <;> simp only [KExpr.alphaEq, Bool.and_eq_true] at h <;> try contradiction
    simp only [evalExpr, ihf vals _ h.1, iha vals _ h.2]
  | lam _ _ t1 b1 iht ihb =>
    intro vals e2 h; cases e2 <;> simp only [KExpr.alphaEq, Bool.and_eq_true] at h <;> try contradiction
    simp only [evalExpr, iht vals _ h.1]; congr 1; funext x; exact ihb (x :: vals) _ h.2
  | forallE _ _ t1 b1 iht ihb =>
    intro vals e2 h; cases e2 <;> simp only [KExpr.alphaEq, Bool.and_eq_true] at h <;> try contradiction
    simp only [evalExpr, iht vals _ h.1]; congr 1; funext x; exact ihb (x :: vals) _ h.2
  | letE _ _ t1 v1 b1 _ ihv ihb =>
    intro vals e2 h; cases e2 <;> simp only [KExpr.alphaEq, Bool.and_eq_true] at h <;> try contradiction
    simp only [evalExpr, ihv vals _ h.1.2]
    exact ihb (evalExpr T rho lv vals _ :: vals) _ h.2
  | litNat k1 => intro vals e2 h; cases e2 <;> simp [KExpr.alphaEq] at h; rw [h]
  | litStr s1 => intro vals e2 h; cases e2 <;> simp [KExpr.alphaEq] at h; rw [h]
  | proj tn1 i1 s1 ihs =>
    intro vals e2 h; cases e2 <;> simp only [KExpr.alphaEq, Bool.and_eq_true, beq_iff_eq] at h <;> try contradiction
    simp only [evalExpr, h.1.1, h.1.2, ihs vals _ h.2]

theorem evalExpr_agree_usesOnly (T : UniverseTowerBase) {rho1 rho2 : ModelEnv T}
    {E : KEnv} (hAgree : forall n, (E.lookup n).isSome ->
      rho1.constVal n = rho2.constVal n /\ rho1.projVal n = rho2.projVal n)
    (lv : KName -> Nat) :
    forall (vals : List (Val T)) (e : KExpr), e.usesOnly E = true ->
      evalExpr T rho1 lv vals e = evalExpr T rho2 lv vals e
  | _, .bvar _, _ | _, .sort _, _ | _, .litNat _, _ | _, .litStr _, _ => rfl
  | _, .const n _, h => by simp only [KExpr.usesOnly] at h; simp only [evalExpr, (hAgree n h).1]
  | vals, .app f a, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_agree_usesOnly T hAgree lv vals f h.1,
      evalExpr_agree_usesOnly T hAgree lv vals a h.2]
  | vals, .lam _ _ ty body, h | vals, .forallE _ _ ty body, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_agree_usesOnly T hAgree lv vals ty h.1]
    congr 1; funext x; exact evalExpr_agree_usesOnly T hAgree lv (x :: vals) body h.2
  | vals, .letE _ _ _ val body, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_agree_usesOnly T hAgree lv vals val h.1.2]
    exact evalExpr_agree_usesOnly T hAgree lv (evalExpr T rho2 lv vals val :: vals) body h.2
  | vals, .proj tn _ s, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h
    simp only [evalExpr, (hAgree tn h.1).2, evalExpr_agree_usesOnly T hAgree lv vals s h.2]

/-! ### Context Satisfaction and Environment Models (`ModelsEnv`) -/

/-- Context valuation `vals` satisfies typing context `G`. -/
def CtxSat (T : UniverseTowerBase) (rho : ModelEnv T) (lv : KName -> Nat) :
    List (Val T) -> KCtx -> Prop
  | [], [] => True
  | v :: vals, A :: G => T.Mem v (evalExpr T rho lv vals A) /\ CtxSat T rho lv vals G
  | _, _ => False

theorem ctxSat_lookup {T : UniverseTowerBase} {rho : ModelEnv T} {lv : KName -> Nat} :
    forall {vals : List (Val T)} {G : KCtx} {i : Nat} {A : KExpr},
      CtxSat T rho lv vals G -> G[i]? = some A ->
      T.Mem (vals.getD i T.star) (evalExpr T rho lv vals (A.lift (i + 1) 0))
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, hSat, _ => False.elim hSat
  | _ :: _, [], _, _, hSat, _ => False.elim hSat
  | v :: vals, A0 :: _, 0, A, hSat, hGet => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
    cases hGet
    have hLift := evalExpr_lift T rho lv A0 [] [v] vals
    simp only [List.nil_append, List.singleton_append, List.length_singleton, List.length_nil] at hLift
    rw [hLift]; exact hSat.1
  | v :: vals, _ :: _, i + 1, A, hSat, hGet => by
    simp only [List.getElem?_cons_succ] at hGet
    have ih := ctxSat_lookup hSat.2 hGet
    have hLift := evalExpr_lift T rho lv (A.lift (i + 1) 0) [] [v] vals
    simp only [List.nil_append, List.singleton_append, List.length_singleton, List.length_nil] at hLift
    rw [<- lift_lift A (i + 1) 1 0, hLift]; exact ih

/-- A typed simultaneous substitution. Each domain is indexed in the same
order as the rule body, and sees the same valuation of levels and slots. -/
structure RuleArgsSat (T : UniverseTowerBase) (rho : ModelEnv T) (lv : KName → Nat)
    (vals vs : List (Val T)) (tys : KCtx) : Prop where
  arity : vs.length = tys.length
  typed : ∀ q, q ∈ vs.zip tys → T.Mem q.1 (evalExpr T rho lv (vs ++ vals) q.2)

private theorem ruleArgsSat_of_checks {T : UniverseTowerBase} {rho : ModelEnv T}
    {lv : KName → Nat} {vals : List (Val T)} {lp : List KName} {us : List KLevel}
    {args : List KExpr} {tys : KCtx} (hLen : args.length = tys.length)
    (ht : ∀ q, q ∈ ruleArgChecks lp us args tys →
      T.Mem (evalExpr T rho lv vals q.1) (evalExpr T rho lv vals q.2)) :
    RuleArgsSat T rho (bindLevelVal lv lp (us.map (KLevel.eval lv))) vals
      (args.map (evalExpr T rho lv vals)) tys := by
  refine ⟨by simp [hLen], ?_⟩
  intro q hq
  rw [List.zip_map_left] at hq
  obtain ⟨⟨a, ty⟩, ha, rfl⟩ := List.mem_map.mp hq
  have h := ht (a, KExpr.substList args (ty.substLevels lp us))
    (List.mem_map.mpr ⟨(a, ty), ha, rfl⟩)
  dsimp only at h
  rw [evalExpr_substList, evalExpr_substLevels] at h
  exact h

private theorem RuleArgsSat.agree {T : UniverseTowerBase} {rho' rho : ModelEnv T}
    {lv : KName → Nat} {vals vs : List (Val T)} {tys : KCtx} {E : KEnv}
    (hs : RuleArgsSat T rho' lv vals vs tys)
    (he : ∀ lv vals e, e.usesOnly E = true → evalExpr T rho' lv vals e = evalExpr T rho lv vals e)
    (hu : ∀ ty, ty ∈ tys → ty.usesOnly E = true) :
    RuleArgsSat T rho lv vals vs tys := by
  refine ⟨hs.arity, ?_⟩
  rintro ⟨a, ty⟩ ha
  rw [← he _ _ ty (hu ty (List.of_mem_zip ha).2)]
  exact hs.typed _ ha

/-- All expressions in a rule, including the domains used by its guard,
refer only to names whose interpretation is fixed by this environment. -/
def RulesUseOnly (E : KEnv) : Prop :=
  (∀ r, r ∈ E.recRules → r.lhs.usesOnly E = true ∧ r.rhs.usesOnly E = true ∧
    ∀ ty, ty ∈ r.argTys → ty.usesOnly E = true) ∧
  (∀ p, p ∈ E.projRules → (E.lookup p.typeName).isSome ∧ (E.lookup p.ctorName).isSome ∧
    p.fieldTy.usesOnly E = true ∧ ∀ ty, ty ∈ p.argTys → ty.usesOnly E = true) ∧
  (∀ e, e ∈ E.etaRules → (E.lookup e.typeName).isSome ∧ (E.lookup e.ctorName).isSome)

/-- Semantic modeling invariant tying `rho : ModelEnv T` to a kernel environment `E`. -/
structure ModelsEnv (T : UniverseTowerBase) (rho : ModelEnv T) (E : KEnv) : Prop where
  declsOk : forall n d, E.lookup n = some d -> forall lv us,
    us.length = d.lparams.length ->
    T.Mem (rho.constVal n us) (evalExpr T rho (bindLevelVal lv d.lparams us) [] d.ty)
  unfoldOk : forall n lp val, E.lookupUnfoldable n = some (lp, val) ->
    val.isClosed = true -> forall lv us, us.length = lp.length ->
    rho.constVal n us = evalExpr T rho (bindLevelVal lv lp us) [] val
  recRulesOk : forall r, Membership.mem E.recRules r -> forall lv ns vals vs,
    ns.length = r.lparams.length ->
    RuleArgsSat T rho (bindLevelVal lv r.lparams ns) vals vs r.argTys ->
    evalExpr T rho (bindLevelVal lv r.lparams ns) (vs ++ vals) r.lhs =
    evalExpr T rho (bindLevelVal lv r.lparams ns) (vs ++ vals) r.rhs
  projRulesOk : forall p, Membership.mem E.projRules p -> forall lv ns vals ps fs val,
    ns.length = p.lparams.length -> ps.length = p.numParams ->
    fs.length = p.numFields -> fs[p.fieldIdx]? = some val ->
    RuleArgsSat T rho (bindLevelVal lv p.lparams ns) vals (ps ++ fs) p.argTys ->
    rho.projVal p.typeName p.fieldIdx (mkAppsVal T (rho.constVal p.ctorName ns) (ps ++ fs)) = val
  projTypeOk : forall p, Membership.mem E.projRules p -> forall lv ns ps vals s,
    ns.length = p.lparams.length -> ps.length = p.numParams ->
    T.Mem s (mkAppsVal T (rho.constVal p.typeName ns) ps) ->
    T.Mem (rho.projVal p.typeName p.fieldIdx s)
      (evalExpr T rho (bindLevelVal lv p.lparams ns)
        ((ps ++ (List.range p.fieldIdx).map (fun j => rho.projVal p.typeName j s)) ++ vals)
        p.fieldTy)
  etaRulesOk : forall e, Membership.mem E.etaRules e -> forall ns ps s,
    ns.length = e.lparams.length -> ps.length = e.numParams ->
    T.Mem s (mkAppsVal T (rho.constVal e.typeName ns) ps) ->
    mkAppsVal T (rho.constVal e.ctorName ns)
      (ps ++ (List.range e.numFields).map (fun i => rho.projVal e.typeName i s)) = s
  natOk : HasNatInd E ->
    rho.constVal natName [] = T.natSet /\
    rho.constVal natZeroName [] = T.natVal 0 /\
    forall k, T.app (rho.constVal natSuccName []) (T.natVal k) = T.natVal (k + 1)
  strOk : HasIndDecl E stringName -> rho.constVal stringName [] = T.strSet
  eqOk : HasIndDecl E eqName ->
    forall u A a b, T.Mem A (T.univ u) -> T.Mem a A -> T.Mem b A ->
      T.app (T.app (T.app (rho.constVal eqName [u]) A) a) b = T.eqSet A a b
  iffOk : HasIndDecl E iffName ->
    forall a b, T.Mem a (T.univ 0) -> T.Mem b (T.univ 0) ->
      T.app (T.app (rho.constVal iffName []) a) b = T.iffSet a b
  nonemptyOk : HasIndDecl E nonemptyName ->
    forall u A, T.Mem A (T.univ u) -> T.app (rho.constVal nonemptyName [u]) A = T.nonemptySet A
  quotOk : E.hasQuot = true ->
    (E.lookup quotName).isSome /\ (E.lookup quotMkName).isSome /\
    (E.lookup quotLiftName).isSome /\ (E.lookup quotIndName).isSome /\
    (forall u, rho.constVal quotName [u] = T.quotFn u) /\
    (forall u, rho.constVal quotMkName [u] = T.quotMkFn u) /\
    (forall u v, rho.constVal quotLiftName [u, v] = T.quotLiftFn u v) /\
    (forall u, rho.constVal quotIndName [u] = T.quotIndFn u)
  declsClosed : forall n d, E.lookup n = some d -> d.ty.isClosed = true
  declsUsesOnly : forall n d, E.lookup n = some d ->
    d.ty.usesOnly E = true /\
    (forall lp val, E.lookupUnfoldable n = some (lp, val) -> val.usesOnly E = true)
  rulesUsesOnly : RulesUseOnly E
  noNatPrim : Not (IsAxiomIn E natPrimAxiomName)

private theorem eval_lift1 (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName → Nat) (vals : List (Val T)) (x : Val T) (e : KExpr) :
    evalExpr T rho lv (x :: vals) (e.lift 1 0) = evalExpr T rho lv vals e :=
  evalExpr_lift T rho lv e [] [x] vals

private theorem eval_lift2 (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName → Nat) (vals : List (Val T)) (y x : Val T) (e : KExpr) :
    evalExpr T rho lv (y :: x :: vals) (e.lift 2 0) = evalExpr T rho lv vals e :=
  evalExpr_lift T rho lv e [] [y, x] vals

private theorem eval_lift3 (T : UniverseTowerBase) (rho : ModelEnv T)
    (lv : KName → Nat) (vals : List (Val T)) (p y x : Val T) (e : KExpr) :
    evalExpr T rho lv (p :: y :: x :: vals) (e.lift 3 0) = evalExpr T rho lv vals e :=
  evalExpr_lift T rho lv e [] [p, y, x] vals

/-- Interpret the compatibility type using equality only at typed arguments. -/
private theorem quotCompat_eq {T : UniverseTowerBase} {A B f : T.V} (r eq : T.V)
    (hf : T.Mem f (T.pi A (fun _ => B)))
    (heq : ∀ x y, T.Mem x B → T.Mem y B →
      T.app (T.app (T.app eq B) x) y = T.eqSet B x y) :
    T.pi A (fun x => T.pi A (fun y => T.pi (T.app (T.app r x) y)
      (fun _ => T.app (T.app (T.app eq B) (T.app f x)) (T.app f y)))) =
      T.quotCompat A r B f := by
  apply T.pi_ext; intro x hx
  apply T.pi_ext; intro y hy
  rw [heq _ _ (T.app_mem _ _ _ _ hf hx) (T.app_mem _ _ _ _ hf hy)]

private theorem eval_quotCompatType {T : UniverseTowerBase} {rho : ModelEnv T} {E : KEnv}
    (hMod : ModelsEnv T rho E) (hEq : HasIndDecl E eqName)
    (lv : KName → Nat) (vals : List (Val T)) (v : KLevel) (A r B f : KExpr)
    (hB : T.Mem (evalExpr T rho lv vals B) (T.univ (v.eval lv)))
    (hf : T.Mem (evalExpr T rho lv vals f)
      (T.pi (evalExpr T rho lv vals A) (fun _ => evalExpr T rho lv vals B))) :
    evalExpr T rho lv vals (quotCompatType v A r B f) =
      T.quotCompat (evalExpr T rho lv vals A) (evalExpr T rho lv vals r)
        (evalExpr T rho lv vals B) (evalExpr T rho lv vals f) := by
  simp only [quotCompatType, KExpr.mkApps, evalExpr, eval_lift1, eval_lift2, eval_lift3,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
  exact quotCompat_eq _ _ hf (fun _ _ => hMod.eqOk hEq _ _ _ _ hB)

/-! ### Soundness of `WellTyped` and `DefEq` in `ModelsEnv` -/

theorem welltyped_usesOnly {E : KEnv}
    (hProj : forall p, Membership.mem E.projRules p -> (E.lookup p.typeName).isSome) :
    forall {G e A}, WellTyped E G e A -> e.usesOnly E = true
  | _, _, _, .sort | _, _, _, .bvar _ | _, _, _, .litNat _ | _, _, _, .litStr _ => rfl
  | _, _, _, .const hLook _ => by simp [KExpr.usesOnly, hLook]
  | _, _, _, .app hf ha => by
    simp [KExpr.usesOnly, welltyped_usesOnly hProj hf, welltyped_usesOnly hProj ha]
  | _, _, _, .lam hA hb | _, _, _, .forallE hA hb => by
    simp [KExpr.usesOnly, welltyped_usesOnly hProj hA, welltyped_usesOnly hProj hb]
  | _, _, _, .letE hA hv hu _ => by
    simp [KExpr.usesOnly, welltyped_usesOnly hProj hA, welltyped_usesOnly hProj hv, hu]
  | _, _, _, .proj hp htn _ _ _ _ _ hs => by
    subst htn; simp [KExpr.usesOnly, hProj _ hp, welltyped_usesOnly hProj hs]
  | _, _, _, .conv he _ _ => welltyped_usesOnly hProj he

private theorem list_map_eq_of_pointwise {Alpha Beta : Type} (d : Alpha) (f g : Alpha -> Beta)
    (xs ys : List Alpha) (hLen : xs.length = ys.length)
    (hPt : forall i, i < xs.length -> f (xs.getD i d) = g (ys.getD i d)) :
    xs.map f = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hLen
  | cons _ _ ih =>
    cases ys with
    | nil => simp at hLen
    | cons _ _ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      have h0 := hPt 0 (Nat.zero_lt_succ _)
      simp only [List.getD_cons_zero] at h0
      simp only [List.map_cons]
      rw [h0, ih _ hLen (fun i hi => hPt (i + 1) (Nat.succ_lt_succ hi))]

mutual

theorem models_env_sound_wt {T : UniverseTowerBase} {rho : ModelEnv T} {E : KEnv}
    (hMod : ModelsEnv T rho E) :
    forall {G : KCtx} {e A : KExpr}, WellTyped E G e A ->
    forall lv vals, CtxSat T rho lv vals G -> T.Mem (evalExpr T rho lv vals e) (evalExpr T rho lv vals A)
  | _, _, _, .sort, _, _, _ => T.univ_in_succ _
  | _, _, _, .bvar hGet, _, _, hSat => ctxSat_lookup hSat hGet
  | _, _, _, .const hLook hLen, lv, vals, _ => by
    have hCl := hMod.declsClosed _ _ hLook
    rw [evalExpr_substLevels, evalExpr_closed T rho _ vals hCl]
    exact hMod.declsOk _ _ hLook lv _ (by simp [hLen])
  | _, _, _, .app hf ha, lv, vals, hSat => by
    rw [evalExpr_subst0]
    exact T.app_mem _ _ _ _ (models_env_sound_wt hMod hf lv vals hSat)
      (models_env_sound_wt hMod ha lv vals hSat)
  | _, _, _, .lam _ hb, lv, vals, hSat =>
    T.lam_mem_pi _ _ _ (fun x hx => models_env_sound_wt hMod hb lv (x :: vals) (.intro hx hSat))
  | _, _, _, .forallE hA hB, lv, vals, hSat =>
    T.pi_in_univ _ _ _ _ (models_env_sound_wt hMod hA lv vals hSat)
      (fun x hx => models_env_sound_wt hMod hB lv (x :: vals) (.intro hx hSat))
  | _, _, _, .letE _ _ _ hb, lv, vals, hSat => by
    have h := models_env_sound_wt hMod hb lv vals hSat
    rw [evalExpr_subst0] at h
    exact h
  | _, _, _, .litNat hNat, _, _, _ => by
    simp only [evalExpr, List.map_nil, (hMod.natOk hNat).1]; exact T.natVal_mem _
  | _, _, _, .litStr hStr, _, _, _ => by
    simp only [evalExpr, List.map_nil, hMod.strOk hStr]; exact T.strVal_mem _
  | _, _, _, .proj hp htn hi hLenU hLenP hInd hFty hs, lv, vals, hSat => by
    have hS := models_env_sound_wt hMod hs lv vals hSat
    subst htn hi hInd hFty
    rw [evalExpr_mkApps] at hS
    rw [evalExpr_substList, evalExpr_substLevels]
    simp only [List.map_append, List.map_map]
    exact hMod.projTypeOk _ hp lv _ _ vals _ (by simp [hLenU]) (by simp [hLenP]) hS
  | _, _, _, .conv he hEq _, lv, vals, hSat => by
    rw [<- models_env_sound_de hMod hEq lv vals hSat]
    exact models_env_sound_wt hMod he lv vals hSat

theorem models_env_sound_de {T : UniverseTowerBase} {rho : ModelEnv T} {E : KEnv}
    (hMod : ModelsEnv T rho E) :
    forall {G : KCtx} {e1 e2 : KExpr}, DefEq E G e1 e2 ->
    forall lv vals, CtxSat T rho lv vals G -> evalExpr T rho lv vals e1 = evalExpr T rho lv vals e2
  | _, _, _, .refl, _, _, _ => rfl
  | _, _, _, .symm h, lv, vals, hSat => (models_env_sound_de hMod h lv vals hSat).symm
  | _, _, _, .trans h1 h2, lv, vals, hSat =>
    (models_env_sound_de hMod h1 lv vals hSat).trans (models_env_sound_de hMod h2 lv vals hSat)
  | _, _, _, .sortCongr hEq, lv, _, _ => by simp only [evalExpr, hEq lv]
  | _, _, _, .constCongr hLen hPt, lv, _, _ => by
    simp only [evalExpr]; congr 1
    exact list_map_eq_of_pointwise .zero (KLevel.eval lv) (KLevel.eval lv) _ _ hLen
      (fun i hi => hPt i hi lv)
  | _, _, _, .appCongr hf ha, lv, vals, hSat => by
    simp only [evalExpr, models_env_sound_de hMod hf lv vals hSat,
      models_env_sound_de hMod ha lv vals hSat]
  | _, _, _, .lamCongr hA hb, lv, vals, hSat => by
    have hEqA := models_env_sound_de hMod hA lv vals hSat
    simp only [evalExpr, hEqA]
    apply T.lam_ext; intro x hx
    rw [<- hEqA] at hx; exact models_env_sound_de hMod hb lv (x :: vals) (.intro hx hSat)
  | _, _, _, .forallCongr hA hb, lv, vals, hSat => by
    have hEqA := models_env_sound_de hMod hA lv vals hSat
    simp only [evalExpr, hEqA]
    apply T.pi_ext; intro x hx
    rw [<- hEqA] at hx; exact models_env_sound_de hMod hb lv (x :: vals) (.intro hx hSat)
  | _, _, _, .letCongr _ hv hvT hb, lv, vals, hSat => by
    simp only [evalExpr, <- models_env_sound_de hMod hv lv vals hSat]
    exact models_env_sound_de hMod hb lv (evalExpr T rho lv vals _ :: vals)
      (.intro (models_env_sound_wt hMod hvT lv vals hSat) hSat)
  | _, _, _, .projCongr hs, lv, vals, hSat => by
    simp only [evalExpr, models_env_sound_de hMod hs lv vals hSat]
  | _, _, _, .beta ha, lv, vals, hSat => by
    rw [evalExpr_subst0]
    exact T.app_lam _ _ _ (models_env_sound_wt hMod ha lv vals hSat)
  | _, _, _, .zeta, lv, vals, _ => (evalExpr_subst0 T rho lv vals _ _).symm
  | _, _, _, .delta hUnf hLen hCl, lv, vals, _ => by
    rw [evalExpr_substLevels, evalExpr_closed T rho _ vals hCl]
    exact hMod.unfoldOk _ _ _ hUnf hCl lv _ (by simp [hLen])
  | _, _, _, .iota hr hLenU hLenA ht, lv, vals, hSat => by
    rw [evalExpr_substList, evalExpr_substList, evalExpr_substLevels, evalExpr_substLevels]
    exact hMod.recRulesOk _ hr lv _ vals _ (by simp [hLenU])
      (ruleArgsSat_of_checks hLenA (fun q hq => models_env_sound_wt hMod (ht q hq) lv vals hSat))
  | _, _, _, @DefEq.quotLift _ _ u v A r B f h a hQ ha hEq hA hr hB hf hh, lv, vals, hSat => by
    have hq := hMod.quotOk hQ
    have hr' := models_env_sound_wt hMod hr lv vals hSat
    have hB' := models_env_sound_wt hMod hB lv vals hSat
    have hf' := models_env_sound_wt hMod hf lv vals hSat
    have hh' := models_env_sound_wt hMod hh lv vals hSat
    simp only [quotRelType, evalExpr, eval_lift1, KLevel.eval] at hr' hf'
    rw [eval_quotCompatType hMod hEq lv vals v A r B f hB' hf'] at hh'
    simp only [KExpr.mkApps, evalExpr, List.map_cons, List.map_nil]
    rw [hq.2.2.2.2.2.2.1 _ _, hq.2.2.2.2.2.1 _]
    exact T.quotLift_app_beta _ _ _ _ _ _ _ _ (models_env_sound_wt hMod hA lv vals hSat)
      hr' hB' hf' hh' (models_env_sound_wt hMod ha lv vals hSat)
  | _, _, _, @DefEq.projReduce _ _ p us params fields val hp hLenU hLenP hLenF hGet hLenA ht, lv, vals, hSat => by
    simp only [evalExpr, evalExpr_mkApps, List.map_append]
    have hGetMap : (fields.map (evalExpr T rho lv vals))[p.fieldIdx]? =
        some (evalExpr T rho lv vals val) := by rw [List.getElem?_map, hGet]; rfl
    have hArgs := ruleArgsSat_of_checks (lp := p.lparams) (us := us) hLenA
      (fun q hq => models_env_sound_wt hMod (ht q hq) lv vals hSat)
    rw [List.map_append] at hArgs
    exact hMod.projRulesOk p hp lv (us.map (KLevel.eval lv)) vals (params.map (evalExpr T rho lv vals))
      (fields.map (evalExpr T rho lv vals)) (evalExpr T rho lv vals val)
      (by simp [hLenU]) (by simp [hLenP]) (by simp [hLenF]) hGetMap hArgs
  | _, _, _, .natZero hNat, _, _, _ => (hMod.natOk hNat).2.1
  | _, _, _, .natSucc hNat, _, _, _ => (hMod.natOk hNat).2.2 _
  | _, _, _, .natBinOp hPrim _ _, _, _, _ => False.elim (hMod.noNatPrim hPrim)
  | _, _, _, .strExpand hPrim _, _, _, _ => False.elim (hMod.noNatPrim hPrim)
  | _, _, _, .proofIrrel hP ha hb, lv, vals, hSat =>
    T.prop_irrel _ _ _ (models_env_sound_wt hMod hP lv vals hSat)
      (models_env_sound_wt hMod ha lv vals hSat) (models_env_sound_wt hMod hb lv vals hSat)
  | _, _, _, @DefEq.funEta _ _ _ _ f _ _ hf, lv, vals, hSat => by
    have hF := models_env_sound_wt hMod hf lv vals hSat
    simp only [evalExpr, List.getD_cons_zero] at hF |-
    have hFun : (fun x => T.app (evalExpr T rho lv (x :: vals) (f.lift 1 0)) x) =
        (fun x => T.app (evalExpr T rho lv vals f) x) := by
      funext x
      have hL := evalExpr_lift T rho lv f [] [x] vals
      simp only [List.nil_append, List.singleton_append, List.length_singleton, List.length_nil] at hL
      rw [hL]
    rw [hFun]; exact T.pi_eta _ _ _ hF
  | _, _, _, .structEta he hLenU hLenP hs, lv, vals, hSat => by
    have hS := models_env_sound_wt hMod hs lv vals hSat
    rw [evalExpr_mkApps] at hS; rw [evalExpr_mkApps]
    simp only [List.map_append, List.map_map]
    exact hMod.etaRulesOk _ he _ _ _ (by simp [hLenU]) (by simp [hLenP]) hS

end

/-- Combined soundness theorem for `WellTyped` and `DefEq`. -/
theorem models_env_sound {T : UniverseTowerBase} {rho : ModelEnv T} {E : KEnv}
    (hMod : ModelsEnv T rho E) :
    (forall {G e A}, WellTyped E G e A ->
      forall lv vals, CtxSat T rho lv vals G -> T.Mem (evalExpr T rho lv vals e) (evalExpr T rho lv vals A)) /\
    (forall {G e1 e2}, DefEq E G e1 e2 ->
      forall lv vals, CtxSat T rho lv vals G -> evalExpr T rho lv vals e1 = evalExpr T rho lv vals e2) :=
  (.intro (fun h => models_env_sound_wt hMod h) (fun h => models_env_sound_de hMod h))

/-! ### Extending Models Across `EnvWF` Constructors -/

private theorem usesOnly_mono {E1 E2 : KEnv}
    (hExt : forall n, (E1.lookup n).isSome -> (E2.lookup n).isSome) :
    forall e : KExpr, e.usesOnly E1 = true -> e.usesOnly E2 = true
  | .bvar _, _ | .sort _, _ | .litNat _, _ | .litStr _, _ => rfl
  | .const n _, h => hExt n h
  | .app f a, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h |-
    exact (.intro (usesOnly_mono hExt f h.1) (usesOnly_mono hExt a h.2))
  | .lam _ _ ty bd, h | .forallE _ _ ty bd, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h |-
    exact (.intro (usesOnly_mono hExt ty h.1) (usesOnly_mono hExt bd h.2))
  | .letE _ _ ty vl bd, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h |-
    exact (.intro (.intro (usesOnly_mono hExt ty h.1.1) (usesOnly_mono hExt vl h.1.2)) (usesOnly_mono hExt bd h.2))
  | .proj tn _ s, h => by
    simp only [KExpr.usesOnly, Bool.and_eq_true] at h |-
    exact (.intro (hExt tn h.1) (usesOnly_mono hExt s h.2))

private theorem RulesUseOnly.transport {E E' : KEnv} (hu : RulesUseOnly E)
    (hn : ∀ n, (E.lookup n).isSome → (E'.lookup n).isSome)
    (hr : ∀ r, r ∈ E'.recRules → r ∈ E.recRules)
    (hp : ∀ p, p ∈ E'.projRules → p ∈ E.projRules)
    (he : ∀ e, e ∈ E'.etaRules → e ∈ E.etaRules) : RulesUseOnly E' := by
  refine ⟨?_, ?_, ?_⟩
  · intro r h
    obtain ⟨hl, hrhs, ht⟩ := hu.1 r (hr _ h)
    exact ⟨usesOnly_mono hn _ hl, usesOnly_mono hn _ hrhs,
      fun ty hty => usesOnly_mono hn _ (ht ty hty)⟩
  · intro p h
    obtain ⟨hTy, hCtor, hf, ht⟩ := hu.2.1 p (hp _ h)
    exact ⟨hn _ hTy, hn _ hCtor, usesOnly_mono hn _ hf,
      fun ty hty => usesOnly_mono hn _ (ht ty hty)⟩
  · intro e h
    obtain ⟨hTy, hCtor⟩ := hu.2.2 e (he _ h)
    exact ⟨hn _ hTy, hn _ hCtor⟩

private theorem models_env_empty (T : UniverseTowerBase) :
    ModelsEnv T { constVal := fun _ _ => T.star, projVal := fun _ _ _ => T.star } KEnv.empty :=
  { declsOk := fun _ _ h => by simp [KEnv.empty, KEnv.lookup] at h
    unfoldOk := fun _ _ _ h => by simp [KEnv.empty, KEnv.lookupUnfoldable, KEnv.lookup] at h
    recRulesOk := fun _ h => by simp [KEnv.empty] at h
    projRulesOk := fun _ h => by simp [KEnv.empty] at h
    projTypeOk := fun _ h => by simp [KEnv.empty] at h
    etaRulesOk := fun _ h => by simp [KEnv.empty] at h
    natOk := fun (.intro (.intro _ (.intro _ h)) (.intro _ _)) => by simp [KEnv.empty, KEnv.lookup] at h
    strOk := fun (.intro _ (.intro _ h)) => by simp [KEnv.empty, KEnv.lookup] at h
    eqOk := fun (.intro _ (.intro _ h)) => by simp [KEnv.empty, KEnv.lookup] at h
    iffOk := fun (.intro _ (.intro _ h)) => by simp [KEnv.empty, KEnv.lookup] at h
    nonemptyOk := fun (.intro _ (.intro _ h)) => by simp [KEnv.empty, KEnv.lookup] at h
    quotOk := fun h => by simp [KEnv.empty] at h
    declsClosed := fun _ _ h => by simp [KEnv.empty, KEnv.lookup] at h
    declsUsesOnly := fun _ _ h => by simp [KEnv.empty, KEnv.lookup] at h
    rulesUsesOnly := (.intro (fun _ h => by simp [KEnv.empty] at h) (.intro (fun _ h => by simp [KEnv.empty] at h) (fun _ h => by simp [KEnv.empty] at h)))
    noNatPrim := fun (.intro _ (.intro _ h)) => by simp [KEnv.empty, KEnv.lookup] at h }

private theorem models_env_cons_nonind {T : UniverseTowerBase}
    {rho : ModelEnv T} {E : KEnv} (hMod : ModelsEnv T rho E)
    (d : KDecl) (hFresh : E.lookup d.name = none)
    (hNotInd : forall n lp ty, Ne d (.indDecl n lp ty))
    (hNotCtor : forall n ind lp ty, Ne d (.ctorDecl n ind lp ty))
    (hNotNatPrim : forall lp ty, Ne d (.axiomDecl natPrimAxiomName lp ty))
    (hTyCl : d.ty.isClosed = true) (hTyUses : d.ty.usesOnly E = true)
    (fn : List Nat -> Val T)
    (hFnMem : forall lv us, us.length = d.lparams.length ->
      T.Mem (fn us) (evalExpr T rho (bindLevelVal lv d.lparams us) [] d.ty))
    (hUnfNew : forall lp val,
      ({ E with decls := d :: E.decls }).lookupUnfoldable d.name = some (lp, val) ->
      val.usesOnly E = true /\
      (val.isClosed = true -> forall lv us, us.length = lp.length ->
        fn us = evalExpr T rho (bindLevelVal lv lp us) [] val)) :
    ModelsEnv T (rho.setConst d.name fn) { E with decls := d :: E.decls } := by
  let E' : KEnv := { E with decls := d :: E.decls }
  let rho' := rho.setConst d.name fn
  have hAgree : forall m, (E.lookup m).isSome ->
      rho'.constVal m = rho.constVal m /\ rho'.projVal m = rho.projVal m := by
    intro m hm
    have hNe : Ne m (d.name) := by intro hEq; subst hEq; simp [hFresh] at hm
    have hBeq : (m == d.name) = false := beq_false_of_ne hNe
    exact (.intro (by funext us; simp only [rho', ModelEnv.setConst, hBeq, Bool.false_eq_true, reduceIte]) rfl)
  have hMono : forall m, (E.lookup m).isSome -> (E'.lookup m).isSome := by
    intro m hm; unfold KEnv.lookup at hm |-; simp only [E', List.find?_cons]
    cases hb : (d.name == m) <;> simp [hm]
  have hEvalOld : forall lv vals e, e.usesOnly E = true ->
      evalExpr T rho' lv vals e = evalExpr T rho lv vals e :=
    fun lv vals e hu => evalExpr_agree_usesOnly T hAgree lv vals e hu
  have hSameOther : forall m, Ne m (d.name) -> E'.lookup m = E.lookup m := by
    intro m hNe; have hb : (d.name == m) = false := beq_false_of_ne hNe.symm
    simp only [E', KEnv.lookup, List.find?_cons, hb]
  have hLookSelf : E'.lookup d.name = some d := by simp [E', KEnv.lookup]
  have hIndBack : forall m, HasIndDecl E' m -> HasIndDecl E m := by
    intro m (.intro lp (.intro ty hl))
    by_cases hm : m = d.name
    . subst hm; rw [hLookSelf] at hl; exact absurd (Option.some.inj hl) (hNotInd _ _ _)
    . rw [hSameOther m hm] at hl; exact (.intro lp (.intro ty hl))
  have hCtorBack : forall m ind, (exists lp ty, E'.lookup m = some (.ctorDecl m ind lp ty)) ->
      exists lp ty, E.lookup m = some (.ctorDecl m ind lp ty) := by
    intro m ind (.intro lp (.intro ty hl))
    by_cases hm : m = d.name
    . subst hm; rw [hLookSelf] at hl; exact absurd (Option.some.inj hl) (hNotCtor _ _ _ _)
    . rw [hSameOther m hm] at hl; exact (.intro lp (.intro ty hl))
  refine
    { declsOk := fun m d0 hLook lv us hLen => ?_
      unfoldOk := fun m lp val hUnf hCl lv us hLen => ?_
      recRulesOk := fun r hr lv ns vals vs h1 h2 => ?_
      projRulesOk := fun p hp lv ns vals ps fs val h1 h2 h3 h4 ht => ?_
      projTypeOk := fun p hp lv ns ps vals s h1 h2 hs => ?_
      etaRulesOk := fun e he ns ps s h1 h2 hs => ?_
      natOk := fun hNat => ?_
      strOk := fun hStr => ?_
      eqOk := fun hEq => ?_
      iffOk := fun hIff => ?_
      nonemptyOk := fun hNe => ?_
      quotOk := fun hQ => ?_
      declsClosed := fun m d0 hLook => ?_
      declsUsesOnly := fun m d0 hLook => ?_
      rulesUsesOnly := ?_
      noNatPrim := fun (.intro lp0 (.intro ty0 hl)) => by
        by_cases hm : natPrimAxiomName = d.name
        . have hL : E'.lookup natPrimAxiomName = some d := by rw [hm]; exact hLookSelf
          rw [hL] at hl; exact hNotNatPrim lp0 ty0 (Option.some.inj hl)
        . rw [hSameOther natPrimAxiomName hm] at hl; exact hMod.noNatPrim (.intro lp0 (.intro ty0 hl)) }
  . by_cases hm : m = d.name
    . subst hm; rw [hLookSelf] at hLook; cases hLook; rw [hEvalOld _ _ _ hTyUses]
      simp only [ModelEnv.setConst, beq_self_eq_true, reduceIte]; exact hFnMem lv us hLen
    . rw [hSameOther m hm] at hLook; rw [hEvalOld _ _ _ (hMod.declsUsesOnly m d0 hLook).1]
      have hBeq : (m == d.name) = false := beq_false_of_ne hm
      simp only [ModelEnv.setConst, hBeq, Bool.false_eq_true, reduceIte]
      exact hMod.declsOk m d0 hLook lv us hLen
  . by_cases hm : m = d.name
    . subst hm; have (.intro hVu hVf) := hUnfNew lp val hUnf; rw [hEvalOld _ _ _ hVu]
      simp only [ModelEnv.setConst, beq_self_eq_true, reduceIte]; exact hVf hCl lv us hLen
    . have hUnfOld : E.lookupUnfoldable m = some (lp, val) := by
        unfold KEnv.lookupUnfoldable at hUnf |-; rw [hSameOther m hm] at hUnf; exact hUnf
      cases hL : E.lookup m with
      | none => unfold KEnv.lookupUnfoldable at hUnfOld; rw [hL] at hUnfOld; cases hUnfOld
      | some d0 =>
        rw [hEvalOld _ _ _ ((hMod.declsUsesOnly m d0 hL).2 lp val hUnfOld)]
        have hBeq : (m == d.name) = false := beq_false_of_ne hm
        simp only [ModelEnv.setConst, hBeq, Bool.false_eq_true, reduceIte]
        exact hMod.unfoldOk m lp val hUnfOld hCl lv us hLen
  . have hRu := hMod.rulesUsesOnly.1 r hr
    rw [hEvalOld _ _ _ hRu.1, hEvalOld _ _ _ hRu.2.1]
    exact hMod.recRulesOk r hr lv ns vals vs h1 (h2.agree hEvalOld hRu.2.2)
  . have hPu := hMod.rulesUsesOnly.2.1 p hp
    rw [(hAgree p.ctorName hPu.2.1).1]
    exact hMod.projRulesOk p hp lv ns vals ps fs val h1 h2 h3 h4 (ht.agree hEvalOld hPu.2.2.2)
  . have hPu := hMod.rulesUsesOnly.2.1 p hp; rw [(hAgree p.typeName hPu.1).1] at hs
    rw [hEvalOld _ _ _ hPu.2.2.1]; exact hMod.projTypeOk p hp lv ns ps vals s h1 h2 hs
  . have hEu := hMod.rulesUsesOnly.2.2 e he; rw [(hAgree e.typeName hEu.1).1] at hs
    rw [(hAgree e.ctorName hEu.2).1]; exact hMod.etaRulesOk e he ns ps s h1 h2 hs
  . have (.intro (.intro _ (.intro _ hN)) (.intro (.intro _ (.intro _ hZ)) (.intro _ (.intro _ hS)))) : HasNatInd E :=
      .intro (hIndBack natName hNat.1) (.intro (hCtorBack natZeroName natName hNat.2.1) (hCtorBack natSuccName natName hNat.2.2))
    rw [(hAgree natName (by simp [hN])).1, (hAgree natZeroName (by simp [hZ])).1, (hAgree natSuccName (by simp [hS])).1]
    exact hMod.natOk (.intro (.intro _ (.intro _ hN)) (.intro (.intro _ (.intro _ hZ)) (.intro _ (.intro _ hS))))
  . have (.intro _ (.intro _ hS)) := hIndBack stringName hStr; rw [(hAgree stringName (by simp [hS])).1]; exact hMod.strOk (.intro _ (.intro _ hS))
  . have (.intro _ (.intro _ hE)) := hIndBack eqName hEq; rw [(hAgree eqName (by simp [hE])).1]; exact hMod.eqOk (.intro _ (.intro _ hE))
  . have (.intro _ (.intro _ hI)) := hIndBack iffName hIff; rw [(hAgree iffName (by simp [hI])).1]; exact hMod.iffOk (.intro _ (.intro _ hI))
  . have (.intro _ (.intro _ hN)) := hIndBack nonemptyName hNe; rw [(hAgree nonemptyName (by simp [hN])).1]; exact hMod.nonemptyOk (.intro _ (.intro _ hN))
  . have hq := hMod.quotOk hQ
    exact (.intro (hMono _ hq.1) (.intro (hMono _ hq.2.1) (.intro (hMono _ hq.2.2.1) (.intro (hMono _ hq.2.2.2.1) (.intro (fun u => by rw [(hAgree quotName hq.1).1]; exact hq.2.2.2.2.1 u) (.intro (fun u => by rw [(hAgree quotMkName hq.2.1).1]; exact hq.2.2.2.2.2.1 u) (.intro (fun u v => by rw [(hAgree quotLiftName hq.2.2.1).1]; exact hq.2.2.2.2.2.2.1 u v) (fun u => by rw [(hAgree quotIndName hq.2.2.2.1).1]; exact hq.2.2.2.2.2.2.2 u))))))))
  . by_cases hm : m = d.name
    . subst hm; rw [hLookSelf] at hLook; cases hLook; exact hTyCl
    . rw [hSameOther m hm] at hLook; exact hMod.declsClosed m d0 hLook
  . by_cases hm : m = d.name
    . subst hm; rw [hLookSelf] at hLook; cases hLook
      exact (.intro (usesOnly_mono hMono _ hTyUses) (fun lp val hu => usesOnly_mono hMono _ (hUnfNew lp val hu).1))
    . rw [hSameOther m hm] at hLook
      refine (.intro (usesOnly_mono hMono _ (hMod.declsUsesOnly m d0 hLook).1) (fun lp val hu => ?_))
      have huOld : E.lookupUnfoldable m = some (lp, val) := by
        unfold KEnv.lookupUnfoldable at hu |-; rw [hSameOther m hm] at hu; exact hu
      exact usesOnly_mono hMono _ ((hMod.declsUsesOnly m d0 hLook).2 lp val huOld)
  . exact hMod.rulesUsesOnly.transport hMono (fun _ h => h) (fun _ h => h) (fun _ h => h)

private theorem list_len_one {A : Type} {xs : List A} (h : xs.length = 1) :
    exists a, xs = [a] := by
  cases xs with
  | nil => simp at h
  | cons a rest => cases rest with | nil => exact (.intro a rfl) | cons _ _ => simp at h

private theorem list_len_two {A : Type} {xs : List A} (h : xs.length = 2) :
    exists a b, xs = [a, b] := by
  cases xs with
  | nil => simp at h
  | cons a r1 => cases r1 with
    | nil => simp at h
    | cons b r2 => cases r2 with | nil => exact (.intro a (.intro b rfl)) | cons _ _ => simp at h

private theorem models_env_cons_std_axiom {T : UniverseTowerBase}
    {rho : ModelEnv T} {E : KEnv} (hMod : ModelsEnv T rho E)
    {n : KName} {lp : List KName} {ty : KExpr} {u : KLevel}
    (hFresh : E.lookup n = none) (hCl : ty.isClosed = true)
    (hTy : WellTyped E [] ty (.sort u))
    (hValid : StdAxiomHasValidType E n lp ty) (hStd : IsStandardLeanAxiom n) :
    exists rho' : ModelEnv T, ModelsEnv T rho' { E with decls := .axiomDecl n lp ty :: E.decls } := by
  have hTyUses := welltyped_usesOnly (fun p hp => (hMod.rulesUsesOnly.2.1 p hp).1) hTy
  rcases hStd with hP | hQ | hC
  . subst hP; have (.intro hLp (.intro hTyEq (.intro hEqInd hIffInd))) := hValid.1 rfl; subst hLp
    let fn : List Nat -> Val T := fun _ =>
      T.lam (T.univ 0) (fun a => T.lam (T.univ 0) (fun b => T.lam (T.iffSet a b) (fun _ => T.star)))
    refine (.intro (rho.setConst propextName fn) (models_env_cons_nonind hMod (.axiomDecl propextName [] ty) hFresh
        (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hCl hTyUses fn ?_ ?_))
    . intro lv us _
      simp only [KDecl.ty]
      rw [evalExpr_alphaEq T rho _ ty [] propextTypeExpr hTyEq]
      simp only [fn, propextTypeExpr, KExpr.mkApps, evalExpr, List.map_cons, List.map_nil]
      simp only [KLevel.eval, List.getD_cons_zero, List.getD_cons_succ]
      apply T.lam_mem_pi; intro a ha; apply T.lam_mem_pi; intro b hb
      rw [hMod.iffOk hIffInd a b ha hb]
      apply T.lam_mem_pi; intro h hh
      rw [hMod.eqOk hEqInd 1 (T.univ 0) a b (T.univ_in_succ 0) ha hb]
      exact (T.eq_mem_iff (T.univ 0) a b T.star).mpr (.intro (T.prop_ext a b ha hb (T.iff_mem_iff a b h hh)) rfl)
    . intro lp val hu; simp [KEnv.lookupUnfoldable, KEnv.lookup] at hu
  . subst hQ; have (.intro uName (.intro hLp (.intro hTyEq (.intro hHasQ hEqInd)))) := hValid.2.1 rfl; subst hLp
    let fn : List Nat -> Val T := fun us =>
      let uu := us.getD 0 0
      T.lam (T.univ uu) (fun A => T.lam (T.pi A (fun _ => T.pi A (fun _ => T.univ 0))) (fun r =>
        T.lam A (fun x => T.lam A (fun y => T.lam (T.app (T.app r x) y) (fun _ => T.star)))))
    refine (.intro (rho.setConst quotSoundName fn) (models_env_cons_nonind hMod (.axiomDecl quotSoundName [uName] ty) hFresh
        (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by injection h with hn; exact absurd hn (by decide)) hCl hTyUses fn ?_ ?_))
    . intro lv us hLen
      have (.intro uu hUs) := list_len_one hLen; subst hUs
      have hq := hMod.quotOk hHasQ
      simp only [KDecl.ty, KDecl.lparams]
      rw [evalExpr_alphaEq T rho _ ty [] (quotSoundTypeExpr uName) hTyEq]
      simp only [fn, quotSoundTypeExpr, KExpr.mkApps, evalExpr]
      simp only [List.map_cons, List.map_nil, KLevel.eval, bindLevelVal, beq_self_eq_true, reduceIte]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      apply T.lam_mem_pi; intro A hA; apply T.lam_mem_pi; intro r hr
      apply T.lam_mem_pi; intro x hx; apply T.lam_mem_pi; intro y hy
      apply T.lam_mem_pi; intro p hp
      have hQuot := T.app_mem _ _ _ _ (T.app_mem _ _ _ _ (T.quotFn_mem uu) hA) hr
      have hMk := T.app_mem _ _ _ _ (T.app_mem _ _ _ _ (T.quotMkFn_mem uu) hA) hr
      have hx' := T.app_mem _ _ _ _ hMk hx
      have hy' := T.app_mem _ _ _ _ hMk hy
      rw [hq.2.2.2.2.1 uu, hq.2.2.2.2.2.1 uu, hMod.eqOk hEqInd uu _ _ _ hQuot hx' hy']
      exact (T.eq_mem_iff _ _ _ T.star).mpr ⟨T.quot_sound_eq uu A r x y hA hr hx hy ⟨p, hp⟩, rfl⟩
    . intro lp val hu; simp [KEnv.lookupUnfoldable, KEnv.lookup] at hu
  . subst hC; have (.intro uName (.intro hLp (.intro hTyEq hNeInd))) := hValid.2.2 rfl; subst hLp
    let fn : List Nat -> Val T := fun us =>
      let uu := us.getD 0 0
      T.lam (T.univ uu) (fun A => T.lam (T.nonemptySet A) (fun _ => T.pick A))
    refine (.intro (rho.setConst classicalChoiceName fn) (models_env_cons_nonind hMod (.axiomDecl classicalChoiceName [uName] ty)
        hFresh (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by injection h with hn; exact absurd hn (by decide)) hCl hTyUses fn ?_ ?_))
    . intro lv us hLen
      have (.intro uu hUs) := list_len_one hLen; subst hUs
      simp only [KDecl.ty, KDecl.lparams]
      rw [evalExpr_alphaEq T rho _ ty [] (classicalChoiceTypeExpr uName) hTyEq]
      simp only [fn, classicalChoiceTypeExpr, evalExpr, List.map_cons, List.map_nil]
      simp only [KLevel.eval, bindLevelVal, beq_self_eq_true, reduceIte,
        List.getD_cons_zero, List.getD_cons_succ]
      apply T.lam_mem_pi; intro A hA
      rw [hMod.nonemptyOk hNeInd uu A hA]
      apply T.lam_mem_pi; intro p hp
      exact T.pick_mem (T.nonempty_mem_iff A p hp)
    . intro lp val hu; simp [KEnv.lookupUnfoldable, KEnv.lookup] at hu

private theorem models_env_cons_quot {T : UniverseTowerBase}
    {rho : ModelEnv T} {E : KEnv} (hMod : ModelsEnv T rho E)
    {spec : KQuotSpec} (hQWF : KQuotientWF E spec) :
    exists rho' : ModelEnv T, ModelsEnv T rho' (E.addQuot spec) := by
  have (.intro hUV (.intro hNoQ (.intro hEqInd hFresh))) := hQWF
  let rho1 := rho.setConst quotName (fun us => T.quotFn (us.getD 0 0))
  let rho2 := rho1.setConst quotMkName (fun us => T.quotMkFn (us.getD 0 0))
  let rho3 := rho2.setConst quotLiftName (fun us => T.quotLiftFn (us.getD 0 0) (us.getD 1 0))
  let rho' := rho3.setConst quotIndName (fun us => T.quotIndFn (us.getD 0 0))
  let E' := E.addQuot spec
  have hF0 : E.lookup quotName = none :=
    hFresh (.quotDecl quotName [spec.uParam] (quotTypeExpr spec.uParam)) (by simp [KQuotSpec.toDecls])
  have hF1 : E.lookup quotMkName = none :=
    hFresh (.quotDecl quotMkName [spec.uParam] (quotMkTypeExpr spec.uParam)) (by simp [KQuotSpec.toDecls])
  have hF2 : E.lookup quotLiftName = none :=
    hFresh (.quotDecl quotLiftName [spec.uParam, spec.vParam] (quotLiftTypeExpr spec.uParam spec.vParam))
      (by simp [KQuotSpec.toDecls])
  have hF3 : E.lookup quotIndName = none :=
    hFresh (.quotDecl quotIndName [spec.uParam] (quotIndTypeExpr spec.uParam)) (by simp [KQuotSpec.toDecls])
  have hAgree : forall m, (E.lookup m).isSome ->
      rho'.constVal m = rho.constVal m /\ rho'.projVal m = rho.projVal m := by
    intro m hm
    have h0 : (m == quotName) = false := beq_false_of_ne (by intro h; subst h; simp [hF0] at hm)
    have h1 : (m == quotMkName) = false := beq_false_of_ne (by intro h; subst h; simp [hF1] at hm)
    have h2 : (m == quotLiftName) = false := beq_false_of_ne (by intro h; subst h; simp [hF2] at hm)
    have h3 : (m == quotIndName) = false := beq_false_of_ne (by intro h; subst h; simp [hF3] at hm)
    refine (.intro ?_ rfl); funext us
    simp only [rho', rho3, rho2, rho1, ModelEnv.setConst, h3, Bool.false_eq_true, reduceIte]
    simp only [h2, h1, h0, Bool.false_eq_true, reduceIte]
  have hMono : forall m, (E.lookup m).isSome -> (E'.lookup m).isSome := by
    intro m hm; have hExt := quot_env_extends (.intro hUV (.intro hNoQ (.intro hEqInd hFresh)))
    cases hl : E.lookup m with | none => simp [hl] at hm | some d => rw [hExt.1 m d hl]; rfl
  have hEvalOld : forall lv vals e, e.usesOnly E = true -> evalExpr T rho' lv vals e = evalExpr T rho lv vals e :=
    fun lv vals e hu => evalExpr_agree_usesOnly T hAgree lv vals e hu
  have hSameOther : forall m, Ne m (quotName) -> Ne m (quotMkName) -> Ne m (quotLiftName) ->
      Ne m (quotIndName) -> E'.lookup m = E.lookup m := by
    intro m h0 h1 h2 h3
    simp only [E', KEnv.addQuot, KQuotSpec.toDecls, KEnv.lookup, List.cons_append, List.nil_append]
    simp only [List.find?_cons, KDecl.name, beq_false_of_ne h0.symm, beq_false_of_ne h1.symm,
      beq_false_of_ne h2.symm, beq_false_of_ne h3.symm]
  have hNonQuot : forall m d0, E'.lookup m = some d0 ->
      (forall n lp ty, Ne d0 (.quotDecl n lp ty)) -> E.lookup m = some d0 := by
    intro m d0 hl hNq
    by_cases h0 : m = quotName
    . subst h0; rw [quot_lookup_quot] at hl; exact absurd (Option.some.inj hl.symm) (hNq _ _ _)
    . by_cases h1 : m = quotMkName
      . subst h1; rw [quot_lookup_mk] at hl; exact absurd (Option.some.inj hl.symm) (hNq _ _ _)
      . by_cases h2 : m = quotLiftName
        . subst h2; rw [quot_lookup_lift] at hl; exact absurd (Option.some.inj hl.symm) (hNq _ _ _)
        . by_cases h3 : m = quotIndName
          . subst h3; rw [quot_lookup_ind] at hl; exact absurd (Option.some.inj hl.symm) (hNq _ _ _)
          . rw [<- hSameOther m h0 h1 h2 h3]; exact hl
  have hEqVal : forall u A a b, T.Mem A (T.univ u) -> T.Mem a A -> T.Mem b A ->
      T.app (T.app (T.app (rho'.constVal eqName [u]) A) a) b = T.eqSet A a b := by
    have (.intro _ (.intro _ hEqL)) := hEqInd; rw [(hAgree eqName (by simp [hEqL])).1]; exact hMod.eqOk (.intro _ (.intro _ hEqL))
  have hQ0Val : forall u, rho'.constVal quotName [u] = T.quotFn u := by
    intro u; simp [rho', rho3, rho2, rho1, ModelEnv.setConst, quotName, quotMkName, quotLiftName, quotIndName]
  have hQ1Val : forall u, rho'.constVal quotMkName [u] = T.quotMkFn u := by
    intro u; simp [rho', rho3, rho2, rho1, ModelEnv.setConst, quotMkName, quotLiftName, quotIndName]
  have hQ2Val : forall u v, rho'.constVal quotLiftName [u, v] = T.quotLiftFn u v := by
    intro u v; simp [rho', rho3, rho2, rho1, ModelEnv.setConst, quotLiftName, quotIndName]
  have hQ3Val : forall u, rho'.constVal quotIndName [u] = T.quotIndFn u := by
    intro u; simp [rho', rho3, rho2, rho1, ModelEnv.setConst]
  have hNeUV : (spec.uParam == spec.vParam) = false := beq_false_of_ne hUV
  have hQ0Is : ((E.addQuot spec).lookup quotName).isSome = true := by rw [quot_lookup_quot]; rfl
  have hQ1Is : ((E.addQuot spec).lookup quotMkName).isSome = true := by rw [quot_lookup_mk]; rfl
  refine .intro rho'
    { declsOk := fun m d0 hLook lv us hLen => ?_
      unfoldOk := fun m lp val hUnf hCl lv us hLen => ?_
      recRulesOk := fun r hr lv ns vals vs h1 h2 => ?_
      projRulesOk := fun p hp lv ns vals ps fs val h1 h2 h3 h4 ht => ?_
      projTypeOk := fun p hp lv ns ps vals s h1 h2 hs => ?_
      etaRulesOk := fun e he ns ps s h1 h2 hs => ?_
      natOk := fun (.intro (.intro _ (.intro _ hN)) (.intro (.intro _ (.intro _ hZ)) (.intro _ (.intro _ hS)))) => ?_
      strOk := fun (.intro _ (.intro _ hS)) => ?_
      eqOk := fun _ => hEqVal
      iffOk := fun (.intro _ (.intro _ hI)) => ?_
      nonemptyOk := fun (.intro _ (.intro _ hN)) => ?_
      quotOk := fun _ => (.intro hQ0Is (.intro hQ1Is (.intro (by rw [quot_lookup_lift]; rfl) (.intro (by rw [quot_lookup_ind]; rfl) (.intro hQ0Val (.intro hQ1Val (.intro hQ2Val hQ3Val)))))))
      declsClosed := fun m d0 hLook => ?_
      declsUsesOnly := fun m d0 hLook => ?_
      rulesUsesOnly := ?_
      noNatPrim := fun (.intro lp0 (.intro ty0 hl)) =>
        hMod.noNatPrim (.intro lp0 (.intro ty0 (hNonQuot _ _ hl (fun _ _ _ h => by cases h)))) }
  . by_cases h0 : m = quotName
    . subst h0; rw [quot_lookup_quot] at hLook; cases hLook
      have (.intro uu hUs) := list_len_one hLen; subst hUs
      rw [hQ0Val uu]; simp only [KDecl.ty, KDecl.lparams, quotTypeExpr, evalExpr, KLevel.eval]
      simp only [bindLevelVal, beq_self_eq_true, reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      exact T.quotFn_mem uu
    . by_cases h1 : m = quotMkName
      . subst h1; rw [quot_lookup_mk] at hLook; cases hLook
        have (.intro uu hUs) := list_len_one hLen; subst hUs
        rw [hQ1Val uu]; simp only [KDecl.ty, KDecl.lparams, quotMkTypeExpr, KExpr.lift, Nat.not_lt_zero, reduceIte]
        simp only [evalExpr, List.map_cons, List.map_nil, KLevel.eval, bindLevelVal, beq_self_eq_true, reduceIte]
        simp only [hQ0Val, List.getD_cons_zero, List.getD_cons_succ]; exact T.quotMkFn_mem uu
      . by_cases h2 : m = quotLiftName
        . subst h2; rw [quot_lookup_lift] at hLook; cases hLook
          have (.intro uu (.intro vv hUs)) := list_len_two hLen; subst hUs
          rw [hQ2Val uu vv]
          simp only [KDecl.ty, KDecl.lparams, quotLiftTypeExpr, KExpr.mkApps, evalExpr, List.map_cons, List.map_nil]
          simp only [KLevel.eval, bindLevelVal, beq_self_eq_true, hNeUV, Bool.false_eq_true, reduceIte]
          simp only [hQ0Val, List.getD_cons_zero, List.getD_cons_succ]
          refine Eq.mpr (congrArg (T.Mem (T.quotLiftFn uu vv)) ?_) (T.quotLiftFn_mem uu vv)
          apply T.pi_ext; intro A _
          apply T.pi_ext; intro r _
          apply T.pi_ext; intro B hB
          apply T.pi_ext; intro f hf
          rw [quotCompat_eq r _ hf (fun _ _ => hEqVal vv _ _ _ hB)]
        . by_cases h3 : m = quotIndName
          . subst h3; rw [quot_lookup_ind] at hLook; cases hLook
            have (.intro uu hUs) := list_len_one hLen; subst hUs
            rw [hQ3Val uu]
            simp only [KDecl.ty, KDecl.lparams, quotIndTypeExpr, KExpr.mkApps, KExpr.lift, Nat.not_lt_zero, reduceIte]
            simp only [evalExpr, List.map_cons, List.map_nil, KLevel.eval, bindLevelVal, beq_self_eq_true, reduceIte]
            simp only [hQ0Val, hQ1Val, List.getD_cons_zero, List.getD_cons_succ]; exact T.quotIndFn_mem uu
          . rw [hSameOther m h0 h1 h2 h3] at hLook
            rw [hEvalOld _ _ _ (hMod.declsUsesOnly m d0 hLook).1, (hAgree m (by simp [hLook])).1]
            exact hMod.declsOk m d0 hLook lv us hLen
  . cases hL : E'.lookup m with
    | none => unfold KEnv.lookupUnfoldable at hUnf; rw [hL] at hUnf; cases hUnf
    | some d0 =>
      have hNq : forall n lp ty, Ne d0 (.quotDecl n lp ty) := by
        intro n lp ty heq; subst heq; unfold KEnv.lookupUnfoldable at hUnf; rw [hL] at hUnf; cases hUnf
      have hOldL := hNonQuot m d0 hL hNq
      have hUnfOld : E.lookupUnfoldable m = some (lp, val) := by
        unfold KEnv.lookupUnfoldable at hUnf |-; rw [hL] at hUnf; rw [hOldL]; exact hUnf
      rw [hEvalOld _ _ _ ((hMod.declsUsesOnly m d0 hOldL).2 lp val hUnfOld),
        (hAgree m (by simp [hOldL])).1]
      exact hMod.unfoldOk m lp val hUnfOld hCl lv us hLen
  . have hRu := hMod.rulesUsesOnly.1 r hr
    rw [hEvalOld _ _ _ hRu.1, hEvalOld _ _ _ hRu.2.1]
    exact hMod.recRulesOk r hr lv ns vals vs h1 (h2.agree hEvalOld hRu.2.2)
  . have hPu := hMod.rulesUsesOnly.2.1 p hp
    rw [(hAgree p.ctorName hPu.2.1).1]
    exact hMod.projRulesOk p hp lv ns vals ps fs val h1 h2 h3 h4 (ht.agree hEvalOld hPu.2.2.2)
  . have hPu := hMod.rulesUsesOnly.2.1 p hp; rw [(hAgree p.typeName hPu.1).1] at hs
    rw [hEvalOld _ _ _ hPu.2.2.1]; exact hMod.projTypeOk p hp lv ns ps vals s h1 h2 hs
  . have hEu := hMod.rulesUsesOnly.2.2 e he; rw [(hAgree e.typeName hEu.1).1] at hs
    rw [(hAgree e.ctorName hEu.2).1]; exact hMod.etaRulesOk e he ns ps s h1 h2 hs
  . have hN' := hNonQuot _ _ hN (fun _ _ _ h => by cases h)
    have hZ' := hNonQuot _ _ hZ (fun _ _ _ h => by cases h)
    have hS' := hNonQuot _ _ hS (fun _ _ _ h => by cases h)
    rw [(hAgree natName (by simp [hN'])).1, (hAgree natZeroName (by simp [hZ'])).1, (hAgree natSuccName (by simp [hS'])).1]
    exact hMod.natOk (.intro (.intro _ (.intro _ (hN'))) (.intro (.intro _ (.intro _ (hZ'))) (.intro _ (.intro _ (hS')))))
  . have hS' := hNonQuot _ _ hS (fun _ _ _ h => by cases h); rw [(hAgree stringName (by simp [hS'])).1]; exact hMod.strOk (.intro _ (.intro _ (hS')))
  . have hI' := hNonQuot _ _ hI (fun _ _ _ h => by cases h); rw [(hAgree iffName (by simp [hI'])).1]; exact hMod.iffOk (.intro _ (.intro _ (hI')))
  . have hN' := hNonQuot _ _ hN (fun _ _ _ h => by cases h); rw [(hAgree nonemptyName (by simp [hN'])).1]; exact hMod.nonemptyOk (.intro _ (.intro _ (hN')))
  . by_cases h0 : m = quotName
    . subst h0; rw [quot_lookup_quot] at hLook; cases hLook; rfl
    . by_cases h1 : m = quotMkName
      . subst h1; rw [quot_lookup_mk] at hLook; cases hLook; rfl
      . by_cases h2 : m = quotLiftName
        . subst h2; rw [quot_lookup_lift] at hLook; cases hLook; rfl
        . by_cases h3 : m = quotIndName
          . subst h3; rw [quot_lookup_ind] at hLook; cases hLook; rfl
          . rw [hSameOther m h0 h1 h2 h3] at hLook; exact hMod.declsClosed m d0 hLook
  . by_cases h0 : m = quotName
    . subst h0; rw [quot_lookup_quot] at hLook; cases hLook
      exact (.intro rfl (fun _ _ hu => by simp [KEnv.lookupUnfoldable, quot_lookup_quot] at hu))
    . by_cases h1 : m = quotMkName
      . subst h1; rw [quot_lookup_mk] at hLook; cases hLook
        exact (.intro (by simp [KDecl.ty, quotMkTypeExpr, KExpr.lift, KExpr.usesOnly, hQ0Is]) (fun _ _ hu => by simp [KEnv.lookupUnfoldable, quot_lookup_mk] at hu))
      . by_cases h2 : m = quotLiftName
        . subst h2; rw [quot_lookup_lift] at hLook; cases hLook
          have (.intro _ (.intro _ hEqL)) := hEqInd
          have hEqIs : ((E.addQuot spec).lookup eqName).isSome = true := hMono eqName (by simp [hEqL])
          exact (.intro (by simp [KDecl.ty, quotLiftTypeExpr, KExpr.mkApps, KExpr.usesOnly, hQ0Is, hEqIs]) (fun _ _ hu => by simp [KEnv.lookupUnfoldable, quot_lookup_lift] at hu))
        . by_cases h3 : m = quotIndName
          . subst h3; rw [quot_lookup_ind] at hLook; cases hLook
            exact (.intro (by simp [KDecl.ty, quotIndTypeExpr, KExpr.mkApps, KExpr.lift, KExpr.usesOnly, hQ0Is, hQ1Is]) (fun _ _ hu => by simp [KEnv.lookupUnfoldable, quot_lookup_ind] at hu))
          . rw [hSameOther m h0 h1 h2 h3] at hLook
            refine (.intro (usesOnly_mono hMono _ (hMod.declsUsesOnly m d0 hLook).1) (fun lp val hu => ?_))
            have huOld : E.lookupUnfoldable m = some (lp, val) := by
              unfold KEnv.lookupUnfoldable at hu |-; rw [hSameOther m h0 h1 h2 h3] at hu; exact hu
            exact usesOnly_mono hMono _ ((hMod.declsUsesOnly m d0 hLook).2 lp val huOld)
  . exact hMod.rulesUsesOnly.transport hMono (fun _ h => h) (fun _ h => h) (fun _ h => h)

/-! ### Relative assumptions -/

/-- Existence of the set hierarchy. This contains no assumption about environments. -/
def HasInaccessible : Prop := Nonempty UniverseTowerBase

/-- A set interpretation of the declarations and rules of a particular environment. -/
def HasSetModel (E : KEnv) : Prop :=
  ∃ (T : UniverseTowerBase) (rho : ModelEnv T), ModelsEnv T rho E

/-- Each extension prepends declarations and rules, preserving the earlier lists. -/
def EnvSuffix (E E' : KEnv) : Prop :=
  E.decls.IsSuffix E'.decls ∧ E.recRules.IsSuffix E'.recRules ∧
  E.projRules.IsSuffix E'.projRules ∧ E.etaRules.IsSuffix E'.etaRules

/--
Independent proof obligation for the inductive blocks of E. Syntactic checks on
a block alone do not establish that its constructors, eliminators and reduction
rules have a model. Require model extension only for well-formed prefixes whose
block declarations and rules actually occur in E.
-/
def SupportsInductives (E : KEnv) : Prop :=
  ∀ (E₀ : KEnv) (spec : KIndSpec), EnvExtends (E₀.addInduct spec) E →
    EnvSuffix (E₀.addInduct spec) E → EnvWF E₀ → KInductiveWF E₀ spec →
    ∀ (T : UniverseTowerBase) (rho : ModelEnv T), ModelsEnv T rho E₀ →
      ∃ rho' : ModelEnv T, ModelsEnv T rho' (E₀.addInduct spec)

private theorem SupportsInductives.restrict {E E' : KEnv}
    (h : SupportsInductives E') (hExt : EnvExtends E E') (hs : EnvSuffix E E') :
    SupportsInductives E := by
  intro E₀ spec hExt₀ hs₀
  exact h E₀ spec (env_extends_trans hExt₀ hExt)
    ⟨hs₀.1.trans hs.1, hs₀.2.1.trans hs.2.1, hs₀.2.2.1.trans hs.2.2.1, hs₀.2.2.2.trans hs.2.2.2⟩

private theorem SupportsInductives.of_cons {E : KEnv} {d : KDecl}
    (h : SupportsInductives { E with decls := d :: E.decls })
    (hFresh : E.lookup d.name = none) : SupportsInductives E := by
  refine h.restrict ⟨?_, fun _ h => h, fun _ h => h, fun _ h => h, fun h => h⟩
    ⟨List.suffix_cons _ _, List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩
  intro n d' hLook
  have hne : d.name ≠ n := by intro he; rw [← he, hFresh] at hLook; cases hLook
  simp only [KEnv.lookup, List.find?_cons, beq_false_of_ne hne]
  exact hLook

private theorem bindLevelVal_eq_of_mem (v1 v2 : KName -> Nat) (k : KName) :
    forall (ps : List KName) (ns : List Nat), ns.length = ps.length ->
      LambKernel.IR.listContains k ps = true ->
      bindLevelVal v1 ps ns k = bindLevelVal v2 ps ns k
  | [], _, _, h => by simp [LambKernel.IR.listContains] at h
  | _ :: _, [], hLen, _ => by simp at hLen
  | p :: ps, _ :: ns, hLen, hMem => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    simp only [LambKernel.IR.listContains, Bool.or_eq_true] at hMem
    unfold bindLevelVal
    by_cases hp : p == k
    . simp [hp]
    . simp only [hp, Bool.false_eq_true, reduceIte]
      have hRest : LambKernel.IR.listContains k ps = true := by
        rcases hMem with heq | hr
        . exfalso; apply hp; simp only [beq_iff_eq] at heq |-; exact heq.symm
        . exact hr
      exact bindLevelVal_eq_of_mem v1 v2 k ps ns hLen hRest

private theorem level_eval_paramsIn (v1 v2 : KName -> Nat) (ps : List KName) (ns : List Nat)
    (hLen : ns.length = ps.length) :
    forall l : KLevel, l.paramsIn ps = true ->
      l.eval (bindLevelVal v1 ps ns) = l.eval (bindLevelVal v2 ps ns)
  | .zero, _ => rfl
  | .succ u, h => by simp only [KLevel.eval, level_eval_paramsIn v1 v2 ps ns hLen u h]
  | .max u w, h | .imax u w, h => by
    simp only [KLevel.paramsIn, Bool.and_eq_true] at h
    simp only [KLevel.eval, level_eval_paramsIn v1 v2 ps ns hLen u h.1,
      level_eval_paramsIn v1 v2 ps ns hLen w h.2]
  | .param k, h => bindLevelVal_eq_of_mem v1 v2 k ps ns hLen h

private theorem evalExpr_levelsIn (T : UniverseTowerBase) (rho : ModelEnv T)
    (v1 v2 : KName -> Nat) (ps : List KName) (ns : List Nat)
    (hLen : ns.length = ps.length) :
    forall (vals : List (Val T)) (e : KExpr), e.levelsIn ps = true ->
      evalExpr T rho (bindLevelVal v1 ps ns) vals e = evalExpr T rho (bindLevelVal v2 ps ns) vals e
  | _, .bvar _, _ | _, .litNat _, _ | _, .litStr _, _ => rfl
  | _, .sort u, h => by simp only [evalExpr, level_eval_paramsIn v1 v2 ps ns hLen u h]
  | _, .const _ _, h => by
    simp only [KExpr.levelsIn, List.all_eq_true] at h; simp only [evalExpr]; congr 1
    apply List.map_congr_left; intro l hl; exact level_eval_paramsIn v1 v2 ps ns hLen l (h l hl)
  | vals, .app f a, h => by
    simp only [KExpr.levelsIn, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_levelsIn T rho v1 v2 ps ns hLen vals f h.1,
      evalExpr_levelsIn T rho v1 v2 ps ns hLen vals a h.2]
  | vals, .lam _ _ ty bd, h | vals, .forallE _ _ ty bd, h => by
    simp only [KExpr.levelsIn, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_levelsIn T rho v1 v2 ps ns hLen vals ty h.1]
    congr 1; funext x; exact evalExpr_levelsIn T rho v1 v2 ps ns hLen (x :: vals) bd h.2
  | vals, .letE _ _ _ vl bd, h => by
    simp only [KExpr.levelsIn, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_levelsIn T rho v1 v2 ps ns hLen vals vl h.1.2]
    exact evalExpr_levelsIn T rho v1 v2 ps ns hLen
      (evalExpr T rho (bindLevelVal v2 ps ns) vals vl :: vals) bd h.2
  | vals, .proj _ _ s, h => by simp only [evalExpr, evalExpr_levelsIn T rho v1 v2 ps ns hLen vals s h]

private theorem std_axioms_of_cons_fresh {E : KEnv} {d : KDecl}
    (hFresh : E.lookup d.name = none)
    (hStd : forall ax, IsAxiomIn { E with decls := d :: E.decls } ax -> IsStandardLeanAxiom ax) :
    forall ax, IsAxiomIn E ax -> IsStandardLeanAxiom ax := by
  intro ax (.intro lp0 (.intro ty0 hl))
  have hNe : Ne ax (d.name) := by intro heq; subst heq; rw [hFresh] at hl; cases hl
  have hb : (d.name == ax) = false := beq_false_of_ne hNe.symm
  exact hStd ax (.intro lp0 (.intro ty0 (by simp only [KEnv.lookup, List.find?_cons, hb]; exact hl)))

private theorem models_env_cons_val_decl {T : UniverseTowerBase}
    {rho : ModelEnv T} {E : KEnv} (hMod : ModelsEnv T rho E)
    (d : KDecl) {lp : List KName} {ty val : KExpr} {u : KLevel}
    (hLp : d.lparams = lp) (hTyEq : d.ty = ty)
    (hFresh : E.lookup d.name = none)
    (hNotInd : forall n lp ty, Ne d (.indDecl n lp ty))
    (hNotCtor : forall n ind lp ty, Ne d (.ctorDecl n ind lp ty))
    (hNotNatPrim : forall lp ty, Ne d (.axiomDecl natPrimAxiomName lp ty))
    (hTyCl : ty.isClosed = true) (hValLv : val.levelsIn lp = true)
    (hTy : WellTyped E [] ty (.sort u)) (hVal : WellTyped E [] val ty)
    (hUnfEq : forall lp0 val0,
      ({ E with decls := d :: E.decls }).lookupUnfoldable d.name = some (lp0, val0) ->
      lp0 = lp /\ val0 = val) :
    exists rho' : ModelEnv T, ModelsEnv T rho' { E with decls := d :: E.decls } := by
  have hTyU := welltyped_usesOnly (fun p hp => (hMod.rulesUsesOnly.2.1 p hp).1) hTy
  have hValU := welltyped_usesOnly (fun p hp => (hMod.rulesUsesOnly.2.1 p hp).1) hVal
  let fn : List Nat -> Val T := fun us =>
    evalExpr T rho (bindLevelVal (fun _ => 0) lp us) [] val
  refine (.intro (rho.setConst d.name fn) (models_env_cons_nonind hMod d hFresh hNotInd hNotCtor hNotNatPrim
      (by rw [hTyEq]; exact hTyCl) (by rw [hTyEq]; exact hTyU) fn ?_ ?_))
  . intro lv us hLen
    rw [hLp] at hLen; rw [hLp, hTyEq]
    dsimp only [fn]
    rw [evalExpr_levelsIn T rho (fun _ => 0) lv lp us hLen [] val hValLv]
    exact models_env_sound_wt hMod hVal (bindLevelVal lv lp us) [] trivial
  . intro lp0 val0 hu
    have (.intro hLp0 hVal0) := hUnfEq lp0 val0 hu
    rw [hLp0, hVal0]
    exact (.intro hValU (fun _ lv us hLen =>
      evalExpr_levelsIn T rho (fun _ => 0) lv lp us hLen [] val hValLv))

private theorem env_wf_models_in_tower (T : UniverseTowerBase) {E : KEnv}
    (hWF : EnvWF E)
    (hStd : forall ax, IsAxiomIn E ax -> IsStandardLeanAxiom ax) :
    SupportsInductives E → ∃ rho : ModelEnv T, ModelsEnv T rho E := by
  induction hWF with
  | nil => exact fun _ => ⟨_, models_env_empty T⟩
  | @consAxiom E n lp ty u _ hFresh _ hCl hTy hValid ih =>
    intro hSupport
    have (.intro rho hMod) := ih (std_axioms_of_cons_fresh (d := .axiomDecl n lp ty) hFresh hStd)
      (hSupport.of_cons hFresh)
    have hStdN : IsStandardLeanAxiom n := hStd n (.intro lp (.intro ty (by simp [KEnv.lookup, KDecl.name])))
    exact models_env_cons_std_axiom hMod hFresh hCl hTy hValid hStdN
  | @consDef E n lp ty val hints u _ hFresh _ hTyCl _ hValLv hTy hVal ih =>
    intro hSupport
    have (.intro rho hMod) := ih (std_axioms_of_cons_fresh (d := .defDecl n lp ty val hints) hFresh hStd)
      (hSupport.of_cons hFresh)
    exact models_env_cons_val_decl hMod (.defDecl n lp ty val hints) rfl rfl hFresh
      (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hTyCl hValLv hTy hVal
      (fun _ _ hu => by
        simp only [KEnv.lookupUnfoldable, KEnv.lookup, List.find?_cons, KDecl.name,
          beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hu
        exact (.intro hu.1.symm hu.2.symm))
  | @consThm E n lp ty val _ hFresh _ hTyCl _ hValLv hTy hVal ih =>
    intro hSupport
    have (.intro rho hMod) := ih (std_axioms_of_cons_fresh (d := .thmDecl n lp ty val) hFresh hStd)
      (hSupport.of_cons hFresh)
    exact models_env_cons_val_decl hMod (.thmDecl n lp ty val) rfl rfl hFresh
      (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hTyCl hValLv hTy hVal
      (fun _ _ hu => by
        simp only [KEnv.lookupUnfoldable, KEnv.lookup, List.find?_cons, KDecl.name,
          beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hu
        exact (.intro hu.1.symm hu.2.symm))
  | @consOpaque E n lp ty val u _ hFresh _ hTyCl _ hValLv hTy hVal ih =>
    intro hSupport
    have (.intro rho hMod) := ih (std_axioms_of_cons_fresh (d := .opaqueDecl n lp ty val) hFresh hStd)
      (hSupport.of_cons hFresh)
    exact models_env_cons_val_decl hMod (.opaqueDecl n lp ty val) rfl rfl hFresh
      (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hTyCl hValLv hTy hVal
      (fun _ _ hu => by simp [KEnv.lookupUnfoldable, KEnv.lookup] at hu)
  | @consQuot E spec _ hQWF ih =>
    intro hSupport
    have hExt := quot_env_extends hQWF
    have ⟨rho, hMod⟩ := ih (fun ax ⟨lp, ty, hl⟩ => hStd ax ⟨lp, ty, hExt.1 ax _ hl⟩)
      (hSupport.restrict hExt
        ⟨List.suffix_append _ _, List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩)
    exact models_env_cons_quot hMod hQWF
  | @consInduct E spec hE hIndWF ih =>
    intro hSupport
    have hExt := inductive_env_extends hIndWF
    have ⟨rho, hMod⟩ := ih (fun ax ⟨lp, ty, hl⟩ => hStd ax ⟨lp, ty, hExt.1 ax _ hl⟩)
      (hSupport.restrict hExt
        ⟨List.suffix_append _ _, List.suffix_append _ _, List.suffix_append _ _, List.suffix_append _ _⟩)
    exact hSupport E spec (env_extends_refl _)
      ⟨List.suffix_refl _, List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩
      hE hIndWF T rho hMod

/-- Relative model existence with an explicit obligation for inductive blocks in E. -/
theorem env_wf_has_set_model {E : KEnv} (hInacc : HasInaccessible) (hWF : EnvWF E)
    (hStd : forall ax, IsAxiomIn E ax -> IsStandardLeanAxiom ax)
    (hSupport : SupportsInductives E) : HasSetModel E := by
  obtain ⟨T⟩ := hInacc
  exact ⟨T, env_wf_models_in_tower T hWF hStd hSupport⟩

/-- Consistency: no environment admitting a set model can prove `falseTy`. -/
theorem set_model_consistent {E : KEnv} (hM : HasSetModel E) :
    Not (exists e, WellTyped E [] e falseTy) := by
  have (.intro T (.intro rho hMod)) := hM; intro (.intro e hWT)
  have hMem := (models_env_sound hMod).1 hWT (fun _ => 0) [] trivial
  simp only [falseTy, evalExpr, KLevel.eval] at hMem
  have hApp := T.app_mem (T.univ 0) (fun P => P) _ (T.propOf False) hMem (T.prop_in_u0 False)
  exact ((T.prop_mem_iff False _).mp hApp).1

end

end LambKernel.Calculus
