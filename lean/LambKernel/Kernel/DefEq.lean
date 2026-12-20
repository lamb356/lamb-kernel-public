import LambKernel.Kernel.Whnf

/-!
Stage 2 Wave B: Computable fuel-bounded `isDefEq` (pointer/structural fast path,
`DefEqCache` memoization, `letCongr` fast path, lazy delta unfolding by hint
priority, WHNF, proof irrelevance, function eta, structure eta, Nat/String
literal comparison, binder & App/Proj congruence) + `defEqStep_sound`.
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.Calculus

/-! ### Prop-Type Check & Proof Irrelevance -/

/-- Check whether `ty` has type `Sort u` with `u === 0` (`Prop`). -/
def isPropTypeOps (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (ty : KExpr) :
    Except ErrorKind (Prod Bool ArenaKernelState) :=
  match ensureSortOps ops st G ty with
  | .error _ => .ok (false, st)
  | .ok (u, st1) => .ok (levelEquiv u .zero, st1)

theorem isPropTypeOps_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {ty : KExpr} {b : Bool}
    (hInv : KernelStateInv st) (hOk : isPropTypeOps ops st G ty = .ok (b, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> WellTyped st'.env G ty (.sort .zero)) := by
  unfold isPropTypeOps at hOk
  cases hs : ensureSortOps ops st G ty with
  | error _ =>
    rw [hs] at hOk; injection hOk with hp; injection hp with hb hst; subst hb; subst hst
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  | ok p1 =>
    rw [hs] at hOk; cases p1 with | mk u st1 =>
    injection hOk with hp; injection hp with hb hst; subst hb; subst hst
    have (.intro hI1 (.intro hE1 hWT1)) := ensureSortOps_sound hOps hInv hs
    refine .intro hI1 (.intro hE1 (fun hEq => ?_))
    exact WellTyped.conv hWT1 (DefEq.sortCongr (levelEquiv_sound hEq)) WellTyped.sort

/-- Proof irrelevance: if `e1 : P`, `e2 : Q`, `P : Prop`, `P === Q`, then `e1 === e2`. -/
def tryProofIrrel (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (e1 e2 : KExpr) :
    Except ErrorKind (Prod Bool ArenaKernelState) :=
  match ops.infer st G e1 with
  | .error _ => .ok (false, st)
  | .ok (t1, st1) =>
    match isPropTypeOps ops st1 G t1 with
    | .error _ => .ok (false, st1)
    | .ok (false, st2) => .ok (false, st2)
    | .ok (true, st2) =>
      match ops.infer st2 G e2 with
      | .error _ => .ok (false, st2)
      | .ok (t2, st3) =>
        if t1 == t2 then .ok (true, st3)
        else match ops.defEq st3 G t2 t1 with
        | .error _ => .ok (false, st3)
        | .ok (ok, st4) => .ok (ok, st4)

theorem tryProofIrrel_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e1 e2 : KExpr} {b : Bool}
    (hInv : KernelStateInv st) (hOk : tryProofIrrel ops st G e1 e2 = .ok (b, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> DefEq st'.env G e1 e2) := by
  unfold tryProofIrrel at hOk
  cases h1 : ops.infer st G e1 with
  | error _ =>
    rw [h1] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  | ok p1 =>
    rw [h1] at hOk; cases p1 with | mk t1 st1 =>
    have (.intro hI1 (.intro hE1 hWT1)) := hOps.inferOk st G e1 t1 st1 hInv h1
    dsimp only at hOk
    cases hp : isPropTypeOps ops st1 G t1 with
    | error _ =>
      rw [hp] at hOk; injection hOk with h0; injection h0 with hb hs; subst hb; subst hs
      exact .intro hI1 (.intro hE1 (fun h => by cases h))
    | ok p2 =>
      rw [hp] at hOk; cases p2 with | mk isP st2 =>
      have (.intro hI2 (.intro hE2 hP)) := isPropTypeOps_sound hOps hI1 hp
      cases isP with
      | false =>
        injection hOk with h0; injection h0 with hb hs; subst hb; subst hs
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
      | true =>
        dsimp only at hOk
        cases h2 : ops.infer st2 G e2 with
        | error _ =>
          rw [h2] at hOk; injection hOk with h0; injection h0 with hb hs; subst hb; subst hs
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
        | ok p3 =>
          rw [h2] at hOk; cases p3 with | mk t2 st3 =>
          have (.intro hI3 (.intro hE3 hWT2)) := hOps.inferOk st2 G e2 t2 st3 hI2 h2
          dsimp only at hOk
          have hE13 := env_extends_trans hE1 (env_extends_trans hE2 hE3)
          by_cases heq : (t1 == t2) = true
          . simp only [heq, reduceIte] at hOk
            injection hOk with h0; injection h0 with hb hs; subst hb; subst hs
            rw [<- beq_iff_eq.mp heq] at hWT2
            exact .intro hI3 (.intro hE13 (fun _ =>
              DefEq.proofIrrel (wellTyped_mono hE3 (hP rfl))
                (wellTyped_mono (env_extends_trans hE2 hE3) hWT1) hWT2))
          . simp only [heq, Bool.false_eq_true, reduceIte] at hOk
            cases hd : ops.defEq st3 G t2 t1 with
            | error _ =>
              rw [hd] at hOk; injection hOk with h0; injection h0 with hb hs; subst hb; subst hs
              exact .intro hI3 (.intro hE13 (fun h => by cases h))
            | ok p4 =>
              rw [hd] at hOk; cases p4 with | mk ok4 st4 =>
              injection hOk with h0; injection h0 with hb hs; subst hb; subst hs
              have (.intro hI4 (.intro hE4 hDE4)) := hOps.defEqOk st3 G t2 t1 ok4 st4 hI3 hd
              refine .intro hI4 (.intro (env_extends_trans hE13 hE4) (fun hTrue => ?_))
              have hP4 := wellTyped_mono (env_extends_trans hE3 hE4) (hP rfl)
              have hW1 := wellTyped_mono (env_extends_trans hE2 (env_extends_trans hE3 hE4)) hWT1
              have hW2 := WellTyped.conv (wellTyped_mono hE4 hWT2) (hDE4 hTrue) hP4
              exact DefEq.proofIrrel hP4 hW1 hW2

/-! ### Pairwise Argument Comparison & Lazy Delta Unfolding -/

/-- Pairwise `isDefEq` on two expression lists of equal length. -/
def defEqArgsList (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) :
    List KExpr -> List KExpr -> Except ErrorKind (Prod Bool ArenaKernelState)
  | [], [] => .ok (true, st)
  | x :: xs, y :: ys =>
    if x == y then defEqArgsList ops st G xs ys
    else match ops.defEq st G x y with
    | .error err => .error err
    | .ok (false, st1) => .ok (false, st1)
    | .ok (true, st1) => defEqArgsList ops st1 G xs ys
  | _, _ => .ok (false, st)

theorem defEqArgsList_sound {ops : KernelOps} (hOps : OpsSound ops) (G : KCtx) :
    forall xs ys st b st', KernelStateInv st ->
      defEqArgsList ops st G xs ys = .ok (b, st') ->
      KernelStateInv st' /\ EnvExtends st.env st'.env /\
      (b = true -> xs.length = ys.length /\
        forall i, i < xs.length -> DefEq st'.env G (xs.getD i (.bvar 0)) (ys.getD i (.bvar 0)))
  | [], [], st, b, st', hInv, hOk => by
    unfold defEqArgsList at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun _ => .intro rfl (fun _ hi => by cases hi)))
  | _ :: _, [], st, b, st', hInv, hOk | [], _ :: _, st, b, st', hInv, hOk => by
    unfold defEqArgsList at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  | x :: xs, y :: ys, st, b, st', hInv, hOk => by
    unfold defEqArgsList at hOk
    by_cases heq : (x == y) = true
    . simp only [heq, reduceIte] at hOk
      have (.intro hI1 (.intro hE1 hR)) := defEqArgsList_sound hOps G xs ys st b st' hInv hOk
      refine .intro hI1 (.intro hE1 (fun hb => ?_))
      have (.intro hLen hPt) := hR hb
      refine .intro (by simp [hLen]) (fun i hi => ?_)
      cases i with
      | zero => rw [beq_iff_eq.mp heq]; exact DefEq.refl
      | succ k => exact hPt k (by simp at hi; omega)
    . simp only [heq, Bool.false_eq_true, reduceIte] at hOk
      cases hd : ops.defEq st G x y with
      | error err => rw [hd] at hOk; cases hOk
      | ok p1 =>
        rw [hd] at hOk; cases p1 with | mk ok1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G x y ok1 st1 hInv hd
        cases ok1 with
        | false =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hI1 (.intro hE1 (fun h => by cases h))
        | true =>
          have (.intro hI2 (.intro hE2 hR)) := defEqArgsList_sound hOps G xs ys st1 b st' hI1 hOk
          refine .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun hb => ?_))
          have (.intro hLen hPt) := hR hb
          refine .intro (by simp [hLen]) (fun i hi => ?_)
          cases i with
          | zero => exact defEq_mono hE2 (hDE1 rfl)
          | succ k => exact hPt k (by simp at hi; omega)

/-- Priority ordering on reducibility hints (`abbrev` > higher `regular` > lower `regular`). -/
def hintPrio : KHint -> Prod Nat Nat
  | .abbrevHint => (2, 0)
  | .regular h => (1, h)
  | .opaqueHint => (0, 0)

def prioCmp (a b : Prod Nat Nat) : Ordering :=
  if a.1 < b.1 then .lt else if b.1 < a.1 then .gt
  else if a.2 < b.2 then .lt else if b.2 < a.2 then .gt else .eq

/-- Attempt one head delta-unfolding step on `e` (returning unfolded expr and hint). -/
def tryDeltaStepOne (st : ArenaKernelState) (e : KExpr) : Option (Prod KExpr KHint) :=
  let (h, args) := splitAppSpine e
  match h with
  | .const n us =>
    match stLookupUnfoldable st n with
    | some (lp, val, hint) =>
      if us.length == lp.length && val.isClosed then
        some (KExpr.mkApps (val.substLevels lp us) args, hint)
      else none
    | none => none
  | _ => none

theorem tryDeltaStepOne_sound {st : ArenaKernelState} {G : KCtx} {e e' : KExpr} {hint : KHint}
    (hInv : KernelStateInv st) (hOk : tryDeltaStepOne st e = some (e', hint)) :
    DefEq st.env G e e' := by
  unfold tryDeltaStepOne at hOk
  have hSp := mkApps_splitAppSpine e
  cases hSplit : splitAppSpine e with | mk h args =>
  rw [hSplit] at hOk hSp; dsimp only at hOk hSp
  cases h with
  | const n us =>
    dsimp only at hOk
    cases hu : stLookupUnfoldable st n with
    | none => rw [hu] at hOk; cases hOk
    | some p =>
      rw [hu] at hOk; cases p with | mk lp r => cases r with | mk val hi =>
      dsimp only at hOk
      by_cases hc : (us.length == lp.length && val.isClosed) = true
      . simp only [hc, reduceIte] at hOk; injection hOk with hp; injection hp with he _
        subst he; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [<- hSp]
        exact defEq_mkApps_head (DefEq.delta (stLookupUnfoldable_sound hInv hu) hc.1 hc.2) args
      . simp only [hc, Bool.false_eq_true, reduceIte] at hOk; cases hOk
  | _ => cases hOk

/-! ### Function Eta, Structure Eta, and Literal Comparisons -/

/-- Function eta: compare `.lam n bi A body` against `f`. -/
def tryFunEta (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (n : KName) (bi : KBinderInfo) (A body f : KExpr) :
    Except ErrorKind (Prod Bool ArenaKernelState) :=
  match ops.infer st G f with
  | .error _ => .ok (false, st)
  | .ok (fTy, st1) =>
    match ops.whnf true st1 G fTy with
    | .error _ => .ok (false, st1)
    | .ok (.forallE _ _ A' B', st2) =>
      match ops.defEq st2 G A A' with
      | .error _ => .ok (false, st2)
      | .ok (false, st3) => .ok (false, st3)
      | .ok (true, st3) =>
        let piTy := KExpr.forallE n bi A B'
        match ensureSortOps ops st3 G piTy with
        | .error _ => .ok (false, st3)
        | .ok (_, st4) =>
          ops.defEq st4 (A :: G) body (.app (f.lift 1 0) (.bvar 0))
    | .ok (_, st2) => .ok (false, st2)

theorem tryFunEta_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {n : KName} {bi : KBinderInfo} {A body f : KExpr} {b : Bool}
    (hInv : KernelStateInv st) (hOk : tryFunEta ops st G n bi A body f = .ok (b, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> DefEq st'.env G (.lam n bi A body) f) := by
  unfold tryFunEta at hOk
  cases hi : ops.infer st G f with
  | error _ =>
    rw [hi] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  | ok p1 =>
    rw [hi] at hOk; cases p1 with | mk fTy st1 =>
    have (.intro hI1 (.intro hE1 hWT1)) := hOps.inferOk st G f fTy st1 hInv hi
    dsimp only at hOk
    cases hw : ops.whnf true st1 G fTy with
    | error _ =>
      rw [hw] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hI1 (.intro hE1 (fun h => by cases h))
    | ok p2 =>
      rw [hw] at hOk; cases p2 with | mk w st2 =>
      have (.intro hI2 (.intro hE2 hDEw)) := hOps.whnfOk true st1 G fTy w st2 hI1 hw
      cases w with
      | forallE n' bi' A' B' =>
        dsimp only at hOk
        cases hda : ops.defEq st2 G A A' with
        | error _ =>
          rw [hda] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
        | ok p3 =>
          rw [hda] at hOk; cases p3 with | mk okA st3 =>
          have (.intro hI3 (.intro hE3 hDEA)) := hOps.defEqOk st2 G A A' okA st3 hI2 hda
          cases okA with
          | false =>
            injection hOk with hp; injection hp with hb hs; subst hb; subst hs
            exact .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3) (fun h => by cases h))
          | true =>
            dsimp only at hOk
            cases hsrt : ensureSortOps ops st3 G (.forallE n bi A B') with
            | error _ =>
              rw [hsrt] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
              exact .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3) (fun h => by cases h))
            | ok p4 =>
              rw [hsrt] at hOk; cases p4 with | mk u st4 =>
              have (.intro hI4 (.intro hE4 hPiSrt)) := ensureSortOps_sound hOps hI3 hsrt
              dsimp only at hOk
              have (.intro hI5 (.intro hE5 hDEb)) := hOps.defEqOk st4 (A :: G) body _ b st' hI4 hOk
              have hE15 := env_extends_trans (env_extends_trans (env_extends_trans (env_extends_trans hE1 hE2) hE3) hE4) hE5
              refine .intro hI5 (.intro hE15 (fun hTrue => ?_))
              have hE35 := env_extends_trans hE4 hE5
              have hE25 := env_extends_trans hE3 hE35
              have hPiEq : DefEq st'.env G (.forallE n' bi' A' B') (.forallE n bi A B') :=
                DefEq.symm (DefEq.forallCongr (defEq_mono hE35 (hDEA rfl)) DefEq.refl)
              have hFTy : WellTyped st'.env G f (.forallE n bi A B') :=
                WellTyped.conv (wellTyped_mono (env_extends_trans hE2 hE25) hWT1)
                  (DefEq.trans (defEq_mono hE25 hDEw) hPiEq) (wellTyped_mono hE5 hPiSrt)
              exact DefEq.trans (DefEq.lamCongr DefEq.refl (hDEb hTrue)) (DefEq.funEta hFTy)
      | _ =>
        injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))

/-- Find a matching `KStructEtaRule` by constructor name. -/
def findEtaRule (cname : KName) : List KStructEtaRule -> Option KStructEtaRule
  | [] => none
  | e :: es => if e.ctorName == cname then some e else findEtaRule cname es

theorem findEtaRule_mem {cname : KName} :
    forall {rules : List KStructEtaRule} {e : KStructEtaRule},
      findEtaRule cname rules = some e -> Membership.mem rules e /\ e.ctorName = cname
  | [], _, h => by cases h
  | r :: rs, e, h => by
    unfold findEtaRule at h
    by_cases hc : (r.ctorName == cname) = true
    . simp only [hc, reduceIte] at h; injection h with heq; subst heq
      exact .intro (List.Mem.head _) (beq_iff_eq.mp hc)
    . simp only [hc, Bool.false_eq_true, reduceIte] at h
      have (.intro hm he) := findEtaRule_mem h
      exact .intro (List.Mem.tail _ hm) he

/-- Check structure eta: `mkApps (.const ctor us) cargs === s`. -/
def tryStructEta (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (ctorE s : KExpr) :
    Except ErrorKind (Prod Bool ArenaKernelState) :=
  let (ch, cargs) := splitAppSpine ctorE
  match ch with
  | .const cname us =>
    match findEtaRule cname st.env.etaRules with
    | none => .ok (false, st)
    | some er =>
      if us.length != er.lparams.length || cargs.length != er.numParams + er.numFields then
        .ok (false, st)
      else match ops.infer st G s with
      | .error _ => .ok (false, st)
      | .ok (sTy, st1) =>
        match ops.whnf true st1 G sTy with
        | .error _ => .ok (false, st1)
        | .ok (sTyW, st2) =>
          let (sh, sparams) := splitAppSpine sTyW
          match sh with
          | .const tn us' =>
            if tn != er.typeName || !levelListEquiv us us' || sparams.length != er.numParams then
              .ok (false, st2)
            else match ensureSortOps ops st2 G sTyW with
            | .error _ => .ok (false, st2)
            | .ok (_, st3) =>
              let projs := (List.range er.numFields).map (fun i => KExpr.proj er.typeName i s)
              defEqArgsList ops st3 G cargs (sparams ++ projs)
          | _ => .ok (false, st2)
  | _ => .ok (false, st)

theorem tryStructEta_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {ctorE s : KExpr} {b : Bool}
    (hInv : KernelStateInv st) (hOk : tryStructEta ops st G ctorE s = .ok (b, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> DefEq st'.env G ctorE s) := by
  unfold tryStructEta at hOk
  have hSpC := mkApps_splitAppSpine ctorE
  cases hSplitC : splitAppSpine ctorE with | mk ch cargs =>
  rw [hSplitC] at hOk hSpC; dsimp only at hOk hSpC
  cases ch with
  | const cname us =>
    dsimp only at hOk
    cases hf : findEtaRule cname st.env.etaRules with
    | none =>
      rw [hf] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
    | some er =>
      rw [hf] at hOk; have (.intro hErMem hErC) := findEtaRule_mem hf
      by_cases hBad1 : (us.length != er.lparams.length || cargs.length != er.numParams + er.numFields) = true
      . simp only [hBad1, reduceIte] at hOk
        injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
      . simp only [hBad1, Bool.false_eq_true, reduceIte] at hOk
        have hLenU : us.length = er.lparams.length := by
          cases h : (us.length != er.lparams.length)
          . simp only [bne_eq_false_iff_eq] at h; exact h
          . simp [h] at hBad1
        cases hi : ops.infer st G s with
        | error _ =>
          rw [hi] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
        | ok p1 =>
          rw [hi] at hOk; cases p1 with | mk sTy st1 =>
          have (.intro hI1 (.intro hE1 hWT1)) := hOps.inferOk st G s sTy st1 hInv hi
          dsimp only at hOk
          cases hw : ops.whnf true st1 G sTy with
          | error _ =>
            rw [hw] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
            exact .intro hI1 (.intro hE1 (fun h => by cases h))
          | ok p2 =>
            rw [hw] at hOk; cases p2 with | mk sTyW st2 =>
            dsimp only at hOk
            have (.intro hI2 (.intro hE2 hDEw)) := hOps.whnfOk true st1 G sTy sTyW st2 hI1 hw
            have hSpS := mkApps_splitAppSpine sTyW
            cases hSplitS : splitAppSpine sTyW with | mk sh sparams =>
            rw [hSplitS] at hOk hSpS; dsimp only at hOk hSpS
            cases sh with
            | const tn us' =>
              dsimp only at hOk
              by_cases hBad2 : (tn != er.typeName || !levelListEquiv us us' || sparams.length != er.numParams) = true
              . simp only [hBad2, reduceIte] at hOk
                injection hOk with hp; injection hp with hb hs; subst hb; subst hs
                exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
              . simp only [hBad2, Bool.false_eq_true, reduceIte] at hOk
                have hTn : tn = er.typeName := by
                  cases h : (tn != er.typeName)
                  . simp only [bne_eq_false_iff_eq] at h; exact h
                  . simp [h] at hBad2
                have hLv : levelListEquiv us us' = true := by
                  cases h : levelListEquiv us us'
                  . simp [h] at hBad2
                  . rfl
                have hLp : sparams.length = er.numParams := by
                  cases h : (sparams.length != er.numParams)
                  . simp only [bne_eq_false_iff_eq] at h; exact h
                  . simp [h] at hBad2
                cases hsrt : ensureSortOps ops st2 G sTyW with
                | error _ =>
                  rw [hsrt] at hOk; injection hOk with hp; injection hp with hb hs; subst hb; subst hs
                  exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
                | ok p3 =>
                  rw [hsrt] at hOk; cases p3 with | mk u st3 =>
                  have (.intro hI3 (.intro hE3 hSrt3)) := ensureSortOps_sound hOps hI2 hsrt
                  dsimp only at hOk
                  have (.intro hI4 (.intro hE4 hArgs)) := defEqArgsList_sound hOps G cargs _ st3 b st' hI3 hOk
                  have hE14 := env_extends_trans (env_extends_trans (env_extends_trans hE1 hE2) hE3) hE4
                  refine .intro hI4 (.intro hE14 (fun hTrue => ?_))
                  have (.intro hLenA hPtA) := hArgs hTrue
                  have (.intro hLenU' hPtU) := levelListEquiv_sound hLv
                  have hC : DefEq st'.env G (.const er.ctorName us) (.const er.ctorName us') :=
                    DefEq.constCongr hLenU' hPtU
                  have hApp : DefEq st'.env G ctorE
                      (KExpr.mkApps (.const er.ctorName us')
                        (sparams ++ (List.range er.numFields).map (fun i => KExpr.proj er.typeName i s))) := by
                    rw [<- hSpC, <- hErC]; exact defEq_mkApps_args hC hLenA hPtA
                  have hSWT : WellTyped st'.env G s (KExpr.mkApps (.const er.typeName us') sparams) := by
                    rw [<- hTn, hSpS]
                    exact WellTyped.conv (wellTyped_mono (env_extends_trans hE2 (env_extends_trans hE3 hE4)) hWT1)
                      (defEq_mono (env_extends_trans hE3 hE4) hDEw) (wellTyped_mono hE4 hSrt3)
                  have hEta := DefEq.structEta (hE14.2.2.2.1 er hErMem) (by omega) hLp hSWT
                  exact DefEq.trans hApp hEta
            | _ =>
              injection hOk with hp; injection hp with hb hs; subst hb; subst hs
              exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => by cases h))
  | _ =>
    injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))

/-- Compare a `Nat` literal against `Nat.zero` / `Nat.succ x`. -/
def tryDefEqNatLit (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (k : Nat) (other : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  if !hasNatIndBool st then .ok (false, st)
  else match k, other with
  | 0, .const n [] => .ok (n == natZeroName, st)
  | k' + 1, .app (.const n []) x =>
    if n == natSuccName then ops.defEq st G (.litNat k') x else .ok (false, st)
  | _, _ => .ok (false, st)

theorem tryDefEqNatLit_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {k : Nat} {other : KExpr} {b : Bool}
    (hInv : KernelStateInv st) (hOk : tryDefEqNatLit ops st G k other = .ok (b, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> DefEq st'.env G (.litNat k) other) := by
  unfold tryDefEqNatLit at hOk
  by_cases hNoNat : (!hasNatIndBool st) = true
  . simp only [hNoNat, reduceIte] at hOk
    injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  . simp only [hNoNat, Bool.false_eq_true, reduceIte] at hOk
    have hNat : HasNatInd st.env := by
      have hb : hasNatIndBool st = true := by cases h : hasNatIndBool st <;> simp [h] at hNoNat; rfl
      exact hasNatIndBool_sound hInv hb
    match k, other with
    | 0, .const n [] =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun h => by
        rw [beq_iff_eq.mp h]; exact DefEq.symm (DefEq.natZero hNat)))
    | k' + 1, .app (.const n []) x =>
      dsimp only at hOk
      by_cases hn : (n == natSuccName) = true
      . simp only [hn, reduceIte] at hOk
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G (.litNat k') x b st' hInv hOk
        refine .intro hI1 (.intro hE1 (fun hTrue => ?_))
        rw [beq_iff_eq.mp hn]
        exact DefEq.trans (DefEq.symm (DefEq.natSucc (hasNatInd_mono hE1 hNat)))
          (DefEq.appCongr DefEq.refl (hDE1 hTrue))
      . simp only [hn, Bool.false_eq_true, reduceIte] at hOk
        injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
    | 0, .bvar _ | 0, .sort _ | 0, .const _ (_ :: _) | 0, .app _ _ | 0, .lam _ _ _ _
    | 0, .forallE _ _ _ _ | 0, .letE _ _ _ _ _ | 0, .litNat _ | 0, .litStr _ | 0, .proj _ _ _
    | _ + 1, .bvar _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .lam _ _ _ _
    | _ + 1, .forallE _ _ _ _ | _ + 1, .letE _ _ _ _ _ | _ + 1, .litNat _ | _ + 1, .litStr _
    | _ + 1, .proj _ _ _ | _ + 1, .app (.bvar _) _ | _ + 1, .app (.sort _) _
    | _ + 1, .app (.const _ (_ :: _)) _ | _ + 1, .app (.app _ _) _ | _ + 1, .app (.lam _ _ _ _) _
    | _ + 1, .app (.forallE _ _ _ _) _ | _ + 1, .app (.letE _ _ _ _ _) _ | _ + 1, .app (.litNat _) _
    | _ + 1, .app (.litStr _) _ | _ + 1, .app (.proj _ _ _) _ =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))

/-- Compare a `String` literal against `String.mk ...` via `DefEq.strExpand`. -/
def tryDefEqStrLit (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (s : String) (other : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  if !hasIndDeclBool st stringName then .ok (false, st)
  else match other with
  | .app (.const n []) _ =>
    if n == stringMkName then
      match ensureNatPrim st with
      | .error err => .error err
      | .ok st1 => ops.defEq st1 G (expandStrLitExpr s) other
    else .ok (false, st)
  | _ => .ok (false, st)

theorem tryDefEqStrLit_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {s : String} {other : KExpr} {b : Bool}
    (hInv : KernelStateInv st) (hOk : tryDefEqStrLit ops st G s other = .ok (b, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (b = true -> DefEq st'.env G (.litStr s) other) := by
  unfold tryDefEqStrLit at hOk
  by_cases hNo : (!hasIndDeclBool st stringName) = true
  . simp only [hNo, reduceIte] at hOk
    injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  . simp only [hNo, Bool.false_eq_true, reduceIte] at hOk
    have hStr : HasIndDecl st.env stringName := by
      have hb : hasIndDeclBool st stringName = true := by
        cases h : hasIndDeclBool st stringName <;> simp [h] at hNo; rfl
      exact hasIndDeclBool_sound hInv hb
    cases other with
    | app fn arg =>
      cases fn with
      | const n us =>
        cases us with
        | nil =>
          dsimp only at hOk
          by_cases hn : (n == stringMkName) = true
          . simp only [hn, reduceIte] at hOk
            cases hp : ensureNatPrim st with
            | error err => rw [hp] at hOk; cases hOk
            | ok st1 =>
              rw [hp] at hOk
              have (.intro hI1 (.intro hE1 hAx)) := ensureNatPrim_inv hInv hp
              have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 G (expandStrLitExpr s) _ b st' hI1 hOk
              exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun hTrue =>
                DefEq.trans (DefEq.strExpand (isAxiomIn_mono hE2 hAx)
                  (hasIndDecl_mono (env_extends_trans hE1 hE2) hStr)) (hDE2 hTrue)))
          . simp only [hn, Bool.false_eq_true, reduceIte] at hOk
            injection hOk with hp; injection hp with hb hs; subst hb; subst hs
            exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
        | cons _ _ =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
      | _ =>
        injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
    | _ =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))

/-! ### Structural Conversion, Lazy Delta, and Main `defEqStep` -/

/-- Try function eta or structure eta (both directions) after structural mismatch. -/
def defEqFallbackEta (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (a b : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  match a, b with
  | .lam n bi A body, f => tryFunEta ops st G n bi A body f
  | f, .lam n bi A body => tryFunEta ops st G n bi A body f
  | .litNat k, other => tryDefEqNatLit ops st G k other
  | other, .litNat k => tryDefEqNatLit ops st G k other
  | .litStr s, other => tryDefEqStrLit ops st G s other
  | other, .litStr s => tryDefEqStrLit ops st G s other
  | a, b =>
    match tryStructEta ops st G a b with
    | .error err => .error err
    | .ok (true, st1) => .ok (true, st1)
    | .ok (false, st1) => tryStructEta ops st1 G b a

theorem defEqFallbackEta_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {a b : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : defEqFallbackEta ops st G a b = .ok (ok, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G a b) := by
  unfold defEqFallbackEta at hOk
  have hStructBoth : forall (x y : KExpr),
      (match tryStructEta ops st G x y with
       | Except.error err => Except.error err
       | Except.ok (true, st1) => Except.ok (true, st1)
       | Except.ok (false, st1) => tryStructEta ops st1 G y x) = .ok (ok, st') ->
      KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G x y) := by
    intro x y hM
    cases h1 : tryStructEta ops st G x y with
    | error err => rw [h1] at hM; cases hM
    | ok p1 =>
      rw [h1] at hM; cases p1 with | mk o1 st1 =>
      have (.intro hI1 (.intro hE1 hDE1)) := tryStructEta_sound hOps hInv h1
      cases o1 with
      | true =>
        dsimp only at hM; injection hM with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hI1 (.intro hE1 hDE1)
      | false =>
        dsimp only at hM
        have (.intro hI2 (.intro hE2 hDE2)) := tryStructEta_sound hOps hI1 hM
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => DefEq.symm (hDE2 h)))
  match a, b with
  | .lam n bi A body, f => exact tryFunEta_sound hOps hInv hOk
  | .bvar _, .lam n bi A body | .sort _, .lam n bi A body | .const _ _, .lam n bi A body
  | .app _ _, .lam n bi A body | .forallE _ _ _ _, .lam n bi A body | .letE _ _ _ _ _, .lam n bi A body
  | .litNat _, .lam n bi A body | .litStr _, .lam n bi A body | .proj _ _ _, .lam n bi A body =>
    have (.intro hI (.intro hE hDE)) := tryFunEta_sound hOps hInv hOk
    exact .intro hI (.intro hE (fun h => DefEq.symm (hDE h)))
  | .litNat k, .bvar _ | .litNat k, .sort _ | .litNat k, .const _ _ | .litNat k, .app _ _
  | .litNat k, .forallE _ _ _ _ | .litNat k, .letE _ _ _ _ _ | .litNat k, .litNat _
  | .litNat k, .litStr _ | .litNat k, .proj _ _ _ =>
    exact tryDefEqNatLit_sound hOps hInv hOk
  | .bvar _, .litNat k | .sort _, .litNat k | .const _ _, .litNat k | .app _ _, .litNat k
  | .forallE _ _ _ _, .litNat k | .letE _ _ _ _ _, .litNat k | .litStr _, .litNat k
  | .proj _ _ _, .litNat k =>
    have (.intro hI (.intro hE hDE)) := tryDefEqNatLit_sound hOps hInv hOk
    exact .intro hI (.intro hE (fun h => DefEq.symm (hDE h)))
  | .litStr s, .bvar _ | .litStr s, .sort _ | .litStr s, .const _ _ | .litStr s, .app _ _
  | .litStr s, .forallE _ _ _ _ | .litStr s, .letE _ _ _ _ _ | .litStr s, .litStr _
  | .litStr s, .proj _ _ _ =>
    exact tryDefEqStrLit_sound hOps hInv hOk
  | .bvar _, .litStr s | .sort _, .litStr s | .const _ _, .litStr s | .app _ _, .litStr s
  | .forallE _ _ _ _, .litStr s | .letE _ _ _ _ _, .litStr s | .proj _ _ _, .litStr s =>
    have (.intro hI (.intro hE hDE)) := tryDefEqStrLit_sound hOps hInv hOk
    exact .intro hI (.intro hE (fun h => DefEq.symm (hDE h)))
  | .bvar _, .bvar _ | .bvar _, .sort _ | .bvar _, .const _ _ | .bvar _, .app _ _
  | .bvar _, .forallE _ _ _ _ | .bvar _, .letE _ _ _ _ _ | .bvar _, .proj _ _ _
  | .sort _, .bvar _ | .sort _, .sort _ | .sort _, .const _ _ | .sort _, .app _ _
  | .sort _, .forallE _ _ _ _ | .sort _, .letE _ _ _ _ _ | .sort _, .proj _ _ _
  | .const _ _, .bvar _ | .const _ _, .sort _ | .const _ _, .const _ _ | .const _ _, .app _ _
  | .const _ _, .forallE _ _ _ _ | .const _ _, .letE _ _ _ _ _ | .const _ _, .proj _ _ _
  | .app _ _, .bvar _ | .app _ _, .sort _ | .app _ _, .const _ _ | .app _ _, .app _ _
  | .app _ _, .forallE _ _ _ _ | .app _ _, .letE _ _ _ _ _ | .app _ _, .proj _ _ _
  | .forallE _ _ _ _, .bvar _ | .forallE _ _ _ _, .sort _ | .forallE _ _ _ _, .const _ _
  | .forallE _ _ _ _, .app _ _ | .forallE _ _ _ _, .forallE _ _ _ _ | .forallE _ _ _ _, .letE _ _ _ _ _
  | .forallE _ _ _ _, .proj _ _ _
  | .letE _ _ _ _ _, .bvar _ | .letE _ _ _ _ _, .sort _ | .letE _ _ _ _ _, .const _ _
  | .letE _ _ _ _ _, .app _ _ | .letE _ _ _ _ _, .forallE _ _ _ _ | .letE _ _ _ _ _, .letE _ _ _ _ _
  | .letE _ _ _ _ _, .proj _ _ _
  | .proj _ _ _, .bvar _ | .proj _ _ _, .sort _ | .proj _ _ _, .const _ _ | .proj _ _ _, .app _ _
  | .proj _ _ _, .forallE _ _ _ _ | .proj _ _ _, .letE _ _ _ _ _ | .proj _ _ _, .proj _ _ _ =>
    exact hStructBoth _ _ hOk

/-- Compare two expressions structurally on full WHNF'd terms (`<= 20` lines). -/
def defEqStruct (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (a b : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  if a == b then .ok (true, st)
  else match a, b with
  | .sort u, .sort v => .ok (levelEquiv u v, st)
  | .const n1 us1, .const n2 us2 => .ok (n1 == n2 && levelListEquiv us1 us2, st)
  | .lam _ _ t1 b1, .lam _ _ t2 b2 | .forallE _ _ t1 b1, .forallE _ _ t2 b2 =>
    match ops.defEq st G t1 t2 with
    | .error err => .error err
    | .ok (false, st1) => .ok (false, st1)
    | .ok (true, st1) => ops.defEq st1 (t1 :: G) b1 b2
  | .proj tn1 i1 s1, .proj tn2 i2 s2 =>
    if tn1 == tn2 && i1 == i2 then ops.defEq st G s1 s2 else .ok (false, st)
  | .app f1 a1, .app f2 a2 =>
    match ops.defEq st G f1 f2 with
    | .error err => .error err
    | .ok (true, st1) =>
      match ops.defEq st1 G a1 a2 with
      | .error err => .error err
      | .ok (true, st2) => .ok (true, st2)
      | .ok (false, st2) => defEqFallbackEta ops st2 G (.app f1 a1) (.app f2 a2)
    | .ok (false, st1) => defEqFallbackEta ops st1 G (.app f1 a1) (.app f2 a2)
  | a, b => defEqFallbackEta ops st G a b

theorem defEqStruct_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {a b : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : defEqStruct ops st G a b = .ok (ok, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G a b) := by
  unfold defEqStruct at hOk
  by_cases hEq : (a == b) = true
  . simp only [hEq, reduceIte] at hOk
    injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    rw [beq_iff_eq.mp hEq]; exact .intro hInv (.intro (env_extends_refl _) (fun _ => DefEq.refl))
  . simp only [hEq, Bool.false_eq_true, reduceIte] at hOk
    match a, b with
    | .sort u, .sort v =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun h => DefEq.sortCongr (levelEquiv_sound h)))
    | .const n1 us1, .const n2 us2 =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      refine .intro hInv (.intro (env_extends_refl _) (fun h => ?_))
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]; have (.intro hl hp) := levelListEquiv_sound h.2; exact DefEq.constCongr hl hp
    | .lam _ _ t1 b1, .lam _ _ t2 b2 =>
      dsimp only at hOk
      cases hd1 : ops.defEq st G t1 t2 with
      | error err => rw [hd1] at hOk; cases hOk
      | ok p1 =>
        rw [hd1] at hOk; cases p1 with | mk o1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G t1 t2 o1 st1 hInv hd1
        cases o1 with
        | false =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hI1 (.intro hE1 (fun h => by cases h))
        | true =>
          have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 (t1 :: G) b1 b2 ok st' hI1 hOk
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h =>
            DefEq.lamCongr (defEq_mono hE2 (hDE1 rfl)) (hDE2 h)))
    | .forallE _ _ t1 b1, .forallE _ _ t2 b2 =>
      dsimp only at hOk
      cases hd1 : ops.defEq st G t1 t2 with
      | error err => rw [hd1] at hOk; cases hOk
      | ok p1 =>
        rw [hd1] at hOk; cases p1 with | mk o1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G t1 t2 o1 st1 hInv hd1
        cases o1 with
        | false =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hI1 (.intro hE1 (fun h => by cases h))
        | true =>
          have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 (t1 :: G) b1 b2 ok st' hI1 hOk
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h =>
            DefEq.forallCongr (defEq_mono hE2 (hDE1 rfl)) (hDE2 h)))
    | .proj tn1 i1 s1, .proj tn2 i2 s2 =>
      dsimp only at hOk
      by_cases hc : (tn1 == tn2 && i1 == i2) = true
      . simp only [hc, reduceIte] at hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G s1 s2 ok st' hInv hOk
        rw [hc.1, hc.2]; exact .intro hI1 (.intro hE1 (fun h => DefEq.projCongr (hDE1 h)))
      . simp only [hc, Bool.false_eq_true, reduceIte] at hOk
        injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
    | .app f1 a1, .app f2 a2 =>
      dsimp only at hOk
      cases hd1 : ops.defEq st G f1 f2 with
      | error err => rw [hd1] at hOk; cases hOk
      | ok p1 =>
        rw [hd1] at hOk; cases p1 with | mk o1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G f1 f2 o1 st1 hInv hd1
        cases o1 with
        | false =>
          have (.intro hI2 (.intro hE2 hDE2)) := defEqFallbackEta_sound hOps hI1 hOk
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2) hDE2)
        | true =>
          dsimp only at hOk
          cases hd2 : ops.defEq st1 G a1 a2 with
          | error err => rw [hd2] at hOk; cases hOk
          | ok p2 =>
            rw [hd2] at hOk; cases p2 with | mk o2 st2 =>
            have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 G a1 a2 o2 st2 hI1 hd2
            cases o2 with
            | true =>
              injection hOk with hp; injection hp with hb hs; subst hb; subst hs
              exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun _ =>
                DefEq.appCongr (defEq_mono hE2 (hDE1 rfl)) (hDE2 rfl)))
            | false =>
              have (.intro hI3 (.intro hE3 hDE3)) := defEqFallbackEta_sound hOps hI2 hOk
              exact .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3) hDE3)
    | .bvar _, _ | .sort _, .bvar _ | .sort _, .const _ _ | .sort _, .app _ _ | .sort _, .lam _ _ _ _
    | .sort _, .forallE _ _ _ _ | .sort _, .letE _ _ _ _ _ | .sort _, .litNat _ | .sort _, .litStr _
    | .sort _, .proj _ _ _
    | .const _ _, .bvar _ | .const _ _, .sort _ | .const _ _, .app _ _ | .const _ _, .lam _ _ _ _
    | .const _ _, .forallE _ _ _ _ | .const _ _, .letE _ _ _ _ _ | .const _ _, .litNat _
    | .const _ _, .litStr _ | .const _ _, .proj _ _ _
    | .app _ _, .bvar _ | .app _ _, .sort _ | .app _ _, .const _ _ | .app _ _, .lam _ _ _ _
    | .app _ _, .forallE _ _ _ _ | .app _ _, .letE _ _ _ _ _ | .app _ _, .litNat _
    | .app _ _, .litStr _ | .app _ _, .proj _ _ _
    | .lam _ _ _ _, .bvar _ | .lam _ _ _ _, .sort _ | .lam _ _ _ _, .const _ _
    | .lam _ _ _ _, .app _ _ | .lam _ _ _ _, .forallE _ _ _ _ | .lam _ _ _ _, .letE _ _ _ _ _
    | .lam _ _ _ _, .litNat _ | .lam _ _ _ _, .litStr _ | .lam _ _ _ _, .proj _ _ _
    | .forallE _ _ _ _, .bvar _ | .forallE _ _ _ _, .sort _ | .forallE _ _ _ _, .const _ _
    | .forallE _ _ _ _, .app _ _ | .forallE _ _ _ _, .lam _ _ _ _ | .forallE _ _ _ _, .letE _ _ _ _ _
    | .forallE _ _ _ _, .litNat _ | .forallE _ _ _ _, .litStr _ | .forallE _ _ _ _, .proj _ _ _
    | .letE _ _ _ _ _, _ | .litNat _, _ | .litStr _, _
    | .proj _ _ _, .bvar _ | .proj _ _ _, .sort _ | .proj _ _ _, .const _ _
    | .proj _ _ _, .app _ _ | .proj _ _ _, .lam _ _ _ _ | .proj _ _ _, .forallE _ _ _ _
    | .proj _ _ _, .letE _ _ _ _ _ | .proj _ _ _, .litNat _ | .proj _ _ _, .litStr _ =>
      exact defEqFallbackEta_sound hOps hInv hOk

/-- Try same-head constant spine comparison before delta unfolding. -/
def trySameConstSpine (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (w1 w2 : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  let (h1, args1) := splitAppSpine w1
  let (h2, args2) := splitAppSpine w2
  match h1, h2 with
  | .const n1 us1, .const n2 us2 =>
    if n1 == n2 && levelListEquiv us1 us2 && args1.length == args2.length then
      defEqArgsList ops st G args1 args2
    else .ok (false, st)
  | _, _ => .ok (false, st)

theorem trySameConstSpine_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {w1 w2 : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : trySameConstSpine ops st G w1 w2 = .ok (ok, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G w1 w2) := by
  unfold trySameConstSpine at hOk
  have hS1 := mkApps_splitAppSpine w1; have hS2 := mkApps_splitAppSpine w2
  cases hSp1 : splitAppSpine w1 with | mk h1 args1 =>
  rw [hSp1] at hOk hS1; dsimp only at hOk hS1
  cases hSp2 : splitAppSpine w2 with | mk h2 args2 =>
  rw [hSp2] at hOk hS2; dsimp only at hOk hS2
  cases h1 with
  | const n1 us1 =>
    cases h2 with
    | const n2 us2 =>
      dsimp only at hOk
      by_cases hc : (n1 == n2 && levelListEquiv us1 us2 && args1.length == args2.length) = true
      . simp only [hc, reduceIte] at hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have (.intro hI1 (.intro hE1 hA)) := defEqArgsList_sound hOps G args1 args2 st ok st' hInv hOk
        refine .intro hI1 (.intro hE1 (fun hTrue => ?_))
        have (.intro hLen hPt) := hA hTrue
        have (.intro hLu hPu) := levelListEquiv_sound hc.1.2
        rw [<- hS1, <- hS2, hc.1.1]
        exact defEq_mkApps_args (DefEq.constCongr hLu hPu) hLen hPt
      . simp only [hc, Bool.false_eq_true, reduceIte] at hOk
        injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
    | _ =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  | _ =>
    injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))

/-- Lazy delta step between core-WHNF terms `w1` and `w2`, falling back to `defEqStruct`. -/
def defEqLazyDelta (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (w1 w2 : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  match tryDeltaStepOne st w1, tryDeltaStepOne st w2 with
  | some (u1, h1), some (u2, h2) =>
    match trySameConstSpine ops st G w1 w2 with
    | .error err => .error err
    | .ok (true, st1) => .ok (true, st1)
    | .ok (false, st1) =>
      match prioCmp (hintPrio h1) (hintPrio h2) with
      | .gt => ops.defEq st1 G u1 w2
      | .lt => ops.defEq st1 G w1 u2
      | .eq => ops.defEq st1 G u1 u2
  | some (u1, _), none => ops.defEq st G u1 w2
  | none, some (u2, _) => ops.defEq st G w1 u2
  | none, none => defEqStruct ops st G w1 w2

theorem defEqLazyDelta_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {w1 w2 : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : defEqLazyDelta ops st G w1 w2 = .ok (ok, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G w1 w2) := by
  unfold defEqLazyDelta at hOk
  cases hd1 : tryDeltaStepOne st w1 with
  | none =>
    rw [hd1] at hOk
    cases hd2 : tryDeltaStepOne st w2 with
    | none => rw [hd2] at hOk; exact defEqStruct_sound hOps hInv hOk
    | some p2 =>
      rw [hd2] at hOk; cases p2 with | mk u2 h2 =>
      have hD2 := tryDeltaStepOne_sound (G := G) hInv hd2
      have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G w1 u2 ok st' hInv hOk
      exact .intro hI1 (.intro hE1 (fun h => DefEq.trans (hDE1 h) (DefEq.symm (defEq_mono hE1 hD2))))
  | some p1 =>
    rw [hd1] at hOk; cases p1 with | mk u1 h1 =>
    have hD1 := tryDeltaStepOne_sound (G := G) hInv hd1
    cases hd2 : tryDeltaStepOne st w2 with
    | none =>
      rw [hd2] at hOk
      have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G u1 w2 ok st' hInv hOk
      exact .intro hI1 (.intro hE1 (fun h => DefEq.trans (defEq_mono hE1 hD1) (hDE1 h)))
    | some p2 =>
      rw [hd2] at hOk; cases p2 with | mk u2 h2 =>
      have hD2 := tryDeltaStepOne_sound (G := G) hInv hd2
      dsimp only at hOk
      cases hs : trySameConstSpine ops st G w1 w2 with
      | error err => rw [hs] at hOk; cases hOk
      | ok p0 =>
        rw [hs] at hOk; cases p0 with | mk ok0 st1 =>
        have (.intro hI1 (.intro hE1 hSame)) := trySameConstSpine_sound hOps hInv hs
        cases ok0 with
        | true =>
          injection hOk with hp; injection hp with hb hst; subst hb; subst hst
          exact .intro hI1 (.intro hE1 hSame)
        | false =>
          dsimp only at hOk
          cases hpc : prioCmp (hintPrio h1) (hintPrio h2) with
          | gt =>
            rw [hpc] at hOk; dsimp only at hOk
            have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 G u1 w2 ok st' hI1 hOk
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h =>
              DefEq.trans (defEq_mono (env_extends_trans hE1 hE2) hD1) (hDE2 h)))
          | lt =>
            rw [hpc] at hOk; dsimp only at hOk
            have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 G w1 u2 ok st' hI1 hOk
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h =>
              DefEq.trans (hDE2 h) (DefEq.symm (defEq_mono (env_extends_trans hE1 hE2) hD2))))
          | eq =>
            rw [hpc] at hOk; dsimp only at hOk
            have (.intro hI2 (.intro hE2 hDE2)) := hOps.defEqOk st1 G u1 u2 ok st' hI1 hOk
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h =>
              DefEq.trans (defEq_mono (env_extends_trans hE1 hE2) hD1)
                (DefEq.trans (hDE2 h) (DefEq.symm (defEq_mono (env_extends_trans hE1 hE2) hD2)))))

/-- Fast `letCongr` check for shared-body let-diamonds (`green_dag_memo_let_diamond_12`). -/
def tryLetFast (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (e1 e2 : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  match e1, e2 with
  | .letE _ _ t1 v1 b1, .letE _ _ t2 v2 b2 =>
    if t1 == t2 && b1 == b2 then
      match ops.defEq st G v1 v2 with
      | .error err => .error err
      | .ok (false, st1) => .ok (false, st1)
      | .ok (true, st1) => checkHasTypeOps ops st1 G v1 t1
    else .ok (false, st)
  | _, _ => .ok (false, st)

theorem tryLetFast_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e1 e2 : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : tryLetFast ops st G e1 e2 = .ok (ok, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G e1 e2) := by
  unfold tryLetFast at hOk
  cases e1 with
  | letE _ _ t1 v1 b1 =>
    cases e2 with
    | letE _ _ t2 v2 b2 =>
      by_cases hc : (t1 == t2 && b1 == b2) = true
      . simp only [hc, reduceIte] at hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        cases hd : ops.defEq st G v1 v2 with
        | error err => rw [hd] at hOk; cases hOk
        | ok p1 =>
          rw [hd] at hOk; cases p1 with | mk o1 st1 =>
          have (.intro hI1 (.intro hE1 hDE1)) := hOps.defEqOk st G v1 v2 o1 st1 hInv hd
          cases o1 with
          | false =>
            injection hOk with hp; injection hp with hb hs; subst hb; subst hs
            exact .intro hI1 (.intro hE1 (fun h => by cases h))
          | true =>
            have (.intro hI2 (.intro hE2 hWT)) := checkHasTypeOps_sound hOps hI1 hOk
            rw [hc.1, hc.2]
            refine .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun h => ?_))
            have hW := hWT h; rw [hc.1] at hW
            exact DefEq.letCongr DefEq.refl (defEq_mono hE2 (hDE1 rfl)) hW DefEq.refl
      . simp only [hc, Bool.false_eq_true, reduceIte] at hOk
        injection hOk with hp; injection hp with hb hs; subst hb; subst hs
        exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
    | _ =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))
  | _ =>
    injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun h => by cases h))

/-- Core body of `defEqStep` after cache miss (`<= 18` lines). -/
def defEqCore (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (e1 e2 : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  match tryLetFast ops st G e1 e2 with
  | .error err => .error err
  | .ok (true, st1) => .ok (true, st1)
  | .ok (false, st1) =>
    match ops.whnf false st1 G e1 with
    | .error err => .error err
    | .ok (w1, st2) =>
      match ops.whnf false st2 G e2 with
      | .error err => .error err
      | .ok (w2, st3) =>
        if Sharing.sameExpr w1 w2 then .ok (true, st3)
        else match tryProofIrrel ops st3 G w1 w2 with
        | .error err => .error err
        | .ok (true, st4) => .ok (true, st4)
        | .ok (false, st4) => defEqLazyDelta ops st4 G w1 w2

/-- Top-level `defEqStep` with fast syntactic & memo-cache path (`<= 14` lines). -/
def defEqStep (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (e1 e2 : KExpr) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  if Sharing.sameExpr e1 e2 then .ok (true, st)
  else if defEqCacheLookup st.defEqCache G e1 e2 then .ok (true, st)
  else match defEqCore ops st G e1 e2 with
  | .error err => .error err
  | .ok (false, st1) => .ok (false, st1)
  | .ok (true, st1) =>
    .ok (true, { st1 with defEqCache := defEqCacheInsert st1.defEqCache G e1 e2 })

theorem defEqCore_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e1 e2 : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : defEqCore ops st G e1 e2 = .ok (ok, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G e1 e2) := by
  unfold defEqCore at hOk
  cases hl : tryLetFast ops st G e1 e2 with
  | error err => rw [hl] at hOk; cases hOk
  | ok p1 =>
    rw [hl] at hOk; cases p1 with | mk o1 st1 =>
    have (.intro hI1 (.intro hE1 hL1)) := tryLetFast_sound hOps hInv hl
    cases o1 with
    | true =>
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hI1 (.intro hE1 hL1)
    | false =>
      dsimp only at hOk
      cases hw1 : ops.whnf false st1 G e1 with
      | error err => rw [hw1] at hOk; cases hOk
      | ok p2 =>
        rw [hw1] at hOk; cases p2 with | mk w1 st2 =>
        have (.intro hI2 (.intro hE2 hW1)) := hOps.whnfOk false st1 G e1 w1 st2 hI1 hw1
        dsimp only at hOk
        cases hw2 : ops.whnf false st2 G e2 with
        | error err => rw [hw2] at hOk; cases hOk
        | ok p3 =>
          rw [hw2] at hOk; cases p3 with | mk w2 st3 =>
          have (.intro hI3 (.intro hE3 hW2)) := hOps.whnfOk false st2 G e2 w2 st3 hI2 hw2
          dsimp only at hOk
          have hE13 := env_extends_trans (env_extends_trans hE1 hE2) hE3
          by_cases heq : (Sharing.sameExpr w1 w2) = true
          . simp only [heq, reduceIte] at hOk
            injection hOk with hp; injection hp with hb hs; subst hb; subst hs
            rw [Sharing.sameExpr_eq.mp heq] at hW1
            exact .intro hI3 (.intro hE13 (fun _ => DefEq.trans (defEq_mono hE3 hW1) (DefEq.symm hW2)))
          . simp only [heq, Bool.false_eq_true, reduceIte] at hOk
            cases hpi : tryProofIrrel ops st3 G w1 w2 with
            | error err => rw [hpi] at hOk; cases hOk
            | ok p4 =>
              rw [hpi] at hOk; cases p4 with | mk opi st4 =>
              have (.intro hI4 (.intro hE4 hPI)) := tryProofIrrel_sound hOps hI3 hpi
              cases opi with
              | true =>
                injection hOk with hp; injection hp with hb hs; subst hb; subst hs
                exact .intro hI4 (.intro (env_extends_trans hE13 hE4) (fun _ =>
                  DefEq.trans (defEq_mono (env_extends_trans hE3 hE4) hW1)
                    (DefEq.trans (hPI rfl) (DefEq.symm (defEq_mono hE4 hW2)))))
              | false =>
                have (.intro hI5 (.intro hE5 hLD)) := defEqLazyDelta_sound hOps hI4 hOk
                have hE45 := env_extends_trans hE4 hE5
                exact .intro hI5 (.intro (env_extends_trans hE13 hE45) (fun h =>
                  DefEq.trans (defEq_mono (env_extends_trans hE3 hE45) hW1)
                    (DefEq.trans (hLD h) (DefEq.symm (defEq_mono hE45 hW2)))))

/-- Main soundness theorem for `defEqStep`. -/
theorem defEqStep_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e1 e2 : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : defEqStep ops st G e1 e2 = .ok (ok, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ (ok = true -> DefEq st'.env G e1 e2) := by
  unfold defEqStep at hOk
  by_cases hEq : (Sharing.sameExpr e1 e2) = true
  . simp only [hEq, reduceIte] at hOk
    injection hOk with hp; injection hp with hb hs; subst hb; subst hs
    rw [Sharing.sameExpr_eq.mp hEq]; exact .intro hInv (.intro (env_extends_refl _) (fun _ => DefEq.refl))
  . simp only [hEq, Bool.false_eq_true, reduceIte] at hOk
    by_cases hHit : defEqCacheLookup st.defEqCache G e1 e2 = true
    . simp only [hHit, reduceIte] at hOk
      injection hOk with hp; injection hp with hb hs; subst hb; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (fun _ => defEqCache_lookup_sound hInv.defEqCacheSnd hHit))
    . simp only [hHit, Bool.false_eq_true, reduceIte] at hOk
      cases hc : defEqCore ops st G e1 e2 with
      | error err => rw [hc] at hOk; cases hOk
      | ok p1 =>
        rw [hc] at hOk; cases p1 with | mk o1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := defEqCore_sound hOps hInv hc
        cases o1 with
        | false =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro hI1 (.intro hE1 (fun h => by cases h))
        | true =>
          injection hOk with hp; injection hp with hb hs; subst hb; subst hs
          exact .intro {
            bumpInv := hI1.bumpInv, stackInv := hI1.stackInv, internInv := hI1.internInv
            levelInv := hI1.levelInv, exprInv := hI1.exprInv, envTblInv := hI1.envTblInv
            whnfMemoInv := hI1.whnfMemoInv, whnfMemoSnd := hI1.whnfMemoSnd
            defEqMemoInv := hI1.defEqMemoInv, defEqMemoSnd := hI1.defEqMemoSnd
            inferMemoInv := hI1.inferMemoInv, inferMemoSnd := hI1.inferMemoSnd
            envWF := hI1.envWF, declTableSnd := hI1.declTableSnd
            whnfCacheSnd := hI1.whnfCacheSnd
            defEqCacheSnd := defEqCache_insert_sound hI1.defEqCacheSnd (hDE1 rfl)
            inferCacheSnd := hI1.inferCacheSnd
            natPrimOk := hI1.natPrimOk, axiomsTracked := hI1.axiomsTracked
          } (.intro hE1 (fun _ => hDE1 rfl))

end LambKernel.Kernel
