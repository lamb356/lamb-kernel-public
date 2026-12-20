import LambKernel.Calculus.Weakening
import LambKernel.Kernel.Whnf
import LambKernel.Kernel.DefEq

/-!
Stage 2 Wave B: Computable fuel-bounded `inferType` (Sort, BVar, Const, App,
Lam, Forall, Let, LitNat, LitStr, Proj with Prop-projection guard, `InferCache`
memoization), lazy fuel knot-tying (`kernelOps`, `whnf`, `isDefEq`, `inferType`),
and top-level soundness theorems (`whnf_sound`, `defeq_sound`, `infer_sound`).
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.Calculus

/-! ### Helper Cases of `inferStep` -/

/-- Infer type of `.app f a` with domain check and Pi instantiation. -/
def inferApp (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (f a : KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  match ops.infer st G f with
  | .error err => .error err
  | .ok (fTy, st1) =>
    match ops.whnf true st1 G fTy with
    | .error err => .error err
    | .ok (.forallE n bi A B, st2) =>
      let stPiRes : Except ErrorKind ArenaKernelState :=
        if fTy == .forallE n bi A B then .ok st2
        else match ensureSortOps ops st2 G (.forallE n bi A B) with
        | .error err => .error err
        | .ok (_, st2') => .ok st2'
      match stPiRes with
      | .error err => .error err
      | .ok st3 =>
        match ops.infer st3 G a with
        | .error err => .error err
        | .ok (aTy, st4) =>
          if aTy == A then .ok (B.subst 0 a, st4)
          else match ops.defEq st4 G aTy A with
          | .error err => .error err
          | .ok (false, _) => .error .appTypeMismatch
          | .ok (true, st5) =>
            match ensureSortOps ops st5 G A with
            | .error err => .error err
            | .ok (_, st6) => .ok (B.subst 0 a, st6)
    | .ok (_, _) => .error .funExpected

theorem inferApp_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {f a ty : KExpr}
    (hInv : KernelStateInv st) (hOk : inferApp ops st G f a = .ok (ty, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G (.app f a) ty := by
  unfold inferApp at hOk
  cases hf : ops.infer st G f with
  | error err => rw [hf] at hOk; cases hOk
  | ok p1 =>
    rw [hf] at hOk; cases p1 with | mk fTy st1 =>
    have (.intro hI1 (.intro hE1 hWTf)) := hOps.inferOk st G f fTy st1 hInv hf
    dsimp only at hOk
    cases hw : ops.whnf true st1 G fTy with
    | error err => rw [hw] at hOk; cases hOk
    | ok p2 =>
      rw [hw] at hOk; cases p2 with | mk w st2 =>
      have (.intro hI2 (.intro hE2 hDEw)) := hOps.whnfOk true st1 G fTy w st2 hI1 hw
      cases w with
      | forallE n bi A B =>
        dsimp only at hOk
        have hPiStep : forall st3,
            (if (fTy == .forallE n bi A B) = true then Except.ok st2
             else match ensureSortOps ops st2 G (.forallE n bi A B) with
             | Except.error err => Except.error err
             | Except.ok (_, st2') => Except.ok st2') = Except.ok st3 ->
            KernelStateInv st3 /\ EnvExtends st2.env st3.env /\
            WellTyped st3.env G f (.forallE n bi A B) := by
          intro st3 hP
          by_cases hEq : (fTy == .forallE n bi A B) = true
          . simp only [hEq, reduceIte] at hP; injection hP with hs; subst hs
            rw [beq_iff_eq.mp hEq] at hWTf
            exact .intro hI2 (.intro (env_extends_refl _) (wellTyped_mono hE2 hWTf))
          . simp only [hEq, Bool.false_eq_true, reduceIte] at hP
            cases hsrt : ensureSortOps ops st2 G (.forallE n bi A B) with
            | error err => rw [hsrt] at hP; cases hP
            | ok p3 =>
              rw [hsrt] at hP; cases p3 with | mk u st2' =>
              injection hP with hs; subst hs
              have (.intro hI3 (.intro hE3 hSrt)) := ensureSortOps_sound hOps hI2 hsrt
              exact .intro hI3 (.intro hE3
                (WellTyped.conv (wellTyped_mono (env_extends_trans hE2 hE3) hWTf)
                  (defEq_mono hE3 hDEw) hSrt))
        cases hPi : (if (fTy == .forallE n bi A B) = true then Except.ok st2
             else match ensureSortOps ops st2 G (.forallE n bi A B) with
             | Except.error err => Except.error err
             | Except.ok (_, st2') => Except.ok st2') with
        | error err => rw [hPi] at hOk; cases hOk
        | ok st3 =>
          rw [hPi] at hOk; dsimp only at hOk
          have (.intro hI3 (.intro hE3 hWTf3)) := hPiStep st3 hPi
          cases ha : ops.infer st3 G a with
          | error err => rw [ha] at hOk; cases hOk
          | ok p4 =>
            rw [ha] at hOk; cases p4 with | mk aTy st4 =>
            have (.intro hI4 (.intro hE4 hWTa)) := hOps.inferOk st3 G a aTy st4 hI3 ha
            dsimp only at hOk
            have hE14 := env_extends_trans (env_extends_trans (env_extends_trans hE1 hE2) hE3) hE4
            by_cases hAeq : (aTy == A) = true
            . simp only [hAeq, reduceIte] at hOk
              injection hOk with hp; injection hp with hty hs; subst hty; subst hs
              rw [beq_iff_eq.mp hAeq] at hWTa
              exact .intro hI4 (.intro hE14 (WellTyped.app (wellTyped_mono hE4 hWTf3) hWTa))
            . simp only [hAeq, Bool.false_eq_true, reduceIte] at hOk
              cases hda : ops.defEq st4 G aTy A with
              | error err => rw [hda] at hOk; cases hOk
              | ok p5 =>
                rw [hda] at hOk; cases p5 with | mk okA st5 =>
                have (.intro hI5 (.intro hE5 hDEA)) := hOps.defEqOk st4 G aTy A okA st5 hI4 hda
                cases okA with
                | false => cases hOk
                | true =>
                  dsimp only at hOk
                  cases hsrtA : ensureSortOps ops st5 G A with
                  | error err => rw [hsrtA] at hOk; cases hOk
                  | ok p6 =>
                    rw [hsrtA] at hOk; cases p6 with | mk uA st6 =>
                    injection hOk with hp; injection hp with hty hs; subst hty; subst hs
                    have (.intro hI6 (.intro hE6 hSrtA)) := ensureSortOps_sound hOps hI5 hsrtA
                    have hE46 := env_extends_trans hE5 hE6
                    have hWTa6 := WellTyped.conv (wellTyped_mono hE46 hWTa) (defEq_mono hE6 (hDEA rfl)) hSrtA
                    exact .intro hI6 (.intro (env_extends_trans hE14 hE46)
                      (WellTyped.app (wellTyped_mono (env_extends_trans hE4 hE46) hWTf3) hWTa6))
      | _ => cases hOk

/-- Infer type of `.proj tn idx s` with Prop-projection escape guard (`red_proj_prop_to_type`). -/
def inferProj (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (tn : KName) (idx : Nat) (s : KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  match findProjRule tn idx st.env.projRules with
  | none => .error .invalidProj
  | some p =>
    match ops.infer st G s with
    | .error err => .error err
    | .ok (sTy, st1) =>
      match ops.whnf true st1 G sTy with
      | .error err => .error err
      | .ok (sTyW, st2) =>
        let (sh, params) := splitAppSpine sTyW
        match sh with
        | .const tn' us =>
          if tn' != tn || us.length != p.lparams.length || params.length != p.numParams then
            .error .invalidProj
          else match ensureSortOps ops st2 G sTyW with
          | .error err => .error err
          | .ok (sUniv, st3) =>
            let fTy := KExpr.substList
              (params ++ (List.range idx).map (fun j => KExpr.proj tn j s))
              (p.fieldTy.substLevels p.lparams us)
            if levelEquiv sUniv .zero then
              match ensureSortOps ops st3 G fTy with
              | .error err => .error err
              | .ok (fUniv, st4) =>
                if levelEquiv fUniv .zero then .ok (fTy, st4) else .error .invalidProj
            else .ok (fTy, st3)
        | _ => .error .invalidProj

theorem inferProj_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {tn : KName} {idx : Nat} {s ty : KExpr}
    (hInv : KernelStateInv st) (hOk : inferProj ops st G tn idx s = .ok (ty, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G (.proj tn idx s) ty := by
  unfold inferProj at hOk
  cases hf : findProjRule tn idx st.env.projRules with
  | none => rw [hf] at hOk; cases hOk
  | some p =>
    rw [hf] at hOk; have (.intro hpMem (.intro hpt hpi)) := findProjRule_mem hf
    cases hi : ops.infer st G s with
    | error err => rw [hi] at hOk; cases hOk
    | ok p1 =>
      rw [hi] at hOk; cases p1 with | mk sTy st1 =>
      have (.intro hI1 (.intro hE1 hWTs)) := hOps.inferOk st G s sTy st1 hInv hi
      dsimp only at hOk
      cases hw : ops.whnf true st1 G sTy with
      | error err => rw [hw] at hOk; cases hOk
      | ok p2 =>
        rw [hw] at hOk; cases p2 with | mk sTyW st2 =>
        dsimp only at hOk
        have (.intro hI2 (.intro hE2 hDEw)) := hOps.whnfOk true st1 G sTy sTyW st2 hI1 hw
        have hSp := mkApps_splitAppSpine sTyW
        cases hSplit : splitAppSpine sTyW with | mk sh params =>
        rw [hSplit] at hOk hSp; dsimp only at hOk hSp
        cases sh with
        | const tn' us =>
          dsimp only at hOk
          by_cases hBad : (tn' != tn || us.length != p.lparams.length || params.length != p.numParams) = true
          . simp only [hBad, reduceIte] at hOk; cases hOk
          . simp only [hBad, Bool.false_eq_true, reduceIte] at hOk
            have hTn : tn' = tn := by
              cases h : (tn' != tn)
              . simp only [bne_eq_false_iff_eq] at h; exact h
              . simp [h] at hBad
            have hLu : us.length = p.lparams.length := by
              cases h : (us.length != p.lparams.length)
              . simp only [bne_eq_false_iff_eq] at h; exact h
              . simp [h] at hBad
            have hLp : params.length = p.numParams := by
              cases h : (params.length != p.numParams)
              . simp only [bne_eq_false_iff_eq] at h; exact h
              . simp [h] at hBad
            cases hsrt : ensureSortOps ops st2 G sTyW with
            | error err => rw [hsrt] at hOk; cases hOk
            | ok p3 =>
              rw [hsrt] at hOk; cases p3 with | mk sUniv st3 =>
              have (.intro hI3 (.intro hE3 hSrt3)) := ensureSortOps_sound hOps hI2 hsrt
              have hE13 := env_extends_trans (env_extends_trans hE1 hE2) hE3
              have hWTs3 : WellTyped st3.env G s (KExpr.mkApps (.const tn us) params) := by
                rw [<- hTn, hSp]
                exact WellTyped.conv (wellTyped_mono (env_extends_trans hE2 hE3) hWTs)
                  (defEq_mono hE3 hDEw) hSrt3
              have hRes3 : WellTyped st3.env G (.proj tn idx s)
                  (KExpr.substList (params ++ (List.range idx).map (fun j => KExpr.proj tn j s))
                    (p.fieldTy.substLevels p.lparams us)) :=
                WellTyped.proj (hE13.2.2.1 p hpMem) hpt hpi hLu hLp rfl rfl hWTs3
              dsimp only at hOk
              by_cases hProp : levelEquiv sUniv .zero = true
              . simp only [hProp, reduceIte] at hOk
                cases hf2 : ensureSortOps ops st3 G _ with
                | error err => rw [hf2] at hOk; cases hOk
                | ok p4 =>
                  rw [hf2] at hOk; cases p4 with | mk fUniv st4 =>
                  have (.intro hI4 (.intro hE4 _)) := ensureSortOps_sound hOps hI3 hf2
                  dsimp only at hOk
                  by_cases hFp : levelEquiv fUniv .zero = true
                  . simp only [hFp, reduceIte] at hOk
                    injection hOk with hp; injection hp with hty hs; subst hty; subst hs
                    exact .intro hI4 (.intro (env_extends_trans hE13 hE4) (wellTyped_mono hE4 hRes3))
                  . simp only [hFp, Bool.false_eq_true, reduceIte] at hOk; cases hOk
              . simp only [hProp, Bool.false_eq_true, reduceIte] at hOk
                injection hOk with hp; injection hp with hty hs; subst hty; subst hs
                exact .intro hI3 (.intro hE13 hRes3)
        | _ => cases hOk

/-- Let bodies can contain repeated constants. Use the verified declaration
index for each lookup, including the type name in a projection. -/
def indexedUsesOnly (st : ArenaKernelState) : KExpr → Bool
  | .const n _ => (stLookup st n).isSome
  | .app f a => indexedUsesOnly st f && indexedUsesOnly st a
  | .lam _ _ t b | .forallE _ _ t b => indexedUsesOnly st t && indexedUsesOnly st b
  | .letE _ _ t v b => indexedUsesOnly st t && indexedUsesOnly st v && indexedUsesOnly st b
  | .proj n _ s => (stLookup st n).isSome && indexedUsesOnly st s
  | _ => true

theorem indexedUsesOnly_eq {st : ArenaKernelState} (inv : KernelStateInv st) (e : KExpr) :
    indexedUsesOnly st e = e.usesOnly st.env := by
  induction e <;> simp only [indexedUsesOnly, KExpr.usesOnly, stLookup_eq inv, *]

/-- Infer type of `.letE n nd A v b` (`<= 16` lines). -/
def inferLet (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (A v b : KExpr) : Except ErrorKind (Prod KExpr ArenaKernelState) :=
  match ensureSortOps ops st G A with
  | .error err => .error err
  | .ok (_, st1) =>
    match ops.infer st1 G v with
    | .error err => .error err
    | .ok (vTy, st2) =>
      let okRes : Except ErrorKind (Prod Bool ArenaKernelState) :=
        if vTy == A then .ok (true, st2)
        else ops.defEq st2 G vTy A
      match okRes with
      | .error err => .error err
      | .ok (false, _) => .error .letTypeMismatch
      | .ok (true, st3) =>
        if indexedUsesOnly st3 b then ops.infer st3 G (b.subst 0 v)
        else .error .unknownConstant

theorem inferLet_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {n : KName} {nd : Bool} {A v b ty : KExpr}
    (hInv : KernelStateInv st) (hOk : inferLet ops st G A v b = .ok (ty, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G (.letE n nd A v b) ty := by
  unfold inferLet at hOk
  cases hs : ensureSortOps ops st G A with
  | error err => rw [hs] at hOk; cases hOk
  | ok p1 =>
    rw [hs] at hOk; cases p1 with | mk u st1 =>
    have (.intro hI1 (.intro hE1 hWTA)) := ensureSortOps_sound hOps hInv hs
    dsimp only at hOk
    cases hv : ops.infer st1 G v with
    | error err => rw [hv] at hOk; cases hOk
    | ok p2 =>
      rw [hv] at hOk; cases p2 with | mk vTy st2 =>
      have (.intro hI2 (.intro hE2 hWTv)) := hOps.inferOk st1 G v vTy st2 hI1 hv
      dsimp only at hOk
      have hStep : forall ok3 st3,
          (if (vTy == A) = true then Except.ok (true, st2) else ops.defEq st2 G vTy A) = Except.ok (ok3, st3) ->
          KernelStateInv st3 /\ EnvExtends st2.env st3.env /\ (ok3 = true -> WellTyped st3.env G v A) := by
        intro ok3 st3 hC
        by_cases hEq : (vTy == A) = true
        . simp only [hEq, reduceIte] at hC; injection hC with hp; injection hp with hb hs'; subst hb; subst hs'
          rw [beq_iff_eq.mp hEq] at hWTv; exact .intro hI2 (.intro (env_extends_refl _) (fun _ => hWTv))
        . simp only [hEq, Bool.false_eq_true, reduceIte] at hC
          have (.intro hI3 (.intro hE3 hDE3)) := hOps.defEqOk st2 G vTy A ok3 st3 hI2 hC
          exact .intro hI3 (.intro hE3 (fun h =>
            WellTyped.conv (wellTyped_mono hE3 hWTv) (hDE3 h) (wellTyped_mono (env_extends_trans hE2 hE3) hWTA)))
      cases hC : (if (vTy == A) = true then Except.ok (true, st2) else ops.defEq st2 G vTy A) with
      | error err => rw [hC] at hOk; cases hOk
      | ok p3 =>
        rw [hC] at hOk; cases p3 with | mk ok3 st3 =>
        have (.intro hI3 (.intro hE3 hWTv3)) := hStep ok3 st3 hC
        cases ok3 with
        | false => cases hOk
        | true =>
          dsimp only at hOk
          split at hOk
          · rename_i hUses
            rw [indexedUsesOnly_eq hI3] at hUses
            have ⟨hI4, hE4, hWTb⟩ := hOps.inferOk _ _ _ _ _ hI3 hOk
            have hE24 := env_extends_trans hE3 hE4
            have hE14 := env_extends_trans hE2 hE24
            exact ⟨hI4, env_extends_trans hE1 hE14,
              WellTyped.letE (wellTyped_mono hE14 hWTA) (wellTyped_mono hE4 (hWTv3 rfl))
                (usesOnly_extends hE4 b hUses) hWTb⟩
          · cases hOk

/-- Core body of `inferStep` after cache miss (`<= 20` lines). -/
def inferCore (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  match e with
  | .sort u => .ok (.sort (.succ u), st)
  | .bvar i =>
    match G[i]? with
    | some T => .ok (T.lift (i + 1) 0, st)
    | none => .error .other
  | .const n us =>
    match stLookup st n with
    | none => .error .unknownConstant
    | some d =>
      if us.length == d.lparams.length then .ok (d.ty.substLevels d.lparams us, st)
      else .error .levelParamArity
  | .app f a => inferApp ops st G f a
  | .lam n bi A b =>
    match ensureSortOps ops st G A with
    | .error err => .error err
    | .ok (_, st1) =>
      match ops.infer st1 (A :: G) b with
      | .error err => .error err
      | .ok (B, st2) => .ok (.forallE n bi A B, st2)
  | .forallE _ _ A B =>
    match ensureSortOps ops st G A with
    | .error err => .error err
    | .ok (u, st1) =>
      match ensureSortOps ops st1 (A :: G) B with
      | .error err => .error err
      | .ok (v, st2) => .ok (.sort (.imax u v), st2)
  | .letE _ _ A v b => inferLet ops st G A v b
  | .litNat _ => if hasNatIndBool st then .ok (.const natName [], st) else .error .unknownConstant
  | .litStr _ => if hasIndDeclBool st stringName then .ok (.const stringName [], st) else .error .unknownConstant
  | .proj tn idx s => inferProj ops st G tn idx s

/-- Top-level `inferStep` with `InferCache` lookup/update (`<= 12` lines). -/
def inferStep (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  match inferCacheLookup st.inferCache G e with
  | some ty => .ok (ty, st)
  | none =>
    match inferCore ops st G e with
    | .error err => .error err
    | .ok (ty, st1) =>
      .ok (ty, { st1 with inferCache := inferCacheInsert st1.inferCache G e ty })

theorem inferCore_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e ty : KExpr}
    (hInv : KernelStateInv st) (hOk : inferCore ops st G e = .ok (ty, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G e ty := by
  unfold inferCore at hOk
  cases e with
  | sort u =>
    injection hOk with hp; injection hp with hty hs; subst hty; subst hs
    exact .intro hInv (.intro (env_extends_refl _) WellTyped.sort)
  | bvar i =>
    dsimp only at hOk
    cases hg : G[i]? with
    | none => rw [hg] at hOk; cases hOk
    | some T =>
      rw [hg] at hOk; injection hOk with hp; injection hp with hty hs; subst hty; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (WellTyped.bvar hg))
  | const n us =>
    dsimp only at hOk
    rw [stLookup_eq hInv n] at hOk
    cases hl : st.env.lookup n with
    | none => rw [hl] at hOk; cases hOk
    | some d =>
      rw [hl] at hOk; dsimp only at hOk
      by_cases hLen : (us.length == d.lparams.length) = true
      . simp only [hLen, reduceIte] at hOk
        injection hOk with hp; injection hp with hty hs; subst hty; subst hs
        exact .intro hInv (.intro (env_extends_refl _) (WellTyped.const hl (beq_iff_eq.mp hLen)))
      . simp only [hLen, Bool.false_eq_true, reduceIte] at hOk; cases hOk
  | app f a => exact inferApp_sound hOps hInv hOk
  | lam n bi A b =>
    dsimp only at hOk
    cases hs : ensureSortOps ops st G A with
    | error err => rw [hs] at hOk; cases hOk
    | ok p1 =>
      rw [hs] at hOk; cases p1 with | mk u st1 =>
      have (.intro hI1 (.intro hE1 hWTA)) := ensureSortOps_sound hOps hInv hs
      dsimp only at hOk
      cases hb : ops.infer st1 (A :: G) b with
      | error err => rw [hb] at hOk; cases hOk
      | ok p2 =>
        rw [hb] at hOk; cases p2 with | mk B st2 =>
        injection hOk with hp; injection hp with hty hs'; subst hty; subst hs'
        have (.intro hI2 (.intro hE2 hWTb)) := hOps.inferOk st1 (A :: G) b B st2 hI1 hb
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (WellTyped.lam (wellTyped_mono hE2 hWTA) hWTb))
  | forallE n bi A B =>
    dsimp only at hOk
    cases hs1 : ensureSortOps ops st G A with
    | error err => rw [hs1] at hOk; cases hOk
    | ok p1 =>
      rw [hs1] at hOk; cases p1 with | mk u st1 =>
      have (.intro hI1 (.intro hE1 hWTA)) := ensureSortOps_sound hOps hInv hs1
      dsimp only at hOk
      cases hs2 : ensureSortOps ops st1 (A :: G) B with
      | error err => rw [hs2] at hOk; cases hOk
      | ok p2 =>
        rw [hs2] at hOk; cases p2 with | mk v st2 =>
        injection hOk with hp; injection hp with hty hs'; subst hty; subst hs'
        have (.intro hI2 (.intro hE2 hWTB)) := ensureSortOps_sound hOps hI1 hs2
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2) (WellTyped.forallE (wellTyped_mono hE2 hWTA) hWTB))
  | letE n nd A v b => exact inferLet_sound hOps hInv hOk
  | litNat k =>
    by_cases hN : hasNatIndBool st = true
    . simp only [hN, reduceIte] at hOk
      injection hOk with hp; injection hp with hty hs; subst hty; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (WellTyped.litNat (hasNatIndBool_sound hInv hN)))
    . simp only [hN, Bool.false_eq_true, reduceIte] at hOk; cases hOk
  | litStr s =>
    by_cases hS : hasIndDeclBool st stringName = true
    . simp only [hS, reduceIte] at hOk
      injection hOk with hp; injection hp with hty hs; subst hty; subst hs
      exact .intro hInv (.intro (env_extends_refl _) (WellTyped.litStr (hasIndDeclBool_sound hInv hS)))
    . simp only [hS, Bool.false_eq_true, reduceIte] at hOk; cases hOk
  | proj tn idx s => exact inferProj_sound hOps hInv hOk

theorem inferStep_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e ty : KExpr}
    (hInv : KernelStateInv st) (hOk : inferStep ops st G e = .ok (ty, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G e ty := by
  unfold inferStep at hOk
  cases hc : inferCacheLookup st.inferCache G e with
  | some ty0 =>
    rw [hc] at hOk; injection hOk with hp; injection hp with hty hs; subst hty; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (inferCache_lookup_sound hInv.inferCacheSnd hc))
  | none =>
    rw [hc] at hOk; dsimp only at hOk
    cases hR : inferCore ops st G e with
    | error err => rw [hR] at hOk; cases hOk
    | ok p1 =>
      rw [hR] at hOk; cases p1 with | mk ty1 st1 =>
      injection hOk with hp; injection hp with hty hs; subst hty; subst hs
      have (.intro hI1 (.intro hE1 hWT1)) := inferCore_sound hOps hInv hR
      exact .intro {
        bumpInv := hI1.bumpInv, stackInv := hI1.stackInv, internInv := hI1.internInv
        levelInv := hI1.levelInv, exprInv := hI1.exprInv, envTblInv := hI1.envTblInv
        whnfMemoInv := hI1.whnfMemoInv, whnfMemoSnd := hI1.whnfMemoSnd
        defEqMemoInv := hI1.defEqMemoInv, defEqMemoSnd := hI1.defEqMemoSnd
        inferMemoInv := hI1.inferMemoInv, inferMemoSnd := hI1.inferMemoSnd
        envWF := hI1.envWF, declTableSnd := hI1.declTableSnd
        whnfCacheSnd := hI1.whnfCacheSnd, defEqCacheSnd := hI1.defEqCacheSnd
        inferCacheSnd := inferCache_insert_sound hI1.inferCacheSnd hWT1
        natPrimOk := hI1.natPrimOk, axiomsTracked := hI1.axiomsTracked
      } (.intro hE1 hWT1)

/-- Closed expressions cannot depend on local hypotheses. Running inference
at the empty context gives a reusable proof across sibling telescopes. We
still compare the entire expression and the chosen context on cache hits. -/
def inferShared (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (KExpr × ArenaKernelState) :=
  if !G.isEmpty && e.isClosed then inferStep ops st [] e else inferStep ops st G e

theorem inferShared_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {e ty : KExpr}
    (hInv : KernelStateInv st) (hOk : inferShared ops st G e = .ok (ty, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧ WellTyped st'.env G e ty := by
  unfold inferShared at hOk
  split at hOk
  · obtain ⟨inv, ext, wt⟩ := inferStep_sound hOps hInv hOk
    exact ⟨inv, ext, wellTyped_append G wt⟩
  · exact inferStep_sound hOps hInv hOk

def whnfShared (ops : KernelOps) (delta : Bool) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (KExpr × ArenaKernelState) :=
  if !G.isEmpty && e.isClosed then whnfStep ops delta st [] e else whnfStep ops delta st G e

theorem whnfShared_sound {ops : KernelOps} (hOps : OpsSound ops)
    {delta : Bool} {st st' : ArenaKernelState} {G : KCtx} {e w : KExpr}
    (hInv : KernelStateInv st) (hOk : whnfShared ops delta st G e = .ok (w, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧ DefEq st'.env G e w := by
  unfold whnfShared at hOk
  split at hOk
  · obtain ⟨inv, ext, eq⟩ := whnfStep_sound hOps hInv hOk
    exact ⟨inv, ext, defEq_append G eq⟩
  · exact whnfStep_sound hOps hInv hOk

def defEqShared (ops : KernelOps) (st : ArenaKernelState) (G : KCtx) (a b : KExpr) :
    Except ErrorKind (Bool × ArenaKernelState) :=
  if !G.isEmpty && a.isClosed && b.isClosed then defEqStep ops st [] a b else defEqStep ops st G a b

theorem defEqShared_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {a b : KExpr} {ok : Bool}
    (hInv : KernelStateInv st) (hOk : defEqShared ops st G a b = .ok (ok, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧ (ok = true → DefEq st'.env G a b) := by
  unfold defEqShared at hOk
  split at hOk
  · obtain ⟨inv, ext, eq⟩ := defEqStep_sound hOps hInv hOk
    exact ⟨inv, ext, fun h => defEq_append G (eq h)⟩
  · exact defEqStep_sound hOps hInv hOk

/-! ### Lazy Fuel Knot-Tying & Top-Level `whnf` / `isDefEq` / `inferType` -/

/-- Lazily-expanded fuel-bounded mutual kernel operations. -/
def kernelOps : Nat -> KernelOps
  | 0 =>
    { whnf := fun _ _ _ _ => .error .whnfLimit
      defEq := fun _ _ _ _ => .error .whnfLimit
      infer := fun _ _ _ => .error .whnfLimit }
  | fuel + 1 =>
    { whnf := fun u st G e => whnfShared (kernelOps fuel) u st G e
      defEq := fun st G e1 e2 => defEqShared (kernelOps fuel) st G e1 e2
      infer := fun st G e => inferShared (kernelOps fuel) st G e }

theorem kernelOps_sound : forall fuel : Nat, OpsSound (kernelOps fuel)
  | 0 =>
    { whnfOk := fun _ _ _ _ _ _ _ h => by cases h
      defEqOk := fun _ _ _ _ _ _ _ h => by cases h
      inferOk := fun _ _ _ _ _ _ h => by cases h }
  | fuel + 1 =>
    let hPrev := kernelOps_sound fuel
    { whnfOk := fun _ _ _ _ _ _ hInv hOk => whnfShared_sound hPrev hInv hOk
      defEqOk := fun _ _ _ _ _ _ hInv hOk => defEqShared_sound hPrev hInv hOk
      inferOk := fun _ _ _ _ _ hInv hOk => inferShared_sound hPrev hInv hOk }

/-- Top-level computable fuel-bounded WHNF. -/
def whnf (fuel : Nat) (unfoldDelta : Bool) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  (kernelOps fuel).whnf unfoldDelta st G e

/-- Top-level computable fuel-bounded definitional equality. -/
def isDefEq (fuel : Nat) (st : ArenaKernelState) (G : KCtx) (e1 e2 : KExpr) :
    Except ErrorKind (Prod Bool ArenaKernelState) :=
  (kernelOps fuel).defEq st G e1 e2

/-- Top-level computable fuel-bounded type inference. -/
def inferType (fuel : Nat) (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  (kernelOps fuel).infer st G e

/-- Soundness of `whnf`: `whnf ... = .ok (w, st') -> DefEq st'.env G e w`. -/
theorem whnf_sound {fuel : Nat} {unfoldDelta : Bool} {st st' : ArenaKernelState}
    {G : KCtx} {e w : KExpr} (hInv : KernelStateInv st)
    (hOk : whnf fuel unfoldDelta st G e = .ok (w, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ DefEq st'.env G e w :=
  (kernelOps_sound fuel).whnfOk unfoldDelta st G e w st' hInv hOk

/-- Soundness of `isDefEq`: `isDefEq ... = .ok (true, st') -> DefEq st'.env G e1 e2`. -/
theorem defeq_sound {fuel : Nat} {st st' : ArenaKernelState}
    {G : KCtx} {e1 e2 : KExpr} (hInv : KernelStateInv st)
    (hOk : isDefEq fuel st G e1 e2 = .ok (true, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ DefEq st'.env G e1 e2 :=
  let (.intro hI (.intro hE hD)) := (kernelOps_sound fuel).defEqOk st G e1 e2 true st' hInv hOk
  .intro hI (.intro hE (hD rfl))

/-- Soundness of `inferType`: `inferType ... = .ok (ty, st') -> WellTyped st'.env G e ty`. -/
theorem infer_sound {fuel : Nat} {st st' : ArenaKernelState}
    {G : KCtx} {e ty : KExpr} (hInv : KernelStateInv st)
    (hOk : inferType fuel st G e = .ok (ty, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G e ty :=
  (kernelOps_sound fuel).inferOk st G e ty st' hInv hOk

end LambKernel.Kernel
