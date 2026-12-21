import LambKernelV2.CertCIQ2EqProofs

/-!
# Declaration & Top-Level Soundness Proofs for `LambKernelV2.CertCIQ2` (`CertCIQ2Proofs.lean`)

Proves `checkDecl3_sound`, `checkDecls3_sound`, and `checkCertV3_sound`.
Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.CertCIQ2

open LambKernelV2.Cert LambKernelV2.CertCIQ

private theorem checkTypeRec3_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (lps : List Nat) (tyi tys : Nat) (rp : Bool) (m : Memo2) (ty : CExpr) (m' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size m)
    (h : checkTypeRec3 false allowLit noProj c env fuel lps tyi tys rp m = some (ty, m')) :
    ty.loose = 0 ∧ ty.allParamsIn lps = true ∧ (∃ l, HasTypeV3 env [] ty (.sort l)) ∧
    Memo3Valid env c.steps.size c.eqs.size m' := by
  unfold checkTypeRec3 at h
  cases hg : getEx3 false allowLit noProj c lps tyi with
  | none => rw [hg] at h; cases h
  | some t => cases hs : checkStep3 false allowLit noProj c env lps fuel [] tys m with
    | none => rw [hg, hs] at h; cases h
    | some p =>
      rcases p with ⟨t1, s, m1⟩
      have ⟨hst, hm1⟩ := checkStep3_sound allowLit noProj c env lps fuel [] tys m t1 s m1 hm hs
      cases s with
      | sort l =>
        rw [hg, hs] at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨hl, rfl⟩, _⟩; cases h
          exact ⟨hl, (getEx3_ok hg).2, ⟨l, hst⟩, hm1⟩
        · cases h
      | _ => rw [hg, hs] at h; cases h

private theorem checkValRec3_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (lps : List Nat) (ty : CExpr) (vali vals veq : Nat) (m : Memo2) (v : CExpr) (m' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size m)
    (h : checkValRec3 false allowLit noProj c env fuel lps ty vali vals veq m = some (v, m')) :
    v.loose = 0 ∧ v.allParamsIn lps = true ∧ HasTypeV3 env [] v ty ∧
    Memo3Valid env c.steps.size c.eqs.size m' := by
  unfold checkValRec3 at h
  cases hg : getEx3 false allowLit noProj c lps vali with
  | none => rw [hg] at h; cases h
  | some vv => cases hs : checkStep3 false allowLit noProj c env lps fuel [] vals m with
    | none => rw [hg, hs] at h; cases h
    | some pv =>
      rcases pv with ⟨v1, T', m1⟩
      have ⟨hst, hm1⟩ := checkStep3_sound allowLit noProj c env lps fuel [] vals m v1 T' m1 hm hs
      rw [hg, hs] at h; dsimp only at h
      cases hq : checkEq3 false allowLit noProj c env lps fuel [] veq m1 with
      | none => rw [hq] at h; cases h
      | some pq =>
        rcases pq with ⟨q1, q2, m2⟩
        have ⟨hqt, hm2⟩ := checkEq3_sound allowLit noProj c env lps fuel [] veq m1 q1 q2 m2 hm1 hq
        rw [hq] at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨hl, rfl⟩, rfl⟩, rfl⟩; cases h
          exact ⟨hl, (getEx3_ok hg).2, .conv hst hqt, hm2⟩
        · cases h

private theorem extractPiSorts3_memoValid (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env)
    (stepFuel : Nat) (lps : List Nat) :
    ∀ k Γ sid wFuel m pairs m',
      Memo3Valid env c.steps.size c.eqs.size m →
      extractPiSorts3 false allowLit noProj c env stepFuel lps k Γ sid wFuel m = some (pairs, m') →
      Memo3Valid env c.steps.size c.eqs.size m'
  | 0, _, _, _, m, _, m', hm, h => by simp [extractPiSorts3] at h; rcases h with ⟨_, rfl⟩; exact hm
  | _ + 1, _, _, 0, _, _, _, _, h => by cases h
  | k + 1, Γ, sid, wFuel + 1, m, pairs, m', hm, h => by
    unfold extractPiSorts3 at h
    cases hr : c.steps[sid]? with
    | none => rw [hr] at h; cases h
    | some sr => cases sr with
      | cv inS _ =>
        rw [hr] at h; dsimp only at h; split at h
        · exact extractPiSorts3_memoValid allowLit noProj c env stepFuel lps (k + 1) Γ inS wFuel m pairs m' hm h
        · cases h
      | pi di ds cs =>
        rw [hr] at h; dsimp only at h; split at h
        · cases hd : getEx3 false allowLit noProj c lps di with
          | none => rw [hd] at h; cases h
          | some de => cases hds : checkStep3 false allowLit noProj c env lps stepFuel Γ ds m with
            | none => rw [hd, hds] at h; cases h
            | some pds =>
              rcases pds with ⟨d1, dt, m1⟩
              have hm1 := (checkStep3_sound allowLit noProj c env lps stepFuel Γ ds m d1 dt m1 hm hds).2
              cases dt with
              | sort _ =>
                rw [hd, hds] at h; dsimp only at h; split at h
                · cases hrest : extractPiSorts3 false allowLit noProj c env stepFuel lps k ((de, none) :: Γ) cs wFuel m1 with
                  | none => rw [hrest] at h; cases h
                  | some pr =>
                    rcases pr with ⟨rest, m2⟩; rw [hrest] at h; cases h
                    exact extractPiSorts3_memoValid allowLit noProj c env stepFuel lps k _ cs wFuel m1 rest m' hm1 hrest
                · cases h
              | _ => rw [hd, hds] at h; cases h
        · cases h
      | _ => rw [hr] at h; cases h

private theorem checkCtorDecl3_ok (allowLit : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel)
    (skipPos : Bool) (cr : CtorDeclRec) (mem : Memo2) (cm : CtorMeta) (mem' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size mem)
    (h : checkCtorDecl3 false allowLit c env fuel indNm lps n m paramTys indLevel skipPos cr mem = some (cm, mem')) :
    cm.nm = cr.nm ∧ Memo3Valid env c.steps.size c.eqs.size mem' := by
  unfold checkCtorDecl3 at h
  cases ht : checkTypeRec3 false allowLit false c env fuel lps cr.ty cr.tyS false mem with
  | none => rw [ht] at h; cases h
  | some pt =>
    rcases pt with ⟨ctorTy, mem1⟩
    have hm1 := (checkTypeRec3_sound allowLit false c env fuel lps cr.ty cr.tyS false mem ctorTy mem1 hm ht).2.2.2
    rw [ht] at h; dsimp only at h
    cases hsp : stripPis (n + cr.numFields) ctorTy with
    | none => rw [hsp] at h; cases h
    | some ps =>
      rcases ps with ⟨allDoms, ret⟩; rw [hsp] at h; dsimp only at h
      split at h
      · cases hri : (if skipPos then some [] else checkFieldsPos indNm lps n m 0 (allDoms.drop n)) with
        | none => rw [hri] at h; cases h
        | some recInfo =>
          rw [hri] at h; dsimp only at h
          cases hex : extractPiSorts3 false allowLit false c env fuel lps (n + cr.numFields) [] cr.tyS (c.steps.size + 1) mem1 with
          | none => rw [hex] at h; cases h
          | some pe =>
            rcases pe with ⟨pairs, mem2⟩
            have hm2 := extractPiSorts3_memoValid allowLit false c env fuel lps (n + cr.numFields) [] cr.tyS (c.steps.size + 1) mem1 pairs mem2 hm1 hex
            rw [hex] at h; dsimp only at h
            split at h
            · split at h
              · cases h; exact ⟨rfl, hm2⟩
              · cases h
            · cases h
      · cases h

private theorem checkCtorDecls3_ok (allowLit : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel)
    (skipPos : Bool) :
    ∀ crs mem cms mem',
      Memo3Valid env c.steps.size c.eqs.size mem →
      checkCtorDecls3 false allowLit c env fuel indNm lps n m paramTys indLevel skipPos crs mem = some (cms, mem') →
      cms.map (·.nm) = crs.map (·.nm) ∧ Memo3Valid env c.steps.size c.eqs.size mem'
  | [], mem, cms, mem', hm, h => by simp [checkCtorDecls3] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, hm⟩
  | cr :: crs, mem, cms, mem', hm, h => by
    unfold checkCtorDecls3 at h
    cases h1 : checkCtorDecl3 false allowLit c env fuel indNm lps n m paramTys indLevel skipPos cr mem with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨cm, mem1⟩
      have ⟨hnm1, hm1⟩ := checkCtorDecl3_ok allowLit c env fuel indNm lps n m paramTys indLevel skipPos cr mem cm mem1 hm h1
      rw [h1] at h; dsimp only at h
      cases h2 : checkCtorDecls3 false allowLit c env fuel indNm lps n m paramTys indLevel skipPos crs mem1 with
      | none => rw [h2] at h; cases h
      | some q =>
        rcases q with ⟨rest, mem2⟩; rw [h2] at h; cases h
        have ⟨hnm2, hm2⟩ := checkCtorDecls3_ok allowLit c env fuel indNm lps n m paramTys indLevel skipPos crs mem1 rest mem2 hm1 h2
        exact ⟨by simp [hnm1, hnm2], hm2⟩

private theorem checkMiMemberTys_ok (allowLit : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (np : Nat) (lps : List Nat) (primaryNms : List Nat) :
    ∀ ms mem out mem',
      Memo3Valid env c.steps.size c.eqs.size mem →
      checkMiMemberTys false allowLit c env fuel np lps primaryNms ms mem = some (out, mem') →
      out.map (fun x => x.1.indNm) = ms.map (·.indNm) ∧
      (∀ x ∈ out, exprHasAnyConst primaryNms x.2.1 = false ∧ x.2.1.loose = 0 ∧
        x.2.1.allParamsIn lps = true ∧ ∃ s, HasTypeV3 env [] x.2.1 (.sort s)) ∧
      out.map (fun x => x.1) = ms ∧
      Memo3Valid env c.steps.size c.eqs.size mem'
  | [], _, _, _, hm, h => by
    simp [checkMiMemberTys] at h; rcases h with ⟨rfl, rfl⟩
    exact And.intro rfl (And.intro (fun _ hm => nomatch hm) (And.intro rfl hm))
  | mr :: rest, mem, out, mem', hm, h => by
    unfold checkMiMemberTys at h
    cases ht : checkTypeRec3 false allowLit false c env fuel lps mr.ty mr.tyS false mem with
    | none => rw [ht] at h; cases h
    | some pt =>
      rcases pt with ⟨indTy, mem1⟩
      have ⟨hloose, hpar, htyS, hm1⟩ := checkTypeRec3_sound allowLit false c env fuel lps mr.ty mr.tyS false mem indTy mem1 hm ht
      rw [ht] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hno
        simp only [Bool.not_eq_true] at hno
        cases hst : stripIndTy indTy np mr.ni with
        | none => rw [hst] at h; cases h
        | some pind =>
          rcases pind with ⟨pTys, iTys, lv⟩; rw [hst] at h; dsimp only at h
          cases h2 : checkMiMemberTys false allowLit c env fuel np lps primaryNms rest mem1 with
          | none => rw [h2] at h; cases h
          | some q =>
            rcases q with ⟨tail, mem2⟩; rw [h2] at h; cases h
            have ⟨hi, ho, hmEq, hm2⟩ := checkMiMemberTys_ok allowLit c env fuel np lps primaryNms rest mem1 tail mem2 hm1 h2
            refine ⟨by simp [hi], ?_, by simp [hmEq], hm2⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact ⟨hno, hloose, hpar, htyS⟩
            · exact ho x htl

private theorem checkMiMemberCtors_ok (allowLit : Bool) (c : Cert3) (envAll : CIQ3Env) (fuel : Nat)
    (np : Nat) (lps : List Nat) (primaryNms : List Nat) (indLevel : CLevel) :
    ∀ ms mem out mem',
      Memo3Valid envAll c.steps.size c.eqs.size mem →
      checkMiMemberCtors false allowLit c envAll fuel np lps primaryNms indLevel ms mem = some (out, mem') →
      out.map (fun x => x.1) = ms.map (fun x => x.1) ∧
      (∀ x ∈ out, x.2.2.2.2.map (·.nm) = x.1.ctors.map (·.nm)) ∧
      Memo3Valid envAll c.steps.size c.eqs.size mem'
  | [], _, _, _, hm, h => by
    simp [checkMiMemberCtors] at h; rcases h with ⟨rfl, rfl⟩
    exact And.intro rfl (And.intro (fun _ hm => nomatch hm) hm)
  | (mr, indTy, pTys, iTys, lv) :: rest, mem, out, mem', hm, h => by
    unfold checkMiMemberCtors at h
    cases hcd : checkCtorDecls3 false allowLit c envAll fuel mr.indNm lps np mr.ni pTys indLevel true mr.ctors mem with
    | none => rw [hcd] at h; cases h
    | some pc =>
      rcases pc with ⟨cms, mem1⟩
      have ⟨hcnm, hm1⟩ := checkCtorDecls3_ok allowLit c envAll fuel mr.indNm lps np mr.ni pTys indLevel true mr.ctors mem cms mem1 hm hcd
      rw [hcd] at h; dsimp only at h
      split at h
      · cases h
      · cases h2 : checkMiMemberCtors false allowLit c envAll fuel np lps primaryNms indLevel rest mem1 with
        | none => rw [h2] at h; cases h
        | some q =>
          rcases q with ⟨tail, mem2⟩; rw [h2] at h; cases h
          have ⟨h1, hc2, hm2⟩ := checkMiMemberCtors_ok allowLit c envAll fuel np lps primaryNms indLevel rest mem1 tail mem2 hm1 h2
          refine ⟨by simp [h1], ?_, hm2⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hcnm
          · exact hc2 x htl

private theorem verifyMiRecTypes_ok (allowLit : Bool) (c : Cert3) (mb : MutualBlock) :
    ∀ ti ms targets ims,
      verifyMiRecTypes false allowLit c mb ti ms targets = some ims →
      ims.length = ms.length ∧
      ims.map (·.indNm) = ms.map (fun x => x.1.indNm) ∧
      ims.map (·.recNm) = ms.map (fun x => x.1.recNm) ∧
      (∀ im ∈ ims, ∃ x ∈ ms, im.indNm = x.1.indNm ∧ im.recNm = x.1.recNm ∧
        im.ctors = x.2.2.2.2 ∧ im.ty = x.2.1 ∧ im.paramTys = x.2.2.1) ∧
      (∀ k im, ims[k]? = some im →
        (expectedMutualRecType mb im.paramTys (ti + k)).isSome = true ∧
        im.recTy = (expectedMutualRecType mb im.paramTys (ti + k)).getD (.sort .zero) ∧
        im.recTy.loose = 0 ∧ im.recTy.allParamsIn mb.recLps = true)
  | _, [], _, ims, h => by
    simp [verifyMiRecTypes] at h; subst h
    exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro (fun _ hm => nomatch hm) (fun k _ hk => by simp at hk))))
  | ti, (mr, indTy, pTys, iTys, cms) :: rest, targets, ims, h => by
    unfold verifyMiRecTypes at h
    cases hexp : expectedMutualRecType mb pTys ti with
    | none => rw [hexp] at h; cases h
    | some expRec =>
      cases hrec : getEx3 false allowLit false c mb.recLps mr.recTy with
      | none => rw [hexp, hrec] at h; cases h
      | some recTy =>
        rw [hexp, hrec] at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨_, _⟩, hloose⟩, hreq⟩
          cases h2 : verifyMiRecTypes false allowLit c mb (ti + 1) rest targets with
          | none => rw [h2] at h; cases h
          | some tail =>
            rw [h2] at h; cases h
            have ⟨hl, hin, hrn, hmem, hrec2⟩ := verifyMiRecTypes_ok allowLit c mb (ti + 1) rest targets tail h2
            have hpar := (getEx3_ok hrec).2
            refine ⟨by simp [hl], by simp [hin], by simp [hrn], ?_, ?_⟩
            · intro im' hm'
              rcases List.mem_cons.mp hm' with rfl | htl
              · exact ⟨(mr, indTy, pTys, iTys, cms), List.mem_cons_self .., rfl, rfl, rfl, rfl, rfl⟩
              · rcases hmem im' htl with ⟨x, hx, he⟩
                exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
            · intro k im' hk
              cases k with
              | zero =>
                simp at hk; subst hk
                simp only [Nat.add_zero, hexp, Option.isSome_some, Option.getD_some]
                exact ⟨trivial, hreq, hloose, hpar⟩
              | succ k' =>
                simp at hk
                have := hrec2 k' im' hk
                rwa [show ti + 1 + k' = ti + (k' + 1) by omega] at this
        · cases h

private theorem envArr_set_eq3 (a : Array (Option DeclEntry)) (q : Option QuotMeta)
    (nm : Nat) (d : DeclEntry) (hsz : nm < a.size) :
    (⟨fun k => (a.setIfInBounds nm (some d))[k]?.join, q⟩ : CIQEnv) =
      (⟨fun k => a[k]?.join, q⟩ : CIQEnv).extend nm d := by
  unfold CIQEnv.extend; congr 1; funext k
  rw [getElem?_setIfInBounds_eq3 a nm (some d) hsz k]
  by_cases hk : k = nm <;> simp [hk]

private theorem extendIndArray_eq3 (im : IndMeta) (nmCount : Nat) :
    ∀ (ci : Nat) (cs : List CtorMeta) (a : Array (Option DeclEntry)) (q : Option QuotMeta),
      a.size = nmCount → (∀ c ∈ cs, c.nm < nmCount) →
      (extendIndArray a im ci cs).size = nmCount ∧
      (⟨fun k => (extendIndArray a im ci cs)[k]?.join, q⟩ : CIQEnv) =
        extendIndCtors ⟨fun k => a[k]?.join, q⟩ im ci cs
  | _, [], a, _, hsz, _ => ⟨hsz, rfl⟩
  | ci, c :: cs, a, q, hsz, hlt => by
    have hclt : c.nm < a.size := hsz ▸ hlt c (List.mem_cons_self ..)
    have hsz1 : (a.setIfInBounds c.nm (some (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩))).size = nmCount := by
      simp [Array.size_setIfInBounds, hsz]
    have ⟨hsz2, heq2⟩ := extendIndArray_eq3 im nmCount (ci + 1) cs
      (a.setIfInBounds c.nm (some (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩))) q
      hsz1 (fun c' hc' => hlt c' (List.mem_cons_of_mem _ hc'))
    refine ⟨hsz2, ?_⟩
    unfold extendIndArray extendIndCtors
    rw [heq2, envArr_set_eq3 a q c.nm (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩) hclt]

private theorem extendIndCtors_eq_mut (im : IndMeta) :
    ∀ ci cs e, extendIndCtors e im ci cs = extendMutCtors e im ci cs
  | _, [], _ => rfl
  | ci, c :: cs, e => by
    unfold extendIndCtors extendMutCtors
    exact extendIndCtors_eq_mut im (ci + 1) cs _

private theorem collectAuxRecs_ok (mb : MutualBlock) (baseIndNm : Nat) (pTys0 : List CExpr) :
    ∀ i ns out,
      collectAuxRecs mb baseIndNm pTys0 i ns = some out →
      out.map (·.1) = ns.filterMap id ∧
      ∀ ar ∈ out, ar.2.2.loose = 0 ∧ ar.2.2.allParamsIn mb.recLps = true
  | _, [], out, h => by
    simp [collectAuxRecs] at h; subst h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | i, none :: rest, out, h => by
    unfold collectAuxRecs at h
    exact collectAuxRecs_ok mb baseIndNm pTys0 (i + 1) rest out h
  | i, some rnm :: rest, out, h => by
    unfold collectAuxRecs at h
    cases hr : expectedMutualRecType mb pTys0 (mb.nPrimary + i) with
    | none => rw [hr] at h; cases h
    | some rty =>
      rw [hr] at h; dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        cases h2 : collectAuxRecs mb baseIndNm pTys0 (i + 1) rest with
        | none => rw [h2] at h; cases h
        | some tl =>
          rw [h2] at h; cases h
          have ⟨hmap, hprops⟩ := collectAuxRecs_ok mb baseIndNm pTys0 (i + 1) rest tl h2
          refine ⟨by simp [hmap], ?_⟩
          intro ar har
          rcases List.mem_cons.mp har with rfl | htl
          · exact hc
          · exact hprops ar htl
      · cases h

private theorem installAuxRecs_eq (mb : MutualBlock) (nmCount : Nat) :
    ∀ (auxRecs : List (Nat × Nat × CExpr)) (a : Array (Option DeclEntry)) (q : Option QuotMeta)
      (mm : Nat → Option MutualBlock) (hints : NameHints),
      a.size = nmCount →
      (∀ ar ∈ auxRecs, ar.1 < nmCount) →
      (installAuxRecs a mm mb auxRecs).1.size = nmCount ∧
      (⟨⟨fun k => (installAuxRecs a mm mb auxRecs).1[k]?.join, q⟩,
        (installAuxRecs a mm mb auxRecs).2, hints⟩ : CIQ3Env) =
        extendAuxRecs ⟨⟨fun k => a[k]?.join, q⟩, mm, hints⟩ mb auxRecs
  | [], a, _, _, _, hsz, _ => ⟨hsz, rfl⟩
  | (rnm, baseIndNm, rty) :: rest, a, q, mm, hints, hsz, hlt => by
    have hrLt : rnm < a.size := hsz.symm ▸ hlt (rnm, baseIndNm, rty) (List.mem_cons_self ..)
    let a1 := a.setIfInBounds rnm (some (.recursor baseIndNm ⟨mb.recLps, rty, none, false, false⟩))
    have hs1 : a1.size = nmCount := by simp [a1, Array.size_setIfInBounds, hsz]
    let m1 := fun k => if k = rnm then some mb else mm k
    have ⟨hsFin, heFin⟩ := installAuxRecs_eq mb nmCount rest a1 q m1 hints hs1
      (fun ar har => hlt ar (List.mem_cons_of_mem _ har))
    refine ⟨hsFin, ?_⟩
    unfold installAuxRecs extendAuxRecs
    change (⟨⟨fun k => (installAuxRecs a1 m1 mb rest).1[k]?.join, q⟩,
      (installAuxRecs a1 m1 mb rest).2, hints⟩ : CIQ3Env) = _
    rw [heFin]
    dsimp only [CIQ3Env.extendBase, CIQ3Env.extendMut]
    rw [envArr_set_eq3 a q rnm (.recursor baseIndNm ⟨mb.recLps, rty, none, false, false⟩) hrLt]

private theorem installMutBlock_eq (mb : MutualBlock) (nmCount : Nat) :
    ∀ (ims : List IndMeta) (a : Array (Option DeclEntry)) (q : Option QuotMeta)
      (mm : Nat → Option MutualBlock) (hints : NameHints),
      a.size = nmCount →
      (∀ im ∈ ims, im.indNm < nmCount ∧ im.recNm < nmCount ∧ ∀ c ∈ im.ctors, c.nm < nmCount) →
      (installMutBlock a mm mb ims).1.size = nmCount ∧
      (⟨⟨fun k => (installMutBlock a mm mb ims).1[k]?.join, q⟩,
        (installMutBlock a mm mb ims).2, hints⟩ : CIQ3Env) =
        extendMutEnv ⟨⟨fun k => a[k]?.join, q⟩, mm, hints⟩ mb ims
  | [], a, _, _, _, hsz, _ => ⟨hsz, rfl⟩
  | im :: rest, a, q, mm, hints, hsz, hlt => by
    have ⟨hiLt, hrLt, hcLt⟩ := hlt im (List.mem_cons_self ..)
    let a1 := a.setIfInBounds im.indNm (some (.ind im))
    have hs1 : a1.size = nmCount := by simp [a1, Array.size_setIfInBounds, hsz]
    have ⟨hs2, he2⟩ := extendIndArray_eq3 im nmCount 0 im.ctors a1 q hs1 hcLt
    let a2 := extendIndArray a1 im 0 im.ctors
    let a3 := a2.setIfInBounds im.recNm (some (.recursor im.indNm ⟨mb.recLps, im.recTy, none, false, false⟩))
    have hs3 : a3.size = nmCount := by simp only [a3, Array.size_setIfInBounds]; exact hs2
    let m1 := fun k => if k = im.indNm || k = im.recNm then some mb else mm k
    have ⟨hsFin, heFin⟩ := installMutBlock_eq mb nmCount rest a3 q m1 hints hs3
      (fun im' hm' => hlt im' (List.mem_cons_of_mem _ hm'))
    refine ⟨hsFin, ?_⟩
    unfold installMutBlock extendMutEnv
    change (⟨⟨fun k => (installMutBlock a3 m1 mb rest).1[k]?.join, q⟩,
      (installMutBlock a3 m1 mb rest).2, hints⟩ : CIQ3Env) = _
    rw [heFin]
    have hbEq : (⟨fun k => a3[k]?.join, q⟩ : CIQEnv) =
        (extendIndCtors ((⟨fun k => a[k]?.join, q⟩ : CIQEnv).extend im.indNm (.ind im)) im 0 im.ctors).extend
          im.recNm (.recursor im.indNm ⟨mb.recLps, im.recTy, none, false, false⟩) := by
      rw [envArr_set_eq3 a2 q im.recNm (.recursor im.indNm ⟨mb.recLps, im.recTy, none, false, false⟩) (hs2.symm ▸ hrLt),
          he2, envArr_set_eq3 a q im.indNm (.ind im) (hsz.symm ▸ hiLt)]
    have hmEq : m1 = fun k => if k = im.recNm then some mb else if k = im.indNm then some mb else mm k := by
      funext k; dsimp only [m1]
      by_cases h1 : k = im.recNm <;> by_cases h2 : k = im.indNm <;> simp [h1, h2]
    dsimp only [CIQ3Env.extendBase, CIQ3Env.extendMut]
    rw [hbEq, hmEq, extendIndCtors_eq_mut]

inductive DeclStep3OK : CIQ3Mode → CIQ3Env → DeclRec3 → CIQ3Env → Prop where
  | base {mode env env' nm d r} :
      env' = env.extendBase nm (.base d) →
      env.base.decls nm = none → ValidPureDeclV3 env d →
      isForbiddenAxiomOrUnsafe false env.hints nm = false →
      DeclStep3OK mode env r env'
  | ind {mode env env' im r} :
      env' = ⟨extendIndEnv env.base im, env.mutBlocks, env.hints⟩ →
      mode ≠ .standardOnly →
      (∃ s, HasTypeV3 env [] im.ty (.sort s)) →
      DeclStep3OK mode env r env'
  | qt {mode env env' q r} :
      env' = ⟨extendQuotEnv env.base q, env.mutBlocks, env.hints⟩ →
      mode ≠ .standardOnly → ValidQuotSpec env.base q →
      DeclStep3OK mode env r env'
  | mi {mode env env' mb ims auxSpecs auxRecs r} :
      env' = extendAuxRecs (extendMutEnv env mb ims) mb auxRecs →
      mode = .standardCiq3 →
      ValidMutualSpec env mb ims auxSpecs auxRecs →
      DeclStep3OK mode env r env'

theorem checkDecl3_sound (mode : CIQ3Mode)
    (hmode : mode = .standardOnly ∨ mode = .standardCiq ∨ mode = .standardCiq3)
    (c : Cert3) (envArr : Array (Option DeclEntry)) (quot : Option QuotMeta)
    (mutMap : Nat → Option MutualBlock) (fuel : Nat) (st st' : CertStats3) (mem mem' : Memo2)
    (r : DeclRec3) (envArr' : Array (Option DeclEntry)) (quot' : Option QuotMeta)
    (mutMap' : Nat → Option MutualBlock)
    (hsz : envArr.size = c.nmCount)
    (hm : Memo3Valid ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ c.steps.size c.eqs.size mem)
    (h : checkDecl3 mode c envArr quot mutMap fuel st mem r = some (envArr', quot', mutMap', st', mem')) :
    envArr'.size = c.nmCount ∧
    DeclStep3OK mode ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ r
      ⟨⟨fun k => envArr'[k]?.join, quot'⟩, mutMap', c.hints⟩ ∧
    Memo3Valid ⟨⟨fun k => envArr'[k]?.join, quot'⟩, mutMap', c.hints⟩ c.steps.size c.eqs.size mem' := by
  have hap : mode.allowPrimBool = false := by rcases hmode with rfl | rfl | rfl <;> rfl
  have hjoin : ∀ (k : Nat), (envArr[k]?.join).isNone = true → envArr[k]?.join = none :=
    fun _ hk => Option.isNone_iff_eq_none.mp hk
  unfold checkDecl3 at h; rw [hap] at h; dsimp only at h
  cases r with
  | ax nm tyi tys lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone &&
        !isForbiddenAxiomOrUnsafe false c.hints nm) = true
    · simp only [hk, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨ty, mem1⟩, ht, hp⟩; cases hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
      have ⟨hloose, hpar, _, hm1⟩ := checkTypeRec3_sound _ _ c _ fuel lps tyi tys false mem ty mem1 hm ht
      have hsz1 : (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩))).size = c.nmCount := by
        simp [Array.size_setIfInBounds, hsz]
      have heqE : (⟨⟨fun k => (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)))[k]?.join, quot⟩, mutMap, c.hints⟩ : CIQ3Env) =
          CIQ3Env.extendBase ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ nm (.base ⟨lps, ty, none, false, false⟩) := by
        unfold CIQ3Env.extendBase; congr 1
        exact envArr_set_eq3 envArr quot nm _ (hsz ▸ hk.1.1.1)
      exact ⟨hsz1, .base heqE (hjoin nm hk.1.2)
        ⟨rfl, noDupNat_sound3 lps hk.1.1.2, hloose, hpar, fun _ hv => nomatch hv⟩ hk.2,
        Memo3Valid.nextGen hm1⟩
    · simp [hk] at h
  | df nm tyi vali tys vals veq safe lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone &&
        !isForbiddenAxiomOrUnsafe false c.hints nm) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec3 false mode.allowLitBool (mode == .standardOnly) c _ fuel lps tyi tys false mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨ty, mem1⟩; rw [ht] at h; dsimp only at h
        cases hv : checkValRec3 false mode.allowLitBool (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 with
        | none => rw [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨v, mem2⟩; rw [hv] at h; cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
          have ⟨hlt, hpt, _, hm1⟩ := checkTypeRec3_sound _ _ c _ fuel lps tyi tys false mem ty mem1 hm ht
          have ⟨hlv, hpv, _, hm2⟩ := checkValRec3_sound _ _ c _ fuel lps ty vali vals veq mem1 v mem2 hm1 hv
          let d : EnvDecl := ⟨lps, ty, if safe then some v else none, safe, false⟩
          have hsz1 : (envArr.setIfInBounds nm (some (.base d))).size = c.nmCount := by
            simp [Array.size_setIfInBounds, hsz]
          have heqE : (⟨⟨fun k => (envArr.setIfInBounds nm (some (.base d)))[k]?.join, quot⟩, mutMap, c.hints⟩ : CIQ3Env) =
              CIQ3Env.extendBase ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ nm (.base d) := by
            unfold CIQ3Env.extendBase; congr 1
            exact envArr_set_eq3 envArr quot nm _ (hsz ▸ hk.1.1.1)
          exact ⟨hsz1, .base heqE (hjoin nm hk.1.2)
            ⟨rfl, noDupNat_sound3 lps hk.1.1.2, hlt, hpt, fun w hw => by
              cases safe <;> simp [d] at hw; subst hw; exact ⟨hlv, hpv⟩⟩ hk.2,
            Memo3Valid.nextGen hm2⟩
    · simp [hk] at h
  | th nm tyi vali tys vals veq lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone &&
        !isForbiddenAxiomOrUnsafe false c.hints nm) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec3 false mode.allowLitBool (mode == .standardOnly) c _ fuel lps tyi tys true mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨ty, mem1⟩; rw [ht] at h; dsimp only at h
        cases hv : checkValRec3 false mode.allowLitBool (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 with
        | none => rw [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨v, mem2⟩; rw [hv] at h; cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
          have ⟨hlt, hpt, _, hm1⟩ := checkTypeRec3_sound _ _ c _ fuel lps tyi tys true mem ty mem1 hm ht
          have ⟨_, _, _, hm2⟩ := checkValRec3_sound _ _ c _ fuel lps ty vali vals veq mem1 v mem2 hm1 hv
          have hsz1 : (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩))).size = c.nmCount := by
            simp [Array.size_setIfInBounds, hsz]
          have heqE : (⟨⟨fun k => (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)))[k]?.join, quot⟩, mutMap, c.hints⟩ : CIQ3Env) =
              CIQ3Env.extendBase ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ nm (.base ⟨lps, ty, none, false, false⟩) := by
            unfold CIQ3Env.extendBase; congr 1
            exact envArr_set_eq3 envArr quot nm _ (hsz ▸ hk.1.1.1)
          exact ⟨hsz1, .base heqE (hjoin nm hk.1.2)
            ⟨rfl, noDupNat_sound3 lps hk.1.1.2, hlt, hpt, fun _ hv => nomatch hv⟩ hk.2,
            Memo3Valid.nextGen hm2⟩
    · simp [hk] at h
  | op nm tyi vali tys vals veq lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone &&
        !isForbiddenAxiomOrUnsafe false c.hints nm) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec3 false mode.allowLitBool (mode == .standardOnly) c _ fuel lps tyi tys false mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨ty, mem1⟩; rw [ht] at h; dsimp only at h
        cases hv : checkValRec3 false mode.allowLitBool (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 with
        | none => rw [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨v, mem2⟩; rw [hv] at h; cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
          have ⟨hlt, hpt, _, hm1⟩ := checkTypeRec3_sound _ _ c _ fuel lps tyi tys false mem ty mem1 hm ht
          have ⟨_, _, _, hm2⟩ := checkValRec3_sound _ _ c _ fuel lps ty vali vals veq mem1 v mem2 hm1 hv
          have hsz1 : (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩))).size = c.nmCount := by
            simp [Array.size_setIfInBounds, hsz]
          have heqE : (⟨⟨fun k => (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)))[k]?.join, quot⟩, mutMap, c.hints⟩ : CIQ3Env) =
              CIQ3Env.extendBase ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ nm (.base ⟨lps, ty, none, false, false⟩) := by
            unfold CIQ3Env.extendBase; congr 1
            exact envArr_set_eq3 envArr quot nm _ (hsz ▸ hk.1.1.1)
          exact ⟨hsz1, .base heqE (hjoin nm hk.1.2)
            ⟨rfl, noDupNat_sound3 lps hk.1.1.2, hlt, hpt, fun _ hv => nomatch hv⟩ hk.2,
            Memo3Valid.nextGen hm2⟩
    · simp [hk] at h
  | ind indNm tyi tyS n m isUnsafe lps ctors recNm recTyi elimLvCount elimLvNm =>
    dsimp only at h
    by_cases hguard : ((mode == .standardOnly) || isUnsafe || !noDupNat lps ||
        !noDupNat (indNm :: recNm :: ctors.map (·.nm)) ||
        !(indNm :: recNm :: ctors.map (·.nm)).all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
          !isForbiddenAxiomOrUnsafe false c.hints k)) = true
    · rw [ite_eq_left hguard] at h; cases h
    · rw [ite_eq_right hguard] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard
      rcases hguard with ⟨⟨⟨⟨hnp, _⟩, _⟩, _⟩, hall⟩
      cases ht : checkTypeRec3 false mode.allowLitBool false c _ fuel lps tyi tyS false mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨indTy, mem1⟩
        have ⟨_, _, htyS, hm1⟩ := checkTypeRec3_sound _ _ c _ fuel lps tyi tyS false mem indTy mem1 hm ht
        rw [ht] at h; dsimp only at h
        split at h
        · cases h
        · cases hst : stripIndTy indTy n m with
          | none => rw [hst] at h; cases h
          | some pind =>
            rcases pind with ⟨pTys, iTys, iLv⟩; rw [hst] at h; dsimp only at h
            cases hcd : checkCtorDecls3 false mode.allowLitBool c _ fuel indNm lps n m pTys iLv false ctors mem1.nextGen with
            | none => rw [hcd] at h; cases h
            | some pc =>
              rcases pc with ⟨cms, mem2⟩
              have ⟨hcnms, hm2⟩ := checkCtorDecls3_ok _ c _ fuel indNm lps n m pTys iLv false ctors mem1.nextGen cms mem2 (Memo3Valid.nextGen hm1) hcd
              rw [hcd] at h; dsimp only at h
              by_cases hel : (if elimLvCount = 1 then
                  canLargeElim iLv cms && decide (elimLvNm < c.nmCount) && !lps.contains elimLvNm
                else decide (elimLvCount = 0) && decide (elimLvNm = 0)) = true
              · simp only [hel, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hrec : getEx3 false mode.allowLitBool false c _ recTyi with
                | none => rw [hrec] at h; cases h
                | some recTy =>
                  rw [hrec] at h; dsimp only at h
                  by_cases hrt : (recTy.loose = 0 &&
                      recTy = expectedRecType ⟨indNm, lps, indTy, n, m, pTys, iTys, iLv, cms,
                        cms.any (fun cm => cm.recInfo.any Option.isSome), recNm, recTy, elimLvCount, elimLvNm⟩) = true
                  · simp only [hrt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                    have hall' : ∀ k ∈ indNm :: recNm :: ctors.map (·.nm), k < c.nmCount := by
                      intro k hk
                      have ha := List.all_eq_true.mp hall k hk
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1
                    have hne : mode ≠ .standardOnly := by intro hso; subst hso; simp at hnp
                    let im : IndMeta := ⟨indNm, lps, indTy, n, m, pTys, iTys, iLv, cms,
                      cms.any (fun cm => cm.recInfo.any Option.isSome), recNm, recTy, elimLvCount, elimLvNm⟩
                    have hsz1 : (envArr.setIfInBounds indNm (some (.ind im))).size = c.nmCount := by
                      simp [Array.size_setIfInBounds, hsz]
                    have ⟨hsz2, he2⟩ := extendIndArray_eq3 im c.nmCount 0 cms
                      (envArr.setIfInBounds indNm (some (.ind im))) quot hsz1
                      (fun cm hcm => hall' cm.nm (by right; right; rw [← hcnms]; exact List.mem_map_of_mem hcm))
                    have hrLt : recNm < c.nmCount := hall' recNm (by simp)
                    have hsz3 : ((extendIndArray (envArr.setIfInBounds indNm (some (.ind im))) im 0 cms).setIfInBounds recNm
                        (some (.recursor indNm ⟨im.recLps, recTy, none, false, false⟩))).size = c.nmCount := by
                      simp [Array.size_setIfInBounds, hsz2]
                    have he3 := envArr_set_eq3
                      (extendIndArray (envArr.setIfInBounds indNm (some (.ind im))) im 0 cms)
                      quot recNm (.recursor indNm ⟨im.recLps, recTy, none, false, false⟩) (hsz2.symm ▸ hrLt)
                    refine ⟨hsz3, .ind (im := im) ?_ hne htyS, Memo3Valid.nextGen hm2⟩
                    have hbase : ({ decls := fun k => ((extendIndArray (envArr.setIfInBounds indNm (some (.ind im))) im 0 cms).setIfInBounds recNm
                        (some (.recursor indNm ⟨im.recLps, recTy, none, false, false⟩)))[k]?.join, quot := quot } : CIQEnv) =
                        extendIndEnv ⟨fun k => envArr[k]?.join, quot⟩ im := by
                      rw [he3, he2, envArr_set_eq3 envArr quot indNm (.ind im) (hsz.symm ▸ hall' indNm (by simp))]; rfl
                    exact congrArg (fun b => (⟨b, mutMap, c.hints⟩ : CIQ3Env)) hbase
                  · simp only [hrt, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [Bool.not_eq_true] at hel; simp only [hel, Bool.not_false, ↓reduceIte] at h; cases h
  | qt quotNm mkNm liftNm indNm eqNm =>
    dsimp only at h
    by_cases hguard : ((mode == .standardOnly) || quot.isSome || !isValidEqInd ⟨fun k => envArr[k]?.join, quot⟩ eqNm ||
        !noDupNat [quotNm, mkNm, liftNm, indNm] ||
        ![quotNm, mkNm, liftNm, indNm].all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
          !isForbiddenAxiomOrUnsafe false c.hints k)) = true
    · rw [ite_eq_left hguard] at h; cases h
    · rw [ite_eq_right hguard] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard
      rcases hguard with ⟨⟨⟨⟨hnp, hqn⟩, heqInd⟩, hand⟩, hall⟩
      have hne : mode ≠ .standardOnly := by intro hso; subst hso; simp at hnp
      have hall' : ∀ k ∈ [quotNm, mkNm, liftNm, indNm], k < c.nmCount ∧ envArr[k]?.join = none := by
        intro k hk
        have ha := List.all_eq_true.mp hall k hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ⟨ha.1.1, hjoin k ha.1.2⟩
      have hqnone : quot = none := Option.isNone_iff_eq_none.mp (by cases quot <;> simp at hqn ⊢)
      have hvq : ValidQuotSpec ⟨fun k => envArr[k]?.join, quot⟩ ⟨quotNm, mkNm, liftNm, indNm, eqNm⟩ :=
        ⟨hqnone, heqInd, noDupNat_sound3 _ hand,
         (hall' quotNm (by simp)).2, (hall' mkNm (by simp)).2,
         (hall' liftNm (by simp)).2, (hall' indNm (by simp)).2⟩
      let d1 : Option DeclEntry := some (.base ⟨[0], quotTy, none, false, false⟩)
      let d2 : Option DeclEntry := some (.base ⟨[0], quotMkTy quotNm, none, false, false⟩)
      let d3 : Option DeclEntry := some (.base ⟨[0, 1], quotLiftTy quotNm eqNm, none, false, false⟩)
      let d4 : Option DeclEntry := some (.base ⟨[0], quotIndTy quotNm mkNm, none, false, false⟩)
      have hs1 : (envArr.setIfInBounds quotNm d1).size = c.nmCount := by simp [Array.size_setIfInBounds, hsz]
      have hs2 : ((envArr.setIfInBounds quotNm d1).setIfInBounds mkNm d2).size = c.nmCount := by simp [Array.size_setIfInBounds, hs1]
      have hs3 : (((envArr.setIfInBounds quotNm d1).setIfInBounds mkNm d2).setIfInBounds liftNm d3).size = c.nmCount := by simp [Array.size_setIfInBounds, hs2]
      have hs4 : ((((envArr.setIfInBounds quotNm d1).setIfInBounds mkNm d2).setIfInBounds liftNm d3).setIfInBounds indNm d4).size = c.nmCount := by simp [Array.size_setIfInBounds, hs3]
      refine ⟨hs4, .qt ?_ hne hvq, Memo3Valid.nextGen hm⟩
      congr 1
      rw [envArr_set_eq3 _ _ indNm _ (hs3.symm ▸ (hall' indNm (by simp)).1),
          envArr_set_eq3 _ _ liftNm _ (hs2.symm ▸ (hall' liftNm (by simp)).1),
          envArr_set_eq3 _ _ mkNm _ (hs1.symm ▸ (hall' mkNm (by simp)).1),
          envArr_set_eq3 _ _ quotNm _ (hsz.symm ▸ (hall' quotNm (by simp)).1)]
      rfl
  | mi np isUnsafe lps members auxSpecs =>
    dsimp only at h
    by_cases hguard1 : (!mode.allowLitBool || isUnsafe || members.isEmpty || !noDupNat lps) = true
    · rw [ite_eq_left hguard1] at h; cases h
    · rw [ite_eq_right hguard1] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard1
      rcases hguard1 with ⟨⟨⟨hal, _⟩, hneEmpty⟩, hlnd⟩
      have hmode3 : mode = .standardCiq3 := by
        rcases hmode with rfl | rfl | rfl <;> simp [CIQ3Mode.allowLitBool] at hal; rfl
      subst hmode3
      let primaryNms := members.map (·.indNm)
      let recNms := members.map (·.recNm)
      let ctorNms := members.flatMap (fun mr => mr.ctors.map (·.nm))
      let baseNames := primaryNms ++ recNms ++ ctorNms
      by_cases hguard2 : (!noDupNat baseNames ||
          !baseNames.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
            !isForbiddenAxiomOrUnsafe false c.hints k)) = true
      · rw [ite_eq_left hguard2] at h; cases h
      · rw [ite_eq_right hguard2] at h
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard2
        rcases hguard2 with ⟨hand, hall⟩
        have hall' : ∀ k ∈ baseNames, k < c.nmCount ∧ envArr[k]?.join = none := by
          intro k hk
          have ha := List.all_eq_true.mp hall k hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ⟨ha.1.1, hjoin k ha.1.2⟩
        dsimp only [CIQ3Mode.allowLitBool] at h
        cases hmt : checkMiMemberTys false true c ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩
            fuel np lps (members.map (·.indNm)) members mem with
        | none =>
          rw [hmt] at h; cases h
        | some pt =>
          rcases pt with ⟨memTys, mem1⟩
          have ⟨_, htyProps, hmrEq, hm1⟩ := checkMiMemberTys_ok true c _ fuel np lps (members.map (·.indNm)) members mem memTys mem1 hm hmt
          rw [hmt] at h; dsimp only at h
          cases memTys with
          | nil => cases h
          | cons hd0 tl0 =>
            rcases hd0 with ⟨mr0, ity0, pTys0, iTys0, indLv0⟩; dsimp only at h
            split at h
            · cases h
            · cases hmc : checkMiMemberCtors false true c _ fuel np lps primaryNms indLv0 _ mem1.nextGen with
              | none => rw [hmc] at h; cases h
              | some pc =>
                rcases pc with ⟨memFull, mem2⟩
                have ⟨hmfMr, hmfCnms, hm2⟩ := checkMiMemberCtors_ok true c _ fuel np lps primaryNms indLv0 _ mem1.nextGen memFull mem2 (Memo3Valid.nextGen hm1) hmc
                rw [hmc] at h; dsimp only at h
                let primaryTargets : List NestedTarget := memFull.map fun (mr, _, _, iTys, cms) =>
                  { indNm := mr.indNm, ls := lps.map .param, params := paramVarsAt np 0,
                    numParams := np, numIndices := mr.ni, indexTys := iTys, ctors := cms,
                    mutRecInfo := [], isAux := false }
                let maxTargets := members.length + auxSpecs.length * 8 + 16
                cases hdn : discoverNestedTargets ⟨fun k => envArr[k]?.join, quot⟩ primaryNms members.length np lps indLv0
                    maxTargets (maxTargets + 1) 0 primaryTargets with
                | none => rw [hdn] at h; cases h
                | some allTargets =>
                  rw [hdn] at h; dsimp only at h
                  have ⟨hTgtLe, hposAll⟩ := strictPosMN_sound (maxTargets + 1) 0 primaryTargets allTargets hdn
                    (fun _ ht => by simp at ht)
                  by_cases hauxOk : checkAuxSpecsMatch ⟨fun k => envArr[k]?.join, quot⟩
                      (allTargets.drop members.length) auxSpecs = true
                  · have hauxT : checkAuxSpecsMatch ⟨fun k => envArr[k]?.join, quot⟩
                        (allTargets.drop members.length) auxSpecs = true := hauxOk
                    rw [hauxT] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    let auxRecNms := (List.range (allTargets.length - members.length)).map
                      (fun i => lookupAuxRecNm c.hints members.head!.indNm (i + 1))
                    let defAuxRecNms := auxRecNms.filterMap id
                    let allNames := baseNames ++ defAuxRecNms
                    by_cases hguard3 : (!noDupNat allNames ||
                        !defAuxRecNms.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
                          !isForbiddenAxiomOrUnsafe false c.hints k)) = true
                    · rw [ite_eq_left hguard3] at h; cases h
                    · rw [ite_eq_right hguard3] at h
                      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard3
                      rcases hguard3 with ⟨handAll, hallAux⟩
                      have hallAux' : ∀ k ∈ defAuxRecNms, k < c.nmCount ∧ envArr[k]?.join = none := by
                        intro k hk
                        have ha := List.all_eq_true.mp hallAux k hk
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ⟨ha.1.1, hjoin k ha.1.2⟩
                      have finishMi : ∀ (elc eln : Nat) (ims : List IndMeta) (auxRecs : List (Nat × Nat × CExpr))
                          (hElimSpec : if elc = 1 then
                            (isPosP [] indLv0 = true ∨
                              (members.length = 1 ∧ allTargets.length = 1 ∧
                                ∃ im, ims = [im] ∧ canLargeElim indLv0 im.ctors = true)) ∧
                            eln ∉ lps
                          else elc = 0 ∧ eln = 0)
                          (hv : verifyMiRecTypes false true c ⟨np, lps, indLv0, members.length, elc, eln, recNms, allTargets, auxRecNms⟩ 0 memFull allTargets = some ims)
                          (har : collectAuxRecs ⟨np, lps, indLv0, members.length, elc, eln, recNms, allTargets, auxRecNms⟩ members.head!.indNm pTys0 0 auxRecNms = some auxRecs),
                          let mb : MutualBlock := ⟨np, lps, indLv0, members.length, elc, eln, recNms, allTargets, auxRecNms⟩
                          let (a1, m1) := installMutBlock envArr mutMap mb ims
                          let (aFin, mFin) := installAuxRecs a1 m1 mb auxRecs
                          aFin.size = c.nmCount ∧
                          DeclStep3OK .standardCiq3 ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩
                            (.mi np isUnsafe lps members auxSpecs)
                            ⟨⟨fun k => aFin[k]?.join, quot⟩, mFin, c.hints⟩ ∧
                          Memo3Valid ⟨⟨fun k => aFin[k]?.join, quot⟩, mFin, c.hints⟩ c.steps.size c.eqs.size mem2.nextGen := by
                        intro elc eln ims auxRecs hElimSpec hv har
                        let mb : MutualBlock := ⟨np, lps, indLv0, members.length, elc, eln, recNms, allTargets, auxRecNms⟩
                        have ⟨himsLen, himsIn, himsRn, himsMem, himsRec⟩ := verifyMiRecTypes_ok true c mb 0 memFull allTargets ims hv
                        have ⟨harMap, harProps⟩ := collectAuxRecs_ok mb members.head!.indNm pTys0 0 auxRecNms auxRecs har
                        have hmfEq : memFull.map (fun x => x.1) = members := hmfMr.trans hmrEq
                        have hmemLen : memFull.length = members.length := by
                          have := congrArg List.length hmfEq; simpa using this
                        have hInEq : ims.map (·.indNm) = primaryNms := by
                          rw [himsIn]; simp only [primaryNms, ← hmfEq, List.map_map]; rfl
                        have hRnEq : ims.map (·.recNm) = recNms := by
                          rw [himsRn]; simp only [recNms, ← hmfEq, List.map_map]; rfl
                        have hCtorSub : ∀ im ∈ ims, ∀ cm ∈ im.ctors, cm.nm ∈ ctorNms := by
                          intro im him cm hcm
                          rcases himsMem im him with ⟨x, hx, _, _, hcx, _, _⟩
                          apply List.mem_flatMap.mpr
                          refine ⟨x.1, hmfEq ▸ List.mem_map_of_mem hx, ?_⟩
                          rw [← hmfCnms x hx, ← hcx]; exact List.mem_map_of_mem hcm
                        have hBounds : ∀ im ∈ ims, im.indNm < c.nmCount ∧ im.recNm < c.nmCount ∧
                            ∀ cm ∈ im.ctors, cm.nm < c.nmCount := fun im him =>
                          ⟨(hall' im.indNm (by apply List.mem_append_left; apply List.mem_append_left; rw [← hInEq]; exact List.mem_map_of_mem him)).1,
                           (hall' im.recNm (by apply List.mem_append_left; apply List.mem_append_right; rw [← hRnEq]; exact List.mem_map_of_mem him)).1,
                           fun cm hcm => (hall' cm.nm (List.mem_append_right _ (hCtorSub im him cm hcm))).1⟩
                        have ⟨hsz1, heq1⟩ := installMutBlock_eq mb c.nmCount ims envArr quot mutMap c.hints hsz hBounds
                        have hArBounds : ∀ ar ∈ auxRecs, ar.1 < c.nmCount := fun ar har' =>
                          (hallAux' ar.1 (by show ar.1 ∈ auxRecNms.filterMap id; rw [← harMap]; exact List.mem_map_of_mem har')).1
                        have ⟨hszFin, heqFin⟩ := installAuxRecs_eq mb c.nmCount auxRecs
                          (installMutBlock envArr mutMap mb ims).1 quot (installMutBlock envArr mutMap mb ims).2
                          c.hints hsz1 hArBounds
                        have hAllNd : (ims.map (·.indNm) ++ mb.recNms ++ ims.flatMap (fun im => im.ctors.map (·.nm)) ++
                            mb.auxRecNms.filterMap id).Nodup := by
                          have auxF : ∀ ti (xs : List (MutIndMemberRec × CExpr × List CExpr × List CExpr × List CtorMeta)) ts out',
                              verifyMiRecTypes false true c mb ti xs ts = some out' →
                              out'.flatMap (fun im => im.ctors.map (·.nm)) = xs.flatMap (fun x => x.2.2.2.2.map (·.nm)) := by
                            intro ti xs; induction xs generalizing ti with
                            | nil => intro ts out' hv'; simp [verifyMiRecTypes] at hv'; subst hv'; rfl
                            | cons hd tl ih =>
                              intro ts out' hv'; unfold verifyMiRecTypes at hv'
                              split at hv'
                              · split at hv'
                                · cases h2 : verifyMiRecTypes false true c mb (ti + 1) tl ts with
                                  | none => rw [h2] at hv'; cases hv'
                                  | some t0 => rw [h2] at hv'; cases hv'; simp [ih (ti + 1) ts t0 h2]
                                · cases hv'
                              · cases hv'
                          have auxM : ∀ (xs : List (MutIndMemberRec × CExpr × List CExpr × List CExpr × List CtorMeta)),
                              (∀ x ∈ xs, x.2.2.2.2.map (·.nm) = x.1.ctors.map (·.nm)) →
                              xs.flatMap (fun x => x.2.2.2.2.map (·.nm)) =
                                (xs.map (fun x => x.1)).flatMap (fun mr => mr.ctors.map (·.nm)) := by
                            intro xs; induction xs with
                            | nil => intro _; rfl
                            | cons x xs ih =>
                              intro hh; simp [hh x (List.mem_cons_self ..), ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))]
                          rw [hInEq, auxF 0 memFull allTargets ims hv, auxM memFull hmfCnms, hmfEq]
                          exact noDupNat_sound3 _ handAll
                        have hNp1 : mb.nPrimary ≥ 1 := by
                          cases members with | nil => simp at hneEmpty | cons _ _ => simp [mb]
                        have hImSpec : ∀ im ∈ ims,
                            envArr[im.indNm]?.join = none ∧ envArr[im.recNm]?.join = none ∧
                            (∀ cm ∈ im.ctors, envArr[cm.nm]?.join = none) ∧
                            exprHasAnyConst (ims.map (·.indNm)) im.ty = false ∧
                            im.ty.loose = 0 ∧ im.ty.allParamsIn mb.lps = true ∧
                            (∃ s, HasTypeV3 ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ [] im.ty (.sort s)) := by
                          intro im him
                          rcases himsMem im him with ⟨x, hx, _, _, _, htx, _⟩
                          have auxC : ∀ xs m0 out0 m1,
                              checkMiMemberCtors false true c
                                ⟨⟨fun k => (extendMutTypesArr envArr lps ((mr0, ity0, pTys0, iTys0, indLv0) :: tl0))[k]?.join, quot⟩, mutMap, c.hints⟩
                                fuel np lps primaryNms indLv0 xs m0 = some (out0, m1) →
                              ∀ z ∈ out0, ∃ w ∈ xs, w.1 = z.1 ∧ w.2.1 = z.2.1 := by
                            intro xs; induction xs with
                            | nil => intro m0 out0 m1 hc0; simp [checkMiMemberCtors] at hc0; rcases hc0 with ⟨rfl, _⟩; intro _ hz; nomatch hz
                            | cons w ws ih =>
                              intro m0 out0 m1 hc0; unfold checkMiMemberCtors at hc0
                              rcases w with ⟨mw, iw, pw, iww, lw⟩
                              cases hd1 : checkCtorDecls3 false true c _ fuel mw.indNm lps np mw.ni pw indLv0 true mw.ctors m0 with
                              | none => rw [hd1] at hc0; cases hc0
                              | some p1 =>
                                rcases p1 with ⟨cms1, m01⟩; rw [hd1] at hc0; dsimp only at hc0
                                split at hc0
                                · cases hc0
                                · cases hd2 : checkMiMemberCtors false true c _ fuel np lps primaryNms indLv0 ws m01 with
                                  | none => rw [hd2] at hc0; cases hc0
                                  | some p2 =>
                                    rcases p2 with ⟨t2, m02⟩; rw [hd2] at hc0; cases hc0
                                    intro z hz
                                    rcases List.mem_cons.mp hz with rfl | hzt
                                    · exact ⟨(mw, iw, pw, iww, lw), List.mem_cons_self .., rfl, rfl⟩
                                    · rcases ih m01 t2 m02 hd2 z hzt with ⟨w', hw', he'⟩
                                      exact ⟨w', List.mem_cons_of_mem _ hw', he'⟩
                          rcases auxC _ _ _ _ hmc x hx with ⟨y, hy, _, hy2⟩
                          have ⟨hno, hlt, hpa, hts⟩ := htyProps y hy
                          refine ⟨(hall' im.indNm (by apply List.mem_append_left; apply List.mem_append_left; rw [← hInEq]; exact List.mem_map_of_mem him)).2,
                            (hall' im.recNm (by apply List.mem_append_left; apply List.mem_append_right; rw [← hRnEq]; exact List.mem_map_of_mem him)).2,
                            fun cm hcm => (hall' cm.nm (List.mem_append_right _ (hCtorSub im him cm hcm))).2,
                            by rw [hInEq, htx, ← hy2]; exact hno,
                            by rw [htx, ← hy2]; exact hlt,
                            by rw [htx, ← hy2]; exact hpa,
                            by rw [htx, ← hy2]; exact hts⟩
                        have hElimMb : if mb.elimLvCount = 1 then
                            (isPosP [] mb.indLevel = true ∨
                              (mb.nPrimary = 1 ∧ mb.targets.length = 1 ∧
                                match ims with | [im] => canLargeElim mb.indLevel im.ctors = true | _ => False)) ∧
                            mb.elimLvNm ∉ mb.lps
                          else mb.elimLvCount = 0 ∧ mb.elimLvNm = 0 := by
                          by_cases h1 : elc = 1
                          · simp only [h1, ↓reduceIte, mb] at hElimSpec ⊢
                            refine ⟨?_, hElimSpec.2⟩
                            rcases hElimSpec.1 with hp | ⟨a, b, im0, him0, hcle0⟩
                            · exact .inl hp
                            · subst him0; exact .inr ⟨a, b, hcle0⟩
                          · simp only [h1, ↓reduceIte, mb] at hElimSpec ⊢
                            exact hElimSpec
                        have hArSpec : ∀ ar ∈ auxRecs, envArr[ar.1]?.join = none ∧
                            ar.2.2.loose = 0 ∧ ar.2.2.allParamsIn mb.recLps = true := fun ar har' =>
                          ⟨(hallAux' ar.1 (by show ar.1 ∈ auxRecNms.filterMap id; rw [← harMap]; exact List.mem_map_of_mem har')).2,
                           (harProps ar har').1, (harProps ar har').2⟩
                        have hvs : ValidMutualSpec ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ mb ims auxSpecs auxRecs :=
                          ⟨noDupNat_sound3 lps hlnd, hNp1, by rw [himsLen, hmemLen], by simp [mb, recNms],
                           by simp [mb, auxRecNms],
                           hAllNd, hImSpec, hauxT, by rw [hInEq]; exact hposAll, hElimMb,
                           fun ti im hk => by
                             have ⟨h1, h2, h3, h4⟩ := himsRec ti im hk
                             simp only [Nat.zero_add] at h1 h2; exact ⟨h2, h1, h3, h4⟩,
                           hArSpec, harMap⟩
                        refine ⟨hszFin, .mi ?_ rfl hvs, Memo3Valid.nextGen hm2⟩
                        rw [heqFin, heq1]
                      have hIfNot {α : Type} {b : Bool} {k : Option α} {v : α}
                          (hh : (if (!b) = true then none else k) = some v) : b = true ∧ k = some v := by
                        cases b with
                        | false => simp at hh
                        | true => exact ⟨rfl, by simpa using hh⟩
                      by_cases he1 : members.head!.elimLvCount = 1
                      · let eln := members.head!.elimLvNm
                        simp only [he1, ↓reduceIte] at h
                        rcases hIfNot h with ⟨helT, hrest⟩
                        cases hv : verifyMiRecTypes false true c ⟨np, lps, indLv0, members.length, 1, eln, recNms, allTargets, auxRecNms⟩ 0 memFull allTargets with
                        | none => rw [hv] at hrest; cases hrest
                        | some ims =>
                          cases har : collectAuxRecs ⟨np, lps, indLv0, members.length, 1, eln, recNms, allTargets, auxRecNms⟩ members.head!.indNm pTys0 0 auxRecNms with
                          | none => rw [hv, har] at hrest; cases hrest
                          | some auxRecs =>
                            rw [hv, har] at hrest; cases hrest
                            have ⟨himsLen, _, _, himsMem, _⟩ := verifyMiRecTypes_ok true c _ 0 memFull allTargets ims hv
                            have hmemLen : memFull.length = members.length := by
                              have := congrArg List.length (hmfMr.trans hmrEq); simpa using this
                            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                              List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq, decide_eq_true_eq] at helT
                            have hElim : (isPosP [] indLv0 = true ∨
                                (members.length = 1 ∧ allTargets.length = 1 ∧
                                  ∃ im, ims = [im] ∧ canLargeElim indLv0 im.ctors = true)) ∧
                                eln ∉ lps := by
                              refine ⟨?_, helT.2⟩
                              rcases helT.1.1 with hp | ⟨⟨h1m, h1t⟩, hcle⟩
                              · exact .inl hp
                              · right; refine ⟨h1m, h1t, ?_⟩
                                have hlenI : ims.length = 1 := by rw [himsLen, hmemLen, h1m]
                                have hlenM : memFull.length = 1 := by rw [hmemLen, h1m]
                                cases ims with
                                | nil => simp at hlenI
                                | cons im0 imR => cases imR with
                                  | cons _ _ => simp at hlenI
                                  | nil => cases memFull with
                                    | nil => simp at hlenM
                                    | cons mf0 mfR => cases mfR with
                                      | cons _ _ => simp at hlenM
                                      | nil =>
                                        rcases himsMem im0 (List.mem_cons_self ..) with ⟨x, hx, _, _, hcx, _, _⟩
                                        simp at hx; subst hx
                                        exact ⟨im0, rfl, by rw [hcx]; exact hcle⟩
                            exact finishMi 1 eln ims auxRecs (by simp only [↓reduceIte]; exact hElim) hv har
                      · simp only [he1, ↓reduceIte] at h
                        rcases hIfNot h with ⟨helT, hrest⟩
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at helT
                        simp only [helT.1, helT.2] at hrest
                        cases hv : verifyMiRecTypes false true c ⟨np, lps, indLv0, members.length, 0, 0, recNms, allTargets, auxRecNms⟩ 0 memFull allTargets with
                        | none => rw [hv] at hrest; cases hrest
                        | some ims =>
                          cases har : collectAuxRecs ⟨np, lps, indLv0, members.length, 0, 0, recNms, allTargets, auxRecNms⟩ members.head!.indNm pTys0 0 auxRecNms with
                          | none => rw [hv, har] at hrest; cases hrest
                          | some auxRecs =>
                            rw [hv, har] at hrest; cases hrest
                            exact finishMi 0 0 ims auxRecs (by simp) hv har
                  · have hauxF : _ = false := Bool.eq_false_iff.mpr hauxOk
                    rw [hauxF] at h; simp at h
  | pr _ _ _ _ => simp at h

theorem checkDecls3_sound (mode : CIQ3Mode)
    (hmode : mode = .standardOnly ∨ mode = .standardCiq ∨ mode = .standardCiq3)
    (c : Cert3) (fuel : Nat) :
    ∀ rs envArr quot mutMap st mem st',
      envArr.size = c.nmCount →
      Memo3Valid ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ c.steps.size c.eqs.size mem →
      checkDecls3 mode c fuel envArr quot mutMap st mem rs = some st' →
      ValidEnvV3 ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩ rs
  | [], _, _, _, _, _, _, _, _, _ => .nil
  | r :: rs, envArr, quot, mutMap, st, mem, st', hsz, hm, h => by
    unfold checkDecls3 at h
    cases hd : checkDecl3 mode c envArr quot mutMap fuel st mem r with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨env1, q1, m1, st1, mem1⟩
      rw [hd] at h
      have ⟨hsz1, hok, hm1⟩ := checkDecl3_sound mode hmode c envArr quot mutMap fuel st st1 mem mem1 r env1 q1 m1 hsz hm hd
      have ih := checkDecls3_sound mode hmode c fuel rs env1 q1 m1 st1 mem1 st' hsz1 hm1 h
      cases hok with
      | base heqE hnone hvd _ => rw [heqE] at ih; exact .base hnone hvd ih
      | ind heqE _ htyS => rw [heqE] at ih; exact .ind htyS ih
      | qt heqE _ hvq => rw [heqE] at ih; exact .qt hvq ih
      | mi heqE _ hvs => rw [heqE] at ih; exact .mi hvs ih

private theorem foldZero3 {α : Type} (arr : Array α) (p : α → Bool)
    (hz : arr.foldl (fun n x => if p x then n + 1 else n) 0 = 0) :
    ∀ x ∈ arr, p x = false := by
  have hlist : arr.toList.foldl (fun n x => if p x then n + 1 else n) 0 = 0 := by
    rw [← Array.foldl_toList] at hz; exact hz
  have gen : ∀ (xs : List α) (acc : Nat),
      xs.foldl (fun n x => if p x then n + 1 else n) acc = 0 → acc = 0 ∧ ∀ x ∈ xs, p x = false := by
    intro xs; induction xs with
    | nil => intro acc h; exact ⟨h, fun _ hm => nomatch hm⟩
    | cons y ys ih =>
      intro acc h; simp only [List.foldl_cons] at h
      have ⟨ha, hr⟩ := ih _ h
      split at ha
      · omega
      · rename_i hpy
        exact ⟨ha, fun x hx => (List.mem_cons.mp hx).elim
          (fun he => he ▸ Bool.eq_false_iff.mpr hpy) (hr x)⟩
  intro x hx; exact (gen arr.toList 0 hlist).2 x (by simpa using hx)

theorem checkCertV3_sound (mode : CIQ3Mode)
    (hmode : mode = .standardOnly ∨ mode = .standardCiq ∨ mode = .standardCiq3)
    (c : Cert3) (hok : checkCertV3 mode c = true) :
    c.header.nPrim = 0 ∧
    (∀ s ∈ c.steps, isPrimStep3 s = false) ∧
    (∀ q ∈ c.eqs, isPrimEq3 q = false) ∧
    (∀ d ∈ c.decls, isPrimDecl3 d = false) ∧
    (mode = .standardOnly → c.header.nCiq = 0 ∧ c.header.nLit = 0 ∧ c.header.nMnInd = 0 ∧
      c.hasProjExpr = false ∧ c.hasLitExpr = false) ∧
    (mode = .standardCiq → c.header.nLit = 0 ∧ c.header.nMnInd = 0 ∧ c.hasLitExpr = false) ∧
    ValidEnvV3 ⟨⟨fun _ => none, none⟩, fun _ => none, c.hints⟩ c.decls.toList := by
  have hInitEq : (⟨⟨fun k => (Array.replicate c.nmCount (none : Option DeclEntry))[k]?.join, none⟩,
      fun _ => none, c.hints⟩ : CIQ3Env) = ⟨⟨fun _ => none, none⟩, fun _ => none, c.hints⟩ := by
    congr 1; congr 1; funext k; by_cases hk : k < c.nmCount <;> simp [hk]
  have hInitMem : Memo3Valid ⟨⟨fun k => (Array.replicate c.nmCount (none : Option DeclEntry))[k]?.join, none⟩,
      fun _ => none, c.hints⟩ c.steps.size c.eqs.size
      ⟨Array.replicate c.steps.size none, Array.replicate c.eqs.size none, 0⟩ := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro sid g Γ e T h; by_cases hs : sid < c.steps.size <;> simp [hs] at h
    · intro eid g Γ a b h; by_cases he : eid < c.eqs.size <;> simp [he] at h
  unfold checkCertV3 checkCertV3Stats at hok
  dsimp only at hok
  rcases hmode with rfl | rfl | rfl
  · rcases Option.isSome_iff_exists.mp hok with ⟨st', hst'⟩
    by_cases hcf : ((c.header.nNames == c.nmCount && c.header.nLevels == c.lv.size &&
        c.header.nExprs == c.ex.size && c.header.nDecls == c.decls.size &&
        c.header.nSteps == c.steps.size && c.header.nEqs == c.eqs.size && c.endLines == c.totalLines) &&
      (c.header.nPrim == 0 && c.header.nCiq == 0 && c.header.nLit == 0 && c.header.nMnInd == 0 &&
        (c.steps.foldl (fun n s => if isPrimStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isPrimEq3 q then n + 1 else n) 0 +
          c.decls.foldl (fun n d => if isPrimDecl3 d then n + 1 else n) 0) == 0 &&
        (c.decls.foldl (fun n d => if isCiqDecl3 d then n + 1 else n) 0 +
          c.steps.foldl (fun n s => if isCiqStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isCiqEq3 q then n + 1 else n) 0) == 0 &&
        (c.steps.foldl (fun n s => if isLitStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isLitEq3 q then n + 1 else n) 0) == 0 &&
        c.decls.foldl (fun n d => if isMiDecl3 d then n + 1 else n) 0 == 0 &&
        !c.hasProjExpr && !c.hasLitExpr)) = true
    · simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst'
      have hve := checkDecls3_sound .standardOnly (.inl rfl) c _ c.decls.toList _ none (fun _ => none) _ _ st'
        (by simp) hInitMem hst'
      rw [hInitEq] at hve
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcf
      rcases hcf with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnp, hnc⟩, hnl⟩, hnm⟩, hact⟩, _⟩, _⟩, _⟩, hpj⟩, hlt⟩⟩
      exact And.intro hnp (And.intro (foldZero3 c.steps isPrimStep3 (by omega))
        (And.intro (foldZero3 c.eqs isPrimEq3 (by omega))
          (And.intro (foldZero3 c.decls isPrimDecl3 (by omega))
            (And.intro (fun _ => ⟨hnc, hnl, hnm, hpj, hlt⟩)
              (And.intro (fun h => nomatch h) hve)))))
    · simp only [Bool.not_eq_true] at hcf; simp only [hcf, Bool.not_false, ↓reduceIte] at hst'; cases hst'
  · rcases Option.isSome_iff_exists.mp hok with ⟨st', hst'⟩
    by_cases hcf : ((c.header.nNames == c.nmCount && c.header.nLevels == c.lv.size &&
        c.header.nExprs == c.ex.size && c.header.nDecls == c.decls.size &&
        c.header.nSteps == c.steps.size && c.header.nEqs == c.eqs.size && c.endLines == c.totalLines) &&
      (c.header.nPrim == 0 &&
        c.header.nCiq == (c.decls.foldl (fun n d => if isCiqDecl3 d then n + 1 else n) 0 +
          c.steps.foldl (fun n s => if isCiqStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isCiqEq3 q then n + 1 else n) 0) &&
        c.header.nLit == 0 && c.header.nMnInd == 0 &&
        (c.steps.foldl (fun n s => if isPrimStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isPrimEq3 q then n + 1 else n) 0 +
          c.decls.foldl (fun n d => if isPrimDecl3 d then n + 1 else n) 0) == 0 &&
        (c.steps.foldl (fun n s => if isLitStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isLitEq3 q then n + 1 else n) 0) == 0 &&
        c.decls.foldl (fun n d => if isMiDecl3 d then n + 1 else n) 0 == 0 && !c.hasLitExpr)) = true
    · simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst'
      have hve := checkDecls3_sound .standardCiq (.inr (.inl rfl)) c _ c.decls.toList _ none (fun _ => none) _ _ st'
        (by simp) hInitMem hst'
      rw [hInitEq] at hve
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcf
      rcases hcf with ⟨_, ⟨⟨⟨⟨⟨⟨⟨hnp, _⟩, hnl⟩, hnm⟩, hact⟩, _⟩, _⟩, hlt⟩⟩
      exact And.intro hnp (And.intro (foldZero3 c.steps isPrimStep3 (by omega))
        (And.intro (foldZero3 c.eqs isPrimEq3 (by omega))
          (And.intro (foldZero3 c.decls isPrimDecl3 (by omega))
            (And.intro (fun h => nomatch h)
              (And.intro (fun _ => ⟨hnl, hnm, hlt⟩) hve)))))
    · simp only [Bool.not_eq_true] at hcf; simp only [hcf, Bool.not_false, ↓reduceIte] at hst'; cases hst'
  · rcases Option.isSome_iff_exists.mp hok with ⟨st', hst'⟩
    by_cases hcf : ((c.header.nNames == c.nmCount && c.header.nLevels == c.lv.size &&
        c.header.nExprs == c.ex.size && c.header.nDecls == c.decls.size &&
        c.header.nSteps == c.steps.size && c.header.nEqs == c.eqs.size && c.endLines == c.totalLines) &&
      (c.header.nPrim == 0 &&
        (c.steps.foldl (fun n s => if isPrimStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isPrimEq3 q then n + 1 else n) 0 +
          c.decls.foldl (fun n d => if isPrimDecl3 d then n + 1 else n) 0) == 0 &&
        c.header.nCiq == (c.decls.foldl (fun n d => if isCiqDecl3 d then n + 1 else n) 0 +
          c.steps.foldl (fun n s => if isCiqStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isCiqEq3 q then n + 1 else n) 0) &&
        c.header.nLit == (c.steps.foldl (fun n s => if isLitStep3 s then n + 1 else n) 0 +
          c.eqs.foldl (fun n q => if isLitEq3 q then n + 1 else n) 0) &&
        c.header.nMnInd == c.decls.foldl (fun n d => if isMiDecl3 d then n + 1 else n) 0)) = true
    · simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst'
      have hve := checkDecls3_sound .standardCiq3 (.inr (.inr rfl)) c _ c.decls.toList _ none (fun _ => none) _ _ st'
        (by simp) hInitMem hst'
      rw [hInitEq] at hve
      simp only [Bool.and_eq_true, beq_iff_eq] at hcf
      rcases hcf with ⟨_, ⟨⟨⟨⟨hnp, hact⟩, _⟩, _⟩, _⟩⟩
      exact And.intro hnp (And.intro (foldZero3 c.steps isPrimStep3 (by omega))
        (And.intro (foldZero3 c.eqs isPrimEq3 (by omega))
          (And.intro (foldZero3 c.decls isPrimDecl3 (by omega))
            (And.intro (fun h => nomatch h)
              (And.intro (fun h => nomatch h) hve)))))
    · simp only [Bool.not_eq_true] at hcf; simp only [hcf, Bool.not_false, ↓reduceIte] at hst'; cases hst'

end LambKernelV2.CertCIQ2
