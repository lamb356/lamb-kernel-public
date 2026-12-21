import LambKernelV2.CertCIQ
import LambKernelV2.CertProofs

/-!
# Soundness Proofs for `LambKernelV2.CertCIQ` (`CertCIQProofs.lean`)

Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.CertCIQ

open LambKernelV2.Cert

theorem levLeqClosed_sound (a b : CLevel) (h : levLeqClosed a b = true) :
    ∀ ρ, a.eval ρ ≤ b.eval ρ :=
  fun ρ => levLeq_sound _ [] a b h ρ (fun _ hp => nomatch hp)

theorem getAppFnArgsAcc_eq (e : CExpr) (acc : List CExpr) :
    mkApps (getAppFnArgsAcc e acc).1 (getAppFnArgsAcc e acc).2 = mkApps e acc := by
  induction e generalizing acc with
  | app f a ihf _ => exact ihf (a :: acc)
  | _ => rfl

theorem getAppFnArgs_eq (e : CExpr) :
    mkApps (getAppFnArgs e).1 (getAppFnArgs e).2 = e :=
  getAppFnArgsAcc_eq e []

private theorem noDupNat_sound2 : ∀ l, noDupNat l = true → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, noDupNat_sound2 xs h.2⟩

private theorem getEx2_ok {noProj : Bool} {c : Cert2} {lps : List Nat} {i : Nat} {e : CExpr}
    (h : getEx2 false noProj c lps i = some e) :
    (if noProj then e.isPure = true else exprNoPrim e = true) ∧ e.allParamsIn lps = true := by
  unfold getEx2 at h
  cases hx : c.ex[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; dsimp only [Option.bind] at h
    by_cases hp : ((if false then true else if noProj then x.isPure else exprNoPrim x) &&
        x.allParamsIn lps) = true
    · rw [ite_eq_left hp] at h; cases h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hp
      cases noProj <;> simpa using hp
    · rw [ite_eq_right hp] at h; cases h

def Memo2.valid (env : CIQEnv) (nSt nEq : Nat) (m : Memo2) : Prop :=
  m.st.size = nSt ∧ m.eq.size = nEq ∧
  (∀ (sid g : Nat) (Γ : CCtx) (e T : CExpr),
    m.st[sid]?.join = some (g, Γ, e, T) → g ≤ m.gen ∧ (g = m.gen → HasTypeCIQ env Γ e T)) ∧
  (∀ (eid g : Nat) (Γ : CCtx) (a b : CExpr),
    m.eq[eid]?.join = some (g, Γ, a, b) → g ≤ m.gen ∧ (g = m.gen → DefEqCIQ env Γ a b))

private theorem getElem?_setIfInBounds_eq {α : Type} (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) (k : Nat) :
    (a.setIfInBounds i v)[k]? = if k = i then some v else a[k]? := by
  by_cases h : k = i
  · subst h
    simp [Array.setIfInBounds, hi]
  · simp [Array.setIfInBounds, hi, h]
    exact Array.getElem?_set_ne hi (Ne.symm h)

private theorem Memo2.putSt_valid {env : CIQEnv} {nSt nEq : Nat} {m : Memo2}
    (hm : m.valid env nSt nEq) {sid : Nat} (hs : sid < nSt) {Γ : CCtx} {e T : CExpr}
    (ht : HasTypeCIQ env Γ e T) : (m.putSt sid Γ e T).valid env nSt nEq := by
  refine ⟨by simp [Memo2.putSt, Array.size_setIfInBounds, hm.1], hm.2.1, ?_, hm.2.2.2⟩
  intro k g Γ' e' T' hk
  unfold Memo2.putSt at hk; dsimp only at hk ⊢
  rw [getElem?_setIfInBounds_eq m.st sid _ (by have := hm.1; omega) k] at hk
  by_cases hki : k = sid
  · rw [ite_eq_left hki] at hk; simp at hk; rcases hk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Nat.le_refl _, fun _ => ht⟩
  · rw [ite_eq_right hki] at hk; exact hm.2.2.1 k g Γ' e' T' hk

private theorem Memo2.putEq_valid {env : CIQEnv} {nSt nEq : Nat} {m : Memo2}
    (hm : m.valid env nSt nEq) {eid : Nat} (he : eid < nEq) {Γ : CCtx} {a b : CExpr}
    (hq : DefEqCIQ env Γ a b) : (m.putEq eid Γ a b).valid env nSt nEq := by
  refine ⟨hm.1, by simp [Memo2.putEq, Array.size_setIfInBounds, hm.2.1], hm.2.2.1, ?_⟩
  intro k g Γ' a' b' hk
  unfold Memo2.putEq at hk; dsimp only at hk ⊢
  rw [getElem?_setIfInBounds_eq m.eq eid _ (by have := hm.2.1; omega) k] at hk
  by_cases hki : k = eid
  · rw [ite_eq_left hki] at hk; simp at hk; rcases hk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Nat.le_refl _, fun _ => hq⟩
  · rw [ite_eq_right hki] at hk; exact hm.2.2.2 k g Γ' a' b' hk

private theorem Memo2.nextGen_valid {env env' : CIQEnv} {nSt nEq : Nat} {m : Memo2}
    (hm : m.valid env nSt nEq) : m.nextGen.valid env' nSt nEq := by
  refine ⟨hm.1, hm.2.1, ?_, ?_⟩
  · intro sid g Γ e T hs
    have hle := (hm.2.2.1 sid g Γ e T hs).1
    exact ⟨by dsimp [Memo2.nextGen]; omega, fun heq => by dsimp [Memo2.nextGen] at heq; omega⟩
  · intro eid g Γ a b he
    have hle := (hm.2.2.2 eid g Γ a b he).1
    exact ⟨by dsimp [Memo2.nextGen]; omega, fun heq => by dsimp [Memo2.nextGen] at heq; omega⟩

private theorem checkStepRec2_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat)
    (stGo eqGo : StepFn)
    (hst : ∀ Γ s m e T m', m.valid env c.steps.size c.eqs.size →
      stGo Γ s m = some (e, T, m') → HasTypeCIQ env Γ e T ∧ m'.valid env c.steps.size c.eqs.size)
    (heq : ∀ Γ q m a b m', m.valid env c.steps.size c.eqs.size →
      eqGo Γ q m = some (a, b, m') → DefEqCIQ env Γ a b ∧ m'.valid env c.steps.size c.eqs.size)
    (Γ : CCtx) (sid : Nat) (m : Memo2) (r : StepRec2) (e T : CExpr) (m' : Memo2)
    (hm : m.valid env c.steps.size c.eqs.size)
    (h : checkStepRec2 false noProj c env lps stGo eqGo Γ sid m r = some (e, T, m')) :
    HasTypeCIQ env Γ e T ∧ m'.valid env c.steps.size c.eqs.size := by
  cases r with
  | bv i ti =>
    simp only [checkStepRec2] at h
    cases h1 : getEx2 false noProj c lps ti <;> simp [h1] at h
    cases h2 : Γ[i]? <;> simp [h2] at h
    rcases h with ⟨h3, rfl, rfl, rfl⟩; exact ⟨by rw [← h3]; exact .var h2, hm⟩
  | so li =>
    simp only [checkStepRec2, Option.map_eq_some_iff] at h
    rcases h with ⟨l, _, hpair⟩; cases hpair; exact ⟨.sort, hm⟩
  | cn nm lsi =>
    simp only [checkStepRec2] at h
    cases h1 : env.envDecl nm <;> simp [h1] at h
    cases h2 : getLvs2 c lps lsi <;> simp [h2] at h
    rcases h with ⟨h3, rfl, rfl, rfl⟩; exact ⟨.const h1 h3, hm⟩
  | ap fs as ae =>
    simp only [checkStepRec2] at h
    split at h
    · cases hfn : stGo Γ fs m with
      | none => rw [hfn] at h; cases h
      | some pfn =>
        rcases pfn with ⟨fn, ft, m1⟩
        have ⟨hfnt, hm1⟩ := hst Γ fs m fn ft m1 hm hfn
        cases ft with
        | pi A B =>
          rw [hfn] at h; dsimp only at h
          cases ha : stGo Γ as m1 with
          | none => rw [ha] at h; cases h
          | some pa =>
            rcases pa with ⟨a, A', m2⟩
            have ⟨hat, hm2⟩ := hst Γ as m1 a A' m2 hm1 ha
            rw [ha] at h; dsimp only at h
            cases hq : eqGo Γ ae m2 with
            | none => rw [hq] at h; cases h
            | some pq =>
              rcases pq with ⟨q1, q2, m3⟩
              have ⟨hqt, hm3⟩ := heq Γ ae m2 q1 q2 m3 hm2 hq
              rw [hq] at h; dsimp only at h
              split at h
              · rename_i hc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                rcases hc with ⟨rfl, rfl⟩; cases h
                exact ⟨.app hfnt hat hqt, hm3⟩
              · cases h
        | _ => rw [hfn] at h; cases h
    · cases h
  | lm di ds bs =>
    simp only [checkStepRec2] at h
    split at h
    · cases hd : getEx2 false noProj c lps di with
      | none => rw [hd] at h; cases h
      | some de =>
        cases hds : stGo Γ ds m with
        | none => rw [hd, hds] at h; cases h
        | some pds =>
          rcases pds with ⟨d1, dt, m1⟩
          have ⟨hdst, hm1⟩ := hst Γ ds m d1 dt m1 hm hds
          cases dt with
          | sort l =>
            rw [hd, hds] at h; dsimp only at h
            split at h
            · rename_i hde; subst hde
              cases hb : stGo ((de, none) :: Γ) bs m1 with
              | none => rw [hb] at h; cases h
              | some pb =>
                rcases pb with ⟨b, B, m2⟩; rw [hb] at h; cases h
                have ⟨hbt, hm2⟩ := hst _ bs m1 b B m2 hm1 hb
                exact ⟨.lam hdst hbt, hm2⟩
            · cases h
          | _ => rw [hd, hds] at h; cases h
    · cases h
  | pi di ds cs =>
    simp only [checkStepRec2] at h
    split at h
    · cases hd : getEx2 false noProj c lps di with
      | none => rw [hd] at h; cases h
      | some de =>
        cases hds : stGo Γ ds m with
        | none => rw [hd, hds] at h; cases h
        | some pds =>
          rcases pds with ⟨d1, dt, m1⟩
          have ⟨hdst, hm1⟩ := hst Γ ds m d1 dt m1 hm hds
          cases dt with
          | sort l1 =>
            rw [hd, hds] at h; dsimp only at h
            split at h
            · rename_i hde; subst hde
              cases hc : stGo ((de, none) :: Γ) cs m1 with
              | none => rw [hc] at h; cases h
              | some pcs =>
                rcases pcs with ⟨ce, ct, m2⟩
                have ⟨hct, hm2⟩ := hst _ cs m1 ce ct m2 hm1 hc
                cases ct with
                | sort l2 => rw [hc] at h; cases h; exact ⟨.pi hdst hct, hm2⟩
                | _ => rw [hc] at h; cases h
            · cases h
          | _ => rw [hd, hds] at h; cases h
    · cases h
  | lt ti vi ts vs veq bs =>
    simp only [checkStepRec2] at h
    split at h
    · cases hti : getEx2 false noProj c lps ti with
      | none => rw [hti] at h; cases h
      | some te =>
        cases hvi : getEx2 false noProj c lps vi with
        | none => rw [hti, hvi] at h; cases h
        | some ve =>
          cases hts : stGo Γ ts m with
          | none => rw [hti, hvi, hts] at h; cases h
          | some pts =>
            rcases pts with ⟨t1, tt, m1⟩
            have ⟨htst, hm1⟩ := hst Γ ts m t1 tt m1 hm hts
            cases tt with
            | sort l =>
              rw [hti, hvi, hts] at h; dsimp only at h
              cases hvs : stGo Γ vs m1 with
              | none => rw [hvs] at h; cases h
              | some pvs =>
                rcases pvs with ⟨v1, T', m2⟩
                have ⟨hvst, hm2⟩ := hst Γ vs m1 v1 T' m2 hm1 hvs
                rw [hvs] at h; dsimp only at h
                cases hq : eqGo Γ veq m2 with
                | none => rw [hq] at h; cases h
                | some pq =>
                  rcases pq with ⟨q1, q2, m3⟩
                  have ⟨hqt, hm3⟩ := heq Γ veq m2 q1 q2 m3 hm2 hq
                  rw [hq] at h; dsimp only at h
                  split at h
                  · rename_i hc
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                    rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                    cases hb : stGo ((_, some _) :: Γ) bs m3 with
                    | none => rw [hb] at h; cases h
                    | some pb =>
                      rcases pb with ⟨b, B, m4⟩; rw [hb] at h; cases h
                      have ⟨hbt, hm4⟩ := hst _ bs m3 b B m4 hm3 hb
                      exact ⟨.letE htst hvst hqt hbt, hm4⟩
                  · cases h
            | _ => rw [hti, hvi, hts] at h; cases h
    · cases h
  | cv inS eqId =>
    simp only [checkStepRec2] at h
    split at h
    · cases hi : stGo Γ inS m with
      | none => rw [hi] at h; cases h
      | some pi =>
        rcases pi with ⟨e1, T1, m1⟩
        have ⟨hit, hm1⟩ := hst Γ inS m e1 T1 m1 hm hi
        rw [hi] at h; dsimp only at h
        cases hq : eqGo Γ eqId m1 with
        | none => rw [hq] at h; cases h
        | some pq =>
          rcases pq with ⟨q1, q2, m2⟩
          have ⟨hqt, hm2⟩ := heq Γ eqId m1 q1 q2 m2 hm1 hq
          rw [hq] at h; dsimp only at h
          split at h
          · rename_i he1; subst he1; cases h; exact ⟨.conv hit hqt, hm2⟩
          · cases h
    · cases h
  | pj indNm fld structS structTyEq fieldSortS =>
    simp only [checkStepRec2] at h
    split at h
    · cases h
    · cases hind : env.decls indNm with
      | none => rw [hind] at h; cases h
      | some de =>
        cases de with
        | ind im =>
          rw [hind] at h; dsimp only at h
          cases hct : im.ctors with
          | nil => rw [hct] at h; cases h
          | cons ctor rest =>
            cases rest with
            | cons _ _ => rw [hct] at h; cases h
            | nil =>
              rw [hct] at h; dsimp only at h
              split at h
              · rename_i hok
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
                rcases hok with ⟨⟨hrec, hidx⟩, hfld⟩
                cases hs : stGo Γ structS m with
                | none => rw [hs] at h; cases h
                | some ps =>
                  rcases ps with ⟨s, T1, m1⟩
                  have ⟨hsty, hm1⟩ := hst Γ structS m s T1 m1 hm hs
                  rw [hs] at h; dsimp only at h
                  cases hq : eqGo Γ structTyEq m1 with
                  | none => rw [hq] at h; cases h
                  | some pq =>
                    rcases pq with ⟨q1, q2, m2⟩
                    have ⟨hqty, hm2⟩ := heq Γ structTyEq m1 q1 q2 m2 hm1 hq
                    rw [hq] at h; dsimp only at h
                    split at h
                    · rename_i hTq; subst hTq
                      have hqeq := getAppFnArgs_eq q2
                      cases hga : getAppFnArgs q2 with
                      | mk fn params =>
                        rw [hga] at h hqeq; dsimp only at h hqeq
                        cases fn with
                        | const cNm ls =>
                          dsimp only at h
                          split at h
                          · rename_i hcl
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcl
                            rcases hcl with ⟨⟨rfl, hll⟩, hpl⟩
                            cases hpf : projFieldType (ctor.ty.instLevels im.lps ls) params fld cNm s with
                            | none => rw [hpf] at h; cases h
                            | some fieldTy =>
                              rw [hpf] at h; dsimp only at h
                              by_cases hpos : isPosP [] (im.indLevel.inst im.lps ls) = true
                              · rw [ite_eq_left hpos] at h; cases h
                                exact ⟨.projPos hind hct hrec hidx hfld hll hpl hsty (hqeq ▸ hqty) hpf
                                  (fun ρ => isPosP_sound [] _ hpos ρ (fun _ hp => nomatch hp)), hm2⟩
                              · rw [ite_eq_right hpos] at h
                                split at h
                                · cases hfs : stGo Γ fieldSortS m2 with
                                  | none => rw [hfs] at h; cases h
                                  | some pfs =>
                                    rcases pfs with ⟨ft1, fst, m3⟩
                                    have ⟨hfst, hm3⟩ := hst Γ fieldSortS m2 ft1 fst m3 hm2 hfs
                                    cases fst with
                                    | sort fs =>
                                      rw [hfs] at h; dsimp only at h
                                      split at h
                                      · rename_i hfp
                                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
                                        rcases hfp with ⟨rfl, hz⟩; cases h
                                        exact ⟨.projProp hind hct hrec hidx hfld hll hpl hsty (hqeq ▸ hqty) hpf
                                          hfst (isZeroP_sound [] fs hz), hm3⟩
                                      · cases h
                                    | _ => rw [hfs] at h; cases h
                                · cases h
                          · cases h
                        | _ => cases h
                    · cases h
              · cases h
        | _ => rw [hind] at h; cases h
  | pr _ _ _ => simp [checkStepRec2] at h

private theorem checkEqRec2A_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat)
    (eqGo : StepFn)
    (heq : ∀ Γ q m a b m', m.valid env c.steps.size c.eqs.size →
      eqGo Γ q m = some (a, b, m') → DefEqCIQ env Γ a b ∧ m'.valid env c.steps.size c.eqs.size)
    (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec2) (e1 e2 : CExpr) (m' : Memo2)
    (hm : m.valid env c.steps.size c.eqs.size)
    (h : checkEqRec2A false noProj c env lps eqGo Γ eid m r = some (e1, e2, m')) :
    DefEqCIQ env Γ e1 e2 ∧ m'.valid env c.steps.size c.eqs.size := by
  cases r with
  | rf ei =>
    simp only [checkEqRec2A, Option.map_eq_some_iff] at h
    rcases h with ⟨e, _, hpair⟩; cases hpair; exact ⟨.refl, hm⟩
  | sy q =>
    simp only [checkEqRec2A] at h
    split at h
    · cases hq : eqGo Γ q m <;> simp [hq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have ⟨hqt, hm1⟩ := heq Γ q m _ _ _ hm hq
      exact ⟨.symm hqt, hm1⟩
    · cases h
  | tr q1 q2 =>
    simp only [checkEqRec2A] at h
    split at h
    · cases hq1 : eqGo Γ q1 m with
      | none => rw [hq1] at h; cases h
      | some p1 =>
        rcases p1 with ⟨a, b1, m1⟩
        have ⟨ht1, hm1⟩ := heq Γ q1 m a b1 m1 hm hq1
        rw [hq1] at h; dsimp only at h
        cases hq2 : eqGo Γ q2 m1 with
        | none => rw [hq2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨b2, d, m2⟩
          have ⟨ht2, hm2⟩ := heq Γ q2 m1 b2 d m2 hm1 hq2
          rw [hq2] at h; dsimp only at h
          split at h
          · rename_i hbm; subst hbm; cases h; exact ⟨.trans ht1 ht2, hm2⟩
          · cases h
    · cases h
  | sl i1 i2 =>
    simp only [checkEqRec2A] at h
    cases h1 : getLv2 c lps i1 <;> simp [h1] at h
    cases h2 : getLv2 c lps i2 <;> simp [h2] at h
    rcases h with ⟨hl, rfl, rfl, rfl⟩; exact ⟨.sortEq (levEq_sound _ _ hl), hm⟩
  | cl nm is1 is2 =>
    simp only [checkEqRec2A] at h
    cases hd : env.envDecl nm <;> simp [hd] at h
    cases h1 : getLvs2 c lps is1 <;> simp [h1] at h
    cases h2 : getLvs2 c lps is2 <;> simp [h2] at h
    rcases h with ⟨⟨har, hl⟩, rfl, rfl, rfl⟩; exact ⟨.constEq hd har (levEqList_sound _ _ hl), hm⟩
  | bt di bi ai =>
    simp only [checkEqRec2A] at h
    cases h1 : getEx2 false noProj c lps di <;> simp [h1] at h
    cases h2 : getEx2 false noProj c lps bi <;> simp [h2] at h
    cases h3 : getEx2 false noProj c lps ai <;> simp [h3] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨.beta, hm⟩
  | zt ti vi bi =>
    simp only [checkEqRec2A] at h
    cases h1 : getEx2 false noProj c lps ti <;> simp [h1] at h
    cases h2 : getEx2 false noProj c lps vi <;> simp [h2] at h
    cases h3 : getEx2 false noProj c lps bi <;> simp [h3] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨.zeta, hm⟩
  | dl i =>
    simp only [checkEqRec2A] at h
    cases hg : Γ[i]? with
    | none => rw [hg] at h; cases h
    | some p => rcases p with ⟨ty, ov⟩; cases ov with
      | none => rw [hg] at h; cases h
      | some v => rw [hg] at h; cases h; exact ⟨.deltaLocal hg, hm⟩
  | dc nm lsi =>
    simp only [checkEqRec2A] at h
    cases hd : env.envDecl nm <;> simp [hd] at h
    cases hl : getLvs2 c lps lsi <;> simp [hl] at h
    rename_i d ls; cases hv : d.val <;> simp [hv] at h
    rcases h with ⟨⟨⟨hs, hp⟩, har⟩, rfl, rfl, rfl⟩
    exact ⟨.deltaConst hd hs hp hv har, hm⟩
  | io recNm lsi argsi =>
    simp only [checkEqRec2A] at h
    split at h
    · cases h
    · cases hr : env.decls recNm <;> simp [hr] at h
      rename_i de; cases de with
      | recursor indNm rd =>
        cases hl : getLvs2 c lps lsi <;> simp [hl] at h
        cases ha : getExs2 false false c lps argsi <;> simp [ha] at h
        rename_i ls args
        cases hi : env.decls indNm <;> simp [hi] at h
        rename_i ie; cases ie with
        | ind im =>
          dsimp only at h
          by_cases hrnm : im.recNm = recNm
          · rw [ite_eq_left hrnm] at h
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨rhs, hio, hpair⟩; cases hpair
            exact ⟨.iota hr hi hrnm hio, hm⟩
          · rw [ite_eq_right hrnm] at h; cases h
        | base _ => cases h
        | ctor _ _ _ => cases h
        | recursor _ _ => cases h
      | base _ => cases h
      | ind _ => cases h
      | ctor _ _ _ => cases h
  | qr liftNm lui lvi ai ri bi fi hi avi =>
    simp only [checkEqRec2A] at h
    split at h
    · cases h
    · cases hq : env.quot <;> simp [hq] at h
      cases h1 : getLv2 c lps lui <;> simp [h1] at h
      cases h2 : getLv2 c lps lvi <;> simp [h2] at h
      cases h3 : getEx2 false false c lps ai <;> simp [h3] at h
      cases h4 : getEx2 false false c lps ri <;> simp [h4] at h
      cases h5 : getEx2 false false c lps bi <;> simp [h5] at h
      cases h6 : getEx2 false false c lps fi <;> simp [h6] at h
      cases h7 : getEx2 false false c lps hi <;> simp [h7] at h
      cases h8 : getEx2 false false c lps avi <;> simp [h8] at h
      rcases h with ⟨_, rfl, rfl, rfl⟩
      exact ⟨.quotRed hq, hm⟩
  | prj indNm fld ctorNm lsi argsi =>
    simp only [checkEqRec2A] at h
    split at h
    · cases h
    · cases hi : env.decls indNm <;> simp [hi] at h
      rename_i ie; cases ie with
      | ind im =>
        cases hl : getLvs2 c lps lsi <;> simp [hl] at h
        cases ha : getExs2 false false c lps argsi <;> simp [ha] at h
        rename_i ls args
        cases hct : im.ctors with
        | nil => rw [hct] at h; cases h
        | cons ctor rest =>
          cases rest with
          | cons _ _ => rw [hct] at h; cases h
          | nil =>
            cases harg : args[im.numParams + fld]? with
            | none => simp [hct, harg] at h
            | some rhs =>
              simp [hct, harg] at h
              rcases h with ⟨⟨⟨⟨⟨⟨⟨hrec, hidx⟩, hcnm⟩, hfld⟩, hll⟩, hal⟩, hguard⟩, rfl, rfl, rfl⟩
              have hg : (∀ ρ, (im.indLevel.inst im.lps ls).eval ρ ≥ 1) ∨
                  (∃ fs, ctor.fieldSorts[fld]? = some fs ∧ ∀ ρ, (fs.inst im.lps ls).eval ρ = 0) := by
                rcases hguard with hpos | hz
                · exact .inl (fun ρ => isPosP_sound [] _ hpos ρ (fun _ hp => nomatch hp))
                · cases hfs : ctor.fieldSorts[fld]? with
                  | none => simp [hfs] at hz
                  | some fs =>
                    simp [hfs] at hz
                    exact .inr ⟨fs, rfl, isZeroP_sound [] _ hz⟩
              exact ⟨.projRed hi hct hrec hidx hcnm hfld hll hal hg harg, hm⟩
      | base _ => cases h
      | ctor _ _ _ => cases h
      | recursor _ _ => cases h
  | _ => simp [checkEqRec2A] at h

private theorem checkEqRec2B_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat)
    (stGo eqGo : StepFn)
    (hst : ∀ Γ s m e T m', m.valid env c.steps.size c.eqs.size →
      stGo Γ s m = some (e, T, m') → HasTypeCIQ env Γ e T ∧ m'.valid env c.steps.size c.eqs.size)
    (heq : ∀ Γ q m a b m', m.valid env c.steps.size c.eqs.size →
      eqGo Γ q m = some (a, b, m') → DefEqCIQ env Γ a b ∧ m'.valid env c.steps.size c.eqs.size)
    (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec2) (e1 e2 : CExpr) (m' : Memo2)
    (hm : m.valid env c.steps.size c.eqs.size)
    (h : checkEqRec2B false noProj c lps stGo eqGo Γ eid m r = some (e1, e2, m')) :
    DefEqCIQ env Γ e1 e2 ∧ m'.valid env c.steps.size c.eqs.size := by
  cases r with
  | el fi di beq =>
    simp only [checkEqRec2B] at h
    split at h
    · cases h1 : getEx2 false noProj c lps fi with
      | none => rw [h1] at h; cases h
      | some fn => cases h2 : getEx2 false noProj c lps di with
        | none => rw [h1, h2] at h; cases h
        | some dom =>
          rw [h1, h2] at h; dsimp only at h
          cases hq : eqGo ((dom, none) :: Γ) beq m with
          | none => rw [hq] at h; cases h
          | some pq =>
            rcases pq with ⟨l, r, m1⟩
            have ⟨hqt, hm1⟩ := heq _ beq m l r m1 hm hq
            rw [hq] at h; dsimp only at h
            split at h
            · rename_i hl; subst hl; cases h; exact ⟨.etaLeft hqt, hm1⟩
            · cases h
    · cases h
  | er di bi fi beq =>
    simp only [checkEqRec2B] at h
    split at h
    · cases h1 : getEx2 false noProj c lps di with
      | none => rw [h1] at h; cases h
      | some dom => cases h2 : getEx2 false noProj c lps bi with
        | none => rw [h1, h2] at h; cases h
        | some b => cases h3 : getEx2 false noProj c lps fi with
          | none => rw [h1, h2, h3] at h; cases h
          | some fn =>
            rw [h1, h2, h3] at h; dsimp only at h
            cases hq : eqGo ((dom, none) :: Γ) beq m with
            | none => rw [hq] at h; cases h
            | some pq =>
              rcases pq with ⟨l, r, m1⟩
              have ⟨hqt, hm1⟩ := heq _ beq m l r m1 hm hq
              rw [hq] at h; dsimp only at h
              split at h
              · rename_i hc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                rcases hc with ⟨rfl, rfl⟩; cases h; exact ⟨.etaRight hqt, hm1⟩
              · cases h
    · cases h
  | ca fe ae =>
    simp only [checkEqRec2B] at h
    split at h
    · cases hf : eqGo Γ fe m with
      | none => rw [hf] at h; cases h
      | some pf =>
        rcases pf with ⟨f1, f2, m1⟩
        have ⟨hft, hm1⟩ := heq Γ fe m f1 f2 m1 hm hf
        rw [hf] at h; dsimp only at h
        cases ha : eqGo Γ ae m1 with
        | none => rw [ha] at h; cases h
        | some pa =>
          rcases pa with ⟨a1, a2, m2⟩
          have ⟨hat, hm2⟩ := heq Γ ae m1 a1 a2 m2 hm1 ha
          rw [ha] at h; cases h
          exact ⟨.congApp hft hat, hm2⟩
    · cases h
  | clm de be =>
    simp only [checkEqRec2B] at h
    split at h
    · cases hd : eqGo Γ de m with
      | none => rw [hd] at h; cases h
      | some pd =>
        rcases pd with ⟨d1, d2, m1⟩
        have ⟨hdt, hm1⟩ := heq Γ de m d1 d2 m1 hm hd
        rw [hd] at h; dsimp only at h
        cases hb : eqGo ((d1, none) :: Γ) be m1 with
        | none => rw [hb] at h; cases h
        | some pb =>
          rcases pb with ⟨b1, b2, m2⟩; rw [hb] at h; cases h
          have ⟨hbt, hm2⟩ := heq _ be m1 b1 b2 m2 hm1 hb
          exact ⟨.congLam hdt hbt, hm2⟩
    · cases h
  | cpi de ce =>
    simp only [checkEqRec2B] at h
    split at h
    · cases hd : eqGo Γ de m with
      | none => rw [hd] at h; cases h
      | some pd =>
        rcases pd with ⟨d1, d2, m1⟩
        have ⟨hdt, hm1⟩ := heq Γ de m d1 d2 m1 hm hd
        rw [hd] at h; dsimp only at h
        cases hc : eqGo ((d1, none) :: Γ) ce m1 with
        | none => rw [hc] at h; cases h
        | some pc =>
          rcases pc with ⟨c1, c2, m2⟩; rw [hc] at h; cases h
          have ⟨hct, hm2⟩ := heq _ ce m1 c1 c2 m2 hm1 hc
          exact ⟨.congPi hdt hct, hm2⟩
    · cases h
  | clt te ve be =>
    simp only [checkEqRec2B] at h
    split at h
    · cases ht : eqGo Γ te m with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨t1, t2, m1⟩
        have ⟨htt, hm1⟩ := heq Γ te m t1 t2 m1 hm ht
        rw [ht] at h; dsimp only at h
        cases hv : eqGo Γ ve m1 with
        | none => rw [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨v1, v2, m2⟩
          have ⟨hvt, hm2⟩ := heq Γ ve m1 v1 v2 m2 hm1 hv
          rw [hv] at h; dsimp only at h
          cases hb : eqGo ((t1, some v1) :: Γ) be m2 with
          | none => rw [hb] at h; cases h
          | some pb =>
            rcases pb with ⟨b1, b2, m3⟩; rw [hb] at h; cases h
            have ⟨hbt, hm3⟩ := heq _ be m2 b1 b2 m3 hm2 hb
            exact ⟨.congLet htt hvt hbt, hm3⟩
    · cases h
  | pf d1 d2 teq s0 =>
    simp only [checkEqRec2B] at h
    split at h
    · cases h1 : stGo Γ d1 m with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rcases p1 with ⟨t1, P1, m1⟩
        have ⟨ht1, hm1⟩ := hst Γ d1 m t1 P1 m1 hm h1
        rw [h1] at h; dsimp only at h
        cases h2 : stGo Γ d2 m1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨t2, P2, m2⟩
          have ⟨ht2, hm2⟩ := hst Γ d2 m1 t2 P2 m2 hm1 h2
          rw [h2] at h; dsimp only at h
          cases hq : eqGo Γ teq m2 with
          | none => rw [hq] at h; cases h
          | some pq =>
            rcases pq with ⟨q1, q2, m3⟩
            have ⟨hqt, hm3⟩ := heq Γ teq m2 q1 q2 m3 hm2 hq
            rw [hq] at h; dsimp only at h
            cases h3 : stGo Γ s0 m3 with
            | none => rw [h3] at h; cases h
            | some ps =>
              rcases ps with ⟨p0, s, m4⟩
              have ⟨hst0, hm4⟩ := hst Γ s0 m3 p0 s m4 hm3 h3
              cases s with
              | sort l =>
                rw [h3] at h; dsimp only at h
                split at h
                · rename_i hc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩; cases h
                  exact ⟨.proofIrrel ht1 ht2 hqt hst0 (levEq_sound l .zero hl), hm4⟩
                · cases h
              | _ => rw [h3] at h; cases h
    · cases h
  | _ => simp [checkEqRec2B] at h

theorem checkStepEq2_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat) :
    ∀ fuel,
      (∀ Γ sid m e T m', m.valid env c.steps.size c.eqs.size →
        checkStep2 false noProj c env lps fuel Γ sid m = some (e, T, m') →
        HasTypeCIQ env Γ e T ∧ m'.valid env c.steps.size c.eqs.size) ∧
      (∀ Γ eid m a b m', m.valid env c.steps.size c.eqs.size →
        checkEq2 false noProj c env lps fuel Γ eid m = some (a, b, m') →
        DefEqCIQ env Γ a b ∧ m'.valid env c.steps.size c.eqs.size)
  | 0 => ⟨(fun _ _ _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ _ _ h => nomatch h)⟩
  | f + 1 =>
    have ihs := (checkStepEq2_sound noProj c env lps f).1
    have ihe := (checkStepEq2_sound noProj c env lps f).2
    ⟨fun Γ sid m e T m' hm h => by
        unfold checkStep2 at h
        cases hg : m.st[sid]?.join with
        | none =>
          rw [hg] at h
          cases hr : c.steps[sid]? with
          | none => rw [hr] at h; cases h
          | some r =>
            rw [hr] at h; simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨e', T', m1⟩, hrec, hp⟩; cases hp
            have hlt : sid < c.steps.size := (Array.getElem?_eq_some_iff.mp hr).1
            have ⟨ht, hm1⟩ := checkStepRec2_sound noProj c env lps _ _ ihs ihe Γ sid m r e' T' m1 hm hrec
            exact ⟨ht, Memo2.putSt_valid hm1 hlt ht⟩
        | some ent =>
          rcases ent with ⟨g, Γ', e0, T0⟩
          rw [hg] at h; dsimp only at h
          split at h
          · rename_i hhit
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
            rcases hhit with ⟨rfl, rfl⟩; cases h
            exact ⟨(hm.2.2.1 sid _ _ e T hg).2 rfl, hm⟩
          · cases hr : c.steps[sid]? with
            | none => rw [hr] at h; cases h
            | some r =>
              rw [hr] at h; simp only [Option.map_eq_some_iff] at h
              rcases h with ⟨⟨e', T', m1⟩, hrec, hp⟩; cases hp
              have hlt : sid < c.steps.size := (Array.getElem?_eq_some_iff.mp hr).1
              have ⟨ht, hm1⟩ := checkStepRec2_sound noProj c env lps _ _ ihs ihe Γ sid m r e' T' m1 hm hrec
              exact ⟨ht, Memo2.putSt_valid hm1 hlt ht⟩,
     fun Γ eid m a b m' hm h => by
        unfold checkEq2 at h
        have runRec : ∀ r, c.eqs[eid]? = some r →
            (match r with
              | .rf _ | .sy _ | .tr .. | .sl .. | .cl .. | .bt .. | .zt .. | .dl _
              | .dc .. | .io .. | .qr .. | .prj .. =>
                checkEqRec2A false noProj c env lps (checkEq2 false noProj c env lps f) Γ eid m r
              | _ =>
                checkEqRec2B false noProj c lps (checkStep2 false noProj c env lps f)
                  (checkEq2 false noProj c env lps f) Γ eid m r).map
              (fun (a', b', m'') => (a', b', Memo2.putEq m'' eid Γ a' b')) = some (a, b, m') →
            DefEqCIQ env Γ a b ∧ m'.valid env c.steps.size c.eqs.size := by
          intro r hr hmap
          have hlt : eid < c.eqs.size := (Array.getElem?_eq_some_iff.mp hr).1
          simp only [Option.map_eq_some_iff] at hmap
          rcases hmap with ⟨⟨a', b', m1⟩, hrec, hp⟩; cases hp
          have ⟨hq, hm1⟩ : DefEqCIQ env Γ a' b' ∧ m1.valid env c.steps.size c.eqs.size := by
            cases r <;>
              first
                | exact checkEqRec2A_sound noProj c env lps _ ihe Γ eid m _ a' b' m1 hm hrec
                | exact checkEqRec2B_sound noProj c env lps _ _ ihs ihe Γ eid m _ a' b' m1 hm hrec
          exact ⟨hq, Memo2.putEq_valid hm1 hlt hq⟩
        cases hg : m.eq[eid]?.join with
        | none =>
          rw [hg] at h
          cases hr : c.eqs[eid]? with
          | none => rw [hr] at h; cases h
          | some r => rw [hr] at h; exact runRec r hr h
        | some ent =>
          rcases ent with ⟨g, Γ', a0, b0⟩
          rw [hg] at h; dsimp only at h
          split at h
          · rename_i hhit
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
            rcases hhit with ⟨rfl, rfl⟩; cases h
            exact ⟨(hm.2.2.2 eid _ _ a b hg).2 rfl, hm⟩
          · cases hr : c.eqs[eid]? with
            | none => rw [hr] at h; cases h
            | some r => rw [hr] at h; exact runRec r hr h⟩

theorem checkStep2_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat) (fuel : Nat)
    (Γ : CCtx) (sid : Nat) (m : Memo2) (e T : CExpr) (m' : Memo2)
    (hm : m.valid env c.steps.size c.eqs.size)
    (h : checkStep2 false noProj c env lps fuel Γ sid m = some (e, T, m')) :
    HasTypeCIQ env Γ e T ∧ m'.valid env c.steps.size c.eqs.size :=
  (checkStepEq2_sound noProj c env lps fuel).1 Γ sid m e T m' hm h

theorem checkEq2_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat) (fuel : Nat)
    (Γ : CCtx) (eid : Nat) (m : Memo2) (a b : CExpr) (m' : Memo2)
    (hm : m.valid env c.steps.size c.eqs.size)
    (h : checkEq2 false noProj c env lps fuel Γ eid m = some (a, b, m')) :
    DefEqCIQ env Γ a b ∧ m'.valid env c.steps.size c.eqs.size :=
  (checkStepEq2_sound noProj c env lps fuel).2 Γ eid m a b m' hm h

private theorem checkTypeRec2_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (fuel : Nat)
    (lps : List Nat) (tyi tys : Nat) (rp : Bool) (m : Memo2) (ty : CExpr) (m' : Memo2)
    (hm : m.valid env c.steps.size c.eqs.size)
    (h : checkTypeRec2 false noProj c env fuel lps tyi tys rp m = some (ty, m')) :
    (if noProj then ty.isPure = true else exprNoPrim ty = true) ∧ ty.loose = 0 ∧
      ty.allParamsIn lps = true ∧ (∃ l, HasTypeCIQ env [] ty (.sort l)) ∧
      m'.valid env c.steps.size c.eqs.size := by
  unfold checkTypeRec2 at h
  cases hg : getEx2 false noProj c lps tyi with
  | none => rw [hg] at h; cases h
  | some t => cases hs : checkStep2 false noProj c env lps fuel [] tys m with
    | none => rw [hg, hs] at h; cases h
    | some p =>
      rcases p with ⟨t1, s, m1⟩
      have ⟨hst, hm1⟩ := checkStep2_sound noProj c env lps fuel [] tys m t1 s m1 hm hs
      cases s with
      | sort l =>
        rw [hg, hs] at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨hl, rfl⟩, _⟩; cases h
          have hp := getEx2_ok hg
          exact ⟨hp.1, hl, hp.2, ⟨l, hst⟩, hm1⟩
        · cases h
      | _ => rw [hg, hs] at h; cases h

private theorem checkValRec2_sound (noProj : Bool) (c : Cert2) (env : CIQEnv) (fuel : Nat)
    (lps : List Nat) (ty : CExpr) (vali vals veq : Nat) (m : Memo2) (v : CExpr) (m' : Memo2)
    (hm : m.valid env c.steps.size c.eqs.size)
    (h : checkValRec2 false noProj c env fuel lps ty vali vals veq m = some (v, m')) :
    (if noProj then v.isPure = true else exprNoPrim v = true) ∧ v.loose = 0 ∧
      v.allParamsIn lps = true ∧ HasTypeCIQ env [] v ty ∧
      m'.valid env c.steps.size c.eqs.size := by
  unfold checkValRec2 at h
  cases hg : getEx2 false noProj c lps vali with
  | none => rw [hg] at h; cases h
  | some vv => cases hs : checkStep2 false noProj c env lps fuel [] vals m with
    | none => rw [hg, hs] at h; cases h
    | some pv =>
      rcases pv with ⟨v1, T', m1⟩
      have ⟨hst, hm1⟩ := checkStep2_sound noProj c env lps fuel [] vals m v1 T' m1 hm hs
      rw [hg, hs] at h; dsimp only at h
      cases hq : checkEq2 false noProj c env lps fuel [] veq m1 with
      | none => rw [hq] at h; cases h
      | some pq =>
        rcases pq with ⟨q1, q2, m2⟩
        have ⟨hqt, hm2⟩ := checkEq2_sound noProj c env lps fuel [] veq m1 q1 q2 m2 hm1 hq
        rw [hq] at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨hl, rfl⟩, rfl⟩, rfl⟩; cases h
          have hp := getEx2_ok hg
          exact ⟨hp.1, hl, hp.2, .conv hst hqt, hm2⟩
        · cases h

private def PairsSortsValid (env : CIQEnv) : CCtx → List (CExpr × CLevel) → Prop
  | _, [] => True
  | Γ, (d, l) :: rest =>
    HasTypeCIQ env Γ d (.sort l) ∧ PairsSortsValid env ((d, none) :: Γ) rest

private theorem extractPiSorts_sound (noProj : Bool) (c : Cert2) (env : CIQEnv)
    (stepFuel : Nat) (lps : List Nat) :
    ∀ k Γ sid wFuel m pairs m',
      m.valid env c.steps.size c.eqs.size →
      extractPiSorts false noProj c env stepFuel lps k Γ sid wFuel m = some (pairs, m') →
      PairsSortsValid env Γ pairs ∧ m'.valid env c.steps.size c.eqs.size
  | 0, _, _, _, m, pairs, m', hm, h => by
    simp only [extractPiSorts, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨trivial, hm⟩
  | k + 1, Γ, sid, 0, _, _, _, _, h => by cases h
  | k + 1, Γ, sid, wFuel + 1, m, pairs, m', hm, h => by
    unfold extractPiSorts at h
    cases hr : c.steps[sid]? with
    | none => rw [hr] at h; cases h
    | some sr =>
      cases sr with
      | cv inS eqId =>
        rw [hr] at h; dsimp only at h
        split at h
        · exact extractPiSorts_sound noProj c env stepFuel lps (k + 1) Γ inS wFuel m pairs m' hm h
        · cases h
      | pi di ds cs =>
        rw [hr] at h; dsimp only at h
        split at h
        · cases hd : getEx2 false noProj c lps di with
          | none => rw [hd] at h; cases h
          | some de => cases hds : checkStep2 false noProj c env lps stepFuel Γ ds m with
            | none => rw [hd, hds] at h; cases h
            | some pds =>
              rcases pds with ⟨d1, dt, m1⟩
              have ⟨hdst, hm1⟩ := checkStep2_sound noProj c env lps stepFuel Γ ds m d1 dt m1 hm hds
              cases dt with
              | sort l1 =>
                rw [hd, hds] at h; dsimp only at h
                split at h
                · rename_i hde; subst hde
                  cases hrest : extractPiSorts false noProj c env stepFuel lps k ((de, none) :: Γ) cs wFuel m1 with
                  | none => rw [hrest] at h; cases h
                  | some pr =>
                    rcases pr with ⟨rest, m2⟩
                    have ⟨hvr, hm2⟩ := extractPiSorts_sound noProj c env stepFuel lps k _ cs wFuel m1 rest m2 hm1 hrest
                    rw [hrest] at h; cases h
                    exact ⟨⟨hdst, hvr⟩, hm2⟩
                · cases h
              | _ => rw [hd, hds] at h; cases h
        · cases h
      | _ => rw [hr] at h; cases h

private theorem pairsToFieldSortsValid (env : CIQEnv) (indNm : Nat) (u : CLevel) (n : Nat) :
    ∀ Γ pairs,
      PairsSortsValid env Γ pairs →
      checkFieldsCompat u (pairs.map Prod.snd) = true →
      FieldSortsValid env indNm u n Γ (pairs.map Prod.fst) (pairs.map Prod.snd)
  | _, [], _, _ => trivial
  | Γ, (d, s) :: rest, ⟨ht, hvr⟩, hc => by
    simp only [List.map_cons, checkFieldsCompat, Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
    have hcomp : isZeroP [] u = true ∨ ∀ ρ, s.eval ρ ≤ u.eval ρ :=
      hc.1.elim .inl (fun hle => .inr (levLeqClosed_sound s u hle))
    exact ⟨ht, hcomp, pairsToFieldSortsValid env indNm u n ((d, none) :: Γ) rest hvr hc.2⟩

private theorem pairsDropValid (env : CIQEnv) :
    ∀ n Γ pairs,
      PairsSortsValid env Γ pairs →
      PairsSortsValid env (ctxPrefix ((pairs.take n).map Prod.fst) Γ) (pairs.drop n)
  | 0, _, _, hv => hv
  | _ + 1, _, [], hv => hv
  | n + 1, Γ, (d, _) :: rest, ⟨_, hvr⟩ =>
    pairsDropValid env n ((d, none) :: Γ) rest hvr

private theorem checkCtorDecl_sound (c : Cert2) (env : CIQEnv) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel)
    (cr : CtorDeclRec) (mem : Memo2) (cm : CtorMeta) (mem' : Memo2)
    (hm : mem.valid env c.steps.size c.eqs.size)
    (h : checkCtorDecl false false c env fuel indNm lps n m paramTys indLevel cr mem = some (cm, mem')) :
    cm.nm = cr.nm ∧
    ValidCtorSpec env ⟨indNm, lps, .sort .zero, n, m, paramTys, [], indLevel, [], false, 0, .sort .zero, 0, 0⟩ cm ∧
    mem'.valid env c.steps.size c.eqs.size := by
  unfold checkCtorDecl at h
  cases ht : checkTypeRec2 false false c env fuel lps cr.ty cr.tyS false mem with
  | none => rw [ht] at h; cases h
  | some pt =>
    rcases pt with ⟨ctorTy, mem1⟩
    have ⟨hnop, hloose, hpar, htyS, hm1⟩ := checkTypeRec2_sound false c env fuel lps cr.ty cr.tyS false mem ctorTy mem1 hm ht
    rw [ht] at h; dsimp only at h
    cases hsp : stripPis (n + cr.numFields) ctorTy with
    | none => rw [hsp] at h; cases h
    | some ps =>
      rcases ps with ⟨allDoms, ret⟩
      rw [hsp] at h; dsimp only at h
      have hretEq := getAppFnArgs_eq ret
      cases hga : getAppFnArgs ret with
      | mk retFn retArgs =>
        rw [hga] at h hretEq; dsimp only at h hretEq
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨⟨hptEq, hfnEq⟩, hrl⟩, hrtEq⟩, hidxNo⟩
          cases hpos : checkFieldsPos indNm lps n m 0 (allDoms.drop n) with
          | none => rw [hpos] at h; cases h
          | some recInfo =>
            rw [hpos] at h; dsimp only at h
            cases hex : extractPiSorts false false c env fuel lps (n + cr.numFields) [] cr.tyS (c.steps.size + 1) mem1 with
            | none => rw [hex] at h; cases h
            | some pe =>
              rcases pe with ⟨pairs, mem2⟩
              have ⟨hpv, hm2⟩ := extractPiSorts_sound false c env fuel lps (n + cr.numFields) [] cr.tyS (c.steps.size + 1) mem1 pairs mem2 hm1 hex
              rw [hex] at h; dsimp only at h
              split at h
              · rename_i hfstEq
                split at h
                · rename_i hfok
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfok
                  rcases hfok with ⟨hflen, hcompat⟩
                  cases h
                  have hsplitDoms : paramTys ++ allDoms.drop n = allDoms := by
                    rw [← hptEq]; exact List.take_append_drop n allDoms
                  have hretFull : ret = mkApps (.const indNm (lps.map .param))
                      (paramVarsAt n cr.numFields ++ retArgs.drop n) := by
                    rw [← hretEq, hfnEq, ← hrtEq, List.take_append_drop n retArgs]
                  have hdrop := pairsDropValid env n [] pairs hpv
                  have hfstDrop : (pairs.drop n).map Prod.fst = allDoms.drop n := by
                    rw [List.map_drop, hfstEq]
                  have hfstTake : (pairs.take n).map Prod.fst = paramTys := by
                    rw [List.map_take, hfstEq, hptEq]
                  have hsndDrop : (pairs.drop n).map Prod.snd = (pairs.drop n).map Prod.snd := rfl
                  have hfsv := pairsToFieldSortsValid env indNm indLevel n
                    (ctxPrefix paramTys []) (pairs.drop n) (hfstTake ▸ hdrop) hcompat
                  rw [hfstDrop] at hfsv
                  refine ⟨rfl, ⟨by simpa using hnop, hloose, hpar, htyS, ?_, ?_, hidxNo, hpos, hflen, hfsv⟩, hm2⟩
                  · rw [hsplitDoms, ← hretFull]; exact hsp
                  · simp [hrl]
                · cases h
              · cases h
        · cases h

private theorem checkCtorDecls_sound (c : Cert2) (env : CIQEnv) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel) :
    ∀ crs mem cms mem',
      mem.valid env c.steps.size c.eqs.size →
      checkCtorDecls false false c env fuel indNm lps n m paramTys indLevel crs mem = some (cms, mem') →
      cms.map (·.nm) = crs.map (·.nm) ∧
      (∀ cm ∈ cms, ValidCtorSpec env ⟨indNm, lps, .sort .zero, n, m, paramTys, [], indLevel, [], false, 0, .sort .zero, 0, 0⟩ cm) ∧
      mem'.valid env c.steps.size c.eqs.size
  | [], mem, cms, mem', hm, h => by
    simp only [checkCtorDecls, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact And.intro rfl (And.intro (fun _ hmem => nomatch hmem) hm)
  | cr :: crs, mem, cms, mem', hm, h => by
    unfold checkCtorDecls at h
    cases h1 : checkCtorDecl false false c env fuel indNm lps n m paramTys indLevel cr mem with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨cm, mem1⟩
      have ⟨hnm1, hvc1, hm1⟩ := checkCtorDecl_sound c env fuel indNm lps n m paramTys indLevel cr mem cm mem1 hm h1
      rw [h1] at h; dsimp only at h
      cases h2 : checkCtorDecls false false c env fuel indNm lps n m paramTys indLevel crs mem1 with
      | none => rw [h2] at h; cases h
      | some q =>
        rcases q with ⟨rest, mem2⟩; rw [h2] at h; cases h
        have ⟨hnm2, hvc2, hm2⟩ := checkCtorDecls_sound c env fuel indNm lps n m paramTys indLevel crs mem1 rest mem2 hm1 h2
        refine ⟨by simp [hnm1, hnm2], ?_, hm2⟩
        intro cm' hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact hvc1
        · exact hvc2 cm' htl

private theorem envArr_set_eq (a : Array (Option DeclEntry)) (q : Option QuotMeta)
    (nm : Nat) (d : DeclEntry) (hsz : nm < a.size) :
    (⟨fun k => (a.setIfInBounds nm (some d))[k]?.join, q⟩ : CIQEnv) =
      (⟨fun k => a[k]?.join, q⟩ : CIQEnv).extend nm d := by
  unfold CIQEnv.extend; congr 1; funext k
  rw [getElem?_setIfInBounds_eq a nm (some d) hsz k]
  by_cases hk : k = nm <;> simp [hk]

private theorem extendIndArray_eq (im : IndMeta) (nmCount : Nat) :
    ∀ (ci : Nat) (cs : List CtorMeta) (a : Array (Option DeclEntry)) (q : Option QuotMeta),
      a.size = nmCount →
      (∀ c ∈ cs, c.nm < nmCount) →
      (extendIndArray a im ci cs).size = nmCount ∧
      (⟨fun k => (extendIndArray a im ci cs)[k]?.join, q⟩ : CIQEnv) =
        extendIndCtors ⟨fun k => a[k]?.join, q⟩ im ci cs
  | _, [], a, _, hsz, _ => ⟨hsz, rfl⟩
  | ci, c :: cs, a, q, hsz, hlt => by
    have hclt : c.nm < a.size := hsz ▸ hlt c (List.mem_cons_self ..)
    have hsz1 : (a.setIfInBounds c.nm (some (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩))).size = nmCount := by
      simp [Array.size_setIfInBounds, hsz]
    have ⟨hsz2, heq2⟩ := extendIndArray_eq im nmCount (ci + 1) cs
      (a.setIfInBounds c.nm (some (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩))) q
      hsz1 (fun c' hc' => hlt c' (List.mem_cons_of_mem _ hc'))
    refine ⟨hsz2, ?_⟩
    unfold extendIndArray extendIndCtors
    rw [heq2, envArr_set_eq a q c.nm (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩) hclt]

private theorem isPure_to_noPrim : ∀ e : CExpr, e.isPure = true → exprNoPrim e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .proj .., h | .litNat _, h | .litStr _, h => by cases h
  | .app f a, h => by
    simp only [CExpr.isPure, Bool.and_eq_true] at h
    have hf := isPure_to_noPrim f h.1; have ha := isPure_to_noPrim a h.2
    simp only [exprNoPrim, Bool.not_eq_true'] at hf ha ⊢; simp [exprHasPrim, hf, ha]
  | .lam t b, h | .pi t b, h => by
    simp only [CExpr.isPure, Bool.and_eq_true] at h
    have ht := isPure_to_noPrim t h.1; have hb := isPure_to_noPrim b h.2
    simp only [exprNoPrim, Bool.not_eq_true'] at ht hb ⊢; simp [exprHasPrim, ht, hb]
  | .letE t v b, h => by
    simp only [CExpr.isPure, Bool.and_eq_true] at h
    have ht := isPure_to_noPrim t h.1.1; have hv := isPure_to_noPrim v h.1.2
    have hb := isPure_to_noPrim b h.2
    simp only [exprNoPrim, Bool.not_eq_true'] at ht hv hb ⊢; simp [exprHasPrim, ht, hv, hb]

inductive DeclStepOK : CIQMode → CIQEnv → DeclRec2 → CIQEnv → Prop where
  | base {mode env env' nm d r} :
      env' = env.extend nm (.base d) →
      env.decls nm = none → ValidPureDeclCIQ env d →
      (mode = .standardOnly → ValidPureNoProjDecl env d) →
      DeclStepOK mode env r env'
  | ind {mode env env' im r} :
      env' = extendIndEnv env im →
      mode ≠ .standardOnly → ValidIndSpec env im →
      DeclStepOK mode env r env'
  | qt {mode env env' q r} :
      env' = extendQuotEnv env q →
      mode ≠ .standardOnly → ValidQuotSpec env q →
      DeclStepOK mode env r env'

theorem checkDecl2_sound (mode : CIQMode) (hmode : mode = .standardOnly ∨ mode = .standardCiq)
    (c : Cert2) (envArr : Array (Option DeclEntry)) (quot : Option QuotMeta)
    (fuel : Nat) (st st' : CertStats2) (mem mem' : Memo2)
    (r : DeclRec2) (envArr' : Array (Option DeclEntry)) (quot' : Option QuotMeta)
    (hsz : envArr.size = c.nmCount)
    (hm : mem.valid ⟨fun k => envArr[k]?.join, quot⟩ c.steps.size c.eqs.size)
    (h : checkDecl2 mode c envArr quot fuel st mem r = some (envArr', quot', st', mem')) :
    envArr'.size = c.nmCount ∧
    DeclStepOK mode ⟨fun k => envArr[k]?.join, quot⟩ r ⟨fun k => envArr'[k]?.join, quot'⟩ ∧
    mem'.valid ⟨fun k => envArr'[k]?.join, quot'⟩ c.steps.size c.eqs.size := by
  have hap : mode.allowPrimBool = false := by rcases hmode with rfl | rfl <;> rfl
  let noProj := mode == .standardOnly
  unfold checkDecl2 at h
  rw [hap] at h
  dsimp only at h
  have hjoin : ∀ (k : Nat), (envArr[k]?.join).isNone = true → envArr[k]?.join = none :=
    fun _ hk => Option.isNone_iff_eq_none.mp hk
  cases r with
  | ax nm tyi tys lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone) = true
    · simp only [hk, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨ty, mem1⟩, ht, hpair⟩; cases hpair
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      have hnone := hjoin nm hk.2
      have ⟨hp, hloose, hpa, htyS, hm1⟩ := checkTypeRec2_sound noProj c _ fuel lps tyi tys false mem ty mem1 hm ht
      have hvd : ValidPureDeclCIQ _ ⟨lps, ty, none, false, false⟩ :=
        ⟨rfl, noDupNat_sound2 lps hk.1.2, by
          cases hnp : noProj with
          | false => simpa [hnp] using hp
          | true => exact isPure_to_noPrim ty (by simpa [hnp] using hp),
         hloose, hpa, htyS, fun _ hv => nomatch hv⟩
      have hvp : mode = .standardOnly → ValidPureNoProjDecl ⟨fun k => envArr[k]?.join, quot⟩ ⟨lps, ty, none, false, false⟩ := by
        intro hso; subst hso
        exact ⟨rfl, noDupNat_sound2 lps hk.1.2, by simpa [noProj] using hp,
          hloose, hpa, htyS, fun _ hv => nomatch hv⟩
      have hsz1 : (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩))).size = c.nmCount := by
        simp [Array.size_setIfInBounds, hsz]
      have heqE := envArr_set_eq envArr quot nm (.base ⟨lps, ty, none, false, false⟩) (hsz ▸ hk.1.1)
      refine ⟨hsz1, .base heqE hnone hvd hvp, Memo2.nextGen_valid hm1⟩
    · simp [hk] at h
  | df nm tyi vali tys vals veq safe lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec2 false (mode == .standardOnly) c _ fuel lps tyi tys false mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨ty, mem1⟩; rw [ht] at h; dsimp only at h
        cases hv : checkValRec2 false (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 with
        | none => rw [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨v, mem2⟩; rw [hv] at h; cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          have hnone := hjoin nm hk.2
          have ⟨hpt, hlt, hpat, htyS, hm1⟩ := checkTypeRec2_sound (mode == .standardOnly) c _ fuel lps tyi tys false mem ty mem1 hm ht
          have ⟨hpv, hlv, hpav, hvty, hm2⟩ := checkValRec2_sound (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 v mem2 hm1 hv
          have hvd : ValidPureDeclCIQ _ ⟨lps, ty, if safe then some v else none, safe, false⟩ :=
            ⟨rfl, noDupNat_sound2 lps hk.1.2,
              by cases hnp : (mode == .standardOnly) with
                | false => simpa [hnp] using hpt
                | true => exact isPure_to_noPrim ty (by simpa [hnp] using hpt),
              hlt, hpat, htyS, fun w hw => by
                cases safe <;> simp at hw; subst hw
                refine ⟨?_, hlv, hpav, hvty⟩
                cases hnp : (mode == .standardOnly) with
                | false => simpa [hnp] using hpv
                | true => exact isPure_to_noPrim v (by simpa [hnp] using hpv)⟩
          have hvp : mode = .standardOnly → ValidPureNoProjDecl ⟨fun k => envArr[k]?.join, quot⟩ ⟨lps, ty, if safe then some v else none, safe, false⟩ := by
            intro hso; subst hso
            exact ⟨rfl, noDupNat_sound2 lps hk.1.2, by simpa using hpt, hlt, hpat, htyS,
              fun w hw => by cases safe <;> simp at hw; subst hw; exact ⟨by simpa using hpv, hlv, hpav, hvty⟩⟩
          have hsz1 : (envArr.setIfInBounds nm (some (.base ⟨lps, ty, if safe then some v else none, safe, false⟩))).size = c.nmCount := by
            simp [Array.size_setIfInBounds, hsz]
          have heqE := envArr_set_eq envArr quot nm (.base ⟨lps, ty, if safe then some v else none, safe, false⟩) (hsz ▸ hk.1.1)
          exact ⟨hsz1, .base heqE hnone hvd hvp, Memo2.nextGen_valid hm2⟩
    · simp [hk] at h
  | th nm tyi vali tys vals veq lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec2 false (mode == .standardOnly) c _ fuel lps tyi tys true mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨ty, mem1⟩; rw [ht] at h; dsimp only at h
        cases hv : checkValRec2 false (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 with
        | none => rw [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨v, mem2⟩; rw [hv] at h; cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          have hnone := hjoin nm hk.2
          have ⟨hpt, hlt, hpat, htyS, hm1⟩ := checkTypeRec2_sound (mode == .standardOnly) c _ fuel lps tyi tys true mem ty mem1 hm ht
          have ⟨_, _, _, _, hm2⟩ := checkValRec2_sound (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 v mem2 hm1 hv
          have hvd : ValidPureDeclCIQ _ ⟨lps, ty, none, false, false⟩ :=
            ⟨rfl, noDupNat_sound2 lps hk.1.2,
              by cases hnp : (mode == .standardOnly) with
                | false => simpa [hnp] using hpt
                | true => exact isPure_to_noPrim ty (by simpa [hnp] using hpt),
              hlt, hpat, htyS, fun _ hv => nomatch hv⟩
          have hvp : mode = .standardOnly → ValidPureNoProjDecl ⟨fun k => envArr[k]?.join, quot⟩ ⟨lps, ty, none, false, false⟩ := by
            intro hso; subst hso
            exact ⟨rfl, noDupNat_sound2 lps hk.1.2, by simpa using hpt, hlt, hpat, htyS, fun _ hv => nomatch hv⟩
          have hsz1 : (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩))).size = c.nmCount := by
            simp [Array.size_setIfInBounds, hsz]
          have heqE := envArr_set_eq envArr quot nm (.base ⟨lps, ty, none, false, false⟩) (hsz ▸ hk.1.1)
          exact ⟨hsz1, .base heqE hnone hvd hvp, Memo2.nextGen_valid hm2⟩
    · simp [hk] at h
  | op nm tyi vali tys vals veq lps =>
    by_cases hk : (nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec2 false (mode == .standardOnly) c _ fuel lps tyi tys false mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨ty, mem1⟩; rw [ht] at h; dsimp only at h
        cases hv : checkValRec2 false (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 with
        | none => rw [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨v, mem2⟩; rw [hv] at h; cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          have hnone := hjoin nm hk.2
          have ⟨hpt, hlt, hpat, htyS, hm1⟩ := checkTypeRec2_sound (mode == .standardOnly) c _ fuel lps tyi tys false mem ty mem1 hm ht
          have ⟨_, _, _, _, hm2⟩ := checkValRec2_sound (mode == .standardOnly) c _ fuel lps ty vali vals veq mem1 v mem2 hm1 hv
          have hvd : ValidPureDeclCIQ _ ⟨lps, ty, none, false, false⟩ :=
            ⟨rfl, noDupNat_sound2 lps hk.1.2,
              by cases hnp : (mode == .standardOnly) with
                | false => simpa [hnp] using hpt
                | true => exact isPure_to_noPrim ty (by simpa [hnp] using hpt),
              hlt, hpat, htyS, fun _ hv => nomatch hv⟩
          have hvp : mode = .standardOnly → ValidPureNoProjDecl ⟨fun k => envArr[k]?.join, quot⟩ ⟨lps, ty, none, false, false⟩ := by
            intro hso; subst hso
            exact ⟨rfl, noDupNat_sound2 lps hk.1.2, by simpa using hpt, hlt, hpat, htyS, fun _ hv => nomatch hv⟩
          have hsz1 : (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩))).size = c.nmCount := by
            simp [Array.size_setIfInBounds, hsz]
          have heqE := envArr_set_eq envArr quot nm (.base ⟨lps, ty, none, false, false⟩) (hsz ▸ hk.1.1)
          exact ⟨hsz1, .base heqE hnone hvd hvp, Memo2.nextGen_valid hm2⟩
    · simp [hk] at h
  | ind indNm tyi tyS n m isUnsafe lps ctors recNm recTyi elimLvCount elimLvNm =>
    dsimp only at h
    by_cases hguard : ((mode == .standardOnly) || isUnsafe || !noDupNat lps ||
        !noDupNat (indNm :: recNm :: ctors.map (·.nm)) ||
        !(indNm :: recNm :: ctors.map (·.nm)).all (fun k => k < c.nmCount && (envArr[k]?.join).isNone)) = true
    · rw [ite_eq_left hguard] at h; cases h
    · rw [ite_eq_right hguard] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard
      rcases hguard with ⟨⟨⟨⟨hnp, hun⟩, hlnd⟩, hand⟩, hall⟩
      cases ht : checkTypeRec2 false false c _ fuel lps tyi tyS false mem with
      | none => rw [ht] at h; cases h
      | some pt =>
        rcases pt with ⟨indTy, mem1⟩
        have ⟨hnop, hloose, hpar, htyS, hm1⟩ := checkTypeRec2_sound false c _ fuel lps tyi tyS false mem indTy mem1 hm ht
        rw [ht] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hnoSelf
          simp only [Bool.not_eq_true] at hnoSelf
          cases hst : stripIndTy indTy n m with
          | none => rw [hst] at h; cases h
          | some pind =>
            rcases pind with ⟨paramTys, indexTys, indLevel⟩
            rw [hst] at h; dsimp only at h
            cases hcd : checkCtorDecls false false c
                ((⟨fun k => envArr[k]?.join, quot⟩ : CIQEnv).extend indNm (.base ⟨lps, indTy, none, false, false⟩))
                fuel indNm lps n m paramTys indLevel ctors mem1.nextGen with
            | none => rw [hcd] at h; cases h
            | some pc =>
              rcases pc with ⟨ctorMetas, mem2⟩
              have ⟨hcnms, hvcs, hm2⟩ := checkCtorDecls_sound c _ fuel indNm lps n m paramTys indLevel ctors mem1.nextGen ctorMetas mem2 (Memo2.nextGen_valid hm1) hcd
              rw [hcd] at h; dsimp only at h
              have finishCore : ∀ (recLps0 : List Nat) (recTy : CExpr)
                  (hrecLps : recLps0 = if elimLvCount = 1 then elimLvNm :: lps else lps)
                  (hrec : getEx2 false false c recLps0 recTyi = some recTy)
                  (hrecLoose : recTy.loose = 0)
                  (hrecEq : recTy = expectedRecType ⟨indNm, lps, indTy, n, m, paramTys, indexTys, indLevel,
                      ctorMetas, ctorMetas.any (fun cm => cm.recInfo.any Option.isSome),
                      recNm, recTy, elimLvCount, elimLvNm⟩)
                  (helimSpec : if elimLvCount = 1 then
                    canLargeElim indLevel ctorMetas = true ∧ elimLvNm ∉ lps
                    else elimLvCount = 0 ∧ elimLvNm = 0),
                  let im : IndMeta := ⟨indNm, lps, indTy, n, m, paramTys, indexTys, indLevel,
                    ctorMetas, ctorMetas.any (fun cm => cm.recInfo.any Option.isSome),
                    recNm, recTy, elimLvCount, elimLvNm⟩
                  let a3 := (extendIndArray (envArr.setIfInBounds indNm (some (.ind im))) im 0 ctorMetas).setIfInBounds recNm
                    (some (.recursor indNm ⟨recLps0, recTy, none, false, false⟩))
                  a3.size = c.nmCount ∧
                  DeclStepOK mode ⟨fun k => envArr[k]?.join, quot⟩
                    (.ind indNm tyi tyS n m isUnsafe lps ctors recNm recTyi elimLvCount elimLvNm)
                    ⟨fun k => a3[k]?.join, quot⟩ ∧
                  mem2.nextGen.valid ⟨fun k => a3[k]?.join, quot⟩ c.steps.size c.eqs.size := by
                intro recLps0 recTy hrecLps hrec hrecLoose hrecEq helimSpec
                have hne : mode ≠ .standardOnly := by
                  intro hso; subst hso; simp at hnp
                have hall' : ∀ k ∈ indNm :: recNm :: ctors.map (·.nm),
                    k < c.nmCount ∧ envArr[k]?.join = none := by
                  intro k hk
                  have ha := List.all_eq_true.mp hall k hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
                  exact ⟨ha.1, hjoin k ha.2⟩
                have hnodup : (indNm :: recNm :: ctorMetas.map (·.nm)).Nodup := by
                  rw [hcnms]; exact noDupNat_sound2 _ hand
                have hrecEx := getEx2_ok hrec
                let im : IndMeta := ⟨indNm, lps, indTy, n, m, paramTys, indexTys, indLevel,
                  ctorMetas, ctorMetas.any (fun cm => cm.recInfo.any Option.isSome),
                  recNm, recTy, elimLvCount, elimLvNm⟩
                have himLps : im.recLps = recLps0 := by rw [hrecLps]; rfl
                have hvi : ValidIndSpec ⟨fun k => envArr[k]?.join, quot⟩ im :=
                  ⟨noDupNat_sound2 lps hlnd, hnodup,
                   (hall' indNm (by simp)).2, (hall' recNm (by simp)).2,
                   fun cm hcm => (hall' cm.nm (by
                     right; right; rw [← hcnms]; exact List.mem_map_of_mem hcm)).2,
                   by simpa using hnop, hloose, hpar, hnoSelf, htyS, hst,
                   hvcs, rfl, helimSpec, hrecEq,
                   by simpa using hrecEx.1, hrecLoose, himLps ▸ hrecEx.2⟩
                have hindLt : indNm < envArr.size := hsz ▸ (hall' indNm (by simp)).1
                have hrecLt : recNm < c.nmCount := (hall' recNm (by simp)).1
                have hsz1 : (envArr.setIfInBounds indNm (some (.ind im))).size = c.nmCount := by
                  simp [Array.size_setIfInBounds, hsz]
                have ⟨hsz2, heq2⟩ := extendIndArray_eq im c.nmCount 0 ctorMetas
                  (envArr.setIfInBounds indNm (some (.ind im))) quot hsz1
                  (fun cm hcm => (hall' cm.nm (by
                    right; right; rw [← hcnms]; exact List.mem_map_of_mem hcm)).1)
                have hsz3 : ((extendIndArray (envArr.setIfInBounds indNm (some (.ind im))) im 0 ctorMetas).setIfInBounds recNm
                    (some (.recursor indNm ⟨recLps0, recTy, none, false, false⟩))).size = c.nmCount := by
                  simp [Array.size_setIfInBounds, hsz2]
                have heq3 := envArr_set_eq
                  (extendIndArray (envArr.setIfInBounds indNm (some (.ind im))) im 0 ctorMetas)
                  quot recNm (.recursor indNm ⟨im.recLps, recTy, none, false, false⟩) (hsz2.symm ▸ hrecLt)
                rw [himLps] at heq3
                refine ⟨hsz3, .ind ?_ hne hvi, Memo2.nextGen_valid hm2⟩
                rw [heq3, heq2, envArr_set_eq envArr quot indNm (.ind im) hindLt, ← himLps]
                rfl
              by_cases he1 : elimLvCount = 1
              · simp only [he1, ↓reduceIte] at h
                by_cases hcond : (canLargeElim indLevel ctorMetas && decide (elimLvNm < c.nmCount) && !lps.contains elimLvNm) = true
                · rw [show (!(canLargeElim indLevel ctorMetas && decide (elimLvNm < c.nmCount) && !lps.contains elimLvNm)) = false by rw [hcond]; rfl] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                    decide_eq_false_iff_not, decide_eq_true_eq] at hcond
                  cases hrec : getEx2 false false c (elimLvNm :: lps) recTyi with
                  | none => rw [hrec] at h; cases h
                  | some recTy =>
                    rw [hrec] at h; dsimp only at h
                    split at h
                    · rename_i hrt; cases h
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrt
                      exact by simpa [he1] using finishCore (elimLvNm :: lps) recTy (by simp [he1]) hrec hrt.1 (by simpa [he1] using hrt.2) (by simp [he1, hcond.1.1, hcond.2])
                    · cases h
                · rw [show (!(canLargeElim indLevel ctorMetas && decide (elimLvNm < c.nmCount) && !lps.contains elimLvNm)) = true by
                    cases hb : (canLargeElim indLevel ctorMetas && decide (elimLvNm < c.nmCount) && !lps.contains elimLvNm)
                    · rfl
                    · exact absurd hb hcond] at h
                  simp at h
              · simp only [he1, ↓reduceIte] at h
                by_cases hcond : (decide (elimLvCount = 0) && decide (elimLvNm = 0)) = true
                · rw [show (!(decide (elimLvCount = 0) && decide (elimLvNm = 0))) = false by rw [hcond]; rfl] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  cases hrec : getEx2 false false c lps recTyi with
                  | none => rw [hrec] at h; cases h
                  | some recTy =>
                    rw [hrec] at h; dsimp only at h
                    split at h
                    · rename_i hrt; cases h
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrt
                      exact finishCore lps recTy (by simp [he1]) hrec hrt.1 hrt.2 (by simp [hcond.1, hcond.2])
                    · cases h
                · rw [show (!(decide (elimLvCount = 0) && decide (elimLvNm = 0))) = true by
                    cases hb : (decide (elimLvCount = 0) && decide (elimLvNm = 0))
                    · rfl
                    · exact absurd hb hcond] at h
                  simp at h
  | qt quotNm mkNm liftNm indNm eqNm =>
    dsimp only at h
    by_cases hguard : ((mode == .standardOnly) || quot.isSome || !isValidEqInd ⟨fun k => envArr[k]?.join, quot⟩ eqNm ||
        !noDupNat [quotNm, mkNm, liftNm, indNm] ||
        ![quotNm, mkNm, liftNm, indNm].all (fun k => k < c.nmCount && (envArr[k]?.join).isNone)) = true
    · rw [ite_eq_left hguard] at h; cases h
    · rw [ite_eq_right hguard] at h
      cases h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard
      rcases hguard with ⟨⟨⟨⟨hnp, hqn⟩, heqInd⟩, hand⟩, hall⟩
      have hne : mode ≠ .standardOnly := by intro hso; subst hso; simp at hnp
      have hall' : ∀ k ∈ [quotNm, mkNm, liftNm, indNm], k < c.nmCount ∧ envArr[k]?.join = none := by
        intro k hk
        have ha := List.all_eq_true.mp hall k hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        exact ⟨ha.1, hjoin k ha.2⟩
      have hqnone : quot = none := Option.isNone_iff_eq_none.mp (by cases quot <;> simp at hqn ⊢)
      have hvq : ValidQuotSpec ⟨fun k => envArr[k]?.join, quot⟩ ⟨quotNm, mkNm, liftNm, indNm, eqNm⟩ :=
        ⟨hqnone, heqInd, noDupNat_sound2 _ hand,
         (hall' quotNm (by simp)).2, (hall' mkNm (by simp)).2,
         (hall' liftNm (by simp)).2, (hall' indNm (by simp)).2⟩
      have h1 : quotNm < envArr.size := hsz ▸ (hall' quotNm (by simp)).1
      have h2 : mkNm < envArr.size := hsz ▸ (hall' mkNm (by simp)).1
      have h3 : liftNm < envArr.size := hsz ▸ (hall' liftNm (by simp)).1
      have h4 : indNm < envArr.size := hsz ▸ (hall' indNm (by simp)).1
      let d1 : Option DeclEntry := some (.base ⟨[0], quotTy, none, false, false⟩)
      let d2 : Option DeclEntry := some (.base ⟨[0], quotMkTy quotNm, none, false, false⟩)
      let d3 : Option DeclEntry := some (.base ⟨[0, 1], quotLiftTy quotNm eqNm, none, false, false⟩)
      let d4 : Option DeclEntry := some (.base ⟨[0], quotIndTy quotNm mkNm, none, false, false⟩)
      have hs1 : (envArr.setIfInBounds quotNm d1).size = c.nmCount := by simp [Array.size_setIfInBounds, hsz]
      have hs2 : ((envArr.setIfInBounds quotNm d1).setIfInBounds mkNm d2).size = c.nmCount := by simp [Array.size_setIfInBounds, hs1]
      have hs3 : (((envArr.setIfInBounds quotNm d1).setIfInBounds mkNm d2).setIfInBounds liftNm d3).size = c.nmCount := by simp [Array.size_setIfInBounds, hs2]
      have hs4 : ((((envArr.setIfInBounds quotNm d1).setIfInBounds mkNm d2).setIfInBounds liftNm d3).setIfInBounds indNm d4).size = c.nmCount := by simp [Array.size_setIfInBounds, hs3]
      have hExtEq : (⟨fun k => ((((envArr.setIfInBounds quotNm d1).setIfInBounds mkNm d2).setIfInBounds liftNm d3).setIfInBounds indNm d4)[k]?.join, some ⟨quotNm, mkNm, liftNm, indNm, eqNm⟩⟩ : CIQEnv) =
          extendQuotEnv ⟨fun k => envArr[k]?.join, quot⟩ ⟨quotNm, mkNm, liftNm, indNm, eqNm⟩ := by
        rw [envArr_set_eq _ _ indNm _ (hs3.symm ▸ (hall' indNm (by simp)).1),
            envArr_set_eq _ _ liftNm _ (hs2.symm ▸ (hall' liftNm (by simp)).1),
            envArr_set_eq _ _ mkNm _ (hs1.symm ▸ (hall' mkNm (by simp)).1),
            envArr_set_eq _ _ quotNm _ h1]
        rfl
      refine ⟨hs4, .qt hExtEq hne hvq, Memo2.nextGen_valid hm⟩
  | pr _ _ _ _ => simp at h

theorem checkDecls2_sound (mode : CIQMode) (hmode : mode = .standardOnly ∨ mode = .standardCiq)
    (c : Cert2) (fuel : Nat) :
    ∀ rs envArr quot st mem st',
      envArr.size = c.nmCount →
      mem.valid ⟨fun k => envArr[k]?.join, quot⟩ c.steps.size c.eqs.size →
      checkDecls2 mode c fuel envArr quot st mem rs = some st' →
      (mode = .standardOnly → ValidPureOnlyEnv ⟨fun k => envArr[k]?.join, quot⟩ rs) ∧
      (mode = .standardCiq → ValidEnvCIQ ⟨fun k => envArr[k]?.join, quot⟩ rs)
  | [], _, _, _, _, _, _, _, _ => ⟨fun _ => .nil, fun _ => .nil⟩
  | r :: rs, envArr, quot, st, mem, st', hsz, hm, h => by
    unfold checkDecls2 at h
    cases hd : checkDecl2 mode c envArr quot fuel st mem r with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨env1, q1, st1, mem1⟩
      rw [hd] at h
      have ⟨hsz1, hok, hm1⟩ := checkDecl2_sound mode hmode c envArr quot fuel st st1 mem mem1 r env1 q1 hsz hm hd
      have ⟨ihOnly, ihCiq⟩ := checkDecls2_sound mode hmode c fuel rs env1 q1 st1 mem1 st' hsz1 hm1 h
      refine ⟨fun hso => ?_, fun hsc => ?_⟩
      · cases hok with
        | base heqE hnone _ hvp => rw [heqE] at ihOnly; exact .cons hnone (hvp hso) (ihOnly hso)
        | ind _ hne _ => exact absurd hso hne
        | qt _ hne _ => exact absurd hso hne
      · cases hok with
        | base heqE hnone hvd _ => rw [heqE] at ihCiq; exact .base hnone hvd (ihCiq hsc)
        | ind heqE _ hvi => rw [heqE] at ihCiq; exact .ind hvi (ihCiq hsc)
        | qt heqE _ hvq => rw [heqE] at ihCiq; exact .qt hvq (ihCiq hsc)

theorem checkCertCIQ_sound (mode : CIQMode) (c : Cert2) (hok : checkCertCIQ mode c = true) :
    (mode = .standardOnly →
      c.header.nPrim = 0 ∧ c.header.nCiq = 0 ∧ c.hasPrimExpr = false ∧ c.hasProjExpr = false ∧
      ValidPureOnlyEnv ⟨fun _ => none, none⟩ c.decls.toList) ∧
    (mode = .standardCiq →
      c.header.nPrim = 0 ∧ c.hasPrimExpr = false ∧
      (∀ s ∈ c.steps, isPrimStep2 s = false) ∧
      (∀ q ∈ c.eqs, isPrimEq2 q = false) ∧
      (∀ d ∈ c.decls, isPrimDecl2 d = false) ∧
      ValidEnvCIQ ⟨fun _ => none, none⟩ c.decls.toList) := by
  have foldZero : ∀ {α : Type} (arr : Array α) (p : α → Bool),
      arr.foldl (fun n x => if p x then n + 1 else n) 0 = 0 → ∀ x ∈ arr, p x = false := by
    intro α arr p hz
    have hlist : arr.toList.foldl (fun n x => if p x then n + 1 else n) 0 = 0 := by
      rw [← Array.foldl_toList] at hz; exact hz
    have gen : ∀ (xs : List α) (acc : Nat),
        xs.foldl (fun n x => if p x then n + 1 else n) acc = 0 → acc = 0 ∧ ∀ x ∈ xs, p x = false := by
      intro xs; induction xs with
      | nil => intro acc h; exact ⟨h, fun _ hm => nomatch hm⟩
      | cons y ys ih =>
        intro acc h
        simp only [List.foldl_cons] at h
        have ⟨ha, hr⟩ := ih _ h
        split at ha
        · omega
        · rename_i hpy
          refine ⟨ha, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | ht
          · exact Bool.eq_false_iff.mpr hpy
          · exact hr x ht
    intro x hx
    exact (gen arr.toList 0 hlist).2 x (by simpa using hx)
  have hInitEq : (⟨fun k => (Array.replicate c.nmCount (none : Option DeclEntry))[k]?.join, none⟩ : CIQEnv) =
      ⟨fun _ => none, none⟩ := by
    congr 1; funext k; by_cases hk : k < c.nmCount <;> simp [hk]
  have hInitMem : Memo2.valid ⟨fun k => (Array.replicate c.nmCount (none : Option DeclEntry))[k]?.join, none⟩
      c.steps.size c.eqs.size
      ⟨Array.replicate c.steps.size none, Array.replicate c.eqs.size none, 0⟩ := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro sid g Γ e T h; by_cases hs : sid < c.steps.size <;> simp [hs] at h
    · intro eid g Γ a b h; by_cases he : eid < c.eqs.size <;> simp [he] at h
  refine ⟨fun hso => ?_, fun hsc => ?_⟩
  · subst hso
    unfold checkCertCIQ checkCertCIQStats at hok; dsimp only at hok
    split at hok
    · cases hok
    · rename_i hokf
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hokf
      rcases hokf with ⟨_, ⟨⟨⟨⟨hnp, hnc⟩, hap⟩, _⟩, hpj⟩⟩
      cases hcd : checkDecls2 .standardOnly c (c.steps.size + c.eqs.size + 1)
          (Array.replicate c.nmCount none) none _ _ c.decls.toList with
      | none => rw [hcd] at hok; cases hok
      | some st' =>
        have hve := (checkDecls2_sound .standardOnly (.inl rfl) c _ c.decls.toList _ none _ _ st'
          (by simp) hInitMem hcd).1 rfl
        rw [hInitEq] at hve
        have hpe : c.hasPrimExpr = false := by
          simp only [Bool.or_eq_false_iff] at hap; exact hap.1.1.1
        exact ⟨beq_iff_eq.mp hnp, beq_iff_eq.mp hnc, hpe, hpj, hve⟩
  · subst hsc
    unfold checkCertCIQ checkCertCIQStats at hok; dsimp only at hok
    split at hok
    · cases hok
    · rename_i hokf
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hokf
      rcases hokf with ⟨_, ⟨⟨hnp, hap⟩, _⟩⟩
      cases hcd : checkDecls2 .standardCiq c (c.steps.size + c.eqs.size + 1)
          (Array.replicate c.nmCount none) none _ _ c.decls.toList with
      | none => rw [hcd] at hok; cases hok
      | some st' =>
        have hve := (checkDecls2_sound .standardCiq (.inr rfl) c _ c.decls.toList _ none _ _ st'
          (by simp) hInitMem hcd).2 rfl
        rw [hInitEq] at hve
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hap
        exact ⟨beq_iff_eq.mp hnp, hap.1.1.1,
          foldZero c.steps isPrimStep2 (by omega),
          foldZero c.eqs isPrimEq2 (by omega),
          foldZero c.decls isPrimDecl2 (by omega), hve⟩

end LambKernelV2.CertCIQ
