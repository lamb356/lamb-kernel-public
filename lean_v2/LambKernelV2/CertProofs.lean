import LambKernelV2.CertKernel

/-!
# Soundness Proofs for `LambKernelV2.Cert` (`CertProofs.lean`)

Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.Cert

theorem isZeroP_sound (pos : List Nat) : ∀ (l : CLevel), isZeroP pos l = true → ∀ ρ, l.eval ρ = 0
  | .zero, _, _ => rfl
  | .max a b, h, ρ => by
    simp only [isZeroP, Bool.and_eq_true] at h
    simp only [CLevel.eval, isZeroP_sound pos a h.1 ρ, isZeroP_sound pos b h.2 ρ]; rfl
  | .imax _ b, h, ρ => by
    simp only [isZeroP] at h
    simp only [CLevel.eval, isZeroP_sound pos b h ρ, ↓reduceIte]
  | .succ _, h, _ => by cases h
  | .param _, h, _ => by cases h

theorem isPosP_sound (pos : List Nat) :
    ∀ (l : CLevel), isPosP pos l = true → ∀ ρ, (∀ p ∈ pos, ρ p ≥ 1) → l.eval ρ ≥ 1
  | .succ _, _, _, _ => by simp only [CLevel.eval]; omega
  | .max a b, h, ρ, hp => by
    simp only [isPosP, Bool.or_eq_true] at h
    simp only [CLevel.eval, Nat.max_def]
    rcases h with ha | hb
    · have := isPosP_sound pos a ha ρ hp; split <;> omega
    · have := isPosP_sound pos b hb ρ hp; split <;> omega
  | .imax a b, h, ρ, hp => by
    simp only [isPosP] at h
    have hb := isPosP_sound pos b h ρ hp
    simp only [CLevel.eval, show b.eval ρ ≠ 0 by omega, ↓reduceIte, Nat.max_def]
    split <;> omega
  | .param p, h, ρ, hp => by simp only [isPosP, List.contains_iff_mem] at h; exact hp p h
  | .zero, h, _, _ => by cases h

theorem eval_substZero (p : Nat) (ρ : Nat → Nat) :
    ∀ (l : CLevel), (l.substZero p).eval ρ = l.eval (fun q => if q = p then 0 else ρ q)
  | .zero => rfl
  | .succ a => by simp only [CLevel.substZero, CLevel.eval, eval_substZero p ρ a]
  | .max a b => by
    simp only [CLevel.substZero, CLevel.eval, eval_substZero p ρ a, eval_substZero p ρ b]
  | .imax a b => by
    simp only [CLevel.substZero, CLevel.eval, eval_substZero p ρ a, eval_substZero p ρ b]
  | .param q => by
    simp only [CLevel.substZero, CLevel.eval]
    by_cases hq : q = p <;> simp [hq, CLevel.eval]

private theorem splitRun_sound (go : List Nat → CLevel → CLevel → Bool)
    (ih : ∀ pos a b, go pos a b = true → ∀ ρ, (∀ q ∈ pos, ρ q ≥ 1) → a.eval ρ ≤ b.eval ρ)
    (pos : List Nat) (a b : CLevel) (src : Option Nat)
    (h : splitRun go pos a b src = true) (ρ : Nat → Nat)
    (hp : ∀ q ∈ pos, ρ q ≥ 1) : a.eval ρ ≤ b.eval ρ := by
  cases src with
  | none => cases h
  | some p =>
    simp only [splitRun, Bool.and_eq_true] at h
    by_cases hz : ρ p = 0
    · have hρ : (fun q => if q = p then 0 else ρ q) = ρ := by
        funext q; by_cases hq : q = p
        · subst hq; simp [hz]
        · simp [hq]
      have h1 := ih pos (a.substZero p) (b.substZero p) h.1 ρ hp
      rwa [eval_substZero, eval_substZero, hρ] at h1
    · exact ih (p :: pos) a b h.2 ρ (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · omega
        · exact hp q hm)

private theorem levLeqRhs_sound (go : List Nat → CLevel → CLevel → Bool)
    (ih : ∀ pos a b, go pos a b = true → ∀ ρ, (∀ q ∈ pos, ρ q ≥ 1) → a.eval ρ ≤ b.eval ρ)
    (pos : List Nat) (a b : CLevel) (h : levLeqRhs go pos a b = true)
    (ρ : Nat → Nat) (hp : ∀ q ∈ pos, ρ q ≥ 1) : a.eval ρ ≤ b.eval ρ := by
  cases b with
  | max x y =>
    simp only [levLeqRhs, Bool.or_eq_true] at h
    simp only [CLevel.eval, Nat.max_def]
    rcases h with hx | hy
    · have := ih pos a x hx ρ hp; split <;> omega
    · have := ih pos a y hy ρ hp; split <;> omega
  | imax x y =>
    simp only [levLeqRhs] at h
    by_cases hz : isZeroP pos y = true
    · rw [ite_eq_left hz] at h
      simp only [CLevel.eval, isZeroP_sound pos y hz ρ, ↓reduceIte, isZeroP_sound pos a h ρ]
      exact Nat.le_refl 0
    · rw [ite_eq_right hz] at h
      by_cases hs : isPosP pos y = true
      · rw [ite_eq_left hs] at h
        simp only [Bool.or_eq_true] at h
        have hy := isPosP_sound pos y hs ρ hp
        simp only [CLevel.eval, show y.eval ρ ≠ 0 by omega, ↓reduceIte, Nat.max_def]
        rcases h with hx | hy'
        · have := ih pos a x hx ρ hp; split <;> omega
        · have := ih pos a y hy' ρ hp; split <;> omega
      · rw [ite_eq_right hs] at h
        exact splitRun_sound go ih pos a (.imax x y) (findSplit pos (.imax x y)) h ρ hp
  | succ y =>
    cases a <;> (have := ih pos _ y h ρ hp; simp only [CLevel.eval] at this ⊢; omega)
  | zero => exact splitRun_sound go ih pos a .zero _ h ρ hp
  | param q => exact splitRun_sound go ih pos a (.param q) _ h ρ hp

theorem levLeq_sound : ∀ fuel pos a b, levLeq fuel pos a b = true →
    ∀ ρ, (∀ p ∈ pos, ρ p ≥ 1) → a.eval ρ ≤ b.eval ρ
  | 0, _, a, b, h, _, _ => by
    simp only [levLeq, beq_iff_eq] at h; rw [h]; exact Nat.le_refl _
  | fuel + 1, pos, a, b, h, ρ, hp => by
    simp only [levLeq, levLeqStep] at h
    have ih := levLeq_sound fuel
    by_cases hab : (a == b) = true
    · rw [beq_iff_eq.mp hab]; exact Nat.le_refl _
    rw [ite_eq_right hab] at h
    cases a with
    | zero => exact Nat.zero_le _
    | max x y =>
      simp only [Bool.and_eq_true] at h
      have h1 := ih pos x b h.1 ρ hp; have h2 := ih pos y b h.2 ρ hp
      simp only [CLevel.eval, Nat.max_def]; split <;> omega
    | imax x y =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with hz | ⟨hx, hy⟩
      · simp only [CLevel.eval, isZeroP_sound pos y hz ρ, ↓reduceIte]; exact Nat.zero_le _
      · have h1 := ih pos x b hx ρ hp; have h2 := ih pos y b hy ρ hp
        simp only [CLevel.eval]
        by_cases hy0 : y.eval ρ = 0
        · rw [ite_eq_left hy0]; exact Nat.zero_le _
        · rw [ite_eq_right hy0]; change (if _ ≤ _ then _ else _) ≤ _; split <;> omega
    | param q => exact levLeqRhs_sound (levLeq fuel) ih pos (.param q) b h ρ hp
    | succ s =>
      cases s with
      | max x y =>
        simp only [Bool.and_eq_true] at h
        have h1 := ih pos (.succ x) b h.1 ρ hp; have h2 := ih pos (.succ y) b h.2 ρ hp
        simp only [CLevel.eval, Nat.max_def] at h1 h2 ⊢; split <;> omega
      | imax x y =>
        dsimp only at h
        by_cases hz : isZeroP pos y = true
        · rw [ite_eq_left hz] at h
          have := ih pos (.succ .zero) b h ρ hp
          simp only [CLevel.eval, isZeroP_sound pos y hz ρ, ↓reduceIte] at this ⊢; exact this
        · rw [ite_eq_right hz] at h
          by_cases hs : isPosP pos y = true
          · rw [ite_eq_left hs] at h
            simp only [Bool.and_eq_true] at h
            have h1 := ih pos (.succ x) b h.1 ρ hp; have h2 := ih pos (.succ y) b h.2 ρ hp
            simp only [CLevel.eval] at h1 h2 ⊢
            by_cases hy0 : y.eval ρ = 0
            · rw [ite_eq_left hy0]; omega
            · rw [ite_eq_right hy0]; change (if _ ≤ _ then _ else _) + 1 ≤ _; split <;> omega
          · rw [ite_eq_right hs] at h
            exact splitRun_sound (levLeq fuel) ih pos (.succ (.imax x y)) b (findSplit pos (.succ (.imax x y))) h ρ hp
      | zero => exact levLeqRhs_sound (levLeq fuel) ih pos (.succ .zero) b h ρ hp
      | succ t => exact levLeqRhs_sound (levLeq fuel) ih pos (.succ (.succ t)) b h ρ hp
      | param q => exact levLeqRhs_sound (levLeq fuel) ih pos (.succ (.param q)) b h ρ hp

theorem levEq_sound (a b : CLevel) (h : levEq a b = true) : ∀ ρ, a.eval ρ = b.eval ρ := by
  intro ρ; simp only [levEq, Bool.and_eq_true] at h
  exact Nat.le_antisymm (levLeq_sound _ [] a b h.1 ρ (fun _ hp => nomatch hp))
    (levLeq_sound _ [] b a h.2 ρ (fun _ hp => nomatch hp))

theorem levEqList_sound : ∀ l1 l2, levEqList l1 l2 = true → LevEqAll l1 l2
  | [], [], _ => .nil
  | a :: as, b :: bs, h => by
    simp only [levEqList, Bool.and_eq_true] at h
    exact .cons (levEq_sound a b h.1) (levEqList_sound as bs h.2)

private theorem noDupNat_sound : ∀ l, noDupNat l = true → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, noDupNat_sound xs h.2⟩

private theorem getEx_pure {c : Cert} {lps : List Nat} {i : Nat} {e : CExpr}
    (h : getEx false c lps i = some e) : e.isPure = true ∧ e.allParamsIn lps = true := by
  unfold getEx at h
  cases hx : c.ex[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; dsimp only [Option.bind] at h
    by_cases hp : ((false || x.isPure) && x.allParamsIn lps) = true
    · rw [ite_eq_left hp] at h; cases h
      simp only [Bool.false_or, Bool.and_eq_true] at hp; exact hp
    · rw [ite_eq_right hp] at h; cases h

private theorem checkStepRec_sound (c : Cert) (env : CEnv) (lps : List Nat)
    (stGo eqGo : CCtx → Nat → Option (CExpr × CExpr))
    (hst : ∀ Γ s e T, stGo Γ s = some (e, T) → HasTypeC env Γ e T)
    (heq : ∀ Γ q a b, eqGo Γ q = some (a, b) → DefEqC env Γ a b)
    (Γ : CCtx) (sid : Nat) (r : StepRec) (e T : CExpr)
    (h : checkStepRec false c env lps stGo eqGo Γ sid r = some (e, T)) :
    HasTypeC env Γ e T := by
  cases r with
  | bv i ti =>
    simp only [checkStepRec] at h
    cases h1 : getEx false c lps ti <;> simp [h1] at h
    cases h2 : Γ[i]? <;> simp [h2] at h
    rcases h with ⟨h3, rfl, rfl⟩; rw [← h3]; exact .var h2
  | so li =>
    simp only [checkStepRec, Option.map_eq_some_iff] at h
    rcases h with ⟨l, _, hpair⟩; cases hpair; exact .sort
  | cn nm lsi =>
    simp only [checkStepRec] at h
    cases h1 : env nm <;> simp [h1] at h
    cases h2 : getLvs c lps lsi <;> simp [h2] at h
    rcases h with ⟨h3, rfl, rfl⟩; exact .const h1 h3
  | ap fs as ae =>
    simp only [checkStepRec] at h
    by_cases hlt : (fs < sid && as < sid) = true
    · rw [ite_eq_left hlt] at h
      cases hfn : stGo Γ fs with
      | none => rw [hfn] at h; cases h
      | some pfn =>
        rcases pfn with ⟨fn, ft⟩
        cases ha : stGo Γ as with
        | none => rw [hfn, ha] at h; cases ft <;> cases h
        | some pa =>
          rcases pa with ⟨a, A'⟩
          cases hq : eqGo Γ ae with
          | none => rw [hfn, ha, hq] at h; cases ft <;> cases h
          | some pq =>
            rcases pq with ⟨q1, q2⟩
            cases ft with
            | pi A B =>
              rw [hfn, ha, hq] at h; dsimp only at h
              by_cases hc : (A' = q1 ∧ q2 = A)
              · rcases hc with ⟨rfl, rfl⟩; simp at h; rcases h with ⟨rfl, rfl⟩
                exact .app (hst Γ fs _ _ hfn) (hst Γ as _ _ ha) (heq Γ ae _ _ hq)
              · simp [hc] at h
            | _ => rw [hfn, ha, hq] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | lm di ds bs =>
    simp only [checkStepRec] at h
    by_cases hlt : (ds < sid && bs < sid) = true
    · rw [ite_eq_left hlt] at h
      cases hd : getEx false c lps di with
      | none => rw [hd] at h; cases h
      | some de =>
        cases hds : stGo Γ ds with
        | none => rw [hd, hds] at h; cases h
        | some pds =>
          rcases pds with ⟨d1, dt⟩
          cases dt with
          | sort l =>
            rw [hd, hds] at h; dsimp only at h
            by_cases hde : de = d1
            · subst hde; rw [ite_eq_left rfl] at h
              cases hb : stGo ((de, none) :: Γ) bs with
              | none => rw [hb] at h; cases h
              | some pb =>
                rcases pb with ⟨b, B⟩; rw [hb] at h; cases h
                exact .lam (hst Γ ds _ _ hds) (hst _ bs _ _ hb)
            · rw [ite_eq_right hde] at h; cases h
          | _ => rw [hd, hds] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | pi di ds cs =>
    simp only [checkStepRec] at h
    by_cases hlt : (ds < sid && cs < sid) = true
    · rw [ite_eq_left hlt] at h
      cases hd : getEx false c lps di with
      | none => rw [hd] at h; cases h
      | some de =>
        cases hds : stGo Γ ds with
        | none => rw [hd, hds] at h; cases h
        | some pds =>
          rcases pds with ⟨d1, dt⟩
          cases dt with
          | sort l1 =>
            rw [hd, hds] at h; dsimp only at h
            by_cases hde : de = d1
            · subst hde; rw [ite_eq_left rfl] at h
              cases hc : stGo ((de, none) :: Γ) cs with
              | none => rw [hc] at h; cases h
              | some pcs =>
                rcases pcs with ⟨ce, ct⟩
                cases ct with
                | sort l2 =>
                  rw [hc] at h; cases h
                  exact .pi (hst Γ ds _ _ hds) (hst _ cs _ _ hc)
                | _ => rw [hc] at h; cases h
            · rw [ite_eq_right hde] at h; cases h
          | _ => rw [hd, hds] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | lt ti vi ts vs veq bs =>
    simp only [checkStepRec] at h
    by_cases hlt : (ts < sid && vs < sid && bs < sid) = true
    · rw [ite_eq_left hlt] at h
      cases hti : getEx false c lps ti with
      | none => rw [hti] at h; cases h
      | some te =>
        cases hvi : getEx false c lps vi with
        | none => rw [hti, hvi] at h; cases h
        | some ve =>
          cases hts : stGo Γ ts with
          | none => rw [hti, hvi, hts] at h; cases h
          | some pts =>
            rcases pts with ⟨t1, tt⟩
            cases hvs : stGo Γ vs with
            | none => rw [hti, hvi, hts, hvs] at h; cases tt <;> cases h
            | some pvs =>
              rcases pvs with ⟨v1, T'⟩
              cases hq : eqGo Γ veq with
              | none => rw [hti, hvi, hts, hvs, hq] at h; cases tt <;> cases h
              | some pq =>
                rcases pq with ⟨q1, q2⟩
                cases tt with
                | sort l =>
                  rw [hti, hvi, hts, hvs, hq] at h; dsimp only at h
                  by_cases hc : te = t1 ∧ ve = v1 ∧ T' = q1 ∧ q2 = te
                  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                    simp only [decide_true, Bool.and_self, ↓reduceIte] at h
                    cases hb : stGo ((_, some _) :: Γ) bs with
                    | none => rw [hb] at h; cases h
                    | some pb =>
                      rcases pb with ⟨b, B⟩; rw [hb] at h; cases h
                      exact .letE (hst Γ ts _ _ hts) (hst Γ vs _ _ hvs) (heq Γ veq _ _ hq)
                        (hst _ bs _ _ hb)
                  · split at h
                    · rename_i ht
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                      exact False.elim (hc ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩)
                    · cases h
                | _ => rw [hti, hvi, hts, hvs, hq] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | cv inS eqId =>
    simp only [checkStepRec] at h
    by_cases hlt : inS < sid
    · rw [ite_eq_left hlt] at h
      cases hi : stGo Γ inS with
      | none => rw [hi] at h; cases h
      | some pi =>
        cases hq : eqGo Γ eqId with
        | none => rw [hi, hq] at h; cases h
        | some pq =>
          rcases pi with ⟨e1, T1⟩; rcases pq with ⟨q1, q2⟩
          rw [hi, hq] at h; dsimp only at h
          by_cases h1 : T1 = q1
          · subst h1; rw [ite_eq_left rfl] at h; cases h
            exact .conv (hst Γ inS _ _ hi) (heq Γ eqId _ _ hq)
          · rw [ite_eq_right h1] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | pr _ _ _ => simp [checkStepRec] at h

private theorem checkEqRecA_sound (c : Cert) (env : CEnv) (lps : List Nat)
    (eqGo : CCtx → Nat → Option (CExpr × CExpr))
    (heq : ∀ Γ q a b, eqGo Γ q = some (a, b) → DefEqC env Γ a b)
    (Γ : CCtx) (eid : Nat) (r : EqRec) (e1 e2 : CExpr)
    (h : checkEqRecA false c env lps eqGo Γ eid r = some (e1, e2)) :
    DefEqC env Γ e1 e2 := by
  cases r with
  | rf ei =>
    simp only [checkEqRecA, Option.map_eq_some_iff] at h
    rcases h with ⟨e, _, hpair⟩; cases hpair; exact .refl
  | sy q =>
    simp only [checkEqRecA] at h
    by_cases hlt : q < eid
    · rw [ite_eq_left hlt] at h
      cases hq : eqGo Γ q <;> simp [hq] at h
      rcases h with ⟨rfl, rfl⟩; exact .symm (heq Γ q _ _ hq)
    · rw [ite_eq_right hlt] at h; cases h
  | tr q1 q2 =>
    simp only [checkEqRecA] at h
    by_cases hlt : (q1 < eid && q2 < eid) = true
    · rw [ite_eq_left hlt] at h
      cases hq1 : eqGo Γ q1 with
      | none => rw [hq1] at h; cases h
      | some p1 =>
        cases hq2 : eqGo Γ q2 with
        | none => rw [hq1, hq2] at h; cases h
        | some p2 =>
          rcases p1 with ⟨a, b1⟩; rcases p2 with ⟨b2, d⟩
          rw [hq1, hq2] at h; dsimp only at h
          by_cases hm : b1 = b2
          · subst hm; rw [ite_eq_left rfl] at h; cases h
            exact .trans (heq Γ q1 _ _ hq1) (heq Γ q2 _ _ hq2)
          · rw [ite_eq_right hm] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | sl i1 i2 =>
    simp only [checkEqRecA] at h
    cases h1 : getLv c lps i1 <;> simp [h1] at h
    cases h2 : getLv c lps i2 <;> simp [h2] at h
    rcases h with ⟨hl, rfl, rfl⟩; exact .sortEq (levEq_sound _ _ hl)
  | cl nm is1 is2 =>
    simp only [checkEqRecA] at h
    cases hd : env nm <;> simp [hd] at h
    cases h1 : getLvs c lps is1 <;> simp [h1] at h
    cases h2 : getLvs c lps is2 <;> simp [h2] at h
    rcases h with ⟨⟨har, hl⟩, rfl, rfl⟩; exact .constEq hd har (levEqList_sound _ _ hl)
  | bt di bi ai =>
    simp only [checkEqRecA] at h
    cases h1 : getEx false c lps di with
    | none => rw [h1] at h; cases h
    | some d => cases h2 : getEx false c lps bi with
      | none => rw [h1, h2] at h; cases h
      | some b => cases h3 : getEx false c lps ai with
        | none => rw [h1, h2, h3] at h; cases h
        | some a => rw [h1, h2, h3] at h; cases h; exact .beta
  | zt ti vi bi =>
    simp only [checkEqRecA] at h
    cases h1 : getEx false c lps ti with
    | none => rw [h1] at h; cases h
    | some t => cases h2 : getEx false c lps vi with
      | none => rw [h1, h2] at h; cases h
      | some v => cases h3 : getEx false c lps bi with
        | none => rw [h1, h2, h3] at h; cases h
        | some b => rw [h1, h2, h3] at h; cases h; exact .zeta
  | dl i =>
    simp only [checkEqRecA] at h
    cases hg : Γ[i]? with
    | none => rw [hg] at h; cases h
    | some p => rcases p with ⟨ty, ov⟩; cases ov with
      | none => rw [hg] at h; cases h
      | some v => rw [hg] at h; cases h; exact .deltaLocal hg
  | dc nm lsi =>
    simp only [checkEqRecA] at h
    cases hd : env nm <;> simp [hd] at h
    cases hl : getLvs c lps lsi <;> simp [hl] at h
    rename_i d ls; cases hv : d.val <;> simp [hv] at h
    rcases h with ⟨⟨⟨hs, hp⟩, har⟩, rfl, rfl⟩
    exact .deltaConst hd hs hp hv har
  | _ => simp [checkEqRecA] at h

private theorem checkEqRecB_sound (c : Cert) (env : CEnv) (lps : List Nat)
    (stGo eqGo : CCtx → Nat → Option (CExpr × CExpr))
    (hst : ∀ Γ s e T, stGo Γ s = some (e, T) → HasTypeC env Γ e T)
    (heq : ∀ Γ q a b, eqGo Γ q = some (a, b) → DefEqC env Γ a b)
    (Γ : CCtx) (eid : Nat) (r : EqRec) (e1 e2 : CExpr)
    (h : checkEqRecB false c lps stGo eqGo Γ eid r = some (e1, e2)) :
    DefEqC env Γ e1 e2 := by
  cases r with
  | el fi di beq =>
    simp only [checkEqRecB] at h
    by_cases hlt : beq < eid
    · rw [ite_eq_left hlt] at h
      cases h1 : getEx false c lps fi with
      | none => rw [h1] at h; cases h
      | some fn => cases h2 : getEx false c lps di with
        | none => rw [h1, h2] at h; cases h
        | some dom =>
          rw [h1, h2] at h; dsimp only at h
          cases hq : eqGo ((dom, none) :: Γ) beq with
          | none => rw [hq] at h; cases h
          | some pq =>
            rcases pq with ⟨l, r⟩; rw [hq] at h; dsimp only at h
            by_cases hl : l = .app (fn.liftAt 1 0) (.bvar 0)
            · subst hl; rw [ite_eq_left rfl] at h; cases h; exact .etaLeft (heq _ beq _ _ hq)
            · rw [ite_eq_right hl] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | er di bi fi beq =>
    simp only [checkEqRecB] at h
    by_cases hlt : beq < eid
    · rw [ite_eq_left hlt] at h
      cases h1 : getEx false c lps di with
      | none => rw [h1] at h; cases h
      | some dom => cases h2 : getEx false c lps bi with
        | none => rw [h1, h2] at h; cases h
        | some b => cases h3 : getEx false c lps fi with
          | none => rw [h1, h2, h3] at h; cases h
          | some fn =>
            rw [h1, h2, h3] at h; dsimp only at h
            cases hq : eqGo ((dom, none) :: Γ) beq with
            | none => rw [hq] at h; cases h
            | some pq =>
              rcases pq with ⟨l, r⟩; rw [hq] at h; dsimp only at h
              by_cases hc : l = b ∧ r = .app (fn.liftAt 1 0) (.bvar 0)
              · rcases hc with ⟨rfl, rfl⟩; simp at h; rcases h with ⟨rfl, rfl⟩
                exact .etaRight (heq _ beq _ _ hq)
              · simp [hc] at h
    · rw [ite_eq_right hlt] at h; cases h
  | ca fe ae =>
    simp only [checkEqRecB] at h
    by_cases hlt : (fe < eid && ae < eid) = true
    · rw [ite_eq_left hlt] at h
      cases hf : eqGo Γ fe with
      | none => rw [hf] at h; cases h
      | some pf => cases ha : eqGo Γ ae with
        | none => rw [hf, ha] at h; cases h
        | some pa =>
          rcases pf with ⟨f1, f2⟩; rcases pa with ⟨a1, a2⟩
          rw [hf, ha] at h; cases h; exact .congApp (heq Γ fe _ _ hf) (heq Γ ae _ _ ha)
    · rw [ite_eq_right hlt] at h; cases h
  | clm de be =>
    simp only [checkEqRecB] at h
    by_cases hlt : (de < eid && be < eid) = true
    · rw [ite_eq_left hlt] at h
      cases hd : eqGo Γ de with
      | none => rw [hd] at h; cases h
      | some pd =>
        rcases pd with ⟨d1, d2⟩; rw [hd] at h; dsimp only at h
        cases hb : eqGo ((d1, none) :: Γ) be with
        | none => rw [hb] at h; cases h
        | some pb =>
          rcases pb with ⟨b1, b2⟩; rw [hb] at h; cases h
          exact .congLam (heq Γ de _ _ hd) (heq _ be _ _ hb)
    · rw [ite_eq_right hlt] at h; cases h
  | cpi de ce =>
    simp only [checkEqRecB] at h
    by_cases hlt : (de < eid && ce < eid) = true
    · rw [ite_eq_left hlt] at h
      cases hd : eqGo Γ de with
      | none => rw [hd] at h; cases h
      | some pd =>
        rcases pd with ⟨d1, d2⟩; rw [hd] at h; dsimp only at h
        cases hc : eqGo ((d1, none) :: Γ) ce with
        | none => rw [hc] at h; cases h
        | some pc =>
          rcases pc with ⟨c1, c2⟩; rw [hc] at h; cases h
          exact .congPi (heq Γ de _ _ hd) (heq _ ce _ _ hc)
    · rw [ite_eq_right hlt] at h; cases h
  | clt te ve be =>
    simp only [checkEqRecB] at h
    by_cases hlt : (te < eid && ve < eid && be < eid) = true
    · rw [ite_eq_left hlt] at h
      cases ht : eqGo Γ te with
      | none => rw [ht] at h; cases h
      | some pt => cases hv : eqGo Γ ve with
        | none => rw [ht, hv] at h; cases h
        | some pv =>
          rcases pt with ⟨t1, t2⟩; rcases pv with ⟨v1, v2⟩
          rw [ht, hv] at h; dsimp only at h
          cases hb : eqGo ((t1, some v1) :: Γ) be with
          | none => rw [hb] at h; cases h
          | some pb =>
            rcases pb with ⟨b1, b2⟩; rw [hb] at h; cases h
            exact .congLet (heq Γ te _ _ ht) (heq Γ ve _ _ hv) (heq _ be _ _ hb)
    · rw [ite_eq_right hlt] at h; cases h
  | pf d1 d2 teq s0 =>
    simp only [checkEqRecB] at h
    by_cases hlt : teq < eid
    · rw [ite_eq_left hlt] at h
      cases h1 : stGo Γ d1 with
      | none => rw [h1] at h; cases h
      | some p1 => cases h2 : stGo Γ d2 with
        | none => rw [h1, h2] at h; cases h
        | some p2 => cases hq : eqGo Γ teq with
          | none => rw [h1, h2, hq] at h; cases h
          | some pq => cases h3 : stGo Γ s0 with
            | none => rw [h1, h2, hq, h3] at h; cases h
            | some ps =>
              rcases p1 with ⟨t1, P1⟩; rcases p2 with ⟨t2, P2⟩
              rcases pq with ⟨q1, q2⟩; rcases ps with ⟨p0, s⟩
              cases s with
              | sort l =>
                rw [h1, h2, hq, h3] at h; dsimp only at h
                by_cases hc : P1 = q1 ∧ P2 = q2 ∧ P1 = p0 ∧ levEq l .zero = true
                · rcases hc with ⟨rfl, rfl, rfl, hl⟩
                  simp [hl] at h; rcases h with ⟨rfl, rfl⟩
                  exact .proofIrrel (hst Γ d1 _ _ h1) (hst Γ d2 _ _ h2) (heq Γ teq _ _ hq)
                    (hst Γ s0 _ _ h3) (levEq_sound l .zero hl)
                · split at h
                  · rename_i ht
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                    exact False.elim (hc ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩)
                  · cases h
              | _ => rw [h1, h2, hq, h3] at h; cases h
    · rw [ite_eq_right hlt] at h; cases h
  | _ => simp [checkEqRecB] at h

theorem checkStepEq_sound (c : Cert) (env : CEnv) (lps : List Nat) :
    ∀ fuel,
      (∀ Γ sid e T, checkStep false c env lps fuel Γ sid = some (e, T) → HasTypeC env Γ e T) ∧
      (∀ Γ eid e1 e2, checkEq false c env lps fuel Γ eid = some (e1, e2) → DefEqC env Γ e1 e2)
  | 0 => ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | f + 1 =>
    ⟨fun Γ sid e T h => by
        unfold checkStep at h
        cases hr : c.steps[sid]? with
        | none => rw [hr] at h; cases h
        | some r =>
          rw [hr] at h
          exact checkStepRec_sound c env lps _ _ (checkStepEq_sound c env lps f).1
            (checkStepEq_sound c env lps f).2 Γ sid r e T h,
     fun Γ eid e1 e2 h => by
        unfold checkEq at h
        cases hr : c.eqs[eid]? with
        | none => rw [hr] at h; cases h
        | some r =>
          have ihs := (checkStepEq_sound c env lps f).1
          have ihe := (checkStepEq_sound c env lps f).2
          rw [hr] at h; cases r <;> dsimp only [Option.bind] at h <;>
            first
              | exact checkEqRecA_sound c env lps _ ihe Γ eid _ e1 e2 h
              | exact checkEqRecB_sound c env lps _ _ ihs ihe Γ eid _ e1 e2 h⟩

theorem checkStep_sound (c : Cert) (env : CEnv) (lps : List Nat) (fuel : Nat)
    (Γ : CCtx) (sid : Nat) (e T : CExpr)
    (h : checkStep false c env lps fuel Γ sid = some (e, T)) : HasTypeC env Γ e T :=
  (checkStepEq_sound c env lps fuel).1 Γ sid e T h

theorem checkEq_sound (c : Cert) (env : CEnv) (lps : List Nat) (fuel : Nat)
    (Γ : CCtx) (eid : Nat) (e1 e2 : CExpr)
    (h : checkEq false c env lps fuel Γ eid = some (e1, e2)) : DefEqC env Γ e1 e2 :=
  (checkStepEq_sound c env lps fuel).2 Γ eid e1 e2 h

private theorem checkTypeRec_sound (c : Cert) (env : CEnv) (fuel : Nat) (lps : List Nat)
    (tyi tys : Nat) (rp : Bool) (ty : CExpr)
    (h : checkTypeRec false c env fuel lps tyi tys rp = some ty) :
    ty.isPure = true ∧ ty.loose = 0 ∧ ty.allParamsIn lps = true ∧
      ∃ l, HasTypeC env [] ty (.sort l) := by
  unfold checkTypeRec at h
  cases hg : getEx false c lps tyi with
  | none => rw [hg] at h; cases h
  | some t => cases hs : checkStep false c env lps fuel [] tys with
    | none => rw [hg, hs] at h; cases h
    | some p =>
      rcases p with ⟨t1, s⟩; cases s with
      | sort l =>
        rw [hg, hs] at h; dsimp only at h
        by_cases hc : t.loose = 0 ∧ t = t1 ∧ (!rp || levEq l .zero) = true
        · rcases hc with ⟨hl, rfl, hpr⟩
          simp only [hl, decide_true, hpr, Bool.and_self, ↓reduceIte] at h
          cases h
          have hp := getEx_pure hg
          exact ⟨hp.1, hl, hp.2, l, checkStep_sound c env lps fuel [] tys _ _ hs⟩
        · split at h
          · rename_i ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact False.elim (hc ⟨ht.1.1, ht.1.2, ht.2⟩)
          · cases h
      | _ => rw [hg, hs] at h; cases h

private theorem checkValRec_sound (c : Cert) (env : CEnv) (fuel : Nat) (lps : List Nat)
    (ty : CExpr) (vali vals veq : Nat) (v : CExpr)
    (h : checkValRec false c env fuel lps ty vali vals veq = some v) :
    v.isPure = true ∧ v.loose = 0 ∧ v.allParamsIn lps = true ∧ HasTypeC env [] v ty := by
  unfold checkValRec at h
  cases hg : getEx false c lps vali with
  | none => rw [hg] at h; cases h
  | some vv => cases hs : checkStep false c env lps fuel [] vals with
    | none => rw [hg, hs] at h; cases h
    | some pv => cases hq : checkEq false c env lps fuel [] veq with
      | none => rw [hg, hs, hq] at h; cases h
      | some pq =>
        rcases pv with ⟨v1, T'⟩; rcases pq with ⟨q1, q2⟩
        rw [hg, hs, hq] at h; dsimp only at h
        by_cases hc : vv.loose = 0 ∧ vv = v1 ∧ T' = q1 ∧ q2 = ty
        · rcases hc with ⟨hl, rfl, rfl, rfl⟩
          simp only [hl, decide_true, Bool.and_self, ↓reduceIte] at h; cases h
          have hp := getEx_pure hg
          exact ⟨hp.1, hl, hp.2, .conv (checkStep_sound c env lps fuel [] vals _ _ hs)
            (checkEq_sound c env lps fuel [] veq _ _ hq)⟩
        · split at h
          · rename_i ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact False.elim (hc ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩)
          · cases h

theorem checkDecl_sound (c : Cert) (env : CEnv) (fuel : Nat) (st st' : CertStats)
    (r : DeclRec) (nm : Nat) (d : EnvDecl)
    (h : checkDecl false c env fuel st r = some (nm, d, st')) :
    env nm = none ∧ ValidPureDecl env d := by
  unfold checkDecl at h
  cases r with
  | ax nm0 tyi tys lps =>
    by_cases hk : (nm0 < c.nmCount && noDupNat lps && (env nm0).isNone) = true
    · simp only [hk, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨ty, ht, hpair⟩; cases hpair
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
      have ⟨hp, hl, hpa, hty⟩ := checkTypeRec_sound _ _ _ _ _ _ _ _ ht
      exact ⟨hk.2, rfl, noDupNat_sound lps hk.1.2, hp, hl, hpa, hty, fun _ hv => nomatch hv⟩
    · simp [hk] at h
  | df nm0 tyi vali tys vals veq safe lps =>
    by_cases hk : (nm0 < c.nmCount && noDupNat lps && (env nm0).isNone) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec false c env fuel lps tyi tys false with
      | none => rw [ht] at h; cases h
      | some ty =>
        rw [ht] at h; dsimp only at h
        cases hv : checkValRec false c env fuel lps ty vali vals veq with
        | none => rw [hv] at h; cases h
        | some v =>
          rw [hv] at h; cases h
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
          have ⟨hp, hl, hpa, hty⟩ := checkTypeRec_sound _ _ _ _ _ _ _ _ ht
          have hvs := checkValRec_sound _ _ _ _ _ _ _ _ _ hv
          refine ⟨hk.2, rfl, noDupNat_sound lps hk.1.2, hp, hl, hpa, hty, fun _ hve => ?_⟩
          cases safe <;> simp at hve; subst hve; exact hvs
    · simp [hk] at h
  | th nm0 tyi vali tys vals veq lps =>
    by_cases hk : (nm0 < c.nmCount && noDupNat lps && (env nm0).isNone) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec false c env fuel lps tyi tys true with
      | none => rw [ht] at h; cases h
      | some ty =>
        rw [ht] at h; dsimp only at h
        cases hv : checkValRec false c env fuel lps ty vali vals veq with
        | none => rw [hv] at h; cases h
        | some v =>
          rw [hv] at h; cases h
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
          have ⟨hp, hl, hpa, hty⟩ := checkTypeRec_sound _ _ _ _ _ _ _ _ ht
          exact ⟨hk.2, rfl, noDupNat_sound lps hk.1.2, hp, hl, hpa, hty, fun _ hv => nomatch hv⟩
    · simp [hk] at h
  | op nm0 tyi vali tys vals veq lps =>
    by_cases hk : (nm0 < c.nmCount && noDupNat lps && (env nm0).isNone) = true
    · simp only [hk, ↓reduceIte] at h
      cases ht : checkTypeRec false c env fuel lps tyi tys false with
      | none => rw [ht] at h; cases h
      | some ty =>
        rw [ht] at h; dsimp only at h
        cases hv : checkValRec false c env fuel lps ty vali vals veq with
        | none => rw [hv] at h; cases h
        | some v =>
          rw [hv] at h; cases h
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
          have ⟨hp, hl, hpa, hty⟩ := checkTypeRec_sound _ _ _ _ _ _ _ _ ht
          exact ⟨hk.2, rfl, noDupNat_sound lps hk.1.2, hp, hl, hpa, hty, fun _ hv => nomatch hv⟩
    · simp [hk] at h
  | pr _ _ _ _ => simp at h

theorem checkDecls_sound (c : Cert) (fuel : Nat) :
    ∀ rs env st out st', checkDecls false c fuel env st rs = some (out, st') →
      ValidPureEnv env out ∧ out.length = rs.length
  | [], _, _, _, _, h => by cases h; exact ⟨.nil, rfl⟩
  | r :: rs, env, st, out, st', h => by
    unfold checkDecls at h
    cases hd : checkDecl false c env fuel st r with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨nm, d, st1⟩; rw [hd] at h; dsimp only at h
      cases hr : checkDecls false c fuel (extendEnv env nm d) st1 rs with
      | none => rw [hr] at h; cases h
      | some q =>
        rcases q with ⟨rest, st2⟩; rw [hr] at h; cases h
        have ⟨hnone, hvd⟩ := checkDecl_sound c env fuel _ _ r _ _ hd
        have ⟨hve, hlen⟩ := checkDecls_sound c fuel rs _ _ _ _ hr
        exact ⟨.cons hnone hvd hve, by simp [hlen]⟩

theorem checkCert_sound (ap : Bool) (c : Cert) (hok : checkCert ap c = true) :
    ap = false → ∃ out, ValidPureEnv (fun _ => none) out ∧ out.length = c.decls.size := by
  intro hap; rw [hap] at hok
  unfold checkCert checkCertStats at hok
  dsimp only at hok
  rw [Bool.not_false, ite_eq_left rfl] at hok
  split at hok
  · cases hok
  · cases hcd : checkDecls false c (c.steps.size + c.eqs.size + 1) (fun _ => none)
      { primSteps := c.steps.foldl (fun n s => if isPrimStep s then n + 1 else n) 0,
        primEqs := c.eqs.foldl (fun n q => if isPrimEq q then n + 1 else n) 0 }
      c.decls.toList with
    | none => rw [hcd] at hok; cases hok
    | some pair =>
      have ⟨hve, hlen⟩ := checkDecls_sound c _ c.decls.toList _ _ pair.1 pair.2 hcd
      exact ⟨pair.1, hve, by simpa using hlen⟩

end LambKernelV2.Cert
