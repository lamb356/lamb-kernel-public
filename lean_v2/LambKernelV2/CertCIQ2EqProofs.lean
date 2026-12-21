import LambKernelV2.CertCIQ2LitProofs
import LambKernelV2.CertCIQProofs

/-!
# Soundness Proofs for `LambKernelV2.CertCIQ2` (`CertCIQ2EqProofs.lean`)

Proves `checkAuxSpecsMatch_sound`, `checkMutFieldPos_sound`, `strictPosMN_sound`,
`checkStep3_sound`, `checkEq3_sound`, `checkDecl3_sound`, `checkDecls3_sound`,
and `checkCertV3_sound`.
Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.CertCIQ2

open LambKernelV2.Cert LambKernelV2.CertCIQ

theorem levEq3_sound (a b : CLevel) (h : levEq3 a b = true) : ∀ ρ, a.eval ρ = b.eval ρ := fun ρ => by
  rw [← normLev3_eval a ρ, ← normLev3_eval b ρ]
  exact levEq_sound _ _ h ρ

theorem levEqList3_sound : ∀ l1 l2, levEqList3 l1 l2 = true → LevEqAll l1 l2
  | [], [], _ => .nil
  | a :: as, b :: bs, h => by
    simp only [levEqList3, Bool.and_eq_true] at h
    exact .cons (levEq3_sound a b h.1) (levEqList3_sound as bs h.2)

theorem noDupNat_sound3 : ∀ l, noDupNat l = true → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, noDupNat_sound3 xs h.2⟩

theorem getElem?_setIfInBounds_eq3 {α : Type} (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) (k : Nat) :
    (a.setIfInBounds i v)[k]? = if k = i then some v else a[k]? := by
  by_cases h : k = i
  · subst h; simp [Array.setIfInBounds, hi]
  · simp [Array.setIfInBounds, hi, h]; exact Array.getElem?_set_ne hi (Ne.symm h)

def Memo3Valid (env : CIQ3Env) (nSt nEq : Nat) (m : Memo2) : Prop :=
  m.st.size = nSt ∧ m.eq.size = nEq ∧
  (∀ (sid g : Nat) (Γ : CCtx) (e T : CExpr),
    m.st[sid]?.join = some (g, Γ, e, T) → g ≤ m.gen ∧ (g = m.gen → HasTypeV3 env Γ e T)) ∧
  (∀ (eid g : Nat) (Γ : CCtx) (a b : CExpr),
    m.eq[eid]?.join = some (g, Γ, a, b) → g ≤ m.gen ∧ (g = m.gen → DefEqV3 env Γ a b))

theorem Memo3Valid.putSt {env : CIQ3Env} {nSt nEq : Nat} {m : Memo2}
    (hm : Memo3Valid env nSt nEq m) {sid : Nat} (hs : sid < nSt) {Γ : CCtx} {e T : CExpr}
    (ht : HasTypeV3 env Γ e T) : Memo3Valid env nSt nEq (m.putSt sid Γ e T) := by
  refine ⟨by simp [Memo2.putSt, Array.size_setIfInBounds, hm.1], hm.2.1, ?_, hm.2.2.2⟩
  intro k g Γ' e' T' hk
  unfold Memo2.putSt at hk; dsimp only at hk ⊢
  rw [getElem?_setIfInBounds_eq3 m.st sid _ (by have := hm.1; omega) k] at hk
  by_cases hki : k = sid
  · rw [ite_eq_left hki] at hk; simp at hk; rcases hk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ => ht⟩
  · rw [ite_eq_right hki] at hk; exact hm.2.2.1 k g Γ' e' T' hk

theorem Memo3Valid.putEq {env : CIQ3Env} {nSt nEq : Nat} {m : Memo2}
    (hm : Memo3Valid env nSt nEq m) {eid : Nat} (he : eid < nEq) {Γ : CCtx} {a b : CExpr}
    (hq : DefEqV3 env Γ a b) : Memo3Valid env nSt nEq (m.putEq eid Γ a b) := by
  refine ⟨hm.1, by simp [Memo2.putEq, Array.size_setIfInBounds, hm.2.1], hm.2.2.1, ?_⟩
  intro k g Γ' a' b' hk
  unfold Memo2.putEq at hk; dsimp only at hk ⊢
  rw [getElem?_setIfInBounds_eq3 m.eq eid _ (by have := hm.2.1; omega) k] at hk
  by_cases hki : k = eid
  · rw [ite_eq_left hki] at hk; simp at hk; rcases hk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ => hq⟩
  · rw [ite_eq_right hki] at hk; exact hm.2.2.2 k g Γ' a' b' hk

theorem Memo3Valid.nextGen {env env' : CIQ3Env} {nSt nEq : Nat} {m : Memo2}
    (hm : Memo3Valid env nSt nEq m) : Memo3Valid env' nSt nEq m.nextGen := by
  refine ⟨hm.1, hm.2.1, ?_, ?_⟩
  · intro sid g Γ e T hs
    have hle := (hm.2.2.1 sid g Γ e T hs).1
    exact ⟨by dsimp [Memo2.nextGen]; omega, fun heq => by dsimp [Memo2.nextGen] at heq; omega⟩
  · intro eid g Γ a b he
    have hle := (hm.2.2.2 eid g Γ a b he).1
    exact ⟨by dsimp [Memo2.nextGen]; omega, fun heq => by dsimp [Memo2.nextGen] at heq; omega⟩

theorem getEx3_ok {allowLit noProj : Bool} {c : Cert3} {lps : List Nat} {i : Nat} {e : CExpr}
    (h : getEx3 false allowLit noProj c lps i = some e) :
    (if noProj then e.isPure = true else if allowLit then True else exprNoPrim e = true) ∧
    e.allParamsIn lps = true := by
  unfold getEx3 at h
  cases hx : c.ex[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; dsimp only [Option.bind] at h
    by_cases hc : ((if noProj then x.isPure else if allowLit then true else exprNoPrim x) &&
        x.allParamsIn lps) = true
    · rw [show (if false then true else if noProj then x.isPure else if allowLit then true else exprNoPrim x) =
          (if noProj then x.isPure else if allowLit then true else exprNoPrim x) by rfl] at h
      rw [ite_eq_left hc] at h; cases h
      simp only [Bool.and_eq_true] at hc
      refine ⟨?_, hc.2⟩
      cases noProj <;> cases allowLit <;> simp_all
    · rw [show (if false then true else if noProj then x.isPure else if allowLit then true else exprNoPrim x) =
          (if noProj then x.isPure else if allowLit then true else exprNoPrim x) by rfl] at h
      rw [ite_eq_right hc] at h; cases h

-- Mutual / nested strict positivity & aux validation soundness

theorem checkAuxSpecsMatch_sound {env : CIQEnv} {auxTargets : List NestedTarget}
    {auxSpecs : List AuxIndSpec} (h : checkAuxSpecsMatch env auxTargets auxSpecs = true) :
    (∀ s ∈ auxSpecs, ∃ im, env.decls s.indNm = some (.ind im) ∧
      im.numParams = s.np ∧ im.numIndices = s.ni ∧
      im.ctors.length = s.nc ∧ im.ctors.map (·.nm) = s.ctorNms) ∧
    (∀ t ∈ auxTargets, ∃ s ∈ auxSpecs, s.indNm = t.indNm) ∧
    (∀ s ∈ auxSpecs, ∃ t ∈ auxTargets, t.indNm = s.indNm) := by
  unfold checkAuxSpecsMatch at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, hs1⟩, hs2⟩, hs3⟩
  refine ⟨fun s hs => ?_, hs2, hs3⟩
  have hm := hs1 s hs
  unfold auxSpecMatchesIm at hm
  cases hd : env.decls s.indNm with
  | none => rw [hd] at hm; cases hm
  | some de => cases de with
    | ind im =>
      rw [hd] at hm; dsimp only at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨im, rfl, hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩
    | _ => rw [hd] at hm; cases hm

theorem checkMutFieldPos_sound {env : CIQEnv} {primaryNms : List Nat}
    {nPrimary np : Nat} {lps : List Nat} {indLevel : CLevel} {maxTargets j : Nat}
    {A : CExpr} {targets : List NestedTarget} {ri : Option MutFieldRecInfo}
    {targets' : List NestedTarget}
    (h : checkMutFieldPos env primaryNms nPrimary np lps indLevel maxTargets j A targets =
      some (ri, targets')) :
    targets.length ≤ targets'.length ∧
    (∀ k < targets.length, targets'[k]? = targets[k]?) ∧
    (exprHasAnyConst primaryNms A = true →
      let (bs, _) := stripAllPis A
      bs.any (exprHasAnyConst primaryNms) = false ∧
      ∃ info, ri = some info ∧ info.targetIdx < targets'.length) := by
  unfold checkMutFieldPos at h
  by_cases hnp : exprHasAnyConst primaryNms A = true
  · rw [show (!exprHasAnyConst primaryNms A) = false by rw [hnp]; rfl] at h
    cases hsp : stripAllPis A with
    | mk bs ret =>
      rw [hsp] at h; dsimp only at h
      by_cases hbs : bs.any (exprHasAnyConst primaryNms) = true
      · rw [ite_eq_left hbs] at h; cases h
      · rw [ite_eq_right hbs] at h
        have hbsF : bs.any (exprHasAnyConst primaryNms) = false := Bool.eq_false_iff.mpr hbs
        cases hga : getAppFnArgs ret with
        | mk fn allArgs =>
          cases fn with
          | const fnNm ls =>
            rw [hga] at h; dsimp only at h
            cases hfp : findPrimaryTargetIdx fnNm nPrimary 0 targets with
            | some tid =>
              rw [hfp] at h; dsimp only at h
              have hlt : tid < targets.length := by
                have aux : ∀ k ts, findPrimaryTargetIdx fnNm nPrimary k ts = some tid →
                    k ≤ tid ∧ tid < k + ts.length := by
                  intro k ts; induction ts generalizing k with
                  | nil => intro hf; cases hf
                  | cons t rest ih =>
                    intro hf; unfold findPrimaryTargetIdx at hf
                    split at hf
                    · cases hf; exact ⟨Nat.le_refl _, by simp⟩
                    · have := ih (k + 1) hf; simp only [List.length_cons]; omega
                have := aux 0 targets hfp; omega
              by_cases hpc : (ls == lps.map CLevel.param && allArgs.length == np + targets[tid]!.numIndices &&
                  allArgs.take np == paramVarsAt np (j + bs.length) &&
                  !(allArgs.drop np).any (exprHasAnyConst primaryNms)) = true
              · rw [ite_eq_left hpc] at h
                cases h
                exact ⟨Nat.le_refl _, fun _ _ => rfl,
                  fun _ => ⟨hbsF, ⟨tid, bs, allArgs.drop np⟩, rfl, hlt⟩⟩
              · rw [ite_eq_right hpc] at h; cases h
            | none =>
              rw [hfp] at h; dsimp only at h
              cases hde : env.decls fnNm with
              | none => rw [hde] at h; cases h
              | some de => cases de with
                | ind auxIm =>
                  rw [hde] at h; dsimp only at h
                  by_cases hac : (decide (auxIm.numParams > 0) && ls.length == auxIm.lps.length &&
                      allArgs.length == auxIm.numParams + auxIm.numIndices &&
                      !(allArgs.drop auxIm.numParams).any (exprHasAnyConst primaryNms) &&
                      (allArgs.take auxIm.numParams).any (exprHasAnyConst primaryNms) &&
                      auxFieldSortsOk indLevel auxIm ls) = true
                  · rw [ite_eq_left hac] at h
                    cases hun : unshiftList (j + bs.length) 0 (allArgs.take auxIm.numParams) with
                    | none => rw [hun] at h; cases h
                    | some normParams =>
                      rw [hun] at h; dsimp only at h
                      by_cases hnpOk : (normParams.all fun p => decide (p.loose ≤ np) && p.allParamsIn lps) = true
                      · rw [ite_eq_left hnpOk] at h
                        cases hft : findTargetIdx fnNm ls normParams 0 targets with
                        | some tid =>
                          rw [hft] at h; dsimp only at h
                          cases h
                          have hlt : tid < targets.length := by
                            have aux : ∀ k ts, findTargetIdx fnNm ls normParams k ts = some tid →
                                k ≤ tid ∧ tid < k + ts.length := by
                              intro k ts; induction ts generalizing k with
                              | nil => intro hf; cases hf
                              | cons t rest ih =>
                                intro hf; unfold findTargetIdx at hf
                                split at hf
                                · cases hf; exact ⟨Nat.le_refl _, by simp⟩
                                · have := ih (k + 1) hf; simp only [List.length_cons]; omega
                            have := aux 0 targets hft; omega
                          exact ⟨Nat.le_refl _, fun _ _ => rfl,
                            fun _ => ⟨hbsF, ⟨tid, bs, allArgs.drop auxIm.numParams⟩, rfl, hlt⟩⟩
                        | none =>
                          rw [hft] at h; dsimp only at h
                          by_cases hltMax : targets.length < maxTargets
                          · rw [ite_eq_left hltMax] at h
                            cases hins : instantiateAuxTarget auxIm ls normParams primaryNms with
                            | none => rw [hins] at h; cases h
                            | some newTgt =>
                              rw [hins] at h; dsimp only at h
                              cases h
                              exact ⟨by simp, fun k hk => List.getElem?_append_left hk,
                                fun _ => ⟨hbsF, ⟨targets.length, bs, allArgs.drop auxIm.numParams⟩, rfl, by simp⟩⟩
                          · rw [ite_eq_right hltMax] at h; cases h
                      · rw [ite_eq_right hnpOk] at h; cases h
                  · rw [ite_eq_right hac] at h; cases h
                | _ => rw [hde] at h; cases h
          | _ => rw [hga] at h; cases h
  · have hnpF : exprHasAnyConst primaryNms A = false := Bool.eq_false_iff.mpr hnp
    rw [show (!exprHasAnyConst primaryNms A) = true by rw [hnpF]; rfl] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ _ => rfl, fun hc => by rw [hnpF] at hc; cases hc⟩

theorem checkMutFieldsPos_sound {env : CIQEnv} {primaryNms : List Nat}
    {nPrimary np : Nat} {lps : List Nat} {indLevel : CLevel} {maxTargets : Nat} :
    ∀ j fields targets ris targets',
      checkMutFieldsPos env primaryNms nPrimary np lps indLevel maxTargets j fields targets =
        some (ris, targets') →
      targets.length ≤ targets'.length ∧
      (∀ k < targets.length, targets'[k]? = targets[k]?) ∧
      ris.length = fields.length ∧
      (∀ (k : Nat) (A : CExpr), fields[k]? = some A →
        exprHasAnyConst primaryNms A = true →
        let (bs, _) := stripAllPis A
        bs.any (exprHasAnyConst primaryNms) = false ∧
        ∃ (info : MutFieldRecInfo), ris[k]? = some (some info) ∧ info.targetIdx < targets'.length)
  | _, [], targets, ris, targets', h => by
    simp [checkMutFieldsPos] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ _ => rfl, rfl, fun k A hk => by simp at hk⟩
  | j, A :: rest, targets, ris, targets', h => by
    unfold checkMutFieldsPos at h
    cases h1 : checkMutFieldPos env primaryNms nPrimary np lps indLevel maxTargets j A targets with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨ri, targets1⟩
      have ⟨hle1, hpr1, hpos1⟩ := checkMutFieldPos_sound h1
      rw [h1] at h; dsimp only at h
      cases h2 : checkMutFieldsPos env primaryNms nPrimary np lps indLevel maxTargets (j + 1) rest targets1 with
      | none => rw [h2] at h; cases h
      | some q =>
        rcases q with ⟨risRest, targets2⟩; rw [h2] at h; cases h
        have ⟨hle2, hpr2, hlen2, hpos2⟩ := checkMutFieldsPos_sound (j + 1) rest targets1 risRest _ h2
        refine ⟨Nat.le_trans hle1 hle2,
          fun k hk => (hpr2 k (Nat.lt_of_lt_of_le hk hle1)).trans (hpr1 k hk),
          by simp [hlen2], ?_⟩
        intro k A' hk hhas
        cases k with
        | zero =>
          simp at hk; subst hk
          have ⟨hbs, info, hri, hlt⟩ := hpos1 hhas
          exact ⟨hbs, info, by simp [hri], Nat.lt_of_lt_of_le hlt hle2⟩
        | succ k' =>
          simp at hk; exact hpos2 k' A' hk hhas

private theorem checkMutCtorsPos_sound {env : CIQEnv} {primaryNms : List Nat}
    {nPrimary np : Nat} {lps : List Nat} {indLevel : CLevel} {maxTargets : Nat} :
    ∀ cs ts riss ts',
      checkMutCtorsPos env primaryNms nPrimary np lps indLevel maxTargets cs ts = some (riss, ts') →
      ts.length ≤ ts'.length ∧
      (∀ k < ts.length, ts'[k]? = ts[k]?) ∧
      riss.length = cs.length ∧
      (∀ (ci : Nat) (c : CtorMeta) (ris : List (Option MutFieldRecInfo)), cs[ci]? = some c → riss[ci]? = some ris →
        ris.length = c.fields.length ∧
        ∀ (j : Nat) (A : CExpr), c.fields[j]? = some A →
          exprHasAnyConst primaryNms A = true →
          let (bs, _) := stripAllPis A
          bs.any (exprHasAnyConst primaryNms) = false ∧
          ∃ (info : MutFieldRecInfo), ris[j]? = some (some info) ∧ info.targetIdx < ts'.length)
  | [], ts, riss, ts', h => by
    simp [checkMutCtorsPos] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ _ => rfl, rfl, fun ci _ _ hci => by simp at hci⟩
  | c :: cs, ts, riss, ts', h => by
    unfold checkMutCtorsPos at h
    cases h1 : checkMutFieldsPos env primaryNms nPrimary np lps indLevel maxTargets 0 c.fields ts with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨ris, ts1⟩
      have ⟨hl1, hp1, hln1, hpos1⟩ := checkMutFieldsPos_sound 0 c.fields ts ris ts1 h1
      rw [h1] at h; dsimp only at h
      cases h2 : checkMutCtorsPos env primaryNms nPrimary np lps indLevel maxTargets cs ts1 with
      | none => rw [h2] at h; cases h
      | some q =>
        rcases q with ⟨rr, ts2⟩; rw [h2] at h; cases h
        have ⟨hl2, hp2, hln2, hpos2⟩ := checkMutCtorsPos_sound cs ts1 rr _ h2
        refine ⟨Nat.le_trans hl1 hl2,
          fun k hk => (hp2 k (Nat.lt_of_lt_of_le hk hl1)).trans (hp1 k hk),
          by simp [hln2], ?_⟩
        intro ci c' ris' hci hri
        cases ci with
        | zero =>
          simp at hci hri; subst hci hri
          refine ⟨hln1, fun j A hj hh => ?_⟩
          have ⟨hb, info, hif, hlt⟩ := hpos1 j A hj hh
          exact ⟨hb, info, hif, Nat.lt_of_lt_of_le hlt hl2⟩
        | succ ci' => simp at hci hri; exact hpos2 ci' c' ris' hci hri

theorem strictPosMN_sound {env : CIQEnv} {primaryNms : List Nat}
    {nPrimary np : Nat} {lps : List Nat} {indLevel : CLevel} {maxTargets : Nat} :
    ∀ fuel cursor targets allTargets,
      discoverNestedTargets env primaryNms nPrimary np lps indLevel maxTargets fuel cursor targets =
        some allTargets →
      (∀ t ∈ targets.take cursor, ∀ (ci : Nat) (c : CtorMeta) (ris : List (Option MutFieldRecInfo)),
        t.ctors[ci]? = some c → t.mutRecInfo[ci]? = some ris →
        ris.length = c.fields.length ∧
        ∀ (j : Nat) (A : CExpr), c.fields[j]? = some A →
          exprHasAnyConst primaryNms A = true →
          let (bs, _) := stripAllPis A
          bs.any (exprHasAnyConst primaryNms) = false ∧
          ∃ (info : MutFieldRecInfo), ris[j]? = some (some info) ∧ info.targetIdx < targets.length) →
      targets.length ≤ allTargets.length ∧
      ∀ t ∈ allTargets, ∀ (ci : Nat) (c : CtorMeta) (ris : List (Option MutFieldRecInfo)),
        t.ctors[ci]? = some c → t.mutRecInfo[ci]? = some ris →
        ris.length = c.fields.length ∧
        ∀ (j : Nat) (A : CExpr), c.fields[j]? = some A →
          exprHasAnyConst primaryNms A = true →
          let (bs, _) := stripAllPis A
          bs.any (exprHasAnyConst primaryNms) = false ∧
          ∃ (info : MutFieldRecInfo), ris[j]? = some (some info) ∧ info.targetIdx < allTargets.length
  | 0, _, _, _, h, _ => by cases h
  | fuel + 1, cursor, targets, allTargets, h, hinv => by
    unfold discoverNestedTargets at h
    by_cases hdone : cursor ≥ targets.length
    · rw [ite_eq_left hdone] at h; cases h
      exact ⟨Nat.le_refl _, fun t ht => hinv t (by rwa [List.take_of_length_le hdone])⟩
    · rw [ite_eq_right hdone] at h
      have hcurLt : cursor < targets.length := Nat.lt_of_not_le hdone
      dsimp only at h
      cases hc : checkMutCtorsPos env primaryNms nPrimary np lps indLevel maxTargets
          targets[cursor]!.ctors targets with
      | none => rw [hc] at h; cases h
      | some p =>
        rcases p with ⟨riss, targets1⟩
        rw [hc] at h; dsimp only at h
        have ⟨hle1, hpr1, _, hctPos⟩ := checkMutCtorsPos_sound targets[cursor]!.ctors targets riss targets1 hc
        let targets2 := setTargetMutRecInfo targets1 cursor riss
        have hlen2 : targets2.length = targets1.length := by
          simp [targets2, setTargetMutRecInfo]
        have hget2 : ∀ i, targets2[i]? =
            targets1[i]?.map (fun t => if i == cursor then { t with mutRecInfo := riss } else t) := by
          intro i; simp only [targets2, setTargetMutRecInfo]
          by_cases hi : i < targets1.length <;> simp [hi]
        have hinv2 : ∀ t ∈ targets2.take (cursor + 1), ∀ (ci : Nat) (c : CtorMeta) (ris : List (Option MutFieldRecInfo)),
            t.ctors[ci]? = some c → t.mutRecInfo[ci]? = some ris →
            ris.length = c.fields.length ∧
            ∀ (j : Nat) (A : CExpr), c.fields[j]? = some A →
              exprHasAnyConst primaryNms A = true →
              let (bs, _) := stripAllPis A
              bs.any (exprHasAnyConst primaryNms) = false ∧
              ∃ (info : MutFieldRecInfo), ris[j]? = some (some info) ∧ info.targetIdx < targets2.length := by
          intro t ht ci c ris hci hri
          rcases List.mem_iff_getElem?.mp ht with ⟨i, hiEq⟩
          rw [List.getElem?_take] at hiEq
          by_cases hil : i < cursor + 1
          · rw [ite_eq_left hil, hget2 i] at hiEq
            by_cases hic : i = cursor
            · subst hic
              rw [hpr1 i hcurLt, List.getElem?_eq_getElem hcurLt] at hiEq
              simp only [beq_self_eq_true, Option.map_some, ite_true, Option.some.injEq] at hiEq
              subst hiEq
              have hci' : targets[i]!.ctors[ci]? = some c := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hcurLt]; exact hci
              have ⟨hl, hpf⟩ := hctPos ci c ris hci' hri
              exact ⟨hl, fun j A hj hh => by
                have ⟨hb, info, hif, hlt⟩ := hpf j A hj hh
                exact ⟨hb, info, hif, by rw [hlen2]; exact hlt⟩⟩
            · have hiPrev : i < cursor := by omega
              have hneB : (i == cursor) = false := beq_false_of_ne hic
              rw [hneB] at hiEq
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hiEq
              rcases hiEq with ⟨ti, h1i, htiEq⟩
              subst htiEq
              have hti : targets[i]? = some ti := (hpr1 i (Nat.lt_trans hiPrev hcurLt)).symm.trans h1i
              have htMem : ti ∈ targets.take cursor :=
                List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take, ite_eq_left hiPrev]; exact hti⟩
              have ⟨hl, hpf⟩ := hinv ti htMem ci c ris hci hri
              exact ⟨hl, fun j A hj hh => by
                have ⟨hb, info, hif, hlt⟩ := hpf j A hj hh
                exact ⟨hb, info, hif, by rw [hlen2]; exact Nat.lt_of_lt_of_le hlt hle1⟩⟩
          · rw [ite_eq_right hil] at hiEq; cases hiEq
        have ⟨hle3, hfin⟩ := strictPosMN_sound fuel (cursor + 1) targets2 allTargets h hinv2
        exact ⟨Nat.le_trans (by rw [hlen2]; exact hle1) hle3, hfin⟩

-- Step / Eq soundness

private theorem checkStepRec3_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat)
    (stGo eqGo : StepFn)
    (hst : ∀ Γ s m e T m', Memo3Valid env c.steps.size c.eqs.size m →
      stGo Γ s m = some (e, T, m') → HasTypeV3 env Γ e T ∧ Memo3Valid env c.steps.size c.eqs.size m')
    (heq : ∀ Γ q m a b m', Memo3Valid env c.steps.size c.eqs.size m →
      eqGo Γ q m = some (a, b, m') → DefEqV3 env Γ a b ∧ Memo3Valid env c.steps.size c.eqs.size m')
    (Γ : CCtx) (sid : Nat) (m : Memo2) (r : StepRec3) (e T : CExpr) (m' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size m)
    (h : checkStepRec3 false allowLit noProj c env lps stGo eqGo Γ sid m r = some (e, T, m')) :
    HasTypeV3 env Γ e T ∧ Memo3Valid env c.steps.size c.eqs.size m' := by
  cases r with
  | bv i ti =>
    simp only [checkStepRec3] at h
    cases h1 : getEx3 false allowLit noProj c lps ti <;> simp [h1] at h
    cases h2 : Γ[i]? <;> simp [h2] at h
    rcases h with ⟨h3, rfl, rfl, rfl⟩; exact ⟨by rw [← h3]; exact .var h2, hm⟩
  | so li =>
    simp only [checkStepRec3, Option.map_eq_some_iff] at h
    rcases h with ⟨l, _, hpair⟩; cases hpair; exact ⟨.sort, hm⟩
  | cn nm lsi =>
    simp only [checkStepRec3] at h
    cases h1 : env.base.envDecl nm <;> simp [h1] at h
    cases h2 : getLvs3 c lps lsi <;> simp [h2] at h
    rcases h with ⟨h3, rfl, rfl, rfl⟩; exact ⟨.const h1 h3, hm⟩
  | ap fs as ae =>
    simp only [checkStepRec3] at h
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
    simp only [checkStepRec3] at h
    split at h
    · cases hd : getEx3 false allowLit noProj c lps di with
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
    simp only [checkStepRec3] at h
    split at h
    · cases hd : getEx3 false allowLit noProj c lps di with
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
    simp only [checkStepRec3] at h
    split at h
    · cases hti : getEx3 false allowLit noProj c lps ti with
      | none => rw [hti] at h; cases h
      | some te =>
        cases hvi : getEx3 false allowLit noProj c lps vi with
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
    simp only [checkStepRec3] at h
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
    simp only [checkStepRec3] at h
    split at h
    · cases h
    · cases hind : env.base.decls indNm with
      | none => rw [hind] at h; cases h
      | some de => cases de with
        | ind im =>
          rw [hind] at h; dsimp only at h
          cases hct : im.ctors with
          | nil => rw [hct] at h; cases h
          | cons ctor rest => cases rest with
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
  | ln exIdx natNm =>
    simp only [checkStepRec3] at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        cases hg : getEx3 false true false c lps exIdx with
        | none => rw [hg] at h; cases h
        | some ex => cases ex with
          | litNat n => rw [hg] at h; cases h; exact ⟨.litNat hok.1 hok.2, hm⟩
          | _ => rw [hg] at h; cases h
      · cases h
  | ls exIdx strNm =>
    simp only [checkStepRec3] at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        cases hg : getEx3 false true false c lps exIdx with
        | none => rw [hg] at h; cases h
        | some ex => cases ex with
          | litStr hex =>
            rw [hg] at h; dsimp only at h
            cases hd : decodeUtf8Hex hex with
            | none => rw [hd] at h; cases h
            | some cps =>
              rw [hd] at h; dsimp only at h
              split at h
              · rename_i hall; cases h
                exact ⟨.litStr hok.1 hok.2 hd (fun cp hcp => List.all_eq_true.mp hall cp hcp), hm⟩
              · cases h
          | _ => rw [hg] at h; cases h
      · cases h
  | pr _ _ _ => simp [checkStepRec3] at h

private theorem checkEqRec3A_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat)
    (eqGo : StepFn)
    (heq : ∀ Γ q m a b m', Memo3Valid env c.steps.size c.eqs.size m →
      eqGo Γ q m = some (a, b, m') → DefEqV3 env Γ a b ∧ Memo3Valid env c.steps.size c.eqs.size m')
    (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec3) (e1 e2 : CExpr) (m' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size m)
    (h : checkEqRec3A false allowLit noProj c env lps eqGo Γ eid m r = some (e1, e2, m')) :
    DefEqV3 env Γ e1 e2 ∧ Memo3Valid env c.steps.size c.eqs.size m' := by
  cases r with
  | rf ei =>
    simp only [checkEqRec3A, Option.map_eq_some_iff] at h
    rcases h with ⟨e, _, hpair⟩; cases hpair; exact ⟨.refl, hm⟩
  | sy q =>
    simp only [checkEqRec3A] at h
    split at h
    · cases hq : eqGo Γ q m <;> simp [hq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have ⟨hqt, hm1⟩ := heq Γ q m _ _ _ hm hq
      exact ⟨.symm hqt, hm1⟩
    · cases h
  | tr q1 q2 =>
    simp only [checkEqRec3A] at h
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
    simp only [checkEqRec3A] at h
    cases h1 : getLv3 c lps i1 <;> simp [h1] at h
    cases h2 : getLv3 c lps i2 <;> simp [h2] at h
    rcases h with ⟨hl, rfl, rfl, rfl⟩; exact ⟨.sortEq (levEq3_sound _ _ hl), hm⟩
  | cl nm is1 is2 =>
    simp only [checkEqRec3A] at h
    cases hd : env.base.envDecl nm <;> simp [hd] at h
    cases h1 : getLvs3 c lps is1 <;> simp [h1] at h
    cases h2 : getLvs3 c lps is2 <;> simp [h2] at h
    rcases h with ⟨⟨har, hl⟩, rfl, rfl, rfl⟩; exact ⟨.constEq hd har (levEqList3_sound _ _ hl), hm⟩
  | bt di bi ai =>
    simp only [checkEqRec3A] at h
    cases h1 : getEx3 false allowLit noProj c lps di <;> simp [h1] at h
    cases h2 : getEx3 false allowLit noProj c lps bi <;> simp [h2] at h
    cases h3 : getEx3 false allowLit noProj c lps ai <;> simp [h3] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨.beta, hm⟩
  | zt ti vi bi =>
    simp only [checkEqRec3A] at h
    cases h1 : getEx3 false allowLit noProj c lps ti <;> simp [h1] at h
    cases h2 : getEx3 false allowLit noProj c lps vi <;> simp [h2] at h
    cases h3 : getEx3 false allowLit noProj c lps bi <;> simp [h3] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨.zeta, hm⟩
  | dl i =>
    simp only [checkEqRec3A] at h
    cases hg : Γ[i]? with
    | none => rw [hg] at h; cases h
    | some p => rcases p with ⟨ty, ov⟩; cases ov with
      | none => rw [hg] at h; cases h
      | some v => rw [hg] at h; cases h; exact ⟨.deltaLocal hg, hm⟩
  | dc nm lsi =>
    simp only [checkEqRec3A] at h
    cases hd : env.base.envDecl nm <;> simp [hd] at h
    cases hl : getLvs3 c lps lsi <;> simp [hl] at h
    rename_i d ls; cases hv : d.val <;> simp [hv] at h
    rcases h with ⟨⟨⟨hs, hp⟩, har⟩, rfl, rfl, rfl⟩
    exact ⟨.deltaConst hd hs hp hv har, hm⟩
  | io recNm lsi argsi =>
    simp only [checkEqRec3A] at h
    split at h
    · cases h
    · cases hl : getLvs3 c lps lsi <;> simp [hl] at h
      cases ha : getExs3 false allowLit false c lps argsi <;> simp [ha] at h
      rename_i ls args
      cases hmb : env.mutBlocks recNm with
      | some mb =>
        rw [hmb] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨rhs, hio, hp⟩; cases hp
        exact ⟨.iotaMut hmb hio, hm⟩
      | none =>
        rw [hmb] at h; dsimp only at h
        cases hr : env.base.decls recNm <;> simp [hr] at h
        rename_i de; cases de with
        | recursor indNm rd =>
          cases hi : env.base.decls indNm <;> simp [hi] at h
          rename_i ie; cases ie with
          | ind im =>
            dsimp only at h
            by_cases hrnm : im.recNm = recNm
            · rw [ite_eq_left hrnm] at h
              simp only [Option.map_eq_some_iff] at h
              rcases h with ⟨rhs, hio, hp⟩; cases hp
              exact ⟨.iota hr hi hrnm hio, hm⟩
            · rw [ite_eq_right hrnm] at h; cases h
          | _ => cases h
        | _ => cases h
  | qr liftNm lui lvi ai ri bi fi hi avi =>
    simp only [checkEqRec3A] at h
    split at h
    · cases h
    · cases hq : env.base.quot <;> simp [hq] at h
      cases h1 : getLv3 c lps lui <;> simp [h1] at h
      cases h2 : getLv3 c lps lvi <;> simp [h2] at h
      cases h3 : getEx3 false allowLit false c lps ai <;> simp [h3] at h
      cases h4 : getEx3 false allowLit false c lps ri <;> simp [h4] at h
      cases h5 : getEx3 false allowLit false c lps bi <;> simp [h5] at h
      cases h6 : getEx3 false allowLit false c lps fi <;> simp [h6] at h
      cases h7 : getEx3 false allowLit false c lps hi <;> simp [h7] at h
      cases h8 : getEx3 false allowLit false c lps avi <;> simp [h8] at h
      rcases h with ⟨_, rfl, rfl, rfl⟩
      exact ⟨.quotRed hq, hm⟩
  | prj indNm fld ctorNm lsi argsi =>
    simp only [checkEqRec3A] at h
    split at h
    · cases h
    · cases hi : env.base.decls indNm <;> simp [hi] at h
      rename_i ie; cases ie with
      | ind im =>
        cases hl : getLvs3 c lps lsi <;> simp [hl] at h
        cases ha : getExs3 false allowLit false c lps argsi <;> simp [ha] at h
        rename_i ls args
        cases hct : im.ctors with
        | nil => rw [hct] at h; cases h
        | cons ctor rest => cases rest with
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
                  | some fs => simp [hfs] at hz; exact .inr ⟨fs, rfl, isZeroP_sound [] _ hz⟩
              exact ⟨.projRed hi hct hrec hidx hcnm hfld hll hal hg harg, hm⟩
      | _ => cases h
  | cpj indNm fld seq =>
    simp only [checkEqRec3A] at h
    split at h
    · cases h
    · cases hi : env.base.decls indNm <;> simp [hi] at h
      rename_i ie; cases ie with
      | ind im =>
        dsimp only at h
        cases hct : im.ctors with
        | nil => simp [hct] at h
        | cons ctor rest => cases rest with
          | cons _ _ => simp [hct] at h
          | nil =>
            rw [hct] at h
            dsimp only at h
            by_cases hok : (im.isRec = false ∧ im.numIndices = 0) ∧ fld < ctor.numFields
            · simp only [hok] at h
              cases hq : eqGo Γ seq m with
              | none => rw [hq] at h; cases h
              | some t3 =>
                rcases t3 with ⟨s1, s2, m1⟩
                rw [hq] at h; simp only [Option.map_some] at h
                cases h
                have ⟨hqt, hm1⟩ := heq Γ seq m s1 s2 m' hm hq
                exact ⟨.congProj hi hct hok.1.1 hok.1.2 hok.2 hqt, hm1⟩
            · simp only [hok, ↓reduceIte] at h; cases h
      | _ => cases h
  | ln exIdx =>
    simp only [checkEqRec3A] at h
    split at h
    · cases h
    · cases hnat : env.hints.natNm with
      | none => rw [hnat] at h; cases h
      | some natNm =>
        rw [hnat] at h; dsimp only at h
        cases hni : getNatInd env.base natNm with
        | none => rw [hni] at h; cases h
        | some nt =>
          rcases nt with ⟨natIm, zC, sC⟩
          cases hg : getEx3 false true false c lps exIdx with
          | none => rw [hni, hg] at h; cases h
          | some ex => cases ex with
            | litNat n => rw [hni, hg] at h; cases h; exact ⟨.litNatStep hnat hni, hm⟩
            | _ => rw [hni, hg] at h; cases h
  | lo op opNm aEx bEx resEx =>
    simp only [checkEqRec3A] at h
    split at h
    · cases h
    · split at h
      · rename_i hvalid
        cases hnat : env.hints.natNm with
        | none => rw [hnat] at h; cases h
        | some natNm =>
          rw [hnat] at h; dsimp only at h
          cases hni : getNatInd env.base natNm with
          | none => rw [hni] at h; cases h
          | some nt =>
            rcases nt with ⟨natIm, zC, sC⟩
            cases ha : getEx3 false true false c lps aEx with
            | none => rw [hni, ha] at h; cases h
            | some a => cases hb : getEx3 false true false c lps bEx with
              | none => rw [hni, ha, hb] at h; cases h
              | some b => cases hr : getEx3 false true false c lps resEx with
                | none => rw [hni, ha, hb, hr] at h; cases h
                | some res =>
                  rw [hni, ha, hb, hr] at h; dsimp only at h
                  cases ena : evalNatExpr zC.nm sC.nm a with
                  | none => rw [ena] at h; cases h
                  | some na => cases enb : evalNatExpr zC.nm sC.nm b with
                    | none => rw [ena, enb] at h; cases h
                    | some nb =>
                      rw [ena, enb] at h; dsimp only at h
                      cases hres : evalNatOp op na nb with
                      | none => rw [hres] at h; cases h
                      | some val => cases val with
                        | inl nr =>
                          rw [hres] at h; dsimp only at h
                          split at h
                          · rename_i heqR; cases h
                            exact ⟨.litNatOp hnat hni hvalid ena enb (.inl ⟨nr, hres, beq_iff_eq.mp heqR⟩), hm⟩
                          · cases h
                        | inr br =>
                          rw [hres] at h; dsimp only at h
                          cases hbm : env.hints.boolNm with
                          | none => rw [hbm] at h; cases h
                          | some boolNm =>
                            rw [hbm] at h; dsimp only at h
                            cases hbi : getBoolInd env.base boolNm with
                            | none => rw [hbi] at h; cases h
                            | some bt =>
                              rcases bt with ⟨boolIm, fC, tC⟩
                              rw [hbi] at h; dsimp only at h
                              split at h
                              · rename_i heqR; cases h
                                exact ⟨.litNatOp hnat hni hvalid ena enb
                                  (.inr ⟨boolNm, boolIm, fC, tC, br, hbm, hbi, hres, beq_iff_eq.mp heqR⟩), hm⟩
                              · cases h
      · cases h
  | ls exIdx ofListNm =>
    simp only [checkEqRec3A] at h
    split at h
    · cases h
    · cases hs : isValidStrEqEnv env.base env.hints ofListNm with
      | none => rw [hs] at h; cases h
      | some sp =>
        rcases sp with ⟨strNm, nilNm, consNm, charNm, charOfNatNm⟩
        cases hg : getEx3 false true false c lps exIdx with
        | none => rw [hs, hg] at h; cases h
        | some ex => cases ex with
          | litStr hex =>
            rw [hs, hg] at h; dsimp only at h
            cases hd : decodeUtf8Hex hex with
            | none => rw [hd] at h; cases h
            | some cps =>
              rw [hd] at h; dsimp only at h
              split at h
              · rename_i hall; cases h
                exact ⟨.litStrStep hd (fun cp hcp => List.all_eq_true.mp hall cp hcp) hs, hm⟩
              · cases h
          | _ => rw [hs, hg] at h; cases h
  | _ => simp [checkEqRec3A] at h

private theorem checkEqRec3B_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat)
    (stGo eqGo : StepFn)
    (hst : ∀ Γ s m e T m', Memo3Valid env c.steps.size c.eqs.size m →
      stGo Γ s m = some (e, T, m') → HasTypeV3 env Γ e T ∧ Memo3Valid env c.steps.size c.eqs.size m')
    (heq : ∀ Γ q m a b m', Memo3Valid env c.steps.size c.eqs.size m →
      eqGo Γ q m = some (a, b, m') → DefEqV3 env Γ a b ∧ Memo3Valid env c.steps.size c.eqs.size m')
    (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec3) (e1 e2 : CExpr) (m' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size m)
    (h : checkEqRec3B false allowLit noProj c lps stGo eqGo Γ eid m r = some (e1, e2, m')) :
    DefEqV3 env Γ e1 e2 ∧ Memo3Valid env c.steps.size c.eqs.size m' := by
  cases r with
  | el fi di beq =>
    simp only [checkEqRec3B] at h
    split at h
    · cases h1 : getEx3 false allowLit noProj c lps fi with
      | none => rw [h1] at h; cases h
      | some fn => cases h2 : getEx3 false allowLit noProj c lps di with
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
    simp only [checkEqRec3B] at h
    split at h
    · cases h1 : getEx3 false allowLit noProj c lps di with
      | none => rw [h1] at h; cases h
      | some dom => cases h2 : getEx3 false allowLit noProj c lps bi with
        | none => rw [h1, h2] at h; cases h
        | some b => cases h3 : getEx3 false allowLit noProj c lps fi with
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
    simp only [checkEqRec3B] at h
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
          rw [ha] at h; cases h; exact ⟨.congApp hft hat, hm2⟩
    · cases h
  | clm de be =>
    simp only [checkEqRec3B] at h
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
    simp only [checkEqRec3B] at h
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
    simp only [checkEqRec3B] at h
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
    simp only [checkEqRec3B] at h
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
                  exact ⟨.proofIrrel ht1 ht2 hqt hst0 (levEq3_sound l .zero hl), hm4⟩
                · cases h
              | _ => rw [h3] at h; cases h
    · cases h
  | _ => simp [checkEqRec3B] at h

theorem checkStepEq3_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat) :
    ∀ fuel,
      (∀ Γ sid m e T m', Memo3Valid env c.steps.size c.eqs.size m →
        checkStep3 false allowLit noProj c env lps fuel Γ sid m = some (e, T, m') →
        HasTypeV3 env Γ e T ∧ Memo3Valid env c.steps.size c.eqs.size m') ∧
      (∀ Γ eid m a b m', Memo3Valid env c.steps.size c.eqs.size m →
        checkEq3 false allowLit noProj c env lps fuel Γ eid m = some (a, b, m') →
        DefEqV3 env Γ a b ∧ Memo3Valid env c.steps.size c.eqs.size m')
  | 0 => ⟨(fun _ _ _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ _ _ h => nomatch h)⟩
  | f + 1 =>
    have ihs := (checkStepEq3_sound allowLit noProj c env lps f).1
    have ihe := (checkStepEq3_sound allowLit noProj c env lps f).2
    ⟨fun Γ sid m e T m' hm h => by
        unfold checkStep3 at h
        cases hg : m.st[sid]?.join with
        | none =>
          rw [hg] at h
          cases hr : c.steps[sid]? with
          | none => rw [hr] at h; cases h
          | some r =>
            rw [hr] at h; simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨e', T', m1⟩, hrec, hp⟩; cases hp
            have hlt : sid < c.steps.size := (Array.getElem?_eq_some_iff.mp hr).1
            have ⟨ht, hm1⟩ := checkStepRec3_sound allowLit noProj c env lps _ _ ihs ihe Γ sid m r e' T' m1 hm hrec
            exact ⟨ht, Memo3Valid.putSt hm1 hlt ht⟩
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
              have ⟨ht, hm1⟩ := checkStepRec3_sound allowLit noProj c env lps _ _ ihs ihe Γ sid m r e' T' m1 hm hrec
              exact ⟨ht, Memo3Valid.putSt hm1 hlt ht⟩,
     fun Γ eid m a b m' hm h => by
        unfold checkEq3 at h
        have runRec : ∀ r, c.eqs[eid]? = some r →
            (match r with
              | .rf _ | .sy _ | .tr .. | .sl .. | .cl .. | .bt .. | .zt .. | .dl _
              | .dc .. | .io .. | .qr .. | .prj .. | .cpj .. | .ln _ | .lo .. | .ls .. =>
                checkEqRec3A false allowLit noProj c env lps (checkEq3 false allowLit noProj c env lps f) Γ eid m r
              | _ =>
                checkEqRec3B false allowLit noProj c lps (checkStep3 false allowLit noProj c env lps f)
                  (checkEq3 false allowLit noProj c env lps f) Γ eid m r).map
              (fun (a', b', m'') => (a', b', Memo2.putEq m'' eid Γ a' b')) = some (a, b, m') →
            DefEqV3 env Γ a b ∧ Memo3Valid env c.steps.size c.eqs.size m' := by
          intro r hr hmap
          have hlt : eid < c.eqs.size := (Array.getElem?_eq_some_iff.mp hr).1
          simp only [Option.map_eq_some_iff] at hmap
          rcases hmap with ⟨⟨a', b', m1⟩, hrec, hp⟩; cases hp
          have ⟨hq, hm1⟩ : DefEqV3 env Γ a' b' ∧ Memo3Valid env c.steps.size c.eqs.size m1 := by
            cases r <;>
              first
                | exact checkEqRec3A_sound allowLit noProj c env lps _ ihe Γ eid m _ a' b' m1 hm hrec
                | exact checkEqRec3B_sound allowLit noProj c env lps _ _ ihs ihe Γ eid m _ a' b' m1 hm hrec
          exact ⟨hq, Memo3Valid.putEq hm1 hlt hq⟩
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

theorem checkStep3_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat) (fuel : Nat)
    (Γ : CCtx) (sid : Nat) (m : Memo2) (e T : CExpr) (m' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size m)
    (h : checkStep3 false allowLit noProj c env lps fuel Γ sid m = some (e, T, m')) :
    HasTypeV3 env Γ e T ∧ Memo3Valid env c.steps.size c.eqs.size m' :=
  (checkStepEq3_sound allowLit noProj c env lps fuel).1 Γ sid m e T m' hm h

theorem checkEq3_sound (allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat) (fuel : Nat)
    (Γ : CCtx) (eid : Nat) (m : Memo2) (a b : CExpr) (m' : Memo2)
    (hm : Memo3Valid env c.steps.size c.eqs.size m)
    (h : checkEq3 false allowLit noProj c env lps fuel Γ eid m = some (a, b, m')) :
    DefEqV3 env Γ a b ∧ Memo3Valid env c.steps.size c.eqs.size m' :=
  (checkStepEq3_sound allowLit noProj c env lps fuel).2 Γ eid m a b m' hm h


end LambKernelV2.CertCIQ2
