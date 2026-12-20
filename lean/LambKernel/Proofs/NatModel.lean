import LambKernel.Proofs.NatBlock
import LambKernel.Proofs.NatRec

/-! Model the two substitution-ordered equations of the generated Nat
recursor and instantiate the local extension obligation for this block. -/
namespace LambKernel.Proofs.NatModel
open LambKernel.Kernel LambKernel.Calculus
noncomputable section
variable (T : UniverseTowerBase)

def rho : ModelEnv T where
  constVal n us := if n == natName then T.natSet else
    if n == natZeroName then T.natVal 0 else
    if n == natSuccName then successor T else recursor T (us.headD 0)
  projVal _ _ _ := T.star

private theorem decl_cases {n d} (hl : env.lookup n = some d) :
    d = typeDecl ∨ d = zeroDecl ∨ d = succDecl ∨ d = recDecl := by
  have hd : d ∈ [typeDecl, zeroDecl, succDecl, recDecl] := List.mem_of_find?_eq_some hl
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hd

private theorem decls_ok {n d} (hl : env.lookup n = some d) (lv : KName → Nat)
    (us : List Nat) (hu : us.length = d.lparams.length) :
    T.Mem ((rho T).constVal n us)
      (evalExpr T (rho T) (bindLevelVal lv d.lparams us) [] d.ty) := by
  have hn : d.name = n :=
    eq_of_beq (List.find?_some (p := fun k : KDecl => k.name == n) hl)
  subst n
  rcases decl_cases hl with rfl | rfl | rfl | rfl
  · exact T.natSet_in_u1
  · exact T.natVal_mem 0
  · exact succ_mem T
  · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hu
    exact rec_mem T u

private theorem zero_eq (lv : KName → Nat) (vals vs : List T.V)
    (h : RuleArgsSat T (rho T) lv vals vs zeroRule.argTys) :
    evalExpr T (rho T) lv (vs ++ vals) zeroRule.lhs =
      evalExpr T (rho T) lv (vs ++ vals) zeroRule.rhs := by
  have len : vs.length = 3 := h.arity
  rcases vs with _ | ⟨m, _ | ⟨z, _ | ⟨s, _ | ⟨_, _⟩⟩⟩⟩ <;> try simp at len
  exact run_nat T (u := lv levelName) (m := m) (z := z) (s := s)
    (h.typed (m, motiveTy) (.head _))
    (h.typed (z, zeroTy) (.tail _ (.head _)))
    (h.typed (s, stepTy 0) (.tail _ (.tail _ (.head _)))) 0

private theorem succ_eq (lv : KName → Nat) (vals vs : List T.V)
    (h : RuleArgsSat T (rho T) lv vals vs succRule.argTys) :
    evalExpr T (rho T) lv (vs ++ vals) succRule.lhs =
      evalExpr T (rho T) lv (vs ++ vals) succRule.rhs := by
  have len : vs.length = 4 := h.arity
  rcases vs with _ | ⟨m, _ | ⟨z, _ | ⟨s, _ | ⟨x, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try simp at len
  exact run_succ T (u := lv levelName) (m := m) (z := z) (s := s) (x := x)
    (h.typed (m, motiveTy) (.head _))
    (h.typed (z, zeroTy) (.tail _ (.head _)))
    (h.typed (s, stepTy 0) (.tail _ (.tail _ (.head _))))
    (h.typed (x, N) (.tail _ (.tail _ (.tail _ (.head _)))))

private theorem no_unfold (n : KName) : env.lookupUnfoldable n = none := by
  unfold KEnv.lookupUnfoldable
  cases hl : env.lookup n with
  | none => rfl
  | some d => rcases decl_cases hl with rfl | rfl | rfl | rfl <;> rfl

/-- Subsets of the generated computation rules are modeled as well. -/
private theorem models {E : KEnv} (he : EnvExtends E env) (hd : E.decls = env.decls) :
    ModelsEnv T (rho T) E := by
  obtain ⟨ds, rs, ps, es, q⟩ := E
  dsimp only at hd
  subst ds
  have hr : ∀ r, r ∈ rs → r = zeroRule ∨ r = succRule := by
    intro r h
    have hh : r ∈ [zeroRule, succRule] := he.2.1 r h
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hh
  have hp : ∀ p, p ∈ ps → False := fun p h => List.not_mem_nil (he.2.2.1 p h)
  have hη : ∀ e, e ∈ es → False := fun e h => List.not_mem_nil (he.2.2.2.1 e h)
  refine {
    declsOk := fun _ _ h => decls_ok T h
    unfoldOk := fun n _ _ h => by cases (no_unfold n).symm.trans h
    recRulesOk := ?_
    projRulesOk := fun p h => (hp p h).elim
    projTypeOk := fun p h => (hp p h).elim
    etaRulesOk := fun e h => (hη e h).elim
    natOk := fun _ => ⟨rfl, rfl, succ_nat T⟩
    strOk := fun ⟨_, _, h⟩ => by cases h
    eqOk := fun ⟨_, _, h⟩ => by cases h
    iffOk := fun ⟨_, _, h⟩ => by cases h
    nonemptyOk := fun ⟨_, _, h⟩ => by cases h
    quotOk := fun h => by cases (he.2.2.2.2 h)
    declsClosed := ?_
    declsUsesOnly := ?_
    rulesUsesOnly := ?_
    noNatPrim := fun ⟨_, _, h⟩ => by cases h }
  · intro r h
    rcases hr r h with rfl | rfl
    · exact fun _ _ _ _ _ => zero_eq T _ _ _
    · exact fun _ _ _ _ _ => succ_eq T _ _ _
  · intro n d h
    rcases decl_cases (he.1 n d h) with rfl | rfl | rfl | rfl <;> rfl
  · intro n d h
    refine ⟨?_, fun _ _ hu => by cases (no_unfold n).symm.trans hu⟩
    rcases decl_cases (he.1 n d h) with rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨?_, fun p h => (hp p h).elim, fun e h => (hη e h).elim⟩
    intro r h
    rcases hr r h with rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩
    · intro d hd
      change d ∈ [motiveTy, zeroTy, stepTy 0] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> rfl
    · intro d hd
      change d ∈ [motiveTy, zeroTy, stepTy 0, N] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> rfl

theorem modeled : ModelsEnv T (rho T) env := models T (env_extends_refl _) rfl

private theorem whole_block {E₀ : KEnv} {family : KIndSpec}
    (hs : EnvSuffix (E₀.addInduct family) env) (hw : KInductiveWF E₀ family) :
    (E₀.addInduct family).decls = env.decls := by
  obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil hw.1
  have hin : KDecl.indDecl t.name family.lparams t.ty ∈ (E₀.addInduct family).decls := by
    simp [KEnv.addInduct, KIndSpec.toDecls, ht]
  have hf := hs.1
  change (E₀.addInduct family).decls.IsSuffix [typeDecl, zeroDecl, succDecl, recDecl] at hf
  rcases List.suffix_cons_iff.mp hf with h | h
  · exact h
  · have hmem := h.subset hin
    simp [zeroDecl, succDecl, recDecl] at hmem

theorem supports : SupportsInductives env := by
  intro E₀ family he hs _ hw T' _ _
  exact ⟨rho T', models T' he (whole_block hs hw)⟩

/-- Every literal is typed. Unlike a singleton interpretation, this
one separates any two different numerals by evaluation. -/
theorem literals (n : Nat) :
    WellTyped env [] (.litNat n) N ∧
    DefEq env [] (.app S (.litNat n)) (.litNat (n + 1)) :=
  ⟨.litNat declared, .natSucc declared⟩

theorem consistent (tower : HasInaccessible) : ¬ ∃ e, WellTyped env [] e falseTy := by
  obtain ⟨U⟩ := tower
  exact set_model_consistent ⟨U, rho U, modeled U⟩

end
end LambKernel.Proofs.NatModel
