import LambKernel.Guarantee

/-! A checked inductive with a dependent eliminator in every universe.
The singleton model discharges the local model-extension obligation for
the complete Unit fixture, including its typed computation and eta rules. -/
namespace LambKernel.Proofs
open LambKernel.Kernel LambKernel.Calculus

/-- LKIR bytes of the Unit entry in research/fixtures/literal_regressions.json. -/
def unitLkir : ByteArray := ⟨#[
  76, 75, 76, 73, 82, 48, 48, 49, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0,
  2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85, 109, 107, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩

def unitRun := checkLkirWithEnv unitLkir (Array.replicate 4096 0) { memoPow2 := 0 }

namespace UnitModel
noncomputable section

/-! ### The declaration block and its rules -/
def typeName : KName := .str .anon "U"
def ctorName : KName := .str typeName "mk"
def recName : KName := .str typeName "rec"
def levelName : KName := .str .anon "u_1"
def motiveTy : KExpr :=
  .forallE .anon .default (.const typeName []) (.sort (.param levelName))
def minorTy : KExpr := .app (.bvar 0) (.const ctorName [])
def recTy : KExpr :=
  .forallE .anon .implicit motiveTy (.forallE .anon .default minorTy
    (.forallE .anon .default (.const typeName []) (.app (.bvar 2) (.bvar 0))))

/-- The minor premise depends on slot zero, the motive. -/
def iota : KRecRule where
  recName := recName
  ctorName := ctorName
  lparams := [levelName]
  argTys := [motiveTy, minorTy]
  lhs := .app (.app (.app (.const recName [.param levelName]) (.bvar 0)) (.bvar 1))
    (.const ctorName [])
  rhs := .bvar 1

def eta : KStructEtaRule where
  typeName := typeName
  ctorName := ctorName
  lparams := []
  numParams := 0
  numFields := 0

def typeDecl := KDecl.indDecl typeName [] (.sort (.succ .zero))
def ctorDecl := KDecl.ctorDecl ctorName typeName [] (.const typeName [])
def recDecl := KDecl.recDecl recName typeName [levelName] recTy

def env : KEnv where
  decls := [typeDecl, ctorDecl, recDecl]
  recRules := [iota]
  projRules := []
  etaRules := [eta]
  hasQuot := false

variable (T : UniverseTowerBase)

/-- The singleton {∅} is small at level one by transitivity. -/
def carrier := T.propOf True

theorem small : T.Mem (carrier T) (T.univ 1) :=
  T.transitive (T.univ_in_succ 0) (T.prop_in_u0 True)

theorem mk_mem : T.Mem T.star (carrier T) := (T.prop_mem_iff True _).mpr ⟨trivial, rfl⟩

theorem unique {x : T.V} (hx : T.Mem x (carrier T)) : x = T.star :=
  ((T.prop_mem_iff True _).mp hx).2

def motives (u : Nat) := T.pi (carrier T) (fun _ => T.univ u)

def recFn (u : Nat) :=
  T.lam (motives T u) fun m => T.lam (T.app m T.star) fun b => T.lam (carrier T) fun _ => b

theorem rec_mem (u : Nat) :
    T.Mem (recFn T u) (T.pi (motives T u) fun m =>
      T.pi (T.app m T.star) fun _ => T.pi (carrier T) fun x => T.app m x) := by
  apply T.lam_mem_pi
  intro m _
  apply T.lam_mem_pi
  intro b hb
  apply T.lam_mem_pi
  intro x hx
  rw [unique T hx]
  exact hb

theorem rec_iota (u : Nat) (m b : T.V)
    (hm : T.Mem m (motives T u)) (hb : T.Mem b (T.app m T.star)) :
    T.app (T.app (T.app (recFn T u) m) b) T.star = b := by
  rw [recFn, T.app_lam _ _ _ hm, T.app_lam _ _ _ hb, T.app_lam _ _ _ (mk_mem T)]

/-- The constructor denotes ∅. This is also the default for unknown names. -/
def interpretation : ModelEnv T where
  constVal n us := if n == typeName then carrier T else
    if n == recName then recFn T (us.headD 0) else T.star
  projVal _ _ _ := T.star

private theorem decl_cases {n d} (hl : env.lookup n = some d) :
    d = typeDecl ∨ d = ctorDecl ∨ d = recDecl := by
  have hd : d ∈ env.decls := List.mem_of_find?_eq_some hl
  simpa only [env, List.mem_cons, List.not_mem_nil, or_false] using hd

private theorem decls_ok {n d} (hl : env.lookup n = some d) (lv : KName → Nat)
    (us : List Nat) (hu : us.length = d.lparams.length) :
    T.Mem ((interpretation T).constVal n us)
      (evalExpr T (interpretation T) (bindLevelVal lv d.lparams us) [] d.ty) := by
  have hn : d.name = n :=
    eq_of_beq (List.find?_some (p := fun k : KDecl => k.name == n) hl)
  subst n
  rcases decl_cases hl with rfl | rfl | rfl
  · exact small T
  · exact mk_mem T
  · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hu
    exact rec_mem T u

/-- The only inductive declaration occurs first. A suffix containing a
nonempty inductive block therefore contains the three declarations. -/
private theorem whole_block {E₀ : KEnv} {spec : KIndSpec}
    (hs : EnvSuffix (E₀.addInduct spec) env) (hw : KInductiveWF E₀ spec) :
    (E₀.addInduct spec).decls = env.decls := by
  obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil hw.1
  have hin : KDecl.indDecl t.name spec.lparams t.ty ∈ (E₀.addInduct spec).decls := by
    simp [KEnv.addInduct, KIndSpec.toDecls, ht]
  rcases List.suffix_cons_iff.mp hs.1 with h | h
  · exact h
  · have hmem := h.subset hin
    simp [ctorDecl, recDecl] at hmem

def motive : KExpr := .lam .anon .default (.const typeName []) (.sort (.succ .zero))

/-- A closed computation that returns the type U. Its value contains ∅,
so interpreting all applications by the default value could not satisfy it. -/
def sample : KExpr :=
  .app (.app (.app (.const recName [.succ (.succ .zero)]) motive) (.const typeName []))
    (.const ctorName [])

private theorem sample_typed : WellTyped env [] sample (.sort (.succ .zero)) ∧
    DefEq env [] sample (.const typeName []) := by
  let A := KExpr.const typeName []
  let a := KExpr.const ctorName []
  let u := KLevel.succ (.succ .zero)
  have hA : WellTyped env [] A (.sort (.succ .zero)) :=
    WellTyped.const (n := typeName) (us := []) (d := typeDecl) rfl rfl
  have ha : WellTyped env [] a A :=
    WellTyped.const (n := ctorName) (us := []) (d := ctorDecl) rfl rfl
  have hm : WellTyped env [] motive (.forallE .anon .default A (.sort u)) :=
    WellTyped.lam hA WellTyped.sort
  have hma : WellTyped env [] (.app motive a) (.sort u) := WellTyped.app hm ha
  have hβ : DefEq env [] (.app motive a) (.sort (.succ .zero)) :=
    DefEq.beta (n := .anon) (bi := .default) (body := .sort (.succ .zero)) ha
  have hb := WellTyped.conv hA hβ.symm hma
  have hr := WellTyped.const (E := env) (G := []) (n := recName) (us := [u])
    (d := recDecl) rfl rfl
  have hlhs : WellTyped env [] sample (.app motive a) :=
    WellTyped.app (WellTyped.app (WellTyped.app hr hm) hb) ha
  refine ⟨.conv hlhs hβ .sort, DefEq.iota (r := iota) (us := [u])
    (args := [motive, A]) (.head _) rfl rfl ?_⟩
  intro p hp
  change p ∈ [(motive, .forallE .anon .default A (.sort u)), (A, .app motive a)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hm
  · exact hb

private theorem typed_iota (lv : KName → Nat) (vals vs : List (Val T))
    (h : RuleArgsSat T (interpretation T) lv vals vs iota.argTys) :
    evalExpr T (interpretation T) lv (vs ++ vals) iota.lhs =
    evalExpr T (interpretation T) lv (vs ++ vals) iota.rhs := by
  cases vs with
  | nil => cases h.arity
  | cons m bs =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj h.arity)
    exact rec_iota T (lv levelName) m b
      (h.typed (m, motiveTy) (.head _))
      (h.typed (b, minorTy) (.tail _ (.head _)))

private theorem no_unfold (n : KName) : env.lookupUnfoldable n = none := by
  unfold KEnv.lookupUnfoldable
  cases hl : env.lookup n with
  | none => rfl
  | some d =>
    rcases decl_cases hl with rfl | rfl | rfl <;> rfl

/-- All three declarations, with any subset of the checked rules. -/
private theorem models {E : KEnv} (he : EnvExtends E env) (hd : E.decls = env.decls) :
    ModelsEnv T (interpretation T) E := by
  obtain ⟨ds, rs, ps, es, q⟩ := E
  dsimp only at hd
  subst ds
  have hr : ∀ r, r ∈ rs → r = iota := fun r h => List.eq_of_mem_singleton (he.2.1 r h)
  have hp : ∀ p, p ∈ ps → False := fun p h => List.not_mem_nil (he.2.2.1 p h)
  have hη : ∀ e, e ∈ es → e = eta := fun e h => List.eq_of_mem_singleton (he.2.2.2.1 e h)
  refine {
    declsOk := fun _ _ h => decls_ok T h
    unfoldOk := fun n _ _ h => by cases (no_unfold n).symm.trans h
    recRulesOk := ?_
    projRulesOk := fun p h => (hp p h).elim
    projTypeOk := fun p h => (hp p h).elim
    etaRulesOk := ?_
    natOk := fun ⟨⟨_, _, h⟩, _⟩ => by cases h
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
    obtain rfl := hr r h
    exact fun _ _ _ _ _ => typed_iota T _ _ _
  · intro e h ns args s _ hargs hs
    obtain rfl := hη e h
    obtain rfl := List.length_eq_zero_iff.mp hargs
    exact (unique T hs).symm
  · intro n d h
    rcases decl_cases (he.1 n d h) with rfl | rfl | rfl <;> rfl
  · intro n d h
    refine ⟨?_, fun _ _ hu => by cases (no_unfold n).symm.trans hu⟩
    rcases decl_cases (he.1 n d h) with rfl | rfl | rfl <;> rfl
  · refine ⟨?_, fun p h => (hp p h).elim, ?_⟩
    · intro r h
      obtain rfl := hr r h
      refine ⟨rfl, rfl, ?_⟩
      intro ty ht
      simp only [iota, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rfl
    · intro e h
      obtain rfl := hη e h
      exact ⟨rfl, rfl⟩

theorem supports : SupportsInductives env := by
  intro E₀ spec he hs _ hw T _ _
  exact ⟨interpretation T, models T he (whole_block hs hw)⟩

end
end UnitModel

/-! ### Concrete acceptance and relative consistency -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Compute the actual checker output, including the entire typed rule. -/
theorem unit_checked :
    unitRun.1.accepted = true ∧ unitRun.1.declsChecked = 1 ∧
    unitRun.1.usedAxioms = [] ∧ unitRun.2 = UnitModel.env := by
  decide +kernel

theorem unit_models (T : UniverseTowerBase) :
    ModelsEnv T (UnitModel.interpretation T) unitRun.2 := by
  rw [unit_checked.2.2.2]
  exact UnitModel.models T (env_extends_refl _) rfl

theorem unit_support : SupportsInductives unitRun.2 := by
  rw [unit_checked.2.2.2]
  exact UnitModel.supports

open UnitModel in
/-- The checked rule fires for `U.rec.{2} (fun _ : U => Type) U U.mk`. -/
theorem unit_iota : WellTyped unitRun.2 [] sample (.sort (.succ .zero)) ∧
    DefEq unitRun.2 [] sample (.const typeName []) := by
  rw [unit_checked.2.2.2]
  exact sample_typed

open UnitModel in
theorem unit_iota_nonempty (T : UniverseTowerBase) (lv : KName → Nat) :
    T.Mem T.star (evalExpr T (interpretation T) lv [] sample) := by
  rw [(models_env_sound (unit_models T)).2 unit_iota.2 lv [] trivial]
  exact mk_mem T

theorem unit_consistent (tower : HasInaccessible) :
    HasSetModel unitRun.2 ∧ ¬ ∃ e, WellTyped unitRun.2 [] e falseTy := by
  have std : ∀ ax, ax ∈ unitRun.1.usedAxioms → IsStandardLeanAxiom ax := by
    simp only [unit_checked.2.2.1, List.not_mem_nil, false_implies, implies_true]
  obtain ⟨_, E, _, _, _, he, _, model, consistent⟩ :=
    verified_lamb_kernel_consistent tower unitLkir 4096 { memoPow2 := 0 }
      unitRun.1 rfl unit_checked.1 std unit_support
  change E = unitRun.2 at he
  exact he ▸ And.intro model consistent

end LambKernel.Proofs
