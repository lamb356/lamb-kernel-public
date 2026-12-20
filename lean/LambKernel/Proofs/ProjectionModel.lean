import LambKernel.Kernel.CheckInduct
import LambKernel.Calculus.SetModel

/-! A genuine projection model. Wrap has one field P : Prop.
Its carrier is the set of propositions. Both true and false occur as fields. -/
namespace LambKernel.Proofs.ProjectionModel
open LambKernel.Kernel LambKernel.Calculus

/-! ### Generated inductive block -/

def W := KName.str .anon "Wrap"
def mk := KName.str W "mk"
def recN := KName.str W "rec"
def uName := KName.str .anon "u_1"
def ty := KExpr.sort (.succ .zero)
def pr := KExpr.sort .zero
def wrap := KExpr.const W []
def ctor := KExpr.const mk []
def pi := fun A B => KExpr.forallE .anon .default A B
def motiveTy := pi wrap (.sort (.param uName))
def minorTy := pi pr (.app (.bvar 1) (.app ctor (.bvar 0)))
def recTy := KExpr.forallE .anon .implicit motiveTy
  (pi minorTy (pi wrap (.app (.bvar 2) (.bvar 0))))
def rule : KRecRule :=
  { recName := recN, ctorName := mk, lparams := [uName]
    argTys := [motiveTy, minorTy, pr], numFields := 1
    lhs := KExpr.mkApps (.const recN [.param uName]) [.bvar 0, .bvar 1, .app ctor (.bvar 2)]
    rhs := .app (.bvar 1) (.bvar 2) }
def proj : KProjRule :=
  { typeName := W, ctorName := mk, lparams := [], numParams := 0, numFields := 1
    fieldIdx := 0, argTys := [pr], fieldTy := pr }
def eta : KStructEtaRule :=
  { typeName := W, ctorName := mk, lparams := [], numParams := 0, numFields := 1 }
def ind : KIndTypeSpec :=
  { name := W, ty := ty, level := .succ .zero, ctors := [⟨mk, pi pr wrap⟩]
    recName := recN, recLParams := [uName], recTy := recTy, isProp := false
    allowsLargeElim := true, isKLike := false }
def spec : KIndSpec :=
  { lparams := [], numParams := 0, types := [ind], recRules := [rule]
    projRules := [proj], etaRules := [eta] }
def env := KEnv.empty.addInduct spec

def parsedInd : ParsedIndInfo :=
  { name := W, ty := ty, indices := [], sortLevel := .succ .zero, isProp := false,
    rawCtors := [(mk, pi pr wrap)] }
def parsedCtor : ParsedCtorInfo :=
  { indIdx := 0, name := mk, ty := pi pr wrap, fields := [⟨.anon, .default, pr⟩],
    recFields := [], retIndices := [], nonPropNonIdx := false, fieldIsProp := [false] }

set_option maxRecDepth 2048 in
/-- The full block, including both dependent domains and all three rules,
is definitionally the output of the operational rule generator. -/
theorem generated : (buildIndSpec [] [] false [parsedInd] [parsedCtor] false).1 = spec := by
  rfl

private def di := KDecl.indDecl W [] ty
private def dc := KDecl.ctorDecl mk W [] (pi pr wrap)
private def dr := KDecl.recDecl recN W [uName] recTy

theorem wellFormed : EnvWF env := by
  apply EnvWF.consInduct EnvWF.nil
  refine ⟨by decide, by decide, fun _ _ => rfl, by decide, ?_, ?_, ?_, fun _ h => by cases h⟩
  · intro t ht
    obtain rfl : t = ind := List.mem_singleton.mp ht
    refine ⟨rfl, ⟨_, WellTyped.sort⟩, by decide, by decide, ?_⟩
    intro c hc
    obtain rfl : c = ⟨mk, pi pr wrap⟩ := List.mem_singleton.mp hc
    exact ⟨rfl, strictly_positive_forall rfl
      (strictly_positive_target (n := W) (us := []) (args := []) (List.Mem.head _))⟩
  · intro r hr
    obtain rfl : r = rule := List.mem_singleton.mp hr
    exact ⟨⟨⟨ind, List.Mem.head _, rfl, rfl, ⟨⟨mk, pi pr wrap⟩, List.Mem.head _, rfl⟩,
      by decide⟩, by decide, by decide⟩, rfl, rfl⟩
  · intro p hp
    obtain rfl : p = proj := List.mem_singleton.mp hp
    exact ⟨⟨ind, List.Mem.head _, rfl⟩, rfl⟩

/-! ### Set interpretation -/

noncomputable section
variable (T : UniverseTowerBase)

/-- Packing a proposition is the identity on the set of propositions. -/
def ctorVal : Val T := T.lam (T.univ 0) id
def motive (u : Nat) := T.pi (T.univ 0) (fun _ => T.univ u)
def minor (m : Val T) := T.pi (T.univ 0) (fun P => T.app m (T.app (ctorVal T) P))
def recVal (u : Nat) := T.lam (motive T u) (fun m => T.lam (minor T m) id)

def rho : ModelEnv T :=
  { constVal := fun n ns => if n == W then T.univ 0
      else if n == mk then ctorVal T else recVal T (ns.getD 0 0)
    projVal := fun _ _ x => x }

theorem ctorBeta {x : Val T} (hx : T.Mem x (T.univ 0)) : T.app (ctorVal T) x = x :=
  T.app_lam _ _ _ hx

theorem twoFields : T.app (ctorVal T) (T.propOf True) ≠ T.app (ctorVal T) (T.propOf False) := by
  rw [ctorBeta T (T.prop_in_u0 _), ctorBeta T (T.prop_in_u0 _)]
  intro h
  have ht := (T.prop_mem_iff True T.star).mpr ⟨trivial, rfl⟩
  rw [h] at ht
  exact ((T.prop_mem_iff _ _).mp ht).1

private theorem recMem (u : Nat) :
    T.Mem (recVal T u) (T.pi (motive T u) fun m =>
      T.pi (minor T m) fun _ => T.pi (T.univ 0) (fun x => T.app m x)) := by
  refine T.lam_mem_pi _ _ _ (fun m _ => T.lam_mem_pi _ _ _ ?_)
  intro f hf
  have he : minor T m = T.pi (T.univ 0) (fun x => T.app m x) :=
    T.pi_ext _ _ _ (fun _ h => by rw [ctorBeta T h])
  rw [← he]
  exact hf

private def slice (rs : List KRecRule) (ps : List KProjRule) (es : List KStructEtaRule) : KEnv :=
  { env with recRules := rs, projRules := ps, etaRules := es }

private theorem onLookup {rs ps es n d} (h : (slice rs ps es).lookup n = some d) :
    d.name = n ∧ (d = di ∨ d = dc ∨ d = dr) := by
  unfold KEnv.lookup at h
  have hn : d.name = n :=
    eq_of_beq (List.find?_some (p := fun k : KDecl => k.name == n) h)
  have hd : d ∈ [di, dc, dr] := List.mem_of_find?_eq_some h
  exact ⟨hn, by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hd⟩

private theorem noUnfold (rs ps es n) : (slice rs ps es).lookupUnfoldable n = none := by
  unfold KEnv.lookupUnfoldable
  cases hl : (slice rs ps es).lookup n with
  | none => rfl
  | some d => rcases (onLookup hl).2 with rfl | rfl | rfl <;> rfl

/-- The full declarations admit a model for any subset of the three
rules. This includes every inductive extension in the support obligation. -/
private theorem modelsSlice (rs ps es) (hr : ∀ r, r ∈ rs → r = rule)
    (hp : ∀ p, p ∈ ps → p = proj) (he : ∀ e, e ∈ es → e = eta) :
    ModelsEnv T (rho T) (slice rs ps es) := by
  refine
    { declsOk := ?_
      unfoldOk := fun n _ _ hu => by rw [noUnfold] at hu; cases hu
      recRulesOk := ?_
      projRulesOk := ?_
      projTypeOk := ?_
      etaRulesOk := ?_
      natOk := fun ⟨⟨_, _, h⟩, _⟩ => by cases h
      strOk := fun ⟨_, _, h⟩ => by cases h
      eqOk := fun ⟨_, _, h⟩ => by cases h
      iffOk := fun ⟨_, _, h⟩ => by cases h
      nonemptyOk := fun ⟨_, _, h⟩ => by cases h
      quotOk := fun h => by cases h
      declsClosed := ?_
      declsUsesOnly := ?_
      rulesUsesOnly := ?_
      noNatPrim := ?_ }
  · intro n d hl lv us hlv
    obtain ⟨rfl, hd⟩ := onLookup hl
    rcases hd with rfl | rfl | rfl
    · exact T.univ_in_succ 0
    · exact T.lam_mem_pi (T.univ 0) (fun _ => T.univ 0) id (fun _ h => h)
    · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlv
      exact recMem T u
  · intro r h lv ns vals vs hlv ht
    obtain rfl := hr r h
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlv
    have hvs : vs.length = 3 := ht.arity
    rcases vs with _ | ⟨m, _ | ⟨k, _ | ⟨p, _ | ⟨q, rest⟩⟩⟩⟩ <;> try simp at hvs
    have hm : T.Mem m (motive T u) :=
      ht.typed (m, motiveTy) (List.Mem.head _)
    have hk : T.Mem k (minor T m) :=
      ht.typed (k, minorTy) (List.Mem.tail _ (List.Mem.head _))
    have hP : T.Mem p (T.univ 0) :=
      ht.typed (p, pr) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    change T.app (T.app (T.app (recVal T u) m) k) (T.app (ctorVal T) p) = T.app k p
    unfold recVal
    rw [T.app_lam _ _ _ hm, T.app_lam _ _ _ hk, ctorBeta T hP]
    rfl
  · intro p h lv ns vals params fields value _ hparams hfields hget ht
    obtain rfl := hp p h
    obtain rfl : params = [] := List.eq_nil_of_length_eq_zero hparams
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hfields
    have hx : x = value := Option.some.inj hget
    rw [← hx]
    exact ctorBeta T (ht.typed (x, pr) (List.Mem.head _))
  · intro p h lv ns params vals s _ hparams hs
    obtain rfl := hp p h
    obtain rfl : params = [] := List.eq_nil_of_length_eq_zero hparams
    exact hs
  · intro e h ns params s _ hparams hs
    obtain rfl := he e h
    obtain rfl : params = [] := List.eq_nil_of_length_eq_zero hparams
    exact ctorBeta T hs
  · intro n d hl
    rcases (onLookup hl).2 with rfl | rfl | rfl <;> rfl
  · intro n d hl
    refine ⟨?_, fun _ _ hu => by rw [noUnfold] at hu; cases hu⟩
    rcases (onLookup hl).2 with rfl | rfl | rfl <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro r h
      obtain rfl := hr r h
      refine ⟨rfl, rfl, ?_⟩
      intro a ha
      change a ∈ [motiveTy, minorTy, pr] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl
    · intro p h
      obtain rfl := hp p h
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro a ha
      obtain rfl : a = pr := List.mem_singleton.mp ha
      rfl
    · intro e h
      obtain rfl := he e h
      exact ⟨rfl, rfl⟩
  · rintro ⟨lp, a, hl⟩
    rcases (onLookup hl).2 with h | h | h <;> cases h

theorem modeled : ModelsEnv T (rho T) env :=
  modelsSlice T [rule] [proj] [eta] (fun _ h => List.mem_singleton.mp h)
    (fun _ h => List.mem_singleton.mp h) (fun _ h => List.mem_singleton.mp h)

/-- The checker may project either variable from a packed proposition. -/
def project (i : Nat) := KExpr.proj W 0 (.app ctor (.bvar i))

theorem projection_typed {i : Nat} (hi : i < 2) :
    WellTyped env [pr, pr] (project i) pr ∧ DefEq env [pr, pr] (project i) (.bvar i) := by
  have hv : WellTyped env [pr, pr] (.bvar i) pr := by
    have hget : [pr, pr][i]? = some pr := by
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> rfl
    exact WellTyped.bvar (T := pr) hget
  have hc : WellTyped env [pr, pr] ctor (pi pr wrap) :=
    WellTyped.const (n := mk) (us := []) (d := dc) rfl rfl
  have hval : WellTyped env [pr, pr] (.app ctor (.bvar i)) wrap := WellTyped.app hc hv
  refine ⟨WellTyped.proj (p := proj) (us := []) (params := [])
      (.head _) rfl rfl rfl rfl rfl rfl hval,
    DefEq.projReduce (p := proj) (us := []) (params := []) (fields := [.bvar i])
      (.head _) rfl rfl rfl rfl rfl ?_⟩
  intro q hq
  obtain rfl : q = (.bvar i, pr) := List.mem_singleton.mp hq
  exact hv

/-- Two different answers are observable under one well-typed valuation.
An interpretation returning a constant on every projection cannot witness this. -/
theorem distinct_projections (lv : KName → Nat) :
    let vals := [T.propOf True, T.propOf False]
    evalExpr T (rho T) lv vals (project 0) ≠ evalExpr T (rho T) lv vals (project 1) := by
  let vals := [T.propOf True, T.propOf False]
  have hs : CtxSat T (rho T) lv vals [pr, pr] :=
    ⟨T.prop_in_u0 _, T.prop_in_u0 _, trivial⟩
  have h₀ := models_env_sound_de (modeled T) (projection_typed (i := 0) (by decide)).2 lv vals hs
  have h₁ := models_env_sound_de (modeled T) (projection_typed (i := 1) (by decide)).2 lv vals hs
  dsimp only
  intro h
  have hEq : T.propOf True = T.propOf False := h₀.symm.trans (h.trans h₁)
  exact twoFields T (congrArg (T.app (ctorVal T)) hEq)

/-! ### Inductive support -/

private theorem allDecls {E₀ : KEnv} {s : KIndSpec} (hs : EnvSuffix (E₀.addInduct s) env)
    (hw : KInductiveWF E₀ s) : (E₀.addInduct s).decls = env.decls := by
  have h := hs.1
  change (E₀.addInduct s).decls.IsSuffix [di, dc, dr] at h
  rcases List.suffix_cons_iff.mp h with h | h
  · exact h
  · have hne := hw.1
    cases ht : s.types with
    | nil => exact False.elim (hne ht)
    | cons t ts =>
      have hm : KDecl.indDecl t.name s.lparams t.ty ∈ (E₀.addInduct s).decls := by
        simp only [KEnv.addInduct, KIndSpec.toDecls, ht, List.foldr_cons, List.cons_append]
        exact List.Mem.head _
      have hh : KDecl.indDecl t.name s.lparams t.ty ∈ [dc, dr] := h.mem hm
      simp [dc, dr] at hh

theorem supports : SupportsInductives env := by
  intro E₀ s he hs _ hw T' _ _
  have hd := allDecls hs hw
  have hq : (E₀.addInduct s).hasQuot = false := by
    cases h : (E₀.addInduct s).hasQuot with
    | false => rfl
    | true => cases he.2.2.2.2 h
  let e := E₀.addInduct s
  have eq : e = slice e.recRules e.projRules e.etaRules := by
    change e.decls = env.decls at hd
    change e.hasQuot = false at hq
    cases hv : e with
    | mk ds rs ps es q =>
      rw [hv] at hd hq
      change q = false at hq
      subst q
      exact congrArg (fun ds => KEnv.mk ds rs ps es false) hd
  refine ⟨rho T', ?_⟩
  change ModelsEnv T' (rho T') e
  rw [eq]
  exact modelsSlice T' _ _ _ (fun r h => List.mem_singleton.mp (he.2.1 r h))
    (fun p h => List.mem_singleton.mp (he.2.2.1 p h))
    (fun e h => List.mem_singleton.mp (he.2.2.2.1 e h))

end
end LambKernel.Proofs.ProjectionModel
