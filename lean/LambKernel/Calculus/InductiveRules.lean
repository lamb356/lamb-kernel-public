import LambKernel.Calculus.MetaleanBridge

/-!
Inductive type rules in core Lean v4.34.0:
`StrictlyPositive`, `InductiveSpec`, `InductiveWF`, `RecRuleWF`,
`env_wf_cons_inductive`, covering mutual & nested inductives, strict positivity,
universe constraints, Prop large-elim / subsingleton elimination, and K-like recursors.
-/

namespace LambKernel.Calculus

/-- Specification of a (possibly mutual or nested) inductive family block. -/
abbrev InductiveSpec := KIndSpec

/-- Single inductive type specification inside a block. -/
abbrev IndTypeSpec := KIndTypeSpec

/-- Constructor specification inside an inductive type. -/
abbrev IndCtorSpec := KIndCtorSpec

/-- Strict positivity predicate for constructor types. -/
abbrev StrictlyPositive := KStrictlyPos

/-- Well-formedness of a recursor iota reduction rule. -/
abbrev RecRuleWF := KRecRuleWF

/-- Well-formedness of an inductive block in `E`. -/
abbrev InductiveWF := KInductiveWF

/-- Mutual inductive block predicate (`>= 2` mutually recursive types). -/
def IsMutualInductive (spec : InductiveSpec) : Prop :=
  1 < spec.types.length

/-- Nested inductive block predicate. -/
def IsNestedInductive (spec : InductiveSpec) : Prop :=
  spec.isNested = true

/-- Universe constraint for constructor field at level `argLvl` inside `indLvl`:
either the inductive lives in `Prop` (`zero`) or `argLvl <= indLvl`. -/
def CtorUniverseOk (indLvl argLvl : KLevel) : Prop :=
  indLvl = .zero \/ argLvl.leq indLvl

/-- Prop large-elimination / subsingleton elimination rule:
a `Prop` inductive may eliminate into `Type` only if it has `<= 1` constructor
with proof/parameter-only fields (subsingleton). -/
def PropLargeElimOk (t : IndTypeSpec) : Prop :=
  t.isProp = true -> t.allowsLargeElim = true -> t.ctors.length <= 1

/-- K-like recursor rule: K-like elimination applies only to `Prop` single-ctor inductives. -/
def KLikeRuleOk (t : IndTypeSpec) : Prop :=
  t.isKLike = true -> t.isProp = true /\ t.ctors.length = 1

theorem strictly_positive_arg_non_occ {inds : List KName} :
    forall {e : KExpr}, e.mentionsAny inds = false -> KStrictlyPosArg inds e
  | .forallE _ _ dom cod, h => by
    unfold KExpr.mentionsAny at h; simp only [List.any_eq_false] at h
    have hD : dom.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.1]
    have hC : cod.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.2]
    exact .intro hD (strictly_positive_arg_non_occ hC)
  | .app f a, h => by
    unfold KExpr.mentionsAny at h; simp only [List.any_eq_false] at h
    have hF : f.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.1]
    have hA : a.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.2]
    exact .intro (strictly_positive_arg_non_occ hF) (strictly_positive_arg_non_occ hA)
  | .bvar _, h | .sort _, h | .const _ _, h | .lam _ _ _ _, h | .letE _ _ _ _ _, h
  | .litNat _, h | .litStr _, h | .proj _ _ _, h => Or.inl h

theorem strictly_positive_non_occ {inds : List KName} :
    forall {e : KExpr}, e.mentionsAny inds = false -> StrictlyPositive inds e
  | .forallE _ _ dom cod, h => by
    unfold KExpr.mentionsAny at h; simp only [List.any_eq_false] at h
    have hD : dom.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.1]
    have hC : cod.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.2]
    exact .intro (strictly_positive_arg_non_occ hD) (strictly_positive_non_occ hC)
  | .letE _ _ ty val body, h => by
    unfold KExpr.mentionsAny at h; simp only [List.any_eq_false] at h
    have hT : ty.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.1.1]
    have hV : val.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.1.2]
    have hB : body.mentionsAny inds = false := by
      unfold KExpr.mentionsAny; simp only [List.any_eq_false]
      intro x hx; have hx' := h x hx; simp [KExpr.mentionsConst] at hx'; simp [hx'.2]
    exact .intro hT (.intro hV (strictly_positive_non_occ hB))
  | .bvar _, h | .sort _, h | .const _ _, h | .app _ _, h | .lam _ _ _ _, h
  | .litNat _, h | .litStr _, h | .proj _ _ _, h => Or.inl h

theorem strictly_positive_forall {inds : List KName} {n : KName} {bi : KBinderInfo}
    {dom cod : KExpr}
    (hDom : dom.mentionsAny inds = false)
    (hCod : StrictlyPositive inds cod) :
    StrictlyPositive inds (.forallE n bi dom cod) :=
  .intro (strictly_positive_arg_non_occ hDom) hCod

theorem strictly_positive_target {inds : List KName} {n : KName}
    {us : List KLevel} {args : List KExpr} (hn : Membership.mem inds n) :
    StrictlyPositive inds (KExpr.mkApps (.const n us) args) := by
  have hNotF : forall (f : KExpr) (as : List KExpr),
      (forall m bi a b, Ne f (.forallE m bi a b)) ->
      (forall m nd t v b, Ne f (.letE m nd t v b)) ->
      (forall m bi a b, Ne (KExpr.mkApps f as) (.forallE m bi a b)) /\
      (forall m nd t v b, Ne (KExpr.mkApps f as) (.letE m nd t v b)) := by
    intro f as
    induction as generalizing f with
    | nil => intro hf hl; exact .intro hf hl
    | cons x xs ih =>
      intro _ _
      exact ih (.app f x) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  have hNF := hNotF (.const n us) args (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  cases hApp : KExpr.mkApps (.const n us) args with
  | forallE _ _ _ _ => exact absurd hApp (hNF.1 _ _ _ _)
  | letE _ _ _ _ _ => exact absurd hApp (hNF.2 _ _ _ _ _)
  | _ => exact Or.inr (.intro n (.intro us (.intro args (.intro hn hApp.symm))))

theorem ctor_universe_prop (argLvl : KLevel) :
    CtorUniverseOk .zero argLvl :=
  Or.inl rfl

theorem ctor_universe_refl (u : KLevel) :
    CtorUniverseOk u u :=
  Or.inr (fun _ => Nat.le_refl _)

private theorem find_append_of_none {l1 l2 : List KDecl} {n : KName} {d : KDecl}
    (h1 : l1.find? (fun x => x.name == n) = none)
    (h2 : l2.find? (fun x => x.name == n) = some d) :
    (l1 ++ l2).find? (fun x => x.name == n) = some d := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    simp only [List.find?_cons] at h1
    cases hx : (x.name == n) with
    | true => rw [hx] at h1; cases h1
    | false =>
      rw [hx] at h1
      simp only [List.cons_append, List.find?_cons, hx]
      exact ih h1

theorem inductive_env_extends {E : KEnv} {spec : InductiveSpec}
    (hWF : InductiveWF E spec) : EnvExtends E (E.addInduct spec) := by
  have .intro _ (.intro _ (.intro hFresh _)) := hWF
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
  . intro n d hLook
    unfold KEnv.addInduct KEnv.lookup
    dsimp only
    apply find_append_of_none _ hLook
    cases hf : spec.toDecls.find? (fun x => x.name == n) with
    | none => rfl
    | some x =>
      exfalso
      have hMem := List.mem_of_find?_eq_some hf
      have hEq := List.find?_some hf
      simp only [beq_iff_eq] at hEq
      have hNone := hFresh x hMem
      rw [hEq, hLook] at hNone
      cases hNone
  . intro r hr; exact List.mem_append_right _ hr
  . intro p hp; exact List.mem_append_right _ hp
  . intro e he; exact List.mem_append_right _ he
  . intro hq; exact hq

/-- Admission of a well-formed (mutual or nested) inductive block preserves `EnvWF`. -/
theorem env_wf_cons_inductive {E : KEnv} {spec : InductiveSpec}
    (hE : EnvWF E) (hInd : InductiveWF E spec) :
    EnvWF (E.addInduct spec) :=
  EnvWF.consInduct hE hInd

theorem klike_implies_prop_and_single_ctor {E : KEnv} {spec : InductiveSpec}
    {t : IndTypeSpec} (hWF : InductiveWF E spec) (ht : Membership.mem spec.types t)
    (hk : t.isKLike = true) :
    t.isProp = true /\ t.ctors.length = 1 /\ t.level = .zero := by
  have hT := hWF.2.2.2.2.1 t ht
  have hK := hT.2.2.2.1 hk
  exact .intro hK.1 (.intro hK.2 (hT.2.2.1 hK.1))

/-- A block adds its own types, constructors and recursors. A nested
specialization contributes only a new recursor. -/
theorem KIndSpec.mem_toDecls {spec : KIndSpec} {d : KDecl} :
    d ∈ spec.toDecls ↔
      (∃ t ∈ spec.types, d = .indDecl t.name spec.lparams t.ty ∨
        (∃ c ∈ t.ctors, KDecl.ctorDecl c.name t.name spec.lparams c.ty = d) ∨
        d = .recDecl t.recName t.name t.recLParams t.recTy) ∨ d ∈ spec.nestedDecls := by
  unfold KIndSpec.toDecls
  generalize spec.types = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hcons (p : KIndTypeSpec → Prop) : (∃ x ∈ t :: ts, p x) ↔ p t ∨ ∃ x ∈ ts, p x := by
      simp
    rw [List.foldr_cons, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_cons, ih, hcons]
    simp only [or_assoc]

theorem KIndSpec.lookup_of_mem {spec : KIndSpec} {d : KDecl} (E : KEnv)
    (hNd : (spec.toDecls.map KDecl.name).Nodup) (hd : d ∈ spec.toDecls) :
    (E.addInduct spec).lookup d.name = some d := by
  have hFind : forall (ds : List KDecl) (d : KDecl),
      (ds.map KDecl.name).Nodup -> Membership.mem ds d ->
      (ds ++ E.decls).find? (fun x => x.name == d.name) = some d := by
    intro ds d hD hM; induction ds with
    | nil => cases hM
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hD
      simp only [List.cons_append, List.find?_cons]
      cases hM with
      | head => simp
      | tail _ hm =>
        have hNe : (x.name == d.name) = false := by
          cases he : (x.name == d.name)
          · rfl
          · exfalso; exact hD.1 ⟨d, hm, (beq_iff_eq.mp he).symm⟩
        rw [hNe]; exact ih hD.2 hm
  exact hFind spec.toDecls d hNd hd

/-- Every iota rule refers to a declared recursor and a constructor of
its family. For an auxiliary rule the type and constructor already existed
before the current block. The recursor's level parameters are exact. -/
theorem recRule_declarations {E : KEnv} {spec : KIndSpec} {r : KRecRule}
    (hw : KInductiveWF E spec) (hr : r ∈ spec.recRules) :
    ∃ n lp ty cty rty,
      (E.addInduct spec).lookup n = some (.indDecl n lp ty) ∧
      (E.addInduct spec).lookup r.ctorName = some (.ctorDecl r.ctorName n lp cty) ∧
      (E.addInduct spec).lookup r.recName = some (.recDecl r.recName n r.lparams rty) := by
  obtain ⟨⟨⟨t, ht, hn, hp, ⟨c, hc, hcn⟩, _⟩, _, _⟩, _, _⟩ := hw.2.2.2.2.2.1 r hr
  rw [hn, hp, hcn]
  have hNd := hw.2.2.2.1
  have hRec : KDecl.recDecl t.recName t.name t.recLParams t.recTy ∈ spec.toDecls := by
    rw [KIndSpec.mem_toDecls]
    rcases List.mem_append.mp ht with ht | ht
    · exact .inl ⟨t, ht, .inr (.inr rfl)⟩
    · exact .inr (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hr' := KIndSpec.lookup_of_mem E hNd hRec
  rcases List.mem_append.mp ht with ht | ht
  · have hi : KDecl.indDecl t.name spec.lparams t.ty ∈ spec.toDecls :=
      KIndSpec.mem_toDecls.mpr (.inl ⟨t, ht, .inl rfl⟩)
    have hctor : KDecl.ctorDecl c.name t.name spec.lparams c.ty ∈ spec.toDecls :=
      KIndSpec.mem_toDecls.mpr (.inl ⟨t, ht, .inr (.inl ⟨c, hc, rfl⟩)⟩)
    exact ⟨t.name, spec.lparams, t.ty, c.ty, t.recTy, KIndSpec.lookup_of_mem E hNd hi,
      KIndSpec.lookup_of_mem E hNd hctor, hr'⟩
  · obtain ⟨_, _, _, _, _, lp, hi, hctors⟩ := hw.2.2.2.2.2.2.2 t ht
    have hExt := inductive_env_extends hw
    exact ⟨t.name, lp, t.ty, c.ty, t.recTy, hExt.1 _ _ hi, hExt.1 _ _ (hctors c hc), hr'⟩

end LambKernel.Calculus
