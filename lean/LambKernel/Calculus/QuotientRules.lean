import LambKernel.Calculus.MetaleanBridge

/-!
Quotient type admission (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) and
computational reduction rule (`quot_lift_beta`) in core Lean v4.34.0.
-/

namespace LambKernel.Calculus

/-- Quotient admission specification (`u`, `v` universe parameter names). -/
abbrev QuotientSpec := KQuotSpec

/-- Quotient admission well-formedness precondition. -/
abbrev QuotientWF := KQuotientWF

private theorem find_append_of_none_q {l1 l2 : List KDecl} {n : KName} {d : KDecl}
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

theorem quot_env_extends {E : KEnv} {spec : QuotientSpec}
    (hWF : QuotientWF E spec) : EnvExtends E (E.addQuot spec) := by
  have .intro _ (.intro _ (.intro _ hFresh)) := hWF
  refine .intro ?_ (.intro (fun _ h => h) (.intro (fun _ h => h) (.intro (fun _ h => h) (fun _ => rfl))))
  intro n d hLook
  unfold KEnv.addQuot KEnv.lookup
  dsimp only
  apply find_append_of_none_q _ hLook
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

/-- Computational beta rule for `Quot.lift`:
`Quot.lift f h (Quot.mk r a) === f a`. -/
theorem quot_lift_beta {E : KEnv} {G : KCtx} {u v : KLevel}
    {A r B f h a : KExpr}
    (hQ : E.hasQuot = true)
    (ha : WellTyped E G a A)
    (hEq : HasIndDecl E eqName)
    (hA : WellTyped E G A (.sort u))
    (hr : WellTyped E G r (quotRelType A))
    (hB : WellTyped E G B (.sort v))
    (hf : WellTyped E G f (.forallE .anon .default A (B.lift 1 0)))
    (hh : WellTyped E G h (quotCompatType v A r B f)) :
    DefEq E G
      (KExpr.mkApps (.const quotLiftName [u, v])
        [A, r, B, f, h, KExpr.mkApps (.const quotMkName [u]) [A, r, a]])
      (.app f a) :=
  DefEq.quotLift hQ ha hEq hA hr hB hf hh

/-- Admission of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` preserves `EnvWF`. -/
theorem env_wf_cons_quot {E : KEnv} {spec : QuotientSpec}
    (hE : EnvWF E) (hQ : QuotientWF E spec) :
    EnvWF (E.addQuot spec) :=
  EnvWF.consQuot hE hQ

theorem quot_lookup_quot (E : KEnv) (spec : QuotientSpec) :
    (E.addQuot spec).lookup quotName =
      some (.quotDecl quotName [spec.uParam] (quotTypeExpr spec.uParam)) := by
  rfl

theorem quot_lookup_mk (E : KEnv) (spec : QuotientSpec) :
    (E.addQuot spec).lookup quotMkName =
      some (.quotDecl quotMkName [spec.uParam] (quotMkTypeExpr spec.uParam)) := by
  rfl

theorem quot_lookup_lift (E : KEnv) (spec : QuotientSpec) :
    (E.addQuot spec).lookup quotLiftName =
      some (.quotDecl quotLiftName [spec.uParam, spec.vParam]
        (quotLiftTypeExpr spec.uParam spec.vParam)) := by
  rfl

theorem quot_lookup_ind (E : KEnv) (spec : QuotientSpec) :
    (E.addQuot spec).lookup quotIndName =
      some (.quotDecl quotIndName [spec.uParam] (quotIndTypeExpr spec.uParam)) := by
  rfl

theorem quot_has_quot_after_add (E : KEnv) (spec : QuotientSpec) :
    (E.addQuot spec).hasQuot = true :=
  rfl

end LambKernel.Calculus
