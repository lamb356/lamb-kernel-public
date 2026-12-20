import LambKernel.Guarantee

/-!
The internal marker records an additional rule of the object calculus.
It is not a Lean axiom. Ordinary literal typing and the zero and successor
rules need no marker. A run using the extra arithmetic or string rule
cannot satisfy the standard-only premise of the consistency theorem.
-/
namespace LambKernel.Proofs
open LambKernel.Calculus LambKernel.Kernel

/-- The runtime operation agrees with the simpler state transition on
initially fresh and subsequently marked states. -/
theorem primitive_transition {s : ArenaKernelState} (inv : KernelStateInv s)
    (fresh : s.usedNatPrim = false → s.env.lookup natPrimAxiomName = none) :
    ensureNatPrim s = .ok (ensureNatPrimAxiom s) := by
  unfold ensureNatPrim ensureNatPrimAxiom
  rw [stLookup_eq inv]
  cases mark : s.usedNatPrim with
  | false => rw [fresh mark]; rfl
  | true =>
    obtain ⟨lp, ty, present⟩ := inv.natPrimOk mark
    rw [present]
    simp

/-- No subsequent monotone extension can hide a successful primitive
transition, including transitions made while evaluating subterms. -/
theorem primitive_tracked {s t u : ArenaKernelState}
    (inv : KernelStateInv s) (step : ensureNatPrim s = .ok t)
    (ext : EnvExtends t.env u.env) (endInv : KernelStateInv u) :
    natPrimAxiomName ∈ u.usedAxioms ∧
    ¬ (∀ ax, ax ∈ u.usedAxioms → IsStandardLeanAxiom ax) := by
  have present := isAxiomIn_mono ext (ensureNatPrim_inv inv step).2.2
  have tracked := endInv.axiomsTracked _ present
  exact ⟨tracked, fun standard => natPrim_not_standard (standard _ tracked)⟩

/-- The executable's standard-only contract excludes the marker in the
actual returned environment, even if the caller uses a raw wire count. -/
theorem standard_run_unmarked {bytes : ByteArray} {cap : Nat} {cfg : CheckConfig}
    {out : CheckOutcome}
    (run : checkLkirInArena bytes (Array.replicate cap 0) cfg = out)
    (accepted : out.accepted = true)
    (standard : ∀ ax, ax ∈ out.usedAxioms → IsStandardLeanAxiom ax) :
    ¬ IsAxiomIn (checkLkirWithEnv bytes (Array.replicate cap 0) cfg).2 natPrimAxiomName := by
  obtain ⟨_, _, _, _, _, _, tracked, eq, _⟩ := checkLkirInArena_sound run accepted
  rw [← eq]
  exact fun found => natPrim_not_standard (standard _ (tracked _ found))

/-- Literal typing and constructor conversion, with no arithmetic assumption. -/
theorem literal_rules {E : KEnv} (nat : HasNatInd E) (str : HasIndDecl E stringName)
    (G : KCtx) (n : Nat) (s : String) :
    WellTyped E G (.litNat n) (.const natName []) ∧
    WellTyped E G (.litStr s) (.const stringName []) ∧
    DefEq E G (.const natZeroName []) (.litNat 0) ∧
    DefEq E G (.app (.const natSuccName []) (.litNat n)) (.litNat (n + 1)) :=
  ⟨.litNat nat, .litStr str, .natZero nat, .natSucc nat⟩

/-- A committed primitive step cannot be lost by subsequently extending the
environment. The last conjunct is specific to the current model definition,
which explicitly excludes this object rule. -/
structure TracksPrimitive (s : ArenaKernelState) : Prop where
  declared : IsAxiomIn s.env natPrimAxiomName
  reported : natPrimAxiomName ∈ s.usedAxioms
  nonstandard : ¬ (∀ ax, ax ∈ s.usedAxioms → IsStandardLeanAxiom ax)
  excluded : ¬ HasSetModel s.env

private theorem tracked_after {s t u : ArenaKernelState}
    (inv : KernelStateInv s) (step : ensureNatPrim s = .ok t)
    (ext : EnvExtends t.env u.env) (endInv : KernelStateInv u) :
    TracksPrimitive u := by
  have present := isAxiomIn_mono ext (ensureNatPrim_inv inv step).2.2
  obtain ⟨reported, excluded⟩ := primitive_tracked inv step ext endInv
  refine ⟨present, reported, excluded, ?_⟩
  rintro ⟨_, _, model⟩
  exact model.noNatPrim present

/-- All successful binary Nat reductions go through the marker operation.
Neither the operation, its arguments nor the result are restricted here. -/
theorem nat_reduction_tracked {ops : KernelOps} (sound : OpsSound ops)
    {s t u : ArenaKernelState} {G : KCtx} {op : KName} {a b w : KExpr}
    (inv : KernelStateInv s)
    (step : tryReduceNatBinOp ops s G op a b = .ok (some w, t))
    (ext : EnvExtends t.env u.env) (endInv : KernelStateInv u) :
    TracksPrimitive u := by
  unfold tryReduceNatBinOp at step
  split at step
  · cases step
  split at step <;> try cases step
  rename_i n s₁ h₁
  have inv₁ := (whnfToNatLit_sound sound inv h₁).1
  split at step <;> try cases step
  rename_i m s₂ h₂
  have inv₂ := (whnfToNatLit_sound sound inv₁ h₂).1
  split at step <;> try cases step
  cases mark : ensureNatPrim s₂ with
  | error err => rw [mark] at step; cases step
  | ok s₃ =>
    rw [mark] at step
    injection step with pair
    have same : s₃ = t := congrArg Prod.snd pair
    subst t
    exact tracked_after inv₂ mark ext endInv

/-- Expanding a string to compare it with a constructor records the marker,
even when the recursive comparison returns a later state. Direct comparisons
of two literals do not require this expansion. -/
theorem string_expansion_tracked {ops : KernelOps} (sound : OpsSound ops)
    {s t u : ArenaKernelState} {G : KCtx} {text : String} {rhs : KExpr}
    (inv : KernelStateInv s)
    (step : tryDefEqStrLit ops s G text rhs = .ok (true, t))
    (ext : EnvExtends t.env u.env) (endInv : KernelStateInv u) :
    TracksPrimitive u := by
  unfold tryDefEqStrLit at step
  split at step
  · cases step
  split at step
  · split at step
    · cases mark : ensureNatPrim s with
      | error err => rw [mark] at step; cases step
      | ok s₁ =>
        rw [mark] at step
        have inv₁ := (ensureNatPrim_inv inv mark).1
        have mid := (sound.defEqOk s₁ G _ _ true t inv₁ step).2.1
        exact tracked_after inv mark (env_extends_trans mid ext) endInv
    · cases step
  · cases step

/-- In the empty context a modeled environment cannot convert unequal
literals. This concerns conversion, independently of whether the declarations
needed to type the two literals are present. -/
theorem literal_separation {E : KEnv} (model : HasSetModel E) :
    (∀ m n, DefEq E [] (.litNat m) (.litNat n) ↔ m = n) ∧
    (∀ s t, DefEq E [] (.litStr s) (.litStr t) ↔ s = t) := by
  obtain ⟨T, rho, hm⟩ := model
  constructor
  · intro m n
    refine ⟨fun h => T.naturals.injective ?_, by rintro rfl; exact .refl⟩
    exact models_env_sound_de hm h (fun _ => 0) [] trivial
  · intro s t
    refine ⟨fun h => T.strings.injective ?_, by rintro rfl; exact .refl⟩
    exact models_env_sound_de hm h (fun _ => 0) [] trivial

/-- The specialization to the actual environment computed from a wire file.
It uses exactly the premises required by the relative consistency result. -/
theorem checked_literal_separation (tower : HasInaccessible)
    (bytes : ByteArray) (cap : Nat) (cfg : CheckConfig) (out : CheckOutcome)
    (run : checkLkirInArena bytes (Array.replicate cap 0) cfg = out)
    (accepted : out.accepted = true)
    (standard : ∀ ax, ax ∈ out.usedAxioms → IsStandardLeanAxiom ax)
    (support : SupportsInductives (checkLkirWithEnv bytes (Array.replicate cap 0) cfg).2) :
    let E := (checkLkirWithEnv bytes (Array.replicate cap 0) cfg).2
    (∀ m n, DefEq E [] (.litNat m) (.litNat n) ↔ m = n) ∧
    (∀ s t, DefEq E [] (.litStr s) (.litStr t) ↔ s = t) := by
  obtain ⟨_, E, _, _, _, he, _, model, _⟩ :=
    verified_lamb_kernel_consistent tower bytes cap cfg out run accepted standard support
  exact literal_separation (he ▸ model)

end LambKernel.Proofs
