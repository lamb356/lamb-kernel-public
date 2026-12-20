import LambKernelV2.Specs.Spec
import LambKernelV2.Specs.Guarantee

/-!
# Proofs 2: Epoch/Generation Memo Caches & Precomputed Prop Bits
-/

namespace LambKernelV2.Proofs

open LambKernelV2.Specs

/-- Inserting an unchecked `known_type` entry never downgrades a checked entry. -/
theorem unary_never_downgrades (epoch : Nat) (s : UnarySlot) (ctx key : Nat) (res : Expr)
    (hctx : ctx < 65536) (he : s.epoch = epoch) (hc : s.ctx = ctx) (hk : s.key = key)
    (hchk : s.checked = true) :
    let s' := unaryPut epoch s ctx key false res
    s'.checked = true ∧ s'.result = s.result := by
  unfold unaryPut
  have h1 : ¬ (ctx ≥ 65536) := by omega
  rw [ite_eq_right h1, ite_eq_left ⟨he, hc, hk⟩, hchk]
  exact ⟨hchk, rfl⟩

/-- An unchecked entry can never satisfy a `require_checked = true` query. -/
theorem unary_unchecked_misses_checked (epoch : Nat) (s : UnarySlot) (ctx key : Nat)
    (_hctx : ctx < 65536) (hchk : s.checked = false) :
    unaryGet epoch s ctx key true = none := by
  unfold unaryGet
  rw [ite_eq_right]
  intro ⟨_, _, _, _, h⟩
  rw [hchk] at h
  cases h

/-- `ctx >= 65536` always bypasses `Unary`. -/
theorem unary_large_ctx_bypass (epoch : Nat) (s : UnarySlot) (ctx key : Nat) (req : Bool)
    (hctx : ctx ≥ 65536) :
    unaryGet epoch s ctx key req = none := by
  unfold unaryGet
  rw [ite_eq_right]
  intro ⟨hlt, _⟩
  omega

/-- Bumping `epoch` invalidates all prior-epoch entries in O(1). -/
theorem unary_epoch_invalidates (epoch1 epoch2 : Nat) (s : UnarySlot) (ctx key : Nat) (req : Bool)
    (hne : epoch1 ≠ epoch2) (he : s.epoch = epoch1) :
    unaryGet epoch2 s ctx key req = none := by
  unfold unaryGet
  rw [ite_eq_right]
  intro ⟨_, heq, _⟩
  exact hne (he.symm.trans heq)

/-- Canonical ordering is symmetric (`eqCanon a b = eqCanon b a`). -/
theorem eqCanon_symm (a b : Nat) : eqCanon a b = eqCanon b a := by
  unfold eqCanon
  by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
  · have : a = b := Nat.le_antisymm hab hba
    subst this; rfl
  · rw [ite_eq_left hab, ite_eq_right hba]
  · rw [ite_eq_right hab, ite_eq_left hba]
  · omega

/-- `strict = true` implies `proof = true`, symmetrically for `{a, b}`. -/
theorem eq_strict_true_implies_proof_true (epoch : Nat) (s : EqSlot) (ctxA ctxB a b : Nat)
    (ha : ctxA < 65536) (hb : ctxB < 65536) :
    let s' := eqPut epoch s ctxA ctxB a b false true
    eqGet epoch s' ctxA ctxB a b true = some true ∧
    eqGet epoch s' ctxB ctxA b a true = some true ∧
    eqGet epoch s' ctxA ctxB a b false = some true := by
  unfold eqPut eqGet
  rw [ite_eq_right (by omega : ¬ (ctxA ≥ 65536 ∨ ctxB ≥ 65536))]
  rw [eqCanon_symm b a]
  generalize eqCanon a b = c
  rcases c with ⟨ca, cb⟩
  dsimp only
  by_cases hhit : s.epoch = epoch ∧ s.a = ca ∧ s.b = cb
  · rw [ite_eq_left hhit]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha, hb]
  · rw [ite_eq_right hhit]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha, hb]

/-- `proof = false` implies `strict = false`, symmetrically for `{a, b}`. -/
theorem eq_proof_false_implies_strict_false (epoch : Nat) (s : EqSlot) (ctxA ctxB a b : Nat)
    (ha : ctxA < 65536) (hb : ctxB < 65536) :
    let s' := eqPut epoch s ctxA ctxB a b true false
    eqGet epoch s' ctxA ctxB a b false = some false ∧
    eqGet epoch s' ctxB ctxA b a false = some false ∧
    eqGet epoch s' ctxA ctxB a b true = some false := by
  unfold eqPut eqGet
  rw [ite_eq_right (by omega : ¬ (ctxA ≥ 65536 ∨ ctxB ≥ 65536))]
  rw [eqCanon_symm b a]
  generalize eqCanon a b = c
  rcases c with ⟨ca, cb⟩
  dsimp only
  by_cases hhit : s.epoch = epoch ∧ s.a = ca ∧ s.b = cb
  · rw [ite_eq_left hhit]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha, hb]
  · rw [ite_eq_right hhit]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha, hb]

/-- `ctx >= 65536` always bypasses `Equality`. -/
theorem eq_large_ctx_bypass (e : EqSlot) (epoch ctxA ctxB a b : Nat) (proof : Bool)
    (h : ctxA ≥ 65536 ∨ ctxB ≥ 65536) :
    eqGet epoch e ctxA ctxB a b proof = none := by
  unfold eqGet
  rw [ite_eq_right]
  intro ⟨ha, hb⟩
  omega

/-- Precomputed `prop_result` bit characterization. -/
theorem prop_result_sound (e : EnvEntry) (h : Entry.isPropResult e = true) :
    e.isThm = true ∨ e.retPropInd = true := by
  unfold Entry.isPropResult at h
  cases ht : e.isThm <;> cases hp : e.retPropInd <;> simp [ht, hp] at h ⊢

/-- Precomputed `non_prop` bit characterization. -/
theorem non_prop_sound (e : EnvEntry) (h : Entry.isNonProp e = true) :
    e.retIsSort = true ∨ e.retPosSort = true := by
  unfold Entry.isNonProp at h
  cases hs : e.retIsSort <;> cases hp : e.retPosSort <;> simp [hs, hp] at h ⊢

/-- `imax(l, 0) = 0`: stripping a `Pi` preserves `retIsPropSort`. -/
theorem retIsPropSort_pi (l : Level) (e : Expr) :
    retIsPropSort (.pi (.sort l) e) = retIsPropSort e := rfl

/-- Exported Spec 2 proof. -/
theorem proved_caches_and_props : CacheAndPropSpec :=
  ⟨unary_never_downgrades, unary_unchecked_misses_checked, unary_large_ctx_bypass,
   unary_epoch_invalidates, eq_strict_true_implies_proof_true, eq_proof_false_implies_strict_false,
   eq_large_ctx_bypass, prop_result_sound, non_prop_sound, retIsPropSort_pi⟩

end LambKernelV2.Proofs
