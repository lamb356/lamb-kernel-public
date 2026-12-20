import LambKernelV2.Specs.Spec
import LambKernelV2.Specs.Guarantee

/-!
# Proofs 1: Delayed-Substitution Closures & Bidirectional Checking
-/

namespace LambKernelV2.Proofs

open LambKernelV2.Specs

/-- `liftAt` fixes every expression whose loose bound variables are `<= k`. -/
theorem liftAt_eq_of_loose_le (d k : Nat) : ∀ (e : Expr), e.loose ≤ k → e.liftAt d k = e
  | .bvar i, h => by
    unfold Expr.loose at h; unfold Expr.liftAt
    rw [ite_eq_left (Nat.lt_of_succ_le h)]
  | .sort _, _ => rfl
  | .const _, _ => rfl
  | .litNat _, _ => rfl
  | .app f a, h => by
    simp only [Expr.loose, Nat.max_le] at h; unfold Expr.liftAt
    rw [liftAt_eq_of_loose_le d k f h.1, liftAt_eq_of_loose_le d k a h.2]
  | .lam t b, h => by
    simp only [Expr.loose, Nat.max_le] at h; unfold Expr.liftAt
    rw [liftAt_eq_of_loose_le d k t h.1, liftAt_eq_of_loose_le d (k + 1) b (by omega)]
  | .pi t b, h => by
    simp only [Expr.loose, Nat.max_le] at h; unfold Expr.liftAt
    rw [liftAt_eq_of_loose_le d k t h.1, liftAt_eq_of_loose_le d (k + 1) b (by omega)]
  | .letE t v b, h => by
    simp only [Expr.loose, Nat.max_le] at h; unfold Expr.liftAt
    rw [liftAt_eq_of_loose_le d k t h.1.1, liftAt_eq_of_loose_le d k v h.1.2,
        liftAt_eq_of_loose_le d (k + 1) b (by omega)]

/-- `psubst` depends only on `σ i` for indices `i < e.loose`. -/
theorem psubst_congr (σ1 σ2 : Nat → Expr) :
    ∀ (e : Expr), (∀ i, i < e.loose → σ1 i = σ2 i) → e.psubst σ1 = e.psubst σ2
  | .bvar i, h => h i (Nat.lt_succ_self i)
  | .sort _, _ => rfl
  | .const _, _ => rfl
  | .litNat _, _ => rfl
  | .app f a, h => by
    unfold Expr.psubst
    rw [psubst_congr σ1 σ2 f (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
        psubst_congr σ1 σ2 a (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
  | .lam t b, h => by
    unfold Expr.psubst
    rw [psubst_congr σ1 σ2 t (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))]
    congr 1
    apply psubst_congr
    intro i hi
    cases i with
    | zero => rfl
    | succ n =>
      unfold Expr.liftSub; dsimp only
      have hn : n < b.loose - 1 := by omega
      rw [h n (Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _))]
  | .pi t b, h => by
    unfold Expr.psubst
    rw [psubst_congr σ1 σ2 t (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))]
    congr 1
    apply psubst_congr
    intro i hi
    cases i with
    | zero => rfl
    | succ n =>
      unfold Expr.liftSub; dsimp only
      have hn : n < b.loose - 1 := by omega
      rw [h n (Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _))]
  | .letE t v b, h => by
    unfold Expr.psubst
    have htv := Nat.le_max_left (Nat.max t.loose v.loose) (b.loose - 1)
    rw [psubst_congr σ1 σ2 t (fun i hi => h i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)) htv)),
        psubst_congr σ1 σ2 v (fun i hi => h i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)) htv))]
    congr 1
    apply psubst_congr
    intro i hi
    cases i with
    | zero => rfl
    | succ n =>
      unfold Expr.liftSub; dsimp only
      have hn : n < b.loose - 1 := by omega
      rw [h n (Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _))]

/-- Identity substitution preserves every expression. -/
theorem psubst_id : ∀ (e : Expr), e.psubst .bvar = e
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ => rfl
  | .litNat _ => rfl
  | .app f a => by unfold Expr.psubst; rw [psubst_id f, psubst_id a]
  | .lam t b => by
    unfold Expr.psubst; rw [psubst_id t]
    have hsub : ∀ i, Expr.liftSub .bvar i = .bvar i := fun i => by cases i <;> rfl
    rw [psubst_congr _ _ b (fun i _ => hsub i), psubst_id b]
  | .pi t b => by
    unfold Expr.psubst; rw [psubst_id t]
    have hsub : ∀ i, Expr.liftSub .bvar i = .bvar i := fun i => by cases i <;> rfl
    rw [psubst_congr _ _ b (fun i _ => hsub i), psubst_id b]
  | .letE t v b => by
    unfold Expr.psubst; rw [psubst_id t, psubst_id v]
    have hsub : ∀ i, Expr.liftSub .bvar i = .bvar i := fun i => by cases i <;> rfl
    rw [psubst_congr _ _ b (fun i _ => hsub i), psubst_id b]

/-- Closed terms (`loose = 0`) ignore any delayed substitution context. -/
theorem denote_closed (e : Expr) (ctx : SubstEnv) (h : e.loose = 0) :
    Closure.denote ⟨e, ctx⟩ = e := by
  unfold Closure.denote
  rw [psubst_congr (SubstEnv.lookup ctx) .bvar e (fun i hi => by omega)]
  exact psubst_id e

private theorem testBit_mask25 (k : Nat) : Nat.testBit 33554431 k = decide (k < 25) := by
  change (2 ^ 25 - 1).testBit k = decide (k < 25)
  exact Nat.testBit_two_pow_sub_one 25 k

private theorem testBit_b25 (k : Nat) : Nat.testBit 33554432 k = decide (25 = k) := by
  change (2 ^ 25).testBit k = decide (25 = k)
  exact Nat.testBit_two_pow

private theorem testBit_b26 (k : Nat) : Nat.testBit 67108864 k = decide (26 = k) := by
  change (2 ^ 26).testBit k = decide (26 = k)
  exact Nat.testBit_two_pow

private theorem testBit_encodeFlags (id : Nat) (isOpen hasLev : Bool) (k : Nat) :
    (encodeFlags id isOpen hasLev).testBit k =
      ((id.testBit k && decide (k < 25)) ||
        (isOpen && decide (26 = k)) ||
        (hasLev && decide (25 = k))) := by
  unfold encodeFlags openBit ulevBit maskBits
  cases isOpen <;> cases hasLev <;>
    simp [Nat.testBit_or, Nat.testBit_and] <;>
    simp only [testBit_mask25, testBit_b25, testBit_b26]

/-- Track A invariant: `ULEV` (bit 25), `OPEN` (bit 26), and `MASK` (bits 0..24)
    are mutually disjoint in `encodeFlags` (pure `Nat.testBit`, zero axioms). -/
theorem encodeFlags_disjoint (id : Nat) (isOpen hasLev : Bool) :
    ((encodeFlags id isOpen hasLev &&& ulevBit) ≠ 0 ↔ hasLev = true) ∧
    ((encodeFlags id isOpen hasLev &&& openBit) ≠ 0 ↔ isOpen = true) ∧
    (encodeFlags id isOpen hasLev &&& maskBits) = (id &&& maskBits) := by
  have hbit_ne : ∀ (x m : Nat), x.testBit m = true → x ≠ 0 := by
    intro x m ht h0; subst h0; simp at ht
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      cases hh : hasLev
      · exfalso; apply h
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, testBit_encodeFlags, Nat.zero_testBit, hh]
        unfold ulevBit
        rw [show (1 <<< 25) = 33554432 by decide, testBit_b25]
        by_cases h25 : 25 = k
        · subst h25; simp
        · simp [h25]
      · rfl
    · intro hh
      apply hbit_ne _ 25
      rw [Nat.testBit_and, testBit_encodeFlags, hh]
      unfold ulevBit
      rw [show (1 <<< 25) = 33554432 by decide, testBit_b25]; simp
  · constructor
    · intro h
      cases ho : isOpen
      · exfalso; apply h
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, testBit_encodeFlags, Nat.zero_testBit, ho]
        unfold openBit
        rw [show (1 <<< 26) = 67108864 by decide, testBit_b26]
        by_cases h26 : 26 = k
        · subst h26; simp
        · simp [h26]
      · rfl
    · intro ho
      apply hbit_ne _ 26
      rw [Nat.testBit_and, testBit_encodeFlags, ho]
      unfold openBit
      rw [show (1 <<< 26) = 67108864 by decide, testBit_b26]; simp
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, testBit_encodeFlags, Nat.testBit_and]
    unfold maskBits
    rw [show (1 <<< 25 - 1) = 33554431 by decide, testBit_mask25]
    by_cases hk : k < 25
    · have h25 : 25 ≠ k := by omega
      have h26 : 26 ≠ k := by omega
      simp [hk, h25, h26]
    · simp [hk]

/-- `enter` extends the immutable environment with `arg.denote` at index `0`. -/
theorem enter_denote (body : Expr) (ctx : SubstEnv) (arg : Closure) :
    Closure.denote (Closure.enter body ctx arg) =
      body.psubst (fun | 0 => arg.denote | n + 1 => SubstEnv.lookup ctx n) := by
  unfold Closure.denote Closure.enter
  apply psubst_congr
  intro i _
  cases i <;> rfl

/-- `beta_block` pushes `k` arguments in application order, matching `k` `enter`s. -/
theorem pushBlock_eq (ctx : SubstEnv) (args : List Closure) :
    Closure.pushBlock ctx args = (args.map Closure.denote).reverse ++ ctx := by
  induction args generalizing ctx with
  | nil => rfl
  | cons a rest ih =>
    unfold Closure.pushBlock
    rw [ih (a.denote :: ctx)]
    simp [List.reverse_cons, List.append_assoc]

/-- Rewinding `FramePool` leaves every frame `< mark` untouched and immutable. -/
theorem framePool_rewind_safe (p : FramePool) (extra : List Expr) (i : Nat)
    (hi : i < p.frames.length) :
    (p.append extra).frames[i]? = p.frames[i]? ∧
    ((p.append extra).rewind p.frames.length).frames = p.frames := by
  constructor
  · unfold FramePool.append
    exact List.getElem?_append_left hi
  · unfold FramePool.append FramePool.rewind
    simp

/-- `same_closure` soundness: matching code and observable bindings imply equal denotations. -/
theorem sameFreeObs_sound (c1 c2 : Closure) (h : sameFreeObs c1 c2) :
    c1.denote = c2.denote := by
  rcases h with ⟨hc, hobs⟩
  unfold Closure.denote
  rw [← hc]
  exact psubst_congr _ _ c1.code hobs

/-- Saturation invariant: `loose >= 64` forces `freeMask = u64::MAX`. -/
theorem freeMask_sat : ∀ (e : Expr), e.loose ≥ 64 → e.freeMask = (1 <<< 64) - 1
  | .bvar i, h => by
    unfold Expr.loose at h; unfold Expr.freeMask
    rw [ite_eq_right (by omega : ¬ (i < 63))]
  | .sort _, h => by unfold Expr.loose at h; omega
  | .const _, h => by unfold Expr.loose at h; omega
  | .litNat _, h => by unfold Expr.loose at h; omega
  | .app _ _, h => by unfold Expr.loose at h; unfold Expr.freeMask; rw [ite_eq_left h]
  | .lam _ _, h => by unfold Expr.loose at h; unfold Expr.freeMask; rw [ite_eq_left h]
  | .pi _ _, h => by unfold Expr.loose at h; unfold Expr.freeMask; rw [ite_eq_left h]
  | .letE _ _ _, h => by unfold Expr.loose at h; unfold Expr.freeMask; rw [ite_eq_left h]

private theorem shift_bound (m n : Nat) (h : m < 2 ^ n) : m >>> 1 < 2 ^ (n - 1) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ n ≤ 2 ^ (n - 1) * 2 := by
    cases n with
    | zero => decide
    | succ k => simp [Nat.pow_succ]
  omega

private theorem body_shift_lt (b : Expr) (hbl : b.loose - 1 < 64)
    (ih : b.loose < 64 → b.freeMask < 2 ^ b.loose) : b.freeMask >>> 1 < 2 ^ (b.loose - 1) := by
  by_cases h64 : b.loose < 64
  · exact shift_bound b.freeMask b.loose (ih h64)
  · have heq : b.loose = 64 := by omega
    rw [freeMask_sat b (by omega), heq]
    decide

/-- Stronger invariant: `freeMask < 2 ^ loose` whenever `loose < 64`. -/
theorem freeMask_lt_pow : ∀ (e : Expr), e.loose < 64 → e.freeMask < 2 ^ e.loose
  | .bvar i, h => by
    unfold Expr.loose at h; unfold Expr.freeMask
    rw [ite_eq_left (by omega : i < 63), Nat.shiftLeft_eq, Nat.one_mul]
    show 2 ^ i < 2 ^ (i + 1)
    rw [Nat.pow_succ]
    have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
    omega
  | .sort _, _ => by unfold Expr.freeMask Expr.loose; exact Nat.zero_lt_one
  | .const _, _ => by unfold Expr.freeMask Expr.loose; exact Nat.zero_lt_one
  | .litNat _, _ => by unfold Expr.freeMask Expr.loose; exact Nat.zero_lt_one
  | .app f a, h => by
    unfold Expr.loose at h; unfold Expr.freeMask
    rw [ite_eq_right (by omega : ¬ (Nat.max f.loose a.loose ≥ 64))]
    have hfl := Nat.le_max_left f.loose a.loose
    have hal := Nat.le_max_right f.loose a.loose
    have hf := Nat.lt_of_lt_of_le (freeMask_lt_pow f (Nat.lt_of_le_of_lt hfl h))
      (Nat.pow_le_pow_right (by decide) hfl)
    have ha := Nat.lt_of_lt_of_le (freeMask_lt_pow a (Nat.lt_of_le_of_lt hal h))
      (Nat.pow_le_pow_right (by decide) hal)
    exact Nat.or_lt_two_pow hf ha
  | .lam t b, h => by
    unfold Expr.loose at h; unfold Expr.freeMask
    rw [ite_eq_right (by omega : ¬ (Nat.max t.loose (b.loose - 1) ≥ 64))]
    have htl := Nat.le_max_left t.loose (b.loose - 1)
    have hbl := Nat.le_max_right t.loose (b.loose - 1)
    have ht := Nat.lt_of_lt_of_le (freeMask_lt_pow t (Nat.lt_of_le_of_lt htl h))
      (Nat.pow_le_pow_right (by decide) htl)
    have hb := Nat.lt_of_lt_of_le (body_shift_lt b (Nat.lt_of_le_of_lt hbl h) (freeMask_lt_pow b))
      (Nat.pow_le_pow_right (by decide) hbl)
    exact Nat.or_lt_two_pow ht hb
  | .pi t b, h => by
    unfold Expr.loose at h; unfold Expr.freeMask
    rw [ite_eq_right (by omega : ¬ (Nat.max t.loose (b.loose - 1) ≥ 64))]
    have htl := Nat.le_max_left t.loose (b.loose - 1)
    have hbl := Nat.le_max_right t.loose (b.loose - 1)
    have ht := Nat.lt_of_lt_of_le (freeMask_lt_pow t (Nat.lt_of_le_of_lt htl h))
      (Nat.pow_le_pow_right (by decide) htl)
    have hb := Nat.lt_of_lt_of_le (body_shift_lt b (Nat.lt_of_le_of_lt hbl h) (freeMask_lt_pow b))
      (Nat.pow_le_pow_right (by decide) hbl)
    exact Nat.or_lt_two_pow ht hb
  | .letE t v b, h => by
    unfold Expr.loose at h; unfold Expr.freeMask
    rw [ite_eq_right (by omega : ¬ (Nat.max (Nat.max t.loose v.loose) (b.loose - 1) ≥ 64))]
    have htv := Nat.le_max_left (Nat.max t.loose v.loose) (b.loose - 1)
    have htl := Nat.le_trans (Nat.le_max_left t.loose v.loose) htv
    have hvl := Nat.le_trans (Nat.le_max_right t.loose v.loose) htv
    have hbl := Nat.le_max_right (Nat.max t.loose v.loose) (b.loose - 1)
    have ht := Nat.lt_of_lt_of_le (freeMask_lt_pow t (Nat.lt_of_le_of_lt htl h))
      (Nat.pow_le_pow_right (by decide) htl)
    have hv := Nat.lt_of_lt_of_le (freeMask_lt_pow v (Nat.lt_of_le_of_lt hvl h))
      (Nat.pow_le_pow_right (by decide) hvl)
    have hb := Nat.lt_of_lt_of_le (body_shift_lt b (Nat.lt_of_le_of_lt hbl h) (freeMask_lt_pow b))
      (Nat.pow_le_pow_right (by decide) hbl)
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow ht hv) hb

/-- Closed-mask invariant: `loose = 0` forces `freeMask = 0`. -/
theorem freeMask_zero (e : Expr) (h : e.loose = 0) : e.freeMask = 0 := by
  have hlt := freeMask_lt_pow e (by omega)
  rw [h] at hlt
  change e.freeMask < 1 at hlt
  omega

private theorem infer_fallback {env : Nat → Option EnvEntry} {Γ : List Expr} {e T : Expr}
    (hinf : ∀ T', inferExpr env Γ e = some T' → HasType env Γ e T')
    (h : (match inferExpr env Γ e with | some T' => decide (T' = T) | none => false) = true) :
    HasType env Γ e T := by
  cases heq : inferExpr env Γ e with
  | none => rw [heq] at h; cases h
  | some T' =>
    rw [heq] at h
    exact (of_decide_eq_true h) ▸ hinf T' heq

mutual
  /-- Mutual soundness of bidirectional `checkExpr` and `inferExpr`. -/
  theorem checkExpr_sound (env : Nat → Option EnvEntry) (Γ : List Expr) :
      ∀ (e T : Expr), checkExpr env Γ e T = true → HasType env Γ e T
    | .lam A b, .pi A' B, h => by
      simp [checkExpr] at h
      rcases h with ⟨hA, hb⟩
      subst hA
      exact .lam_check (checkExpr_sound env (A :: Γ) b B hb)
    | .letE A v b, T, h => by
      simp [checkExpr] at h
      exact .letE_check (checkExpr_sound env Γ v A h.1) (checkExpr_sound env (A :: Γ) b T h.2)
    | .bvar i, T, h => by unfold checkExpr at h; exact infer_fallback (inferExpr_sound env Γ (.bvar i)) h
    | .sort l, T, h => by unfold checkExpr at h; exact infer_fallback (inferExpr_sound env Γ (.sort l)) h
    | .const id, T, h => by unfold checkExpr at h; exact infer_fallback (inferExpr_sound env Γ (.const id)) h
    | .litNat n, T, h => by unfold checkExpr at h; exact infer_fallback (inferExpr_sound env Γ (.litNat n)) h
    | .app f a, T, h => by unfold checkExpr at h; exact infer_fallback (inferExpr_sound env Γ (.app f a)) h
    | .pi A B, T, h => by unfold checkExpr at h; exact infer_fallback (inferExpr_sound env Γ (.pi A B)) h
    | .lam A b, .bvar _, h
    | .lam A b, .sort _, h
    | .lam A b, .const _, h
    | .lam A b, .app _ _, h
    | .lam A b, .lam _ _, h
    | .lam A b, .letE _ _ _, h
    | .lam A b, .litNat _, h => by
      unfold checkExpr at h; exact infer_fallback (inferExpr_sound env Γ (.lam A b)) h

  theorem inferExpr_sound (env : Nat → Option EnvEntry) (Γ : List Expr) :
      ∀ (e T : Expr), inferExpr env Γ e = some T → HasType env Γ e T
    | .bvar i, T, h => by
      unfold inferExpr at h
      cases hg : Γ[i]? with
      | none => simp [hg] at h
      | some U => simp [hg] at h; subst h; exact .var hg
    | .sort l, T, h => by
      unfold inferExpr at h; simp at h; subst h; exact .sort
    | .const id, T, h => by
      unfold inferExpr at h
      cases hc : env id with
      | none => simp [hc] at h
      | some entry => simp [hc] at h; subst h; exact .const hc
    | .litNat n, T, h => by
      unfold inferExpr at h; simp at h; subst h; exact .litNat
    | .app f a, T, h => by
      unfold inferExpr at h
      cases hf : inferExpr env Γ f with
      | none => simp [hf] at h
      | some ft =>
        cases ft with
        | pi A B =>
          simp [hf] at h
          rcases h with ⟨ha, hT⟩
          subst hT
          exact .app (inferExpr_sound env Γ f (.pi A B) hf) (checkExpr_sound env Γ a A ha)
        | _ => simp [hf] at h
    | .lam A b, T, h => by
      unfold inferExpr at h
      cases hA : inferExpr env Γ A with
      | none => simp [hA] at h
      | some At =>
        cases At with
        | sort l =>
          cases hb : inferExpr env (A :: Γ) b with
          | none => simp [hA, hb] at h
          | some B =>
            simp [hA, hb] at h
            subst h
            exact .lam (inferExpr_sound env Γ A (.sort l) hA) (inferExpr_sound env (A :: Γ) b B hb)
        | _ => simp [hA] at h
    | .pi A B, T, h => by
      unfold inferExpr at h
      cases hA : inferExpr env Γ A with
      | none => simp [hA] at h
      | some At =>
        cases At with
        | sort l1 =>
          cases hB : inferExpr env (A :: Γ) B with
          | none => simp [hA, hB] at h
          | some Bt =>
            cases Bt with
            | sort l2 =>
              simp [hA, hB] at h
              subst h
              exact .pi (inferExpr_sound env Γ A (.sort l1) hA) (inferExpr_sound env (A :: Γ) B (.sort l2) hB)
            | _ => simp [hA, hB] at h
        | _ => simp [hA] at h
    | .letE A v b, T, h => by
      unfold inferExpr at h
      cases hA : inferExpr env Γ A with
      | none => simp [hA] at h
      | some At =>
        cases At with
        | sort l =>
          simp [hA] at h
          rcases h with ⟨hv, hrest⟩
          cases hB : inferExpr env (A :: Γ) b with
          | none => simp [hB] at hrest
          | some B =>
            simp [hB] at hrest
            subst hrest
            exact .letE (inferExpr_sound env Γ A (.sort l) hA)
              (checkExpr_sound env Γ v A hv) (inferExpr_sound env (A :: Γ) b B hB)
        | _ => simp [hA] at h
end

theorem check_infer_sound (env : Nat → Option EnvEntry) : checkInferSoundSpec env :=
  ⟨checkExpr_sound env, inferExpr_sound env⟩

/-- Exported Spec 1 proof. -/
theorem proved_closures : ClosureSoundnessSpec :=
  ⟨encodeFlags_disjoint, denote_closed, enter_denote, pushBlock_eq,
   framePool_rewind_safe, sameFreeObs_sound, freeMask_sat, freeMask_zero, check_infer_sound⟩

end LambKernelV2.Proofs
