import LambKernelV2.Specs.Spec
import LambKernelV2.Specs.Guarantee
import LambKernelV2.Specs.V6Specs
import LambKernelV2.Proofs.Closures
import LambKernelV2.Proofs.ParallelEnv

/-!
# LambKernelV2 V6 Proofs (`Proofs/V6Proofs.lean`)

Unconditional proofs for:
- (a) Merkle declaration-cache soundness & transitive invalidation
- (b) Arena-relabeling (BFS packing) isomorphism
- (c) Work-stealing parallel scheduler order-independence
- (d) Reconciliation of frozen `Specs/Spec.lean`'s `Expr.subst0`
-/

namespace LambKernelV2.Proofs

open LambKernelV2.Specs

/-! ## (a) Merkle Declaration-Cache Soundness & Invalidation -/

/-- Exact-payload collision guard guarantees cache-hit soundness unconditionally. -/
theorem merkle_hit_sound_guarded (h : HashFn) (oracle : MerkleKey → Bool)
    (cache : List MerkleEntry) (k : MerkleKey) (out : Bool)
    (hvalid : MerkleCacheValid h oracle cache)
    (hhit : merkleLookup h true k cache = some out) :
    out = oracle k := by
  induction cache with
  | nil => cases hhit
  | cons e rest ih =>
    unfold merkleLookup at hhit
    by_cases hc : e.hash = h k ∧ (!true || decide (e.key = k))
    · rw [ite_eq_left hc] at hhit
      cases hhit
      have hk : e.key = k := of_decide_eq_true (by simpa using hc.2)
      have he := hvalid e (List.mem_cons_self ..)
      rw [he.2, hk]
    · rw [ite_eq_right hc] at hhit
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem e hx)) hhit

/-- Without exact-payload guard, cache-hit soundness holds under `CollisionFree h`. -/
theorem merkle_hit_sound_crypto_corollary (h : HashFn) (oracle : MerkleKey → Bool)
    (cache : List MerkleEntry) (k : MerkleKey) (out : Bool)
    (hcf : CollisionFree h)
    (hvalid : MerkleCacheValid h oracle cache)
    (hhit : merkleLookup h false k cache = some out) :
    out = oracle k := by
  induction cache with
  | nil => cases hhit
  | cons e rest ih =>
    unfold merkleLookup at hhit
    by_cases hc : e.hash = h k ∧ (!false || decide (e.key = k))
    · rw [ite_eq_left hc] at hhit
      cases hhit
      have he := hvalid e (List.mem_cons_self ..)
      have hk : e.key = k := hcf e.key k (he.1.symm.trans hc.1)
      rw [he.2, hk]
    · rw [ite_eq_right hc] at hhit
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem e hx)) hhit

/-- Guarded lookup never aliases across distinct keys (payload, levelParams,
    depHashes, compatLean4, or ruleFlags). -/
theorem merkle_no_alias_guarded (h : HashFn) (e : MerkleEntry) (k : MerkleKey)
    (hne : k ≠ e.key) : merkleLookup h true k [e] = none := by
  simp only [merkleLookup]
  rw [ite_eq_right]
  intro ⟨_, hg⟩
  have hk : e.key = k := of_decide_eq_true (by simpa using hg)
  exact hne hk.symm

/-- Unguarded lookup never aliases under `CollisionFree h` and valid entry hash. -/
theorem merkle_no_alias_crypto (h : HashFn) (e : MerkleEntry) (k : MerkleKey)
    (hcf : CollisionFree h) (he : e.hash = h e.key) (hne : k ≠ e.key) :
    merkleLookup h false k [e] = none := by
  simp only [merkleLookup]
  rw [ite_eq_right]
  intro ⟨hh, _⟩
  exact hne (hcf k e.key (hh.symm.trans he))

private theorem list_map_inj {α β : Type} {f : α → β} {l1 l2 : List α}
    (hinj : ∀ a ∈ l1, ∀ b, f a = f b → a = b) (hmap : l1.map f = l2.map f) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp at hmap ⊢
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hmap
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hxy := hinj x (List.mem_cons_self ..) y hmap.1
      have hxs := ih (fun a ha b hab => hinj a (List.mem_cons_of_mem x ha) b hab) hmap.2
      rw [hxy, hxs]

/-- Exact recursive digest is unconditionally injective on `DeclDag`. -/
theorem declDag_digest_inj : ∀ (d1 d2 : DeclDag), d1.digest = d2.digest → d1 = d2
  | .node p1 l1 c1 f1 deps1, .node p2 l2 c2 f2 deps2, heq => by
    simp only [DeclDag.digest, ExactDigest.mk.injEq] at heq
    rcases heq with ⟨hp, hl, hc, hf, hdeps⟩
    subst hp; subst hl; subst hc; subst hf
    congr 1
    exact list_map_inj (fun a ha b hab => declDag_digest_inj a b hab) hdeps

/-- Under `CollisionFree h`, root Merkle hash is injective on the entire DAG:
    modifying ANY transitive dependency, level param, policy, or flag changes the root hash. -/
theorem declDag_merkle_inj (h : HashFn) (hcf : CollisionFree h) :
    ∀ (d1 d2 : DeclDag), h (d1.merkleKey h) = h (d2.merkleKey h) → d1 = d2
  | .node p1 l1 c1 f1 deps1, .node p2 l2 c2 f2 deps2, heq => by
    have hk := hcf _ _ heq
    simp only [DeclDag.merkleKey, MerkleKey.mk.injEq] at hk
    rcases hk with ⟨hp, hl, hdeps, hc, hf⟩
    subst hp; subst hl; subst hc; subst hf
    congr 1
    exact list_map_inj (fun a _ b hab => declDag_merkle_inj h hcf a b hab) hdeps

/-- Distinct keys with distinct policy, deps, level params, payload, or rule flags
    cannot collide under `exactGuard = true` (explicit specialization). -/
theorem merkle_cross_policy_invalidated (h : HashFn) (k1 k2 : MerkleKey)
    (e : MerkleEntry) (he : e.key = k1) (hpol : k1.compatLean4 ≠ k2.compatLean4) :
    merkleLookup h true k2 [e] = none := by
  apply merkle_no_alias_guarded
  intro heq
  exact hpol (congrArg MerkleKey.compatLean4 (he.symm.trans heq.symm))

theorem merkle_cross_dep_invalidated (h : HashFn) (k1 k2 : MerkleKey)
    (e : MerkleEntry) (he : e.key = k1) (hdep : k1.depHashes ≠ k2.depHashes) :
    merkleLookup h true k2 [e] = none := by
  apply merkle_no_alias_guarded
  intro heq
  exact hdep (congrArg MerkleKey.depHashes (he.symm.trans heq.symm))

theorem merkle_cross_lparam_invalidated (h : HashFn) (k1 k2 : MerkleKey)
    (e : MerkleEntry) (he : e.key = k1) (hlp : k1.levelParams ≠ k2.levelParams) :
    merkleLookup h true k2 [e] = none := by
  apply merkle_no_alias_guarded
  intro heq
  exact hlp (congrArg MerkleKey.levelParams (he.symm.trans heq.symm))

/-! ## (b) Arena-Relabeling (BFS Packing) Isomorphism -/

/-- Arena isomorphism preserves exact fuel-bounded decoding at every valid node ID. -/
theorem arenaIso_decode_eq (a1 a2 : Arena) (iso : ArenaIso a1 a2) (hcl : ArenaClosed a1) :
    ∀ (fuel i : Nat), i < a1.length → decodeAt a2 fuel (iso.fwd i) = decodeAt a1 fuel i
  | 0, _, _ => rfl
  | fuel + 1, i, hi => by
    unfold decodeAt
    have h1 : a1[i]? = some a1[i] := List.getElem?_eq_getElem hi
    have hch := hcl i a1[i] h1
    rw [h1, iso.preserves i a1[i] h1]
    cases hn : a1[i] with
    | bvar k | sort l | const id | litNat n => rfl
    | app f x =>
      rw [hn] at hch
      simp only [Option.bind, relabelNode, decodeNode,
        arenaIso_decode_eq a1 a2 iso hcl fuel f hch.1,
        arenaIso_decode_eq a1 a2 iso hcl fuel x hch.2]
    | lam t b =>
      rw [hn] at hch
      simp only [Option.bind, relabelNode, decodeNode,
        arenaIso_decode_eq a1 a2 iso hcl fuel t hch.1,
        arenaIso_decode_eq a1 a2 iso hcl fuel b hch.2]
    | pi t b =>
      rw [hn] at hch
      simp only [Option.bind, relabelNode, decodeNode,
        arenaIso_decode_eq a1 a2 iso hcl fuel t hch.1,
        arenaIso_decode_eq a1 a2 iso hcl fuel b hch.2]
    | letE t v b =>
      rw [hn] at hch
      simp only [Option.bind, relabelNode, decodeNode,
        arenaIso_decode_eq a1 a2 iso hcl fuel t hch.1,
        arenaIso_decode_eq a1 a2 iso hcl fuel v hch.2.1,
        arenaIso_decode_eq a1 a2 iso hcl fuel b hch.2.2]

theorem arenaIso_subst0_eq (a1 a2 : Arena) (iso : ArenaIso a1 a2) (fuel i j : Nat)
    (ei ej : Expr) (hcl : ArenaClosed a1) (hi : i < a1.length) (hj : j < a1.length)
    (hei : decodeAt a1 fuel i = some ei) (hej : decodeAt a1 fuel j = some ej) :
    ∃ ei' ej', decodeAt a2 fuel (iso.fwd i) = some ei' ∧
      decodeAt a2 fuel (iso.fwd j) = some ej' ∧
      stdSubst0 ei' ej' = stdSubst0 ei ej := by
  refine ⟨ei, ej, ?_, ?_, rfl⟩
  · rw [arenaIso_decode_eq a1 a2 iso hcl fuel i hi, hei]
  · rw [arenaIso_decode_eq a1 a2 iso hcl fuel j hj, hej]

theorem arenaIso_hasType_iff (env : Nat → Option EnvEntry) (Γ : List Expr)
    (a1 a2 : Arena) (iso : ArenaIso a1 a2) (fuel i j : Nat) (ei ej : Expr)
    (hcl : ArenaClosed a1) (hi : i < a1.length) (hj : j < a1.length)
    (hei : decodeAt a1 fuel i = some ei) (hej : decodeAt a1 fuel j = some ej) :
    HasType env Γ ei ej ↔
      ∃ ei' ej', decodeAt a2 fuel (iso.fwd i) = some ei' ∧
        decodeAt a2 fuel (iso.fwd j) = some ej' ∧ HasType env Γ ei' ej' := by
  rw [arenaIso_decode_eq a1 a2 iso hcl fuel i hi, arenaIso_decode_eq a1 a2 iso hcl fuel j hj,
      hei, hej]
  constructor
  · intro ht; exact ⟨ei, ej, rfl, rfl, ht⟩
  · rintro ⟨_, _, h1, h2, ht⟩; cases h1; cases h2; exact ht

theorem arenaIso_infer_eq (env : Nat → Option EnvEntry) (Γ : List Expr)
    (a1 a2 : Arena) (iso : ArenaIso a1 a2) (fuel i : Nat)
    (hcl : ArenaClosed a1) (hi : i < a1.length) :
    (decodeAt a2 fuel (iso.fwd i)).bind (inferExprStd env Γ) =
      (decodeAt a1 fuel i).bind (inferExprStd env Γ) := by
  rw [arenaIso_decode_eq a1 a2 iso hcl fuel i hi]

theorem arenaIso_check_eq (env : Nat → Option EnvEntry) (Γ : List Expr)
    (a1 a2 : Arena) (iso : ArenaIso a1 a2) (fuel i : Nat) (T : Expr)
    (hcl : ArenaClosed a1) (hi : i < a1.length) :
    (decodeAt a2 fuel (iso.fwd i)).map (fun e => checkExprStd env Γ e T) =
      (decodeAt a1 fuel i).map (fun e => checkExprStd env Γ e T) := by
  rw [arenaIso_decode_eq a1 a2 iso hcl fuel i hi]

/-- Composition of two arena isomorphisms is an arena isomorphism. -/
def ArenaIso.comp {a1 a2 a3 : Arena} (i1 : ArenaIso a1 a2) (i2 : ArenaIso a2 a3) :
    ArenaIso a1 a3 where
  fwd x := i2.fwd (i1.fwd x)
  inv z := i1.inv (i2.inv z)
  leftInv x hx := by rw [i2.leftInv (i1.fwd x) (i1.inBounds x hx), i1.leftInv x hx]
  rightInv z hz := by rw [i1.rightInv (i2.inv z) (i2.invBounds z hz), i2.rightInv z hz]
  inBounds x hx := i2.inBounds (i1.fwd x) (i1.inBounds x hx)
  invBounds z hz := i1.invBounds (i2.inv z) (i2.invBounds z hz)
  preserves x n hx := by
    have h2 := i2.preserves (i1.fwd x) (relabelNode i1.fwd n) (i1.preserves x n hx)
    have hrel : relabelNode i2.fwd (relabelNode i1.fwd n) = relabelNode (fun k => i2.fwd (i1.fwd k)) n := by
      cases n <;> rfl
    rwa [hrel] at h2

theorem proved_merkle_cache : MerkleCacheSpec :=
  ⟨merkle_hit_sound_guarded, merkle_hit_sound_crypto_corollary,
   merkle_no_alias_guarded, merkle_no_alias_crypto,
   declDag_digest_inj, fun h d1 d2 hcf heq => declDag_merkle_inj h hcf d1 d2 heq⟩

theorem proved_arena_iso : ArenaIsoSpec :=
  ⟨fun a1 a2 iso fuel i hcl hi => arenaIso_decode_eq a1 a2 iso hcl fuel i hi,
   fun a1 a2 iso fuel i j ei ej hcl hi hj hei hej =>
     arenaIso_subst0_eq a1 a2 iso fuel i j ei ej hcl hi hj hei hej,
   fun env Γ a1 a2 iso fuel i j ei ej hcl hi hj hei hej =>
     arenaIso_hasType_iff env Γ a1 a2 iso fuel i j ei ej hcl hi hj hei hej,
   fun env Γ a1 a2 iso fuel i hcl hi => arenaIso_infer_eq env Γ a1 a2 iso fuel i hcl hi,
   fun env Γ a1 a2 iso fuel i T hcl hi => arenaIso_check_eq env Γ a1 a2 iso fuel i T hcl hi⟩

/-! ## (c) Work-Stealing Parallel Scheduler Soundness -/

theorem worksteal_perm_invariant (chk : CheckFn) (pref s1 s2 : List DeclItem)
    (hp : s1.Perm s2) :
    (∀ d, acceptedIn chk pref s1 d ↔ acceptedIn chk pref s2 d) ∧
    (∀ d, rejectedIn chk pref s1 d ↔ rejectedIn chk pref s2 d) ∧
    batchOutcome chk pref s1 = batchOutcome chk pref s2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro d; unfold acceptedIn runSchedule
    exact (hp.map (fun x => (x, chk pref x))).mem_iff
  · intro d; unfold rejectedIn runSchedule
    exact (hp.map (fun x => (x, chk pref x))).mem_iff
  · unfold batchOutcome
    cases h1 : s1.all (fun d => chk pref d)
    · symm; rw [Bool.eq_false_iff]; intro h2
      rw [List.all_eq_true] at h2
      rw [List.all_eq_false] at h1
      rcases h1 with ⟨d, hd, hfd⟩
      exact hfd (h2 d (hp.subset hd))
    · symm; rw [List.all_eq_true]
      rw [List.all_eq_true] at h1
      intro d hd
      exact h1 d (hp.symm.subset hd)

theorem worksteal_fail_closed (chk : CheckFn) (pref s : List DeclItem) (d : DeclItem)
    (hmem : d ∈ s) (hfail : chk pref d = false) :
    batchOutcome chk pref s = false := by
  unfold batchOutcome
  rw [List.all_eq_false]
  exact ⟨d, hmem, by simp [hfail]⟩

theorem worksteal_implies_serial (chk : CheckFn) (pref stratum s : List DeclItem)
    (hp : s.Perm stratum)
    (hframe : ∀ d ∈ stratum, ∀ p_ext, prefixClosed pref.length d → chk (pref ++ p_ext) d = chk pref d)
    (hclosed : ∀ d ∈ stratum, prefixClosed pref.length d)
    (hok : batchOutcome chk pref s = true) :
    serialCheck chk pref stratum = true := by
  apply parallel_stratum_implies_serial chk pref stratum hframe hclosed
  intro d hd
  unfold batchOutcome at hok
  rw [List.all_eq_true] at hok
  exact hok d (hp.symm.subset hd)

theorem worksteal_trace_sound (chk : CheckFn) (pref tasks : List DeclItem)
    (tr : WorkStealTrace) (hp : (tr.map Prod.snd).Perm tasks) :
    (∀ d, acceptedIn chk pref (tr.map Prod.snd) d ↔ acceptedIn chk pref tasks d) ∧
    (∀ d, rejectedIn chk pref (tr.map Prod.snd) d ↔ rejectedIn chk pref tasks d) ∧
    batchOutcome chk pref (tr.map Prod.snd) = batchOutcome chk pref tasks :=
  worksteal_perm_invariant chk pref (tr.map Prod.snd) tasks hp

theorem proved_worksteal : WorkStealSpec :=
  ⟨worksteal_perm_invariant, worksteal_fail_closed,
   worksteal_implies_serial, worksteal_trace_sound⟩

/-! ## (d) Reconciliation of Frozen `Specs/Spec.lean`'s `Expr.subst0` -/

/-- Exact relation: frozen `Expr.subst0` simply reverses the parameter order of
    standard single substitution `stdSubst0`. -/
theorem expr_subst0_is_swapped (a b : Expr) : Expr.subst0 a b = stdSubst0 b a := rfl

/-- Explicit witness showing dot-notation `B.subst0 a` differs from `stdSubst0 B a`. -/
theorem expr_subst0_dot_mismatch_witness : ∃ B a, B.subst0 a ≠ stdSubst0 B a :=
  ⟨.bvar 0, .bvar 1, by decide⟩

private def substAtSub (k : Nat) (arg : Expr) : Nat → Expr := fun i =>
  if i = k then arg.liftAt k 0
  else if i > k then .bvar (i - 1)
  else .bvar i

private theorem liftAt_liftAt_zero (e : Expr) (k : Nat) :
    (e.liftAt k 0).liftAt 1 0 = e.liftAt (k + 1) 0 := by
  have go : ∀ (c : Nat) (x : Expr), (x.liftAt k c).liftAt 1 c = x.liftAt (k + 1) c := by
    intro c x
    induction x generalizing c with
    | bvar i =>
      simp only [Expr.liftAt]
      by_cases hi : i < c
      · simp only [hi, ↓reduceIte, Expr.liftAt]
      · simp only [hi, ↓reduceIte, Expr.liftAt, show ¬(i + k < c) by omega]
        exact congrArg Expr.bvar (by omega)
    | sort _ | const _ | litNat _ => rfl
    | app f a ihf iha =>
      simp only [Expr.liftAt]; rw [ihf c, iha c]
    | lam t b iht ihb =>
      simp only [Expr.liftAt]; rw [iht c, ihb (c + 1)]
    | pi t b iht ihb =>
      simp only [Expr.liftAt]; rw [iht c, ihb (c + 1)]
    | letE t v b iht ihv ihb =>
      simp only [Expr.liftAt]; rw [iht c, ihv c, ihb (c + 1)]
  exact go 0 e

private theorem liftSub_substAtSub (k : Nat) (arg : Expr) (i : Nat) :
    Expr.liftSub (substAtSub k arg) i = substAtSub (k + 1) arg i := by
  cases i with
  | zero => simp [Expr.liftSub, substAtSub]
  | succ n =>
    unfold Expr.liftSub substAtSub
    by_cases h1 : n = k
    · subst h1; simp [liftAt_liftAt_zero]
    · by_cases h2 : n > k
      · have hgt : n + 1 > k + 1 := by omega
        have hne : n + 1 ≠ k + 1 := by omega
        simp only [h1, h2, hne, hgt, ↓reduceIte, Expr.liftAt]
        have : ¬(n - 1 < 0) := by omega
        simp only [this, ↓reduceIte]
        congr 1; omega
      · have hlt : n < k := by omega
        have hngt : ¬(n + 1 > k + 1) := by omega
        simp [h1, h2, hngt, Expr.liftAt]

private theorem psubst_substAtSub (k : Nat) (arg : Expr) :
    ∀ (e : Expr), e.psubst (substAtSub k arg) = substAt k arg e
  | .bvar i => rfl
  | .sort _ => rfl
  | .const _ => rfl
  | .litNat _ => rfl
  | .app f a => by unfold Expr.psubst substAt; rw [psubst_substAtSub k arg f, psubst_substAtSub k arg a]
  | .lam t b => by
    unfold Expr.psubst substAt; rw [psubst_substAtSub k arg t]
    congr 1
    rw [psubst_congr _ _ b (fun i _ => liftSub_substAtSub k arg i), psubst_substAtSub (k + 1) arg b]
  | .pi t b => by
    unfold Expr.psubst substAt; rw [psubst_substAtSub k arg t]
    congr 1
    rw [psubst_congr _ _ b (fun i _ => liftSub_substAtSub k arg i), psubst_substAtSub (k + 1) arg b]
  | .letE t v b => by
    unfold Expr.psubst substAt; rw [psubst_substAtSub k arg t, psubst_substAtSub k arg v]
    congr 1
    rw [psubst_congr _ _ b (fun i _ => liftSub_substAtSub k arg i), psubst_substAtSub (k + 1) arg b]

private theorem liftAt_zero_id_at (c : Nat) : ∀ (e : Expr), e.liftAt 0 c = e
  | .bvar i => by unfold Expr.liftAt; by_cases hi : i < c <;> simp [hi]
  | .sort _ => rfl
  | .const _ => rfl
  | .litNat _ => rfl
  | .app f a => by unfold Expr.liftAt; rw [liftAt_zero_id_at c f, liftAt_zero_id_at c a]
  | .lam t b => by unfold Expr.liftAt; rw [liftAt_zero_id_at c t, liftAt_zero_id_at (c + 1) b]
  | .pi t b => by unfold Expr.liftAt; rw [liftAt_zero_id_at c t, liftAt_zero_id_at (c + 1) b]
  | .letE t v b => by
    unfold Expr.liftAt
    rw [liftAt_zero_id_at c t, liftAt_zero_id_at c v, liftAt_zero_id_at (c + 1) b]

private theorem liftAt_zero_id (e : Expr) : e.liftAt 0 0 = e :=
  liftAt_zero_id_at 0 e

/-- `stdSubst0` agrees unconditionally with capture-avoiding recursive `substAt 0`. -/
theorem stdSubst0_eq_substAt0 (body arg : Expr) : stdSubst0 body arg = substAt 0 arg body := by
  unfold stdSubst0
  rw [← psubst_substAtSub 0 arg body]
  apply psubst_congr
  intro i _
  cases i with
  | zero => simp [substAtSub, liftAt_zero_id]
  | succ n => simp [substAtSub]

private theorem inferStd_fallback {env : Nat → Option EnvEntry} {Γ : List Expr} {e T : Expr}
    (hinf : ∀ T', inferExprStd env Γ e = some T' → HasTypeStd env Γ e T')
    (h : (match inferExprStd env Γ e with | some T' => decide (T' = T) | none => false) = true) :
    HasTypeStd env Γ e T := by
  cases heq : inferExprStd env Γ e with
  | none => rw [heq] at h; cases h
  | some T' =>
    rw [heq] at h
    exact (of_decide_eq_true h) ▸ hinf T' heq

mutual
  theorem checkExprStd_sound (env : Nat → Option EnvEntry) (Γ : List Expr) :
      ∀ (e T : Expr), checkExprStd env Γ e T = true → HasTypeStd env Γ e T
    | .lam A b, .pi A' B, h => by
      simp [checkExprStd] at h
      rcases h with ⟨hA, hb⟩; subst hA
      exact .lam_check (checkExprStd_sound env (A :: Γ) b B hb)
    | .letE A v b, T, h => by
      simp [checkExprStd] at h
      exact .letE_check (checkExprStd_sound env Γ v A h.1) (checkExprStd_sound env (A :: Γ) b T h.2)
    | .bvar i, T, h => by unfold checkExprStd at h; exact inferStd_fallback (inferExprStd_sound env Γ (.bvar i)) h
    | .sort l, T, h => by unfold checkExprStd at h; exact inferStd_fallback (inferExprStd_sound env Γ (.sort l)) h
    | .const id, T, h => by unfold checkExprStd at h; exact inferStd_fallback (inferExprStd_sound env Γ (.const id)) h
    | .litNat n, T, h => by unfold checkExprStd at h; exact inferStd_fallback (inferExprStd_sound env Γ (.litNat n)) h
    | .app f a, T, h => by unfold checkExprStd at h; exact inferStd_fallback (inferExprStd_sound env Γ (.app f a)) h
    | .pi A B, T, h => by unfold checkExprStd at h; exact inferStd_fallback (inferExprStd_sound env Γ (.pi A B)) h
    | .lam A b, .bvar _, h
    | .lam A b, .sort _, h
    | .lam A b, .const _, h
    | .lam A b, .app _ _, h
    | .lam A b, .lam _ _, h
    | .lam A b, .letE _ _ _, h
    | .lam A b, .litNat _, h => by
      unfold checkExprStd at h; exact inferStd_fallback (inferExprStd_sound env Γ (.lam A b)) h

  theorem inferExprStd_sound (env : Nat → Option EnvEntry) (Γ : List Expr) :
      ∀ (e T : Expr), inferExprStd env Γ e = some T → HasTypeStd env Γ e T
    | .bvar i, T, h => by
      unfold inferExprStd at h
      cases hg : Γ[i]? with
      | none => simp [hg] at h
      | some U => simp [hg] at h; subst h; exact .var hg
    | .sort l, T, h => by unfold inferExprStd at h; simp at h; subst h; exact .sort
    | .const id, T, h => by
      unfold inferExprStd at h
      cases hc : env id with
      | none => simp [hc] at h
      | some entry => simp [hc] at h; subst h; exact .const hc
    | .litNat n, T, h => by unfold inferExprStd at h; simp at h; subst h; exact .litNat
    | .app f a, T, h => by
      unfold inferExprStd at h
      cases hf : inferExprStd env Γ f with
      | none => simp [hf] at h
      | some ft =>
        cases ft with
        | pi A B =>
          simp [hf] at h; rcases h with ⟨ha, hT⟩; subst hT
          exact .app (inferExprStd_sound env Γ f (.pi A B) hf) (checkExprStd_sound env Γ a A ha)
        | _ => simp [hf] at h
    | .lam A b, T, h => by
      unfold inferExprStd at h
      cases hA : inferExprStd env Γ A with
      | none => simp [hA] at h
      | some At =>
        cases At with
        | sort l =>
          cases hb : inferExprStd env (A :: Γ) b with
          | none => simp [hA, hb] at h
          | some B =>
            simp [hA, hb] at h; subst h
            exact .lam (inferExprStd_sound env Γ A (.sort l) hA) (inferExprStd_sound env (A :: Γ) b B hb)
        | _ => simp [hA] at h
    | .pi A B, T, h => by
      unfold inferExprStd at h
      cases hA : inferExprStd env Γ A with
      | none => simp [hA] at h
      | some At =>
        cases At with
        | sort l1 =>
          cases hB : inferExprStd env (A :: Γ) B with
          | none => simp [hA, hB] at h
          | some Bt =>
            cases Bt with
            | sort l2 =>
              simp [hA, hB] at h; subst h
              exact .pi (inferExprStd_sound env Γ A (.sort l1) hA) (inferExprStd_sound env (A :: Γ) B (.sort l2) hB)
            | _ => simp [hA, hB] at h
        | _ => simp [hA] at h
    | .letE A v b, T, h => by
      unfold inferExprStd at h
      cases hA : inferExprStd env Γ A with
      | none => simp [hA] at h
      | some At =>
        cases At with
        | sort l =>
          simp [hA] at h; rcases h with ⟨hv, hrest⟩
          cases hB : inferExprStd env (A :: Γ) b with
          | none => simp [hB] at hrest
          | some B =>
            simp [hB] at hrest; subst hrest
            exact .letE (inferExprStd_sound env Γ A (.sort l) hA)
              (checkExprStd_sound env Γ v A hv) (inferExprStd_sound env (A :: Γ) b B hB)
        | _ => simp [hA] at h
end

theorem proved_subst0_reconciliation : Subst0ReconciliationSpec :=
  ⟨expr_subst0_is_swapped, expr_subst0_dot_mismatch_witness, stdSubst0_eq_substAt0,
   check_infer_sound, fun env => ⟨checkExprStd_sound env, inferExprStd_sound env⟩⟩

theorem proved_combined_v6 : CombinedV6Spec :=
  ⟨proved_merkle_cache, proved_arena_iso, proved_worksteal, proved_subst0_reconciliation⟩

end LambKernelV2.Proofs
