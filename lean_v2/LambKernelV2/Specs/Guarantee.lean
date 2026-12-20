import LambKernelV2.Specs.Spec

/-!
# LambKernelV2 Frozen Guarantee Statements (`Specs/Guarantee.lean`)

`Proofs/` may import `Specs/`, never the reverse.
-/

namespace LambKernelV2.Specs

/-- Top-level Spec 1: delayed-substitution closures, `beta_block`, `ULEV` bit
    separation, `free`/`loose` bounds, `var_cache` rewind safety, `same_closure`,
    and bidirectional `check`/`infer` soundness. -/
def ClosureSoundnessSpec : Prop :=
  (∀ (id : Nat) (isOpen hasLev : Bool),
    ((encodeFlags id isOpen hasLev &&& ulevBit) ≠ 0 ↔ hasLev = true) ∧
    ((encodeFlags id isOpen hasLev &&& openBit) ≠ 0 ↔ isOpen = true) ∧
    (encodeFlags id isOpen hasLev &&& maskBits) = (id &&& maskBits)) ∧
  (∀ (e : Expr) (ctx : SubstEnv), e.loose = 0 → Closure.denote ⟨e, ctx⟩ = e) ∧
  (∀ (body : Expr) (ctx : SubstEnv) (arg : Closure),
    Closure.denote (Closure.enter body ctx arg) =
      body.psubst (fun | 0 => arg.denote | n + 1 => SubstEnv.lookup ctx n)) ∧
  (∀ (ctx : SubstEnv) (args : List Closure),
    Closure.pushBlock ctx args = (args.map Closure.denote).reverse ++ ctx) ∧
  (∀ (p : FramePool) (extra : List Expr) (i : Nat),
    i < p.frames.length →
    (p.append extra).frames[i]? = p.frames[i]? ∧
    ((p.append extra).rewind p.frames.length).frames = p.frames) ∧
  (∀ (c1 c2 : Closure), sameFreeObs c1 c2 → c1.denote = c2.denote) ∧
  (∀ (e : Expr), e.loose ≥ 64 → e.freeMask = (1 <<< 64) - 1) ∧
  (∀ (e : Expr), e.loose = 0 → e.freeMask = 0) ∧
  (∀ (env : Nat → Option EnvEntry), checkInferSoundSpec env)

/-- Top-level Spec 2: epoch/generation memo caches (`Unary`, `Equality`,
    `BindIndex`, `AliasSet`) and precomputed `prop_result`/`non_prop`/
    `has_observed_proof` bits. -/
def CacheAndPropSpec : Prop :=
  (∀ (epoch : Nat) (s : UnarySlot) (ctx key : Nat) (res : Expr),
    ctx < 65536 →
    let s' := unaryPut epoch s ctx key false res
    s.epoch = epoch → s.ctx = ctx → s.key = key → s.checked = true →
    s'.checked = true ∧ s'.result = s.result) ∧
  (∀ (epoch : Nat) (s : UnarySlot) (ctx key : Nat),
    ctx < 65536 → s.checked = false →
    unaryGet epoch s ctx key true = none) ∧
  (∀ (epoch : Nat) (s : UnarySlot) (ctx key : Nat) (req : Bool),
    ctx ≥ 65536 → unaryGet epoch s ctx key req = none) ∧
  (∀ (epoch1 epoch2 : Nat) (s : UnarySlot) (ctx key : Nat) (req : Bool),
    epoch1 ≠ epoch2 → s.epoch = epoch1 →
    unaryGet epoch2 s ctx key req = none) ∧
  (∀ (epoch : Nat) (s : EqSlot) (ctxA ctxB a b : Nat),
    ctxA < 65536 → ctxB < 65536 →
    let s' := eqPut epoch s ctxA ctxB a b false true
    eqGet epoch s' ctxA ctxB a b true = some true ∧
    eqGet epoch s' ctxB ctxA b a true = some true ∧
    eqGet epoch s' ctxA ctxB a b false = some true) ∧
  (∀ (epoch : Nat) (s : EqSlot) (ctxA ctxB a b : Nat),
    ctxA < 65536 → ctxB < 65536 →
    let s' := eqPut epoch s ctxA ctxB a b true false
    eqGet epoch s' ctxA ctxB a b false = some false ∧
    eqGet epoch s' ctxB ctxA b a false = some false ∧
    eqGet epoch s' ctxA ctxB a b true = some false) ∧
  (∀ (e : EqSlot) (epoch ctxA ctxB a b : Nat) (proof : Bool),
    (ctxA ≥ 65536 ∨ ctxB ≥ 65536) → eqGet epoch e ctxA ctxB a b proof = none) ∧
  (∀ (e : EnvEntry), Entry.isPropResult e = true → e.isThm = true ∨ e.retPropInd = true) ∧
  (∀ (e : EnvEntry), Entry.isNonProp e = true → e.retIsSort = true ∨ e.retPosSort = true) ∧
  (∀ (l : Level) (e : Expr), retIsPropSort (.pi (.sort l) e) = retIsPropSort e)

/-- Top-level Spec 3: parallel immutable `SharedEnv` stratum checking implies
    serial well-formedness, and content-addressed cross-file dedup (`CanonCert`)
    is sound and immune to same-name conflicts. -/
def ParallelAndDedupSpec : Prop :=
  (∀ (chk : CheckFn) (pref stratum : List DeclItem),
    (∀ d ∈ stratum, ∀ p_ext, prefixClosed pref.length d → chk (pref ++ p_ext) d = chk pref d) →
    (∀ d ∈ stratum, prefixClosed pref.length d) →
    parallelStratumOk chk pref stratum →
    serialCheck chk pref stratum = true) ∧
  (∀ (d1 d2 : DeclItem) (c1 c2 : CanonCert) (verify : CanonCert → Bool),
    d1.name = d2.name →
    dedupEligible c1 c2 →
    verify c1 = true →
    verify c2 = true) ∧
  (∀ (c1 c2 : CanonCert),
    c1.contentKey ≠ c2.contentKey → ¬ dedupEligible c1 c2) ∧
  (∀ (c1 c2 : CanonCert),
    c1.compatLean4 ≠ c2.compatLean4 → ¬ dedupEligible c1 c2) ∧
  (∀ (c1 c2 : CanonCert),
    c1.builtinsKey ≠ c2.builtinsKey → ¬ dedupEligible c1 c2)

/-- Combined top-level `LambKernelV2` guarantee. -/
def CombinedV4Spec : Prop :=
  ClosureSoundnessSpec ∧ CacheAndPropSpec ∧ ParallelAndDedupSpec

end LambKernelV2.Specs
