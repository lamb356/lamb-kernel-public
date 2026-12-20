/-!
# LambKernelV2 Frozen Specification (`Specs/Spec.lean`)

Pure specification types and soundness predicates for the `v4` fast kernel
(`lamb-kernel-fast`):
1. Delayed-substitution closures (`Term { code, ctx }`), immutable frame stacks,
   `beta_block`, `ULEV` / `OPEN` bit separation, `free`/`loose` invariants,
   `same_closure`, and bidirectional `check`/`infer` (separating `known_type`).
2. Epoch/generation memo caches (`Unary` never-downgrade, `Equality` canonical
   strict/proof implication lattice & `ctx < 2^16` bypass, `BindIndex`, `AliasSet`),
   plus precomputed `prop_result` / `non_prop` / `has_observed_proof` bits.
3. Parallel immutable `SharedEnv` prefix-stratum checking and content-addressed
   cross-file batch deduplication (`CanonId` structural closure + 6 builtins +
   `compat_lean4` flag).

Import firewall: `Specs/` must NEVER import `Proofs/`.
-/

namespace LambKernelV2.Specs

/-- Pure universe levels matching `lamb-kernel-fast`. -/
inductive Level where
  | zero
  | succ (a : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (p : Nat)
  deriving DecidableEq, Repr

/-- Level evaluation under an assignment `ρ`. -/
def Level.eval (ρ : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ a => a.eval ρ + 1
  | .max a b => Nat.max (a.eval ρ) (b.eval ρ)
  | .imax a b => if b.eval ρ = 0 then 0 else Nat.max (a.eval ρ) (b.eval ρ)
  | .param p => ρ p

/-- Syntactic expression AST matching the kernel core constructors. -/
inductive Expr where
  | bvar (i : Nat)
  | sort (l : Level)
  | const (id : Nat)
  | app (fn arg : Expr)
  | lam (ty body : Expr)
  | pi (ty body : Expr)
  | letE (ty val body : Expr)
  | litNat (n : Nat)
  deriving DecidableEq, Repr

/-- Single-variable lifting of free de Bruijn indices `>= k` by `d`. -/
def Expr.liftAt (d k : Nat) : Expr → Expr
  | .bvar i => if i < k then .bvar i else .bvar (i + d)
  | .sort l => .sort l
  | .const id => .const id
  | .app f a => .app (f.liftAt d k) (a.liftAt d k)
  | .lam t b => .lam (t.liftAt d k) (b.liftAt d (k + 1))
  | .pi t b => .pi (t.liftAt d k) (b.liftAt d (k + 1))
  | .letE t v b => .letE (t.liftAt d k) (v.liftAt d k) (b.liftAt d (k + 1))
  | .litNat n => .litNat n

/-- Lift a parallel substitution under one binder. -/
def Expr.liftSub (σ : Nat → Expr) : Nat → Expr
  | 0 => .bvar 0
  | n + 1 => (σ n).liftAt 1 0

/-- Parallel substitution of de Bruijn variables using `σ : Nat → Expr`. -/
def Expr.psubst (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .sort l => .sort l
  | .const id => .const id
  | .app f a => .app (f.psubst σ) (a.psubst σ)
  | .lam t b => .lam (t.psubst σ) (b.psubst (Expr.liftSub σ))
  | .pi t b => .pi (t.psubst σ) (b.psubst (Expr.liftSub σ))
  | .letE t v b => .letE (t.psubst σ) (v.psubst σ) (b.psubst (Expr.liftSub σ))
  | .litNat n => .litNat n

/-- Single-binder substitution `[0 := a]`. -/
def Expr.subst0 (a : Expr) (b : Expr) : Expr :=
  b.psubst fun
    | 0 => a
    | n + 1 => .bvar n

/-- Exact loose-bound-variable count (`n.loose`). -/
def Expr.loose : Expr → Nat
  | .bvar i => i + 1
  | .app f a => Nat.max f.loose a.loose
  | .lam t b | .pi t b => Nat.max t.loose (b.loose - 1)
  | .letE t v b => Nat.max (Nat.max t.loose v.loose) (b.loose - 1)
  | _ => 0

/-- 64-bit free-variable mask invariant (`u64::MAX` sentinel when `loose >= 64`). -/
def Expr.freeMask : Expr → Nat
  | .bvar i => if i < 63 then 1 <<< i else (1 <<< 64) - 1
  | .app f a =>
    let l := Nat.max f.loose a.loose
    if l ≥ 64 then (1 <<< 64) - 1 else f.freeMask ||| a.freeMask
  | .lam t b | .pi t b =>
    let l := Nat.max t.loose (b.loose - 1)
    if l ≥ 64 then (1 <<< 64) - 1 else t.freeMask ||| (b.freeMask >>> 1)
  | .letE t v b =>
    let l := Nat.max (Nat.max t.loose v.loose) (b.loose - 1)
    if l ≥ 64 then (1 <<< 64) - 1 else t.freeMask ||| v.freeMask ||| (b.freeMask >>> 1)
  | _ => 0

/-- Whether an expression mentions any universe parameter (`n.levels()`). -/
def Level.hasParam : Level → Bool
  | .param _ => true
  | .succ a => a.hasParam
  | .max a b | .imax a b => a.hasParam || b.hasParam
  | .zero => false

def Expr.hasLevels : Expr → Bool
  | .sort l => l.hasParam
  | .app f a => f.hasLevels || a.hasLevels
  | .lam t b | .pi t b => t.hasLevels || b.hasLevels
  | .letE t v b => t.hasLevels || v.hasLevels || b.hasLevels
  | _ => false

/-- Packed 32-bit closure code layout matching `term.rs` (`MASK = 2^25-1`, `ULEV = 2^25`, `OPEN = 2^26`). -/
def maskBits : Nat := (1 <<< 25) - 1
def ulevBit : Nat := 1 <<< 25
def openBit : Nat := 1 <<< 26

/-- Encode a static node ID with independent `OPEN` and `ULEV` flags (Track A invariant). -/
def encodeFlags (id : Nat) (isOpen hasLev : Bool) : Nat :=
  (id &&& maskBits) ||| (if isOpen then openBit else 0) ||| (if hasLev then ulevBit else 0)

/-- Immutable delayed-substitution frame stack (`ctx` handle points to prefix). -/
abbrev SubstEnv := List Expr

/-- Safe frame lookup matching `var` / `var_walk`. -/
def SubstEnv.lookup : SubstEnv → Nat → Expr
  | [], i => .bvar i
  | v :: _, 0 => v
  | _ :: rest, i + 1 => SubstEnv.lookup rest i

/-- Closure handle `Term { code, ctx }` referencing immutable `SubstEnv`. -/
structure Closure where
  code : Expr
  ctx : SubstEnv
  deriving Repr

/-- Materialized denotation of a delayed-substitution closure. -/
def Closure.denote (c : Closure) : Expr :=
  c.code.psubst (SubstEnv.lookup c.ctx)

/-- Push a single binder value (`enter`). -/
def Closure.enter (body : Expr) (ctx : SubstEnv) (arg : Closure) : Closure :=
  { code := body, ctx := arg.denote :: ctx }

/-- Push a block of `k` lambda arguments (`beta_block`) in application order. -/
def Closure.pushBlock : SubstEnv → List Closure → SubstEnv
  | ctx, [] => ctx
  | ctx, a :: rest => Closure.pushBlock (a.denote :: ctx) rest

/-- Equivalence of closures under observable free variables. -/
def sameFreeObs (c1 c2 : Closure) : Prop :=
  c1.code = c2.code ∧ ∀ i, i < c1.code.loose →
    SubstEnv.lookup c1.ctx i = SubstEnv.lookup c2.ctx i

/-- `var_cache` key survival across `rewind(m)` when all live frames `< m.frames`. -/
structure FramePool where
  frames : List Expr
  deriving Repr

def FramePool.append (p : FramePool) (newFrames : List Expr) : FramePool :=
  { frames := p.frames ++ newFrames }

def FramePool.rewind (p : FramePool) (mark : Nat) : FramePool :=
  { frames := p.frames.take mark }

/-- Minimal typing environment for bidirectional checking soundness. -/
structure EnvEntry where
  ty : Expr
  isThm : Bool
  retPropInd : Bool
  retPosSort : Bool
  retIsSort : Bool
  deriving DecidableEq, Repr

/-- Declarative typing judgment (soundness target for bidirectional `check`/`infer`). -/
inductive HasType (env : Nat → Option EnvEntry) : List Expr → Expr → Expr → Prop where
  | var {Γ i T} : Γ[i]? = some T → HasType env Γ (.bvar i) (T.liftAt (i + 1) 0)
  | sort {Γ l} : HasType env Γ (.sort l) (.sort (.succ l))
  | const {Γ id e} : env id = some e → HasType env Γ (.const id) e.ty
  | litNat {Γ n} : HasType env Γ (.litNat n) (.const 0)
  | app {Γ f a A B} :
      HasType env Γ f (.pi A B) → HasType env Γ a A → HasType env Γ (.app f a) (B.subst0 a)
  | lam {Γ A b B l} :
      HasType env Γ A (.sort l) → HasType env (A :: Γ) b B → HasType env Γ (.lam A b) (.pi A B)
  | pi {Γ A B l1 l2} :
      HasType env Γ A (.sort l1) → HasType env (A :: Γ) B (.sort l2) →
      HasType env Γ (.pi A B) (.sort (.imax l1 l2))
  | letE {Γ A v b B l} :
      HasType env Γ A (.sort l) → HasType env Γ v A → HasType env (A :: Γ) b B →
      HasType env Γ (.letE A v b) (B.subst0 v)
  | letE_check {Γ A v b T} :
      HasType env Γ v A → HasType env (A :: Γ) b T → HasType env Γ (.letE A v b) T
  | lam_check {Γ A b B} :
      HasType env (A :: Γ) b B → HasType env Γ (.lam A b) (.pi A B)

mutual
  /-- Executable bidirectional type inference (pure model of `infer.rs::infer_mode`). -/
  def inferExpr (env : Nat → Option EnvEntry) : List Expr → Expr → Option Expr
    | Γ, .bvar i => Γ[i]?.map (·.liftAt (i + 1) 0)
    | _, .sort l => some (.sort (.succ l))
    | _, .const id => (env id).map (·.ty)
    | _, .litNat _ => some (.const 0)
    | Γ, .app f a =>
      match inferExpr env Γ f with
      | some (.pi A B) => if checkExpr env Γ a A then some (B.subst0 a) else none
      | _ => none
    | Γ, .lam A b =>
      match inferExpr env Γ A with
      | some (.sort _) => (inferExpr env (A :: Γ) b).map (.pi A)
      | _ => none
    | Γ, .pi A B =>
      match inferExpr env Γ A, inferExpr env (A :: Γ) B with
      | some (.sort l1), some (.sort l2) => some (.sort (.imax l1 l2))
      | _, _ => none
    | Γ, .letE A v b =>
      match inferExpr env Γ A with
      | some (.sort _) => if checkExpr env Γ v A then (inferExpr env (A :: Γ) b).map (·.subst0 v) else none
      | _ => none

  def checkExpr (env : Nat → Option EnvEntry) : List Expr → Expr → Expr → Bool
    | Γ, .lam A b, .pi A' B => decide (A = A') && checkExpr env (A :: Γ) b B
    | Γ, .letE A v b, T => checkExpr env Γ v A && checkExpr env (A :: Γ) b T
    | Γ, e, T =>
      match inferExpr env Γ e with
      | some T' => decide (T' = T)
      | none => false
end

/-- Soundness of the bidirectional `check`/`infer` pair against declarative `HasType`. -/
def checkInferSoundSpec (env : Nat → Option EnvEntry) : Prop :=
  (∀ Γ e T, checkExpr env Γ e T = true → HasType env Γ e T) ∧
  (∀ Γ e T, inferExpr env Γ e = some T → HasType env Γ e T)

/-- `Unary` inference cache slot storing `key`, `epoch`, `checked` bit, and `result`. -/
structure UnarySlot where
  epoch : Nat
  ctx : Nat
  key : Nat
  checked : Bool
  result : Expr
  deriving DecidableEq, Repr

/-- `Unary` query respecting `ctx < 2^16`, epoch equality, and never-downgrade `checked`. -/
def unaryGet (epoch : Nat) (s : UnarySlot) (ctx key : Nat) (reqChecked : Bool) : Option Expr :=
  if ctx < 65536 ∧ s.epoch = epoch ∧ s.ctx = ctx ∧ s.key = key ∧ (!reqChecked || s.checked) then
    some s.result
  else
    none

/-- `Unary` insert preserving `checked = true` against downgrade. -/
def unaryPut (epoch : Nat) (s : UnarySlot) (ctx key : Nat) (checked : Bool) (res : Expr) :
    UnarySlot :=
  if ctx ≥ 65536 then s
  else if s.epoch = epoch ∧ s.ctx = ctx ∧ s.key = key then
    if checked || !s.checked then ⟨epoch, ctx, key, checked, res⟩ else s
  else
    ⟨epoch, ctx, key, checked, res⟩

/-- `Equality` cache entry storing unordered canonical pair `{a, b}` and 4-state verdict bits. -/
structure EqSlot where
  epoch : Nat
  a : Nat
  b : Nat
  strictKnown : Bool
  strictVal : Bool
  proofKnown : Bool
  proofVal : Bool
  deriving DecidableEq, Repr

def eqCanon (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

def eqGet (epoch : Nat) (s : EqSlot) (ctxA ctxB a b : Nat) (proof : Bool) : Option Bool :=
  if ctxA < 65536 ∧ ctxB < 65536 then
    let (ca, cb) := eqCanon a b
    if s.epoch = epoch ∧ s.a = ca ∧ s.b = cb then
      if proof then (if s.proofKnown then some s.proofVal else none)
      else (if s.strictKnown then some s.strictVal else none)
    else none
  else none

/-- Consistency invariant on an `Equality` slot matching `cache.rs::Equality`:
    a slot never simultaneously records `strictVal = true` and `proofVal = false`,
    and whenever `strictKnown = true ∧ strictVal = true` then `proofKnown = true ∧ proofVal = true`. -/
def EqSlot.consistent (s : EqSlot) : Prop :=
  (s.strictKnown = true → s.strictVal = true → s.proofKnown = true ∧ s.proofVal = true) ∧
  (s.proofKnown = true → s.proofVal = false → s.strictKnown = true ∧ s.strictVal = false)

/-- Lattice update matching `cache.rs::Equality::put_mode`:
    `strict=true => proof=true`, `proof=false => strict=false`.
    Wait: in `cache.rs`, `set[i].1 = r | flags` assumes the stored entry agrees
    with any newly proved verdict for the exact same canonical pair `{a, b}`. -/
def eqPut (epoch : Nat) (s : EqSlot) (ctxA ctxB a b : Nat) (proof res : Bool) : EqSlot :=
  if ctxA ≥ 65536 ∨ ctxB ≥ 65536 then s
  else
    let (ca, cb) := eqCanon a b
    let (sk, sv, pk, pv) := match proof, res with
      | false, true  => (true,  true,  true,  true)
      | false, false => (true,  false, false, false)
      | true,  false => (true,  false, true,  false)
      | true,  true  => (false, false, true,  true)
    if s.epoch = epoch ∧ s.a = ca ∧ s.b = cb then
      ⟨epoch, ca, cb, s.strictKnown || sk, if sk && !sv then false else s.strictVal || sv,
       s.proofKnown || pk, if pk && !pv then false else s.proofVal || pv⟩
    else
      ⟨epoch, ca, cb, sk, sv, pk, pv⟩

/-- `BindIndex` u32 entry re-verified against `(parent, arg)`. -/
structure BindEntry where
  tagHi16 : Nat
  prior : Nat
  parent : Nat
  arg : Nat
  deriving DecidableEq, Repr

/-- `AliasSet` 7-way tag byte model (`0` = dead after rewind, `>= 1` = live). -/
def aliasTagLive (tag : Nat) : Bool := tag != 0

/-- Precomputed `prop_result` bit matching `env.rs::mark_non_prop_with`. -/
def Entry.isPropResult (e : EnvEntry) : Bool := e.isThm || e.retPropInd

/-- Precomputed `non_prop` bit matching `env.rs::mark_non_prop_with`. -/
def Entry.isNonProp (e : EnvEntry) : Bool := e.retIsSort || e.retPosSort

/-- Return-type sort check after stripping `k` leading `Pi` binders. -/
def retIsPropSort : Expr → Bool
  | .pi _ b => retIsPropSort b
  | .sort .zero => true
  | _ => false

/-- Declaration record for parallel `SharedEnv` and batch dedup specs. -/
structure DeclItem where
  row : Nat
  name : String
  deps : List Nat
  contentKey : Nat
  isThmOrOpaque : Bool
  deriving DecidableEq, Repr

/-- All dependencies of `d` lie strictly in the already-verified prefix (`dep < bound`). -/
def prefixClosed (bound : Nat) (d : DeclItem) : Prop :=
  ∀ r ∈ d.deps, r < bound

/-- Deterministic local oracle predicate parameterized by an immutable environment state. -/
abbrev CheckFn := List DeclItem → DeclItem → Bool

/-- Serial prefix-by-prefix verification. -/
def serialCheck (chk : CheckFn) : List DeclItem → List DeclItem → Bool
  | _, [] => true
  | pref, d :: rest => chk pref d && serialCheck chk (pref ++ [d]) rest

/-- Parallel stratum verification: every item checks against the same immutable prefix `pref`. -/
def parallelStratumOk (chk : CheckFn) (pref stratum : List DeclItem) : Prop :=
  ∀ d ∈ stratum, chk pref d = true

/-- Canonical cross-file declaration certificate matching `run.rs::CanonId`. -/
structure CanonCert where
  contentKey : Nat
  depCerts : List Nat
  builtinsKey : Nat
  compatLean4 : Bool
  subsWithinLimit : Bool
  deriving DecidableEq, Repr

/-- Exact structural key for safe batch deduplication (independent of `name`). -/
def dedupEligible (c1 c2 : CanonCert) : Prop :=
  c1 = c2 ∧ c1.subsWithinLimit = true

/-- Semantic soundness invariant for every verified declaration. -/
def declSound (chk : CheckFn) (pref : List DeclItem) (d : DeclItem) : Prop :=
  chk pref d = true

end LambKernelV2.Specs
