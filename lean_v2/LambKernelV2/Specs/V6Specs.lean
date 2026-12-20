import LambKernelV2.Specs.Spec
import LambKernelV2.Specs.Guarantee

/-!
# LambKernelV2 V6 Specifications (`Specs/V6Specs.lean`)

Zero-trust-gap specification statements for:
1. Merkle declaration-cache soundness (fail-closed collision guard & cryptographic
   corollary) and transitive dependency/policy invalidation.
2. Arena-relabeling (BFS packing) isomorphism preserving decoding, `subst0`,
   `HasType`, `inferExpr`, and `checkExpr`.
3. Work-stealing parallel scheduler soundness (order-independent accepted/rejected
   sets, permutation-invariant fail-closed `batchOutcome`, and trace soundness).
4. Reconciliation of frozen `Specs/Spec.lean`'s `Expr.subst0` parameter order with
   standard capture-avoiding single substitution `stdSubst0` / `substAt 0`.

Import firewall: `Specs/` must NEVER import `Proofs/`.
-/

namespace LambKernelV2.Specs

/-- Canonical Merkle cache key covering payload, level params, transitive
    dependency hashes, policy (`compat_lean4`), and rule flags. -/
structure MerkleKey where
  payloadBytes : List Nat
  levelParams : List Nat
  depHashes : List Nat
  compatLean4 : Bool
  ruleFlags : Nat
  deriving DecidableEq, Repr

/-- Hash function mapping canonical keys to digests. -/
abbrev HashFn := MerkleKey → Nat

/-- Cryptographic collision-freeness assumption (only needed when exact-payload
    guard is omitted). -/
def CollisionFree (h : HashFn) : Prop :=
  ∀ k1 k2, h k1 = h k2 → k1 = k2

/-- Cached Merkle entry storing key, digest, and verified outcome. -/
structure MerkleEntry where
  key : MerkleKey
  hash : Nat
  outcome : Bool
  deriving DecidableEq, Repr

/-- Cache consistency invariant with respect to hash `h` and oracle `oracle`. -/
def MerkleCacheValid (h : HashFn) (oracle : MerkleKey → Bool)
    (cache : List MerkleEntry) : Prop :=
  ∀ e ∈ cache, e.hash = h e.key ∧ e.outcome = oracle e.key

/-- Lookup in a Merkle cache; `exactGuard = true` models Rust's fail-closed
    exact-payload equality check eliminating hash-collision risk. -/
def merkleLookup (h : HashFn) (exactGuard : Bool) (k : MerkleKey) :
    List MerkleEntry → Option Bool
  | [] => none
  | e :: rest =>
    if e.hash = h k ∧ (!exactGuard || decide (e.key = k)) then
      some e.outcome
    else
      merkleLookup h exactGuard k rest

/-- Recursive declaration node for transitive Merkle invalidation. -/
inductive DeclDag where
  | node (payload levelParams : List Nat) (compat : Bool) (flags : Nat)
      (deps : List DeclDag)
  deriving Repr

/-- Exact structural Merkle key of a declaration DAG (collision-free model). -/
def DeclDag.exactKey : DeclDag → MerkleKey
  | .node p lps c fl deps => ⟨p, lps, deps.map (·.exactKey.ruleFlags), c, fl⟩

/-- Exact recursive structural digest (injective pairing without truncation). -/
inductive ExactDigest where
  | mk (payload levelParams : List Nat) (compat : Bool) (flags : Nat)
      (deps : List ExactDigest)
  deriving Repr

def DeclDag.digest : DeclDag → ExactDigest
  | .node p lps c fl deps => .mk p lps c fl (deps.map DeclDag.digest)

/-- Hash-based Merkle key of a declaration DAG under hash `h`. -/
def DeclDag.merkleKey (h : HashFn) : DeclDag → MerkleKey
  | .node p lps c fl deps => ⟨p, lps, deps.map (fun d => h (d.merkleKey h)), c, fl⟩

/-- Predicate stating `sub` occurs anywhere in the transitive dependency closure of `root`. -/
inductive Reachable : DeclDag → DeclDag → Prop where
  | self {d} : Reachable d d
  | step {p lps c fl deps sub d} :
      d ∈ deps → Reachable sub d → Reachable sub (.node p lps c fl deps)

/-- Flat DAG arena node referencing child node IDs. -/
inductive ArenaNode where
  | bvar (i : Nat)
  | sort (l : Level)
  | const (id : Nat)
  | app (fn arg : Nat)
  | lam (ty body : Nat)
  | pi (ty body : Nat)
  | letE (ty val body : Nat)
  | litNat (n : Nat)
  deriving DecidableEq, Repr

/-- Flat DAG arena backed by a list of nodes. -/
abbrev Arena := List ArenaNode

/-- Relabel a node's child edges using `ρ`. -/
def relabelNode (ρ : Nat → Nat) : ArenaNode → ArenaNode
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const id => .const id
  | .app f a => .app (ρ f) (ρ a)
  | .lam t b => .lam (ρ t) (ρ b)
  | .pi t b => .pi (ρ t) (ρ b)
  | .letE t v b => .letE (ρ t) (ρ v) (ρ b)
  | .litNat n => .litNat n

/-- Decode a single node using `rec` for child lookups. -/
def decodeNode (rec : Nat → Option Expr) : ArenaNode → Option Expr
  | .bvar k => some (.bvar k)
  | .sort l => some (.sort l)
  | .const id => some (.const id)
  | .litNat n => some (.litNat n)
  | .app f x => do let ef ← rec f; let ex ← rec x; pure (.app ef ex)
  | .lam t b => do let et ← rec t; let eb ← rec b; pure (.lam et eb)
  | .pi t b => do let et ← rec t; let eb ← rec b; pure (.pi et eb)
  | .letE t v b => do
    let et ← rec t; let ev ← rec v; let eb ← rec b; pure (.letE et ev eb)

/-- Fuel-bounded decoding of an arena node ID into an `Expr`. -/
def decodeAt (a : Arena) : Nat → Nat → Option Expr
  | 0, _ => none
  | fuel + 1, i => a[i]?.bind (decodeNode (decodeAt a fuel))

/-- Constructive isomorphism witness between two flat DAG arenas (BFS packing). -/
structure ArenaIso (a1 a2 : Arena) where
  fwd : Nat → Nat
  inv : Nat → Nat
  leftInv : ∀ i, i < a1.length → inv (fwd i) = i
  rightInv : ∀ j, j < a2.length → fwd (inv j) = j
  inBounds : ∀ i, i < a1.length → fwd i < a2.length
  invBounds : ∀ j, j < a2.length → inv j < a1.length
  preserves : ∀ i n, a1[i]? = some n → a2[fwd i]? = some (relabelNode fwd n)

/-- Schedule evaluation returning per-declaration outcome pairs. -/
def runSchedule (chk : CheckFn) (pref sched : List DeclItem) : List (DeclItem × Bool) :=
  sched.map fun d => (d, chk pref d)

/-- Fail-closed batch outcome: `true` iff every declaration passes. -/
def batchOutcome (chk : CheckFn) (pref sched : List DeclItem) : Bool :=
  sched.all fun d => chk pref d

/-- Accepted declaration predicate for a schedule run. -/
def acceptedIn (chk : CheckFn) (pref sched : List DeclItem) (d : DeclItem) : Prop :=
  (d, true) ∈ runSchedule chk pref sched

/-- Rejected declaration predicate for a schedule run. -/
def rejectedIn (chk : CheckFn) (pref sched : List DeclItem) (d : DeclItem) : Prop :=
  (d, false) ∈ runSchedule chk pref sched

/-- Multi-worker interleaved work-stealing trace entry `(workerId, decl)`. -/
abbrev WorkStealTrace := List (Nat × DeclItem)

/-- Standard capture-avoiding single substitution `[0 := arg]` on `body`. -/
def stdSubst0 (body arg : Expr) : Expr :=
  body.psubst fun
    | 0 => arg
    | n + 1 => .bvar n

/-- Direct recursive capture-avoiding substitution of index `k` by `arg`. -/
def substAt (k : Nat) (arg : Expr) : Expr → Expr
  | .bvar i =>
    if i = k then arg.liftAt k 0
    else if i > k then .bvar (i - 1)
    else .bvar i
  | .sort l => .sort l
  | .const id => .const id
  | .litNat n => .litNat n
  | .app f a => .app (substAt k arg f) (substAt k arg a)
  | .lam t b => .lam (substAt k arg t) (substAt (k + 1) arg b)
  | .pi t b => .pi (substAt k arg t) (substAt (k + 1) arg b)
  | .letE t v b => .letE (substAt k arg t) (substAt k arg v) (substAt (k + 1) arg b)

/-- Corrected declarative typing judgment using standard `stdSubst0`. -/
inductive HasTypeStd (env : Nat → Option EnvEntry) : List Expr → Expr → Expr → Prop where
  | var {Γ i T} : Γ[i]? = some T → HasTypeStd env Γ (.bvar i) (T.liftAt (i + 1) 0)
  | sort {Γ l} : HasTypeStd env Γ (.sort l) (.sort (.succ l))
  | const {Γ id e} : env id = some e → HasTypeStd env Γ (.const id) e.ty
  | litNat {Γ n} : HasTypeStd env Γ (.litNat n) (.const 0)
  | app {Γ f a A B} :
      HasTypeStd env Γ f (.pi A B) → HasTypeStd env Γ a A →
      HasTypeStd env Γ (.app f a) (stdSubst0 B a)
  | lam {Γ A b B l} :
      HasTypeStd env Γ A (.sort l) → HasTypeStd env (A :: Γ) b B →
      HasTypeStd env Γ (.lam A b) (.pi A B)
  | pi {Γ A B l1 l2} :
      HasTypeStd env Γ A (.sort l1) → HasTypeStd env (A :: Γ) B (.sort l2) →
      HasTypeStd env Γ (.pi A B) (.sort (.imax l1 l2))
  | letE {Γ A v b B l} :
      HasTypeStd env Γ A (.sort l) → HasTypeStd env Γ v A → HasTypeStd env (A :: Γ) b B →
      HasTypeStd env Γ (.letE A v b) (stdSubst0 B v)
  | letE_check {Γ A v b T} :
      HasTypeStd env Γ v A → HasTypeStd env (A :: Γ) b T →
      HasTypeStd env Γ (.letE A v b) T
  | lam_check {Γ A b B} :
      HasTypeStd env (A :: Γ) b B → HasTypeStd env Γ (.lam A b) (.pi A B)

mutual
  /-- Corrected bidirectional inference using standard `stdSubst0`. -/
  def inferExprStd (env : Nat → Option EnvEntry) : List Expr → Expr → Option Expr
    | Γ, .bvar i => Γ[i]?.map (·.liftAt (i + 1) 0)
    | _, .sort l => some (.sort (.succ l))
    | _, .const id => (env id).map (·.ty)
    | _, .litNat _ => some (.const 0)
    | Γ, .app f a =>
      match inferExprStd env Γ f with
      | some (.pi A B) => if checkExprStd env Γ a A then some (stdSubst0 B a) else none
      | _ => none
    | Γ, .lam A b =>
      match inferExprStd env Γ A with
      | some (.sort _) => (inferExprStd env (A :: Γ) b).map (.pi A)
      | _ => none
    | Γ, .pi A B =>
      match inferExprStd env Γ A, inferExprStd env (A :: Γ) B with
      | some (.sort l1), some (.sort l2) => some (.sort (.imax l1 l2))
      | _, _ => none
    | Γ, .letE A v b =>
      match inferExprStd env Γ A with
      | some (.sort _) =>
        if checkExprStd env Γ v A then (inferExprStd env (A :: Γ) b).map (fun B => stdSubst0 B v)
        else none
      | _ => none

  def checkExprStd (env : Nat → Option EnvEntry) : List Expr → Expr → Expr → Bool
    | Γ, .lam A b, .pi A' B => decide (A = A') && checkExprStd env (A :: Γ) b B
    | Γ, .letE A v b, T => checkExprStd env Γ v A && checkExprStd env (A :: Γ) b T
    | Γ, e, T =>
      match inferExprStd env Γ e with
      | some T' => decide (T' = T)
      | none => false
end

/-- Top-level Spec (a): Merkle declaration-cache soundness & invalidation. -/
def MerkleCacheSpec : Prop :=
  (∀ h oracle cache k out,
    MerkleCacheValid h oracle cache →
    merkleLookup h true k cache = some out →
    out = oracle k) ∧
  (∀ h oracle cache k out,
    CollisionFree h →
    MerkleCacheValid h oracle cache →
    merkleLookup h false k cache = some out →
    out = oracle k) ∧
  (∀ h e k, k ≠ e.key → merkleLookup h true k [e] = none) ∧
  (∀ h e k, CollisionFree h → e.hash = h e.key → k ≠ e.key → merkleLookup h false k [e] = none) ∧
  (∀ (d1 d2 : DeclDag), d1.digest = d2.digest → d1 = d2) ∧
  (∀ h (d1 d2 : DeclDag), CollisionFree h → h (d1.merkleKey h) = h (d2.merkleKey h) → d1 = d2)

/-- Closedness of all child node references in an arena. -/
def ArenaClosed (a : Arena) : Prop :=
  ∀ (i : Nat) (n : ArenaNode), a[i]? = some n → match n with
    | ArenaNode.app f x => f < a.length ∧ x < a.length
    | ArenaNode.lam t b | ArenaNode.pi t b => t < a.length ∧ b < a.length
    | ArenaNode.letE t v b => t < a.length ∧ v < a.length ∧ b < a.length
    | _ => True

/-- Top-level Spec (b): BFS arena-relabeling isomorphism preserves decoding,
    `subst0`, `HasType`, `inferExpr`, and `checkExpr`. -/
def ArenaIsoSpec : Prop :=
  (∀ (a1 a2 : Arena) (iso : ArenaIso a1 a2) fuel i,
    ArenaClosed a1 → i < a1.length →
    decodeAt a2 fuel (iso.fwd i) = decodeAt a1 fuel i) ∧
  (∀ (a1 a2 : Arena) (iso : ArenaIso a1 a2) fuel i j ei ej,
    ArenaClosed a1 → i < a1.length → j < a1.length →
    decodeAt a1 fuel i = some ei → decodeAt a1 fuel j = some ej →
    ∃ ei' ej', decodeAt a2 fuel (iso.fwd i) = some ei' ∧
      decodeAt a2 fuel (iso.fwd j) = some ej' ∧
      stdSubst0 ei' ej' = stdSubst0 ei ej) ∧
  (∀ (env : Nat → Option EnvEntry) Γ (a1 a2 : Arena) (iso : ArenaIso a1 a2) fuel i j ei ej,
    ArenaClosed a1 → i < a1.length → j < a1.length →
    decodeAt a1 fuel i = some ei → decodeAt a1 fuel j = some ej →
    (HasType env Γ ei ej ↔
      ∃ ei' ej', decodeAt a2 fuel (iso.fwd i) = some ei' ∧
        decodeAt a2 fuel (iso.fwd j) = some ej' ∧ HasType env Γ ei' ej')) ∧
  (∀ (env : Nat → Option EnvEntry) Γ (a1 a2 : Arena) (iso : ArenaIso a1 a2) fuel i,
    ArenaClosed a1 → i < a1.length →
    (decodeAt a2 fuel (iso.fwd i)).bind (inferExprStd env Γ) =
      (decodeAt a1 fuel i).bind (inferExprStd env Γ)) ∧
  (∀ (env : Nat → Option EnvEntry) Γ (a1 a2 : Arena) (iso : ArenaIso a1 a2) fuel i T,
    ArenaClosed a1 → i < a1.length →
    (decodeAt a2 fuel (iso.fwd i)).map (fun e => checkExprStd env Γ e T) =
      (decodeAt a1 fuel i).map (fun e => checkExprStd env Γ e T))

/-- Top-level Spec (c): work-stealing parallel scheduler order-independence. -/
def WorkStealSpec : Prop :=
  (∀ chk pref s1 s2, s1.Perm s2 →
    (∀ d, acceptedIn chk pref s1 d ↔ acceptedIn chk pref s2 d) ∧
    (∀ d, rejectedIn chk pref s1 d ↔ rejectedIn chk pref s2 d) ∧
    batchOutcome chk pref s1 = batchOutcome chk pref s2) ∧
  (∀ chk pref s d, d ∈ s → chk pref d = false → batchOutcome chk pref s = false) ∧
  (∀ chk pref stratum s, s.Perm stratum →
    (∀ d ∈ stratum, ∀ p_ext, prefixClosed pref.length d → chk (pref ++ p_ext) d = chk pref d) →
    (∀ d ∈ stratum, prefixClosed pref.length d) →
    batchOutcome chk pref s = true →
    serialCheck chk pref stratum = true) ∧
  (∀ chk pref tasks (tr : WorkStealTrace), (tr.map Prod.snd).Perm tasks →
    (∀ d, acceptedIn chk pref (tr.map Prod.snd) d ↔ acceptedIn chk pref tasks d) ∧
    (∀ d, rejectedIn chk pref (tr.map Prod.snd) d ↔ rejectedIn chk pref tasks d) ∧
    batchOutcome chk pref (tr.map Prod.snd) = batchOutcome chk pref tasks)

/-- Top-level Spec (d): reconciliation of frozen `Expr.subst0` with `stdSubst0` / `substAt 0`. -/
def Subst0ReconciliationSpec : Prop :=
  (∀ a b, Expr.subst0 a b = stdSubst0 b a) ∧
  (∃ B a, B.subst0 a ≠ stdSubst0 B a) ∧
  (∀ body arg, stdSubst0 body arg = substAt 0 arg body) ∧
  (∀ env, checkInferSoundSpec env) ∧
  (∀ env,
    (∀ Γ e T, checkExprStd env Γ e T = true → HasTypeStd env Γ e T) ∧
    (∀ Γ e T, inferExprStd env Γ e = some T → HasTypeStd env Γ e T))

/-- Combined V6 specification. -/
def CombinedV6Spec : Prop :=
  MerkleCacheSpec ∧ ArenaIsoSpec ∧ WorkStealSpec ∧ Subst0ReconciliationSpec

end LambKernelV2.Specs
