import LambKernelV2.Specs.Spec

/-!
# LambKernelV2 Rust Bit-Layout, Cache & Packed Executable Model (`Specs/RustLayout.lean`)

Exact `UInt32`/`UInt64` bit-level specification matching:
- `crates/lamb-kernel-fast/src/term.rs` (`Term`, `DYNAMIC`, `SHIFT`, `OPEN`, `ULEV`, `MASK`, `LOCAL`)
- `crates/lamb-kernel-fast/src/env.rs` (`VAR..BIG` node tags)
- `crates/lamb-kernel-fast/src/cache.rs` (`Unary`, `Equality` 4-way buckets, `r | flags`, epoch, `retain`)
- `crates/lamb-kernel-fast/src/run.rs` (`DedupCache` exact structural equality guard)

Plus a computable reference checker operating over the packed `Term`/`Unary`/`Equality`/`SharedEnv`
model. Import firewall: `Specs/` must NEVER import `Proofs/`.
-/

namespace LambKernelV2.Specs

/-! ## Exact `term.rs` / `env.rs` bit constants and `Term` -/

def termDynamic : UInt32 := (1 : UInt32) <<< 31
def termShift : UInt32 := 27
def termOpen : UInt32 := (1 : UInt32) <<< 26
def termUlev : UInt32 := (1 : UInt32) <<< 25
def termMask : UInt32 := ((1 : UInt32) <<< 25) - 1
def termKindMask : UInt32 := (15 : UInt32) <<< 27
def termLocal : UInt8 := 11

def nodeVar : UInt8 := 0
def nodeSort : UInt8 := 1
def nodeConst : UInt8 := 2
def nodeApp : UInt8 := 3
def nodeLam : UInt8 := 4
def nodePi : UInt8 := 5
def nodeLet : UInt8 := 6
def nodeNat : UInt8 := 7
def nodeStr : UInt8 := 8
def nodeProj : UInt8 := 9
def nodeBig : UInt8 := 10

/-- Exact mirror of `term.rs::Term { code: u32, ctx: u32 }`. -/
structure PackedTerm where
  code : UInt32
  ctx : UInt32
  deriving DecidableEq, Repr

namespace PackedTerm

def empty : PackedTerm := ⟨0, 0⟩
def kind (t : PackedTerm) : UInt8 := ((t.code >>> termShift) &&& 15).toUInt8
def index (t : PackedTerm) : UInt32 := t.code &&& termMask
def dynamic (t : PackedTerm) : Bool := (t.code &&& termDynamic) != 0
def isOpen (t : PackedTerm) : Bool := (t.code &&& termOpen) != 0
def hasUlev (t : PackedTerm) : Bool := (t.code &&& termUlev) != 0
def bits (t : PackedTerm) : UInt64 := t.code.toUInt64 ||| (t.ctx.toUInt64 <<< 32)
def operand (key : UInt64) : PackedTerm := ⟨key.toUInt32, ((key >>> 32).toUInt16).toUInt32⟩

def value (k : UInt8) (idx ctx : UInt32) : PackedTerm :=
  ⟨termDynamic ||| (k.toUInt32 <<< termShift) ||| idx, ctx⟩

def nat (v : UInt32) : PackedTerm := value nodeNat 0 v
def sort (l : UInt32) : PackedTerm := value nodeSort 0 l
def constant (slot : UInt32) : PackedTerm := value nodeConst slot 0
def inferredPi (t : PackedTerm) : PackedTerm := value nodePi t.index t.ctx

/-- Encode a static node code with `kind`, `OPEN`, `ULEV`, and 25-bit `idx`. -/
def mkStatic (k : UInt8) (idx ctx : UInt32) (op ul : Bool) : PackedTerm :=
  let o := if op then termOpen else 0
  let u := if ul then termUlev else 0
  ⟨(k.toUInt32 <<< termShift) ||| o ||| u ||| (idx &&& termMask), ctx⟩

end PackedTerm

/-! ## Exact `cache.rs::Unary` 4-way bucket model -/

def unaryMode : UInt64 := (1 : UInt64) <<< 48
def unaryNext : UInt64 := (1 : UInt64) <<< 49
def handleMask48 : UInt64 := ((1 : UInt64) <<< 48) - 1
def ctxLimit64 : UInt32 := (1 : UInt32) <<< 16

structure PackedUnaryEntry where
  key : UInt64
  result : PackedTerm
  deriving DecidableEq, Repr

def PackedUnaryEntry.empty : PackedUnaryEntry := ⟨0, .empty⟩

structure UnaryBucket where
  e0 : PackedUnaryEntry
  e1 : PackedUnaryEntry
  e2 : PackedUnaryEntry
  e3 : PackedUnaryEntry
  deriving DecidableEq, Repr

def UnaryBucket.empty : UnaryBucket := ⟨.empty, .empty, .empty, .empty⟩

def unaryEpochValid (epoch : UInt64) : Bool :=
  epoch != 0 && (epoch &&& (unaryNext - 1)) == 0

def unaryEpochReset (epoch : UInt64) : UInt64 :=
  let next := epoch + unaryNext
  if next == 0 then unaryNext else next

def unaryKeyBase (epoch : UInt64) (t : PackedTerm) : UInt64 :=
  t.bits ||| epoch

def unaryAddress (epoch : UInt64) (t : PackedTerm) (mode : Bool) : UInt64 :=
  let m : UInt64 := if mode then unaryMode else 0
  t.bits ||| m ||| epoch

def UnaryBucket.getAt (b : UnaryBucket) (i : Fin 4) : PackedUnaryEntry :=
  match i with
  | ⟨0, _⟩ => b.e0
  | ⟨1, _⟩ => b.e1
  | ⟨2, _⟩ => b.e2
  | ⟨3, _⟩ => b.e3

def UnaryBucket.setAt (b : UnaryBucket) (i : Fin 4) (e : PackedUnaryEntry) : UnaryBucket :=
  match i with
  | ⟨0, _⟩ => { b with e0 := e }
  | ⟨1, _⟩ => { b with e1 := e }
  | ⟨2, _⟩ => { b with e2 := e }
  | ⟨3, _⟩ => { b with e3 := e }

def UnaryBucket.get (epoch : UInt64) (b : UnaryBucket) (t : PackedTerm) (mode : Bool) :
    Option PackedTerm :=
  if t.ctx < ctxLimit64 then
    let key := unaryAddress epoch t mode
    if b.e0.key == key then some b.e0.result
    else if b.e1.key == key then some b.e1.result
    else if b.e2.key == key then some b.e2.result
    else if b.e3.key == key then some b.e3.result
    else none
  else none

def UnaryBucket.getInfer (epoch : UInt64) (b : UnaryBucket) (t : PackedTerm)
    (requireChecked : Bool) : Option PackedTerm :=
  if t.ctx < ctxLimit64 then
    let keyBase := unaryKeyBase epoch t
    let notMode := ~~~unaryMode
    let hit? :=
      if (b.e0.key &&& notMode) == keyBase then some b.e0
      else if (b.e1.key &&& notMode) == keyBase then some b.e1
      else if (b.e2.key &&& notMode) == keyBase then some b.e2
      else if (b.e3.key &&& notMode) == keyBase then some b.e3
      else none
    match hit? with
    | none => none
    | some e => if !requireChecked || (e.key &&& unaryMode) != 0 then some e.result else none
  else none

def UnaryBucket.firstFree (epoch : UInt64) (b : UnaryBucket) : Option (Fin 4) :=
  if b.e0.key < epoch then some ⟨0, by decide⟩
  else if b.e1.key < epoch then some ⟨1, by decide⟩
  else if b.e2.key < epoch then some ⟨2, by decide⟩
  else if b.e3.key < epoch then some ⟨3, by decide⟩
  else none

def UnaryBucket.findInfer (epoch : UInt64) (b : UnaryBucket) (t : PackedTerm) :
    Option (Fin 4) :=
  let keyBase := unaryKeyBase epoch t
  let notMode := ~~~unaryMode
  if (b.e0.key &&& notMode) == keyBase then some ⟨0, by decide⟩
  else if (b.e1.key &&& notMode) == keyBase then some ⟨1, by decide⟩
  else if (b.e2.key &&& notMode) == keyBase then some ⟨2, by decide⟩
  else if (b.e3.key &&& notMode) == keyBase then some ⟨3, by decide⟩
  else none

/-- Exact mirror of `cache.rs::Unary::put_infer` including non-downgrade guard. -/
def UnaryBucket.putInfer (epoch : UInt64) (b : UnaryBucket) (evictWay : Fin 4)
    (t : PackedTerm) (checked : Bool) (res : PackedTerm) : UnaryBucket :=
  if t.ctx ≥ ctxLimit64 then b
  else
    let keyBase := unaryKeyBase epoch t
    let key := keyBase ||| (if checked then unaryMode else 0)
    match b.findInfer epoch t with
    | some i =>
      let e := b.getAt i
      if checked || (e.key &&& unaryMode) == 0 then b.setAt i ⟨key, res⟩ else b
    | none =>
      let way := (b.firstFree epoch).getD evictWay
      b.setAt way ⟨key, res⟩

def UnaryBucket.retainEntry (epoch : UInt64) (keep : PackedTerm → Bool)
    (e : PackedUnaryEntry) : PackedUnaryEntry :=
  if e.key ≥ epoch && !(keep (PackedTerm.operand e.key) && keep e.result) then
    { e with key := 0 }
  else e

def UnaryBucket.retain (epoch : UInt64) (keep : PackedTerm → Bool)
    (b : UnaryBucket) : UnaryBucket :=
  ⟨retainEntry epoch keep b.e0, retainEntry epoch keep b.e1,
   retainEntry epoch keep b.e2, retainEntry epoch keep b.e3⟩

def UnaryBucket.reset (epoch : UInt64) (b : UnaryBucket) : UInt64 × UnaryBucket :=
  let next := epoch + unaryNext
  if next == 0 then (unaryNext, .empty) else (next, b)

def UnaryBucket.uniqueInfer (epoch : UInt64) (b : UnaryBucket) : Prop :=
  ∀ i j : Fin 4, i ≠ j →
    (b.getAt i).key ≥ epoch → (b.getAt j).key ≥ epoch →
    ((b.getAt i).key &&& ~~~unaryMode) ≠ ((b.getAt j).key &&& ~~~unaryMode)

/-! ## Exact `cache.rs::Equality` 4-way bucket model (`r | flags`) -/

def eqNext : UInt64 := (1 : UInt64) <<< 48
def eqHandleMask : UInt64 := ((1 : UInt64) <<< 48) - 1
def eqStrictKnown : UInt64 := (1 : UInt64) <<< 48
def eqStrictVal : UInt64 := (1 : UInt64) <<< 49
def eqProofKnown : UInt64 := (1 : UInt64) <<< 50
def eqProofVal : UInt64 := (1 : UInt64) <<< 51
def eqFlagsMask : UInt64 := eqStrictKnown ||| eqStrictVal ||| eqProofKnown ||| eqProofVal
def eqUpperMask : UInt64 := ~~~(eqHandleMask ||| eqFlagsMask)

structure PackedEqEntry where
  l : UInt64
  r : UInt64
  deriving DecidableEq, Repr

def PackedEqEntry.empty : PackedEqEntry := ⟨0, 0⟩

structure EqBucket where
  p0 : PackedEqEntry
  p1 : PackedEqEntry
  p2 : PackedEqEntry
  p3 : PackedEqEntry
  deriving DecidableEq, Repr

def EqBucket.empty : EqBucket := ⟨.empty, .empty, .empty, .empty⟩

def eqEpochValid (epoch : UInt64) : Bool :=
  epoch != 0 && (epoch &&& eqHandleMask) == 0

def eqCanonPair (a b : PackedTerm) : PackedTerm × PackedTerm :=
  if a.bits ≤ b.bits then (a, b) else (b, a)

def eqFlags (proof result : Bool) : UInt64 :=
  match proof, result with
  | false, true  => eqStrictKnown ||| eqStrictVal ||| eqProofKnown ||| eqProofVal
  | false, false => eqStrictKnown
  | true,  false => eqProofKnown ||| eqStrictKnown
  | true,  true  => eqProofKnown ||| eqProofVal

def EqBucket.getAt (b : EqBucket) (i : Fin 4) : PackedEqEntry :=
  match i with
  | ⟨0, _⟩ => b.p0
  | ⟨1, _⟩ => b.p1
  | ⟨2, _⟩ => b.p2
  | ⟨3, _⟩ => b.p3

def EqBucket.setAt (b : EqBucket) (i : Fin 4) (e : PackedEqEntry) : EqBucket :=
  match i with
  | ⟨0, _⟩ => { b with p0 := e }
  | ⟨1, _⟩ => { b with p1 := e }
  | ⟨2, _⟩ => { b with p2 := e }
  | ⟨3, _⟩ => { b with p3 := e }

def EqBucket.findPair (b : EqBucket) (key bb : UInt64) : Option (Fin 4) :=
  if b.p0.l == key && (b.p0.r &&& eqHandleMask) == bb then some ⟨0, by decide⟩
  else if b.p1.l == key && (b.p1.r &&& eqHandleMask) == bb then some ⟨1, by decide⟩
  else if b.p2.l == key && (b.p2.r &&& eqHandleMask) == bb then some ⟨2, by decide⟩
  else if b.p3.l == key && (b.p3.r &&& eqHandleMask) == bb then some ⟨3, by decide⟩
  else none

def EqBucket.firstFree (epoch : UInt64) (b : EqBucket) : Option (Fin 4) :=
  if b.p0.l < epoch then some ⟨0, by decide⟩
  else if b.p1.l < epoch then some ⟨1, by decide⟩
  else if b.p2.l < epoch then some ⟨2, by decide⟩
  else if b.p3.l < epoch then some ⟨3, by decide⟩
  else none

/-- Exact mirror of `cache.rs::Equality::get_mode`. -/
def EqBucket.getMode (epoch : UInt64) (b : EqBucket) (a b' : PackedTerm) (proof : Bool) :
    Option Bool :=
  if (a.ctx ||| b'.ctx) < ctxLimit64 then
    let (ca, cb) := eqCanonPair a b'
    let key := ca.bits ||| epoch
    let bb := cb.bits
    match b.findPair key bb with
    | none => none
    | some i =>
      let r := (b.getAt i).r
      let known := if proof then eqProofKnown else eqStrictKnown
      let val := if proof then eqProofVal else eqStrictVal
      if (r &&& known) != 0 then some ((r &&& val) != 0) else none
  else none

/-- Exact mirror of `cache.rs::Equality::put_mode` using bitwise `r ||| flags`. -/
def EqBucket.putMode (epoch : UInt64) (b : EqBucket) (evictWay : Fin 4)
    (a b' : PackedTerm) (proof result : Bool) : EqBucket :=
  if (a.ctx ||| b'.ctx) ≥ ctxLimit64 then b
  else
    let (ca, cb) := eqCanonPair a b'
    let key := ca.bits ||| epoch
    let bb := cb.bits
    let flags := eqFlags proof result
    match b.findPair key bb with
    | some i =>
      let e := b.getAt i
      b.setAt i ⟨e.l, e.r ||| flags⟩
    | none =>
      let way := (b.firstFree epoch).getD evictWay
      b.setAt way ⟨key, bb ||| flags⟩

def EqBucket.retainEntry (epoch : UInt64) (keep : PackedTerm → Bool)
    (e : PackedEqEntry) : PackedEqEntry :=
  if e.l ≥ epoch && !(keep (PackedTerm.operand e.l) && keep (PackedTerm.operand e.r)) then
    { e with l := 0 }
  else e

def EqBucket.retain (epoch : UInt64) (keep : PackedTerm → Bool) (b : EqBucket) : EqBucket :=
  ⟨retainEntry epoch keep b.p0, retainEntry epoch keep b.p1,
   retainEntry epoch keep b.p2, retainEntry epoch keep b.p3⟩

def EqBucket.reset (epoch : UInt64) (b : EqBucket) : UInt64 × EqBucket :=
  let next := epoch + eqNext
  if next == 0 then (eqNext, .empty) else (next, b)

/-- Semantic word invariant for `r` stored in `Equality` relative to true `(strict, proof)`. -/
def eqWordWf (verdict : Bool × Bool) (r bb : UInt64) : Prop :=
  (verdict.1 = true → verdict.2 = true) ∧
  (r &&& eqHandleMask) = bb ∧
  (r &&& eqUpperMask) = 0 ∧
  ((r &&& eqStrictVal) ≠ 0 → (r &&& eqStrictKnown) ≠ 0) ∧
  ((r &&& eqProofVal) ≠ 0 → (r &&& eqProofKnown) ≠ 0) ∧
  ((r &&& eqStrictKnown) ≠ 0 → ((r &&& eqStrictVal) ≠ 0 ↔ verdict.1 = true)) ∧
  ((r &&& eqProofKnown) ≠ 0 → ((r &&& eqProofVal) ≠ 0 ↔ verdict.2 = true))

/-- Canonical pair uniqueness across all 4 ways in the active epoch. -/
def EqBucket.unique (epoch : UInt64) (b : EqBucket) : Prop :=
  ∀ i j : Fin 4, i ≠ j →
    (b.getAt i).l ≥ epoch → (b.getAt j).l ≥ epoch →
    ¬ ((b.getAt i).l = (b.getAt j).l ∧
       ((b.getAt i).r &&& eqHandleMask) = ((b.getAt j).r &&& eqHandleMask))

/-- Every active slot in `b` satisfies `eqWordWf` against semantic oracle `sem`. -/
def EqBucket.wf (epoch : UInt64) (sem : UInt64 → UInt64 → Bool × Bool) (b : EqBucket) : Prop :=
  ∀ i : Fin 4,
    let e := b.getAt i
    e.l ≥ epoch →
    (e.l &&& ~~~eqHandleMask) = epoch →
    eqWordWf (sem (e.l &&& eqHandleMask) (e.r &&& eqHandleMask)) e.r (e.r &&& eqHandleMask)

/-! ## Exact `run.rs::DedupCache` guard model -/

structure DedupEntry where
  hashHi : UInt64
  hashLo : UInt64
  canonCert : CanonCert
  rowName : String
  depsCanon : List Nat
  builtinsCanon : List Nat
  subsCost : Nat
  subLimit : Nat
  deriving DecidableEq, Repr

/-- Exact structural equality guard executed even when 128-bit hashes collide. -/
def dedupProbeGuard (hashHit : Bool) (stored probe : DedupEntry) : Bool :=
  hashHit &&
  stored.canonCert.subsWithinLimit &&
  decide (stored.canonCert = probe.canonCert) &&
  decide (stored.depsCanon = probe.depsCanon) &&
  decide (stored.builtinsCanon = probe.builtinsCanon) &&
  decide (stored.subsCost < probe.subLimit)

/-! ## Computable Packed Reference Checker -/

/-- Packed static expression arena entry pairing `PackedTerm` flags with its `Expr` AST. -/
structure PackedNode where
  term : PackedTerm
  expr : Expr
  deriving DecidableEq, Repr

/-- Encode a pure `Expr` into a `PackedTerm` carrying exact `OPEN`/`ULEV`/`MASK`/`DYNAMIC` bits. -/
def packExpr (id : UInt32) (ctx : UInt32) (e : Expr) : PackedTerm :=
  let ul := e.hasLevels
  let op := e.loose > 0
  match e with
  | .bvar _ => PackedTerm.mkStatic nodeVar id ctx op ul
  | .sort l => if ul then PackedTerm.mkStatic nodeSort id ctx op true
               else PackedTerm.sort (match l with | .zero => 0 | .succ .zero => 1 | _ => id)
  | .const _ => PackedTerm.constant (id &&& termMask)
  | .app _ _ => PackedTerm.mkStatic nodeApp id ctx op ul
  | .lam _ _ => PackedTerm.mkStatic nodeLam id ctx op ul
  | .pi _ _ => PackedTerm.mkStatic nodePi id ctx op ul
  | .letE _ _ _ => PackedTerm.mkStatic nodeLet id ctx op ul
  | .litNat n => PackedTerm.nat n.toUInt32

/-- Checker cache state bundling packed `Unary` and `Equality` 4-way buckets. -/
structure PackedCacheState where
  unaryEpoch : UInt64
  unary : UnaryBucket
  eqEpoch : UInt64
  eq : EqBucket
  exprTable : List (PackedTerm × Expr)
  deriving DecidableEq, Repr

def PackedCacheState.init : PackedCacheState :=
  ⟨unaryNext, .empty, eqNext, .empty, []⟩

/-- Record/check bidirectional typing with `UnaryBucket` caching (`checked=true`).
    On cache hit, returns the cached packed type decoded from `exprTable` if present;
    on miss, runs `inferExpr` and stores the packed result with `MODE=1`. -/
def inferPackedStep (env : Nat → Option EnvEntry) (st : PackedCacheState)
    (Γ : List Expr) (keyTerm : PackedTerm) (e : Expr) (nextId : UInt32) :
    Option Expr × PackedCacheState :=
  match st.unary.getInfer st.unaryEpoch keyTerm true with
  | some cachedT =>
    match st.exprTable.find? (fun p => p.1 == cachedT) with
    | some (_, ty) => (some ty, st)
    | none => (inferExpr env Γ e, st)
  | none =>
    match inferExpr env Γ e with
    | none => (none, st)
    | some ty =>
      let tyTerm := packExpr nextId keyTerm.ctx ty
      let u' := st.unary.putInfer st.unaryEpoch ⟨0, by decide⟩ keyTerm true tyTerm
      (some ty, { st with unary := u', exprTable := (tyTerm, ty) :: st.exprTable })

/-- Soundness invariant linking `PackedCacheState` back to `HasType env Γ`. -/
def PackedCacheState.soundFor (env : Nat → Option EnvEntry) (Γ : List Expr)
    (keyTerm : PackedTerm) (e : Expr) (st : PackedCacheState) : Prop :=
  ∀ cachedT ty,
    st.unary.getInfer st.unaryEpoch keyTerm true = some cachedT →
    (cachedT, ty) ∈ st.exprTable →
    HasType env Γ e ty

/-- Computable exact syntactic/closure equality check cached in packed `EqBucket`. -/
def defEqPackedStep (st : PackedCacheState) (ta tb : PackedTerm)
    (ca cb : Closure) (proofMode : Bool) : Bool × PackedCacheState :=
  match st.eq.getMode st.eqEpoch ta tb proofMode with
  | some v => (v, st)
  | none =>
    let strictEq := decide (ca.denote = cb.denote)
    let res := if proofMode then strictEq else strictEq
    let eq' := st.eq.putMode st.eqEpoch ⟨0, by decide⟩ ta tb proofMode res
    (res, { st with eq := eq' })

/-- Top-level computable check function over packed terms, closures, caches, and env. -/
def checkPackedExpr (env : Nat → Option EnvEntry) (st : PackedCacheState)
    (Γ : List Expr) (keyTerm : PackedTerm) (e T : Expr) (nextId : UInt32) :
    Bool × PackedCacheState :=
  match inferPackedStep env st Γ keyTerm e nextId with
  | (some T', st') =>
    if T' == T then (true, st')
    else (false, st')
  | (none, st') => (false, st')

/-! ## Top-level Frozen Refinement Specs -/

def RustBitLayoutSpec : Prop :=
  (∀ (t : PackedTerm), t.ctx.toNat < 65536 → PackedTerm.operand t.bits = t) ∧
  (∀ (t1 t2 : PackedTerm), t1.bits = t2.bits → t1 = t2) ∧
  (∀ (t : PackedTerm) (hi : UInt64), t.ctx.toNat < 65536 →
    PackedTerm.operand (t.bits ||| (hi <<< 48)) = t) ∧
  (∀ (k : UInt8) (idx ctx : UInt32), k.toNat < 16 → idx.toNat < 2 ^ 25 →
    let t := PackedTerm.value k idx ctx
    t.dynamic = true ∧ t.kind = k ∧ t.index = idx ∧ t.ctx = ctx ∧
    t.isOpen = false ∧ t.hasUlev = false) ∧
  (∀ (t : PackedTerm), t.kind = nodeLam →
    let p := t.inferredPi
    p.dynamic = true ∧ p.kind = nodePi ∧ p.index = t.index ∧ p.ctx = t.ctx ∧
    p.isOpen = false ∧ p.hasUlev = false) ∧
  (∀ (k : UInt8) (idx ctx : UInt32) (op ul : Bool), k.toNat < 16 →
    let t := PackedTerm.mkStatic k idx ctx op ul
    t.dynamic = false ∧ t.kind = k ∧ t.index = (idx &&& termMask) ∧
    t.isOpen = op ∧ t.hasUlev = ul ∧ t.ctx = ctx)

def RustUnaryCacheSpec : Prop :=
  (∀ (e1 e2 : UInt64) (t1 t2 : PackedTerm) (m1 m2 : Bool),
    t1.ctx.toNat < 65536 → t2.ctx.toNat < 65536 →
    unaryEpochValid e1 = true → unaryEpochValid e2 = true →
    unaryAddress e1 t1 m1 = unaryAddress e2 t2 m2 →
    e1 = e2 ∧ t1 = t2 ∧ m1 = m2) ∧
  (∀ (epoch : UInt64) (b : UnaryBucket) (w : Fin 4) (t : PackedTerm) (res res2 : PackedTerm),
    unaryEpochValid epoch = true → t.ctx.toNat < 65536 → b.uniqueInfer epoch →
    b.getInfer epoch t true = some res →
    (b.putInfer epoch w t false res2).getInfer epoch t true = some res) ∧
  (∀ (epoch : UInt64) (b : UnaryBucket) (t : PackedTerm),
    t.ctx.toNat ≥ 65536 → b.getInfer epoch t false = none ∧ b.getInfer epoch t true = none) ∧
  (∀ (epoch : UInt64) (b : UnaryBucket),
    unaryEpochValid epoch = true →
    unaryEpochValid (b.reset epoch).1 = true ∧ ((b.reset epoch).1 ≠ epoch ∨ (b.reset epoch).2 = .empty)) ∧
  (∀ (epoch : UInt64) (keep : PackedTerm → Bool) (b : UnaryBucket) (i : Fin 4),
    let e := b.getAt i
    let e' := (b.retain epoch keep).getAt i
    e.key ≥ epoch → !(keep (PackedTerm.operand e.key) && keep e.result) → e'.key = 0)

def RustEqCacheSpec : Prop :=
  (∀ (a b : PackedTerm), eqCanonPair a b = eqCanonPair b a) ∧
  (∀ (a b : PackedTerm), (eqCanonPair a b).1.bits ≤ (eqCanonPair a b).2.bits) ∧
  (∀ (r : UInt64) (p v : Bool), ((r ||| eqFlags p v) &&& eqHandleMask) = (r &&& eqHandleMask)) ∧
  (∀ (sp : Bool × Bool) (r bb : UInt64) (proof res : Bool),
    res = (if proof then sp.2 else sp.1) →
    eqWordWf sp r bb → eqWordWf sp (r ||| eqFlags proof res) bb) ∧
  (∀ (epoch : UInt64) (b : EqBucket) (w : Fin 4) (a b' : PackedTerm) (p v : Bool),
    eqEpochValid epoch = true → b.unique epoch →
    (b.putMode epoch w a b' p v).unique epoch) ∧
  (∀ (epoch : UInt64) (sem : UInt64 → UInt64 → Bool × Bool) (b : EqBucket)
     (w : Fin 4) (a b' : PackedTerm) (p v : Bool),
    eqEpochValid epoch = true →
    (a.ctx ||| b'.ctx) < ctxLimit64 →
    (∀ x y, (sem x y).1 = true → (sem x y).2 = true) →
    v = (let c := eqCanonPair a b'; if p then (sem c.1.bits c.2.bits).2 else (sem c.1.bits c.2.bits).1) →
    b.unique epoch → b.wf epoch sem →
    (b.putMode epoch w a b' p v).wf epoch sem) ∧
  (∀ (epoch : UInt64) (b : EqBucket),
    eqEpochValid epoch = true →
    eqEpochValid (b.reset epoch).1 = true ∧ ((b.reset epoch).1 ≠ epoch ∨ (b.reset epoch).2 = .empty)) ∧
  (∀ (epoch : UInt64) (keep : PackedTerm → Bool) (b : EqBucket) (i : Fin 4),
    let e := b.getAt i
    let e' := (b.retain epoch keep).getAt i
    e.l ≥ epoch → !(keep (PackedTerm.operand e.l) && keep (PackedTerm.operand e.r)) → e'.l = 0)

def RustDedupAndExecSpec : Prop :=
  (∀ (h : Bool) (c1 c2 : DedupEntry),
    dedupProbeGuard h c1 c2 = true →
    dedupEligible c1.canonCert c2.canonCert ∧
    c1.depsCanon = c2.depsCanon ∧
    c1.builtinsCanon = c2.builtinsCanon ∧
    c1.subsCost < c2.subLimit) ∧
  (∀ (hHi hLo : UInt64) (c1 c2 : DedupEntry),
    c1.hashHi = hHi → c2.hashHi = hHi → c1.hashLo = hLo → c2.hashLo = hLo →
    c1.canonCert ≠ c2.canonCert →
    dedupProbeGuard true c1 c2 = false) ∧
  (∀ (env : Nat → Option EnvEntry) (st : PackedCacheState) (Γ : List Expr)
     (keyTerm : PackedTerm) (e T : Expr) (nextId : UInt32),
    st.soundFor env Γ keyTerm e →
    (inferPackedStep env st Γ keyTerm e nextId).1 = some T →
    HasType env Γ e T) ∧
  (∀ (env : Nat → Option EnvEntry) (st : PackedCacheState) (Γ : List Expr)
     (keyTerm : PackedTerm) (e T : Expr) (nextId : UInt32),
    st.soundFor env Γ keyTerm e →
    (checkPackedExpr env st Γ keyTerm e T nextId).1 = true →
    HasType env Γ e T)

def RustRefinementV2Spec : Prop :=
  RustBitLayoutSpec ∧ RustUnaryCacheSpec ∧ RustEqCacheSpec ∧ RustDedupAndExecSpec

end LambKernelV2.Specs
