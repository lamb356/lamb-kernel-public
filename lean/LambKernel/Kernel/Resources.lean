import LambKernel.IR.Decode

/-!
Executable arena accounting for the validated IR boundary. The double-ended arena
fits exactly when the permanent words plus the live scratch words fit at each step.
All sizes use Nat, so an overflowing sum cannot wrap into a successful allocation.
-/

namespace LambKernel.Kernel

open LambKernel.IR

namespace InitialArena

private def floorPow2 (n : Nat) : Nat :=
  if n == 0 then 0 else 2 ^ n.log2

/-- All bucket caps in the VM are powers of two, and all requests are at least 2. -/
private def buckets (request cap : Nat) : Nat :=
  min cap (2 ^ ((request - 1).log2 + 1))

private def memoWords (p : Nat) : Nat := if p == 0 then 0 else 5 * 2 ^ p

/-- Largest enabled table under both limits. Power zero disables the table. -/
private def memoUnder (target budget : Nat) : Nat :=
  memoWords (min target (budget / 5).log2)

private def memoTotal (cap p exprs : Nat) : Nat :=
  let req := memoWords p
  if p == 0 then 0
  else if p < 12 then
    let rem := cap - req
    req + memoUnder p (rem / 16) + memoUnder p (rem / 10)
  else
    let h := min 20 exprs.log2
    let d := max req (memoUnder (max p (min 18 (max 14 h))) (cap / 12))
    let w := memoUnder (min 17 (max 13 h)) ((cap - d) / 14)
    let rem := cap - d - w
    let i := memoUnder (min 18 (max 14 (h + 1))) (rem / (if rem >= 2000000 then 5 else 10))
    d + w + i

private structure Layout where
  cap : Nat
  fixed : Nat
  slab : Nat
  stack : Nat
  locals : Nat
  smallCache : Bool
  permSlots : Nat
  ephemSlots : Nat

/-- The sizing order is significant. In particular, the slab uses the budget before
    allocating the environment buckets, and the local context uses it after the stack. -/
private def layout (raw : RawEnv) (arenaWords p : Nat) : Layout :=
  let cap := min arenaWords (u32MaxNat - 1)
  let names := raw.names.size
  let levels := raw.levels.size
  let exprs := raw.exprs.size
  let decls := raw.decls.size
  let memos := memoTotal cap p exprs
  let free := cap - memos
  let unfoldWords :=
    if p != 0 && free >= 65536 then
      3 * buckets (max 512 (2 * decls)) (if free >= 2097152 then 16384 else 4096)
    else 0
  let rem := free - unfoldWords
  let limit := max 4 (floorPow2 (rem / 32))
  let strings := buckets (max 32 (2 * names)) (min limit 65536)
  let lvls := buckets (max 16 (2 * levels)) (min limit 32768)
  let perm := buckets (max 64 (2 * exprs)) (min 524288 (max 4 (floorPow2 (rem / 16))))
  let ephem := buckets (max 256 (4 * exprs)) (min 1048576 (max 4 (floorPow2 (rem / 10))))
  let env := buckets (max 32 (4 * decls)) (min limit 65536)
  -- Both string and name buckets, plus the anonymous name and the zero level.
  let tables := 2 * strings + 6 + lvls + 5 + perm + ephem
  let cache := if rem - tables >= 96 + 256 then 96 else 0
  let slab := min (16 * decls) ((rem - tables - cache) / 32)
  let rem2 := rem - tables - cache - env - slab
  let dag := 4 * (if rem2 >= 2097152 then 8192 else if rem2 >= 524288 then 2048
                  else if rem2 >= 65536 then 512 else 0)
  let rest := rem2 - dag
  let stack := if rest >= 1048576 then 65536 else if rest >= 65536 then rest / 16
               else min rest (max 64 (rest / 4))
  let locals := min 4096 (max 16 ((rest - stack) / 64))
  let fixed := memos + unfoldWords + tables + cache + env + slab + dag + stack +
               6 * locals + buckets locals 2048
  { cap, fixed, slab, stack, locals, smallCache := cache != 0
    permSlots := perm - perm / 4, ephemSlots := ephem - ephem / 4 }

/-! The model only needs canonical IDs and word counts. Chained buckets with full key
    comparison preserve equality even on hash collisions. IDs are positive allocation
    positions, with zero reserved for the anonymous name, zero level and absent entries. -/

private abbrev Index (α : Type) := Array (List (α × Nat))

-- Use a transparent bucket function so that the kernel can reduce the full
-- checker on closed files. Equality always compares the complete key.
private class Bucket (α : Type) where
  index : α → Nat

private instance : Bucket String where
  index s := (s.front?.map Char.toNat |>.getD 0) * 131 + s.utf8ByteSize

private instance : Bucket (Nat × Nat × Nat) where
  index k := k.1 + 17 * k.2.1 + 131 * k.2.2

private instance : Bucket (Nat × Nat × Nat × Nat × List Nat) where
  index k := k.1 + 17 * k.2.1 + 131 * k.2.2.1 + 257 * k.2.2.2.1 + k.2.2.2.2.length

private def lookup {α : Type} [BEq α] [Bucket α] (t : Index α) (k : α) : Nat :=
  let chain := t.getD (Bucket.index k % t.size) []
  (chain.findSome? fun x => if x.1 == k then some x.2 else none).getD 0

private def insert {α : Type} [Bucket α] (t : Index α) (k : α) (i : Nat) : Index α :=
  t.modify (Bucket.index k % t.size) ((k, i) :: ·)

private abbrev Node := Nat × Nat × Nat
private abbrev ExprKey := Nat × Nat × Nat × Nat × List Nat

private structure Load where
  cfg : Layout
  used : Nat
  peak : Nat := 0
  strings : Index String
  names : Index Node
  levels : Index Node
  exprs : Index ExprKey
  nameMap : Array Nat := #[]
  levelMap : Array Nat := #[]
  exprMap : Array Nat
  slots : Nat
  halted : Bool := false

private def Load.fits (s : Load) : Bool := max s.used s.peak <= s.cfg.cap

private def Load.string (s : Load) (str : String) : Load × Nat :=
  let hit := lookup s.strings str
  if hit != 0 then (s, hit)
  else
    let len := str.utf8ByteSize
    let cost := if len + 3 > u32MaxNat then u32MaxNat else 3 + (len + 3) / 4
    ({ s with used := s.used + cost, strings := insert s.strings str s.used }, s.used)

private def Load.name (s : Load) (key : Node) : Load × Nat :=
  let hit := lookup s.names key
  if hit != 0 then (s, hit)
  else ({ s with used := s.used + 6, names := insert s.names key s.used }, s.used)

private def Load.segment (s : Load) (parent : Nat) (str : String) : Load × Nat :=
  let (s, sid) := s.string str
  s.name (1, parent, sid)

private def Load.level (s : Load) (key : Node) : Load × Nat :=
  let hit := lookup s.levels key
  if hit != 0 then (s, hit)
  else ({ s with used := s.used + 5, levels := insert s.levels key s.used }, s.used)

/-- Pre-intern the same paths as KernelState.new, sharing both prefixes and segments. -/
private def builtins : List (String × List String) :=
  [("Nat", ["zero", "succ", "add", "sub", "mul", "pow", "div", "mod", "beq", "ble"]),
   ("Bool", ["true", "false"]), ("String", ["mk"]), ("Char", ["ofNat"]),
   ("List", ["nil", "cons"]), ("Eq", []), ("Quot", ["mk", "lift", "ind"])]

private def Load.builtin (s : Load) (path : String × List String) : Load :=
  let (s, parent) := s.segment 0 path.1
  path.2.foldl (fun st str => (st.segment parent str).1) s

private def Load.nameId (s : Load) (i : UInt32) : Nat := s.nameMap.getD i.toNat 0
private def Load.levelId (s : Load) (i : UInt32) : Nat := s.levelMap.getD i.toNat 0
private def Load.exprId (s : Load) (i : UInt32) : Nat := s.exprMap.getD i.toNat 0

private def Load.loadName (s : Load) (n : RawName) : Load :=
  let (s, i) := match n with
    | .anon => (s, 0)
    | .str p str => s.segment (s.nameId p) str
    | .num p k => s.name (2, s.nameId p, k.toNat)
  { s with nameMap := s.nameMap.push i }

private def Load.loadLevel (s : Load) (l : RawLevel) : Load :=
  let (s, i) := match l with
    | .zero => (s, 0)
    | .succ a => s.level (1, s.levelId a, 0)
    | .max a b => s.level (2, s.levelId a, s.levelId b)
    | .imax a b => s.level (3, s.levelId a, s.levelId b)
    | .param n => s.level (4, s.nameId n, 0)
  { s with levelMap := s.levelMap.push i }

/-- The permanent and ephemeral tables stop recording new keys at 75% occupancy.
    A small variable cache can still retain a node beyond this point. Constant level
    lists occupy temporary scratch even on a hit, plus a permanent copy on a miss. -/
private def Load.expr (s : Load) (key : ExprKey) (len : Nat := 0) : Load × Nat :=
  let hit := lookup s.exprs key
  let used := if hit != 0 then s.used else s.used + 6 + len
  let peak := max s.peak (used + len)
  if hit != 0 then ({ s with peak }, hit)
  else
    let cached := s.cfg.smallCache &&
      ((key.1 == 0 && key.2.1 < 32) || (key.1 == 1 && key.2.1 < 64))
    let exprs := if s.slots != 0 || cached then insert s.exprs key s.used else s.exprs
    ({ s with used, peak, exprs, slots := s.slots - 1 }, s.used)

private def Load.sort (s : Load) (level : Nat) : Load × Nat :=
  s.expr (2, level, 0, 0, [])

private def Load.intern (s : Load) (raw : RawEnv) (e : RawExpr) : Load × Nat :=
  match e with
  | .bvar i => s.expr (0, i.toNat, 0, 0, [])
  | .sort l => s.sort (s.levelId l)
  | .const n off len =>
    let ls := (raw.getLevelList off len).map s.levelId
    s.expr (3, s.nameId n, 0, 0, ls) len.toNat
  | .app f a => s.expr (4, s.exprId f, s.exprId a, 0, [])
  -- HashConsExpr deliberately erases binder names, binder info and let nonDep.
  | .lam _ _ ty b => s.expr (5, s.exprId ty, s.exprId b, 0, [])
  | .forallE _ _ ty b => s.expr (6, s.exprId ty, s.exprId b, 0, [])
  | .letE _ _ ty v b => s.expr (7, s.exprId ty, s.exprId v, s.exprId b, [])
  | .litNat str =>
    let (s, sid) := s.string str
    s.expr (8, sid, 0, 0, [])
  | .litStr str =>
    let (s, sid) := s.string str
    s.expr (9, sid, 0, 0, [])
  | .proj n i b => s.expr (10, s.nameId n, i.toNat, s.exprId b, [])

private def children : RawExpr → List UInt32
  | .app f a | .lam _ _ f a | .forallE _ _ f a => [f, a]
  | .letE _ _ ty v b => [ty, v, b]
  | .proj _ _ b => [b]
  | .bvar _ | .sort _ | .const _ _ _ | .litNat _ | .litStr _ => []

/-- Depth-first postorder, including the VM's order for sibling nodes. An unresolved
    node schedules at most three children and one revisit. Backward edges ensure it is
    then resolved before another occurrence can expand. Stack overflow is a distinct
    error and stops the OOM scan before any later allocations. -/
private def resolveLoop (raw : RawEnv) : Nat → List UInt32 → Nat → Load → Load
  | 0, _, _, s => s
  | _ + 1, [], _, s => s
  | fuel + 1, i :: todo, depth, s =>
    if !s.fits then s
    else if depth > s.cfg.stack then { s with halted := true }
    else if s.exprId i != 0 then resolveLoop raw fuel todo (depth - 1) s
    else
      let e := raw.exprs.getD i.toNat (.bvar 0)
      let pending := (children e).filter (fun j => s.exprId j == 0)
      if pending.isEmpty then
        let (s, id) := s.intern raw e
        let s := { s with exprMap := s.exprMap.setIfInBounds i.toNat id }
        resolveLoop raw fuel todo (depth - 1) s
      else resolveLoop raw fuel (pending ++ i :: todo) (depth + pending.length) s

private def resolve (raw : RawEnv) (s : Load) (i : UInt32) : Load :=
  if s.halted || s.exprId i != 0 then s
  else resolveLoop raw (4 * raw.exprs.size + 1) [i] 1 s

/-- Only unfolding bodies are permanent. Proof and opaque bodies are resolved lazily. -/
private def pin (raw : RawEnv) (s : Load) : RawDecl → Load
  | .axiomDecl _ _ _ ty _ | .opaqueDecl _ _ _ ty _ _ | .thmDecl _ _ _ ty _ =>
    resolve raw s ty
  | .defDecl _ _ _ ty v _ _ => resolve raw (resolve raw s ty) v
  | .quotDecl => s
  | .inductDecl _ _ _ start len _ =>
    raw.indTypes.foldl (fun st it =>
      raw.indCtors.foldl (fun acc c => resolve raw acc c.ty) (resolve raw st it.ty)
        it.ctorStart.toNat (it.ctorStart.toNat + it.ctorLen.toNat))
      s start.toNat (start.toNat + len.toNat)
  | .mutualDefDecl start len =>
    raw.mutDefs.foldl (fun st d => resolve raw (resolve raw st d.ty) d.val)
      s start.toNat (start.toNat + len.toNat)

private def load (raw : RawEnv) (cfg : Layout) : Load :=
  let n := raw.names.size
  let l := raw.levels.size
  let e := raw.exprs.size
  let s : Load :=
    { cfg, used := cfg.fixed + n + l + e, slots := cfg.permSlots
      strings := Array.replicate (32 + n + e) [], names := Array.replicate (32 + n) []
      levels := Array.replicate (l + 1) [], exprs := Array.replicate (e + 1) []
      exprMap := Array.replicate e 0 }
  let s := builtins.foldl Load.builtin s
  let s := raw.names.foldl Load.loadName s
  let s := raw.levels.foldl Load.loadLevel s
  raw.decls.foldl (pin raw) s

/-! The first declaration is charged after the initial load.
    This also covers the common tiny-arena boundary where loading just fits but the
    first successor level and its sort do not. -/

private def Load.allocMeta (s : Load) (words : Nat) : Load :=
  if words <= s.cfg.slab then { s with cfg := { s.cfg with slab := s.cfg.slab - words } }
  else { s with used := s.used + words }

/-- Successor chains over zero or a declared parameter are already normalized. -/
private def simpleLevel (raw : RawEnv) (s : Load) (params : List Nat) : Nat → UInt32 → Bool
  | 0, _ => false
  | fuel + 1, i =>
    match raw.levels.getD i.toNat .zero with
    | .zero => true
    | .param n => params.contains (s.nameId n)
    | .succ j => simpleLevel raw s params fuel j
    | .max _ _ | .imax _ _ => false

private inductive Atom where
  | sort (level : Nat)
  | bvar (idx : Nat)

private def atom (raw : RawEnv) (s : Load) (ps : List Nat) (i : UInt32) : Option Atom :=
  match raw.exprs.getD i.toNat (.bvar 0) with
  | .sort l =>
    if simpleLevel raw s ps raw.levels.size l then some (.sort (s.levelId l)) else none
  | .bvar j => some (.bvar j.toNat)
  | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
  | .litNat _ | .litStr _ | .const _ _ _ | .proj _ _ _ => none

private abbrev Bindings := Array (Atom × Atom)

/-- Restrict inference accounting to sorts and let telescopes of sorts and variables.
    Unsupported terms still receive the full IR load check. -/
private def telescope (raw : RawEnv) (s : Load) (ps : List Nat) :
    Nat → UInt32 → Bindings → Option (Bindings × Atom)
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    match raw.exprs.getD i.toNat (.bvar 0) with
    | .letE _ _ ty v b => do
      let t ← atom raw s ps ty
      let a ← atom raw s ps v
      telescope raw s ps fuel b (acc.push (t, a))
    | .bvar _ | .sort _ => (atom raw s ps i).map (acc, ·)
    | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _
    | .litNat _ | .litStr _ | .const _ _ _ | .proj _ _ _ => none

private structure Binding where
  value : Nat
  type : Nat
  dependent : Bool

private def inferAtom (s : Load) (ctx : Array Binding) : Atom → Load × Binding
  | .sort u =>
    let (s, v) := s.level (1, u, 0)
    let (s, _) := s.sort v
    (s, ⟨u, v, false⟩)
  | .bvar j => (s, ctx.getD (ctx.size - 1 - j) ⟨0, 0, false⟩)

/-- Unequal simple universes are compared by flattening both into a pair of
    (base, offset) atoms. The two two-word scratch allocations overlap in time. -/
private def Load.unequalSorts (s : Load) : Load :=
  { s with peak := max s.peak (s.used + 4), halted := true }

private def bindLet (acc : Load × Array Binding) (binding : Atom × Atom) :
    Load × Array Binding :=
  let (s, ctx) := acc
  if s.halted || !s.fits then acc
  else
    let (s, ty) := inferAtom s ctx binding.1
    let (s, val) := inferAtom s ctx binding.2
    if ty.value != val.type then (s.unequalSorts, ctx)
    else
      let (s, _) := s.expr (1, ctx.size, 0, 0, [])
      let dep := match binding.1 with | .bvar _ => true | .sort _ => false
      if ctx.size >= s.cfg.locals then ({ s with halted := true }, ctx)
      else (s, ctx.push { val with dependent := dep })

private def inferBody (s : Load) (expected : Nat) (lets : Bindings) (body : Atom) : Load :=
  -- F_INFER_LET_TEL holds two copies of the input indices, triples of local
  -- metadata, and the instantiated variables. One binder uses the scalar frame.
  let scratch := if lets.size >= 2 then 6 * lets.size else 0
  let (s, ctx) := lets.foldl bindLet ({ s with used := s.used + scratch }, #[])
  if s.halted || !s.fits then s
  else
    let (s, result) := inferAtom s ctx body
    let s := if result.dependent then (s.expr (0, 0, 0, 0, [])).1 else s
    let s := { s with used := s.used - scratch }
    if expected == result.type then s.allocMeta 8 else s.unequalSorts

private def firstSimple (raw : RawEnv) (s : Load) (ls ll ty : UInt32)
    (value : Option UInt32) (placeholder theoremBody : Bool) : Load :=
  let s := if s.halted then s else s.allocMeta ll.toNat
  let ps := (raw.getNameList ls ll).map s.nameId
  if s.halted || !s.fits || ps.eraseDups.length != ps.length then s
  else
    match atom raw s ps ty with
    | some (.sort u) =>
      match value with
      | none => (inferAtom s #[] (.sort u)).1.allocMeta 8
      | some v =>
        match telescope raw s ps raw.exprs.size v #[] with
        | none => s
        | some (lets, body) =>
          let s := (inferAtom s #[] (.sort u)).1
          -- A sort cannot be a proposition, so theorem checking stops here.
          if theoremBody then s
          else inferBody (if placeholder then s.allocMeta 8 else s) u lets body
    | some (.bvar _) | none => s

private def checkFirst (raw : RawEnv) (s : Load) : Load :=
  if s.halted || !s.fits then s
  else
    let s := { s with slots := s.cfg.ephemSlots }
    match raw.decls.getD 0 .quotDecl with
    | .axiomDecl _ ls ll ty _ => firstSimple raw s ls ll ty none false false
    | .defDecl _ ls ll ty val _ safety =>
      let unsafeDef := match safety with | .unsafeDecl => true | .safe | .partialDecl => false
      firstSimple raw s ls ll ty (some val) unsafeDef false
    | .opaqueDecl _ ls ll ty val _ =>
      firstSimple raw (resolve raw s val) ls ll ty (some val) false false
    | .thmDecl _ ls ll ty val =>
      firstSimple raw (resolve raw s val) ls ll ty (some val) false true
    | .inductDecl .. => s
    | .mutualDefDecl _ _ | .quotDecl => s

/-! Small initial inductive blocks. The counts below describe the canonical
construction of one motive, one minor per constructor, iota right-hand sides
and a recursor telescope. They are a resource model of `add_induct_inner`,
not a second typing rule. They can change a rejection boundary, never allow
a declaration to skip type checking. -/

private def arity (raw : RawEnv) : Nat → UInt32 → Nat
  | 0, _ => 0
  | fuel + 1, e =>
    match raw.exprs[e.toNat]? with
    | some (.forallE _ _ _ b) => arity raw fuel b + 1
    | _ => 0

private def fieldCounts (raw : RawEnv) (it : RawIndType) (p : Nat) : List Nat :=
  raw.indCtors.foldr (fun c acc => (arity raw raw.exprs.size c.ty - p) :: acc)
    [] (it.ctorStart.toNat + it.ctorLen.toNat) it.ctorStart.toNat

/-- The two monomorphic forms have either one nullary constructor, or
a nullary constructor and a direct recursive field. The polymorphic forms
have one type parameter and a head and recursive tail, or two parameters
and an index with one nullary constructor. -/
private inductive Form where
  | singleton
  | unary
  | sequence
  | indexed
  deriving BEq

private def form (raw : RawEnv) (s : Load) (it : RawIndType) (levels params : Nat) :
    Option Form :=
  let args := arity raw raw.exprs.size it.ty
  match levels, params, args, fieldCounts raw it params with
  | 0, 0, 0, [0] => some .singleton
  | 0, 0, 0, [0, 1] => do
    let second ← raw.indCtors[it.ctorStart.toNat + 1]?
    let .forallE _ _ dom ret ← raw.exprs[second.ty.toNat]? | none
    let .const name _ 0 ← raw.exprs[dom.toNat]? | none
    if s.exprId dom == s.exprId ret && s.nameId name == s.nameId it.name then some .unary else none
  | 1, 1, 1, [0, 2] => some .sequence
  | 1, 2, 3, [0] => some .indexed
  | _, _, _, _ => none

/-- Six-word nodes introduced by the canonical telescope construction.
Bound variables are separately interned against the already pinned input.
Level arguments of constants need their own word slices. The two
polymorphic rows describe the next block, with the first motive interned. -/
private structure Generated where
  sorts : Nat
  freeVars : Nat
  constants : Nat
  applications : Nat
  lambdas : Nat
  foralls : Nat
  bvars : List Nat
  levelArgs : Nat
  newLevels : Nat

private def generated : Form → Generated
  | .singleton => ⟨3, 3, 1, 5, 2, 6, [0, 2], 0, 2⟩
  | .unary => ⟨2, 6, 3, 24, 7, 13, [0, 1, 2, 3], 1, 2⟩
  | .sequence => ⟨2, 9, 3, 41, 7, 28, [0, 1, 2, 3, 4, 5], 4, 2⟩
  | .indexed => ⟨2, 8, 1, 39, 7, 29, [0, 1, 2, 3, 4], 1, 4⟩

private def Generated.words (g : Generated) : Nat :=
  6 * (g.sorts + g.freeVars + g.constants + g.applications + g.lambdas + g.foralls) +
    g.levelArgs + 5 * g.newLevels

/-- The scratch arrays remain live together through recursor registration.
Return and direct recursive spines retain their argument slices. -/
private def scratchWords (kind : Form) (levels params ctors : Nat) : Nat :=
  let indices := if kind == .indexed then 1 else 0
  let recursive := if kind == .unary || kind == .sequence then 1 else 0
  let fields := recursive + (if kind == .sequence then 1 else 0)
  let names := 2 + ctors
  let parsed := 4 + 6 + 6 * params + 11 * indices + levels
  let nested := 64 * 7
  let spines := (params + indices) * (ctors + recursive)
  let constructorData := (11 + 10) * ctors + 11 * fields + 13 * recursive + spines
  let recLevels := levels + 1
  let motivesMinors := 3 + 3 * ctors
  let recNamesPrefix := 1 + (params + 1 + ctors)
  names + parsed + nested + constructorData + recLevels + motivesMinors + recNamesPrefix

/-- DAG scratch is opportunistic. The first insertion grabs 64 four-word
slots if it can leave 32 words free. No table is allocated otherwise, so
a larger arena can actually run out before a smaller arena. Only scopes
creating more than 32 subsequent words can introduce an extra failure. -/
private def considerDag (s : Load) (live trailing made : Nat) : Load :=
  let last := s.used + live - trailing
  let start := last - made
  if start + 64 * 4 + 32 <= s.cfg.cap then
    { s with peak := max s.peak (last + 64 * 4) }
  else s

private def register (s : Load) (it : RawIndType) (kind : Form) (levels params : Nat) : Load :=
  let ctors := it.ctorLen.toNat
  let g := generated kind
  let s := (s.segment (s.nameId it.name) "rec").1
  let s := (s.segment 0 "u_1").1
  let s := g.bvars.foldl (fun acc i => (acc.expr (0, i, 0, 0, [])).1) s
  let metadata := 1 + (levels + 1) + (3 + 1 + 10) * ctors + 14 + 16
  let live := scratchWords kind levels params ctors
  let used := s.used + metadata + g.words
  let s := { s with used, peak := max s.peak (used + live) }
  -- Abstracting the motive uses one extra word and leaves one Pi
  -- plus the 16-word RecInfo. Parameter abstraction then closes the type.
  match kind with
  | .singleton => s
  | .unary => considerDag s (live + 1) (16 + 6) (8 * 6)
  | .sequence =>
    let s := considerDag s (live + 1) (16 + 6 * (1 + 15 + 1)) (8 * 6)
    considerDag s live (16 + 6) (15 * 6)
  | .indexed =>
    let s := considerDag s live (16 + 6 * (1 + 16 + 2)) (13 * 6)
    considerDag s live (16 + 6) (16 * 6)

/-- Stop the dynamic cost estimate at the first unsupported shape. In
particular, no corresponding claim is made for nested inductives, large
graphs with different sharing or later arbitrary declaration sequences. -/
private def inductiveBudget (raw : RawEnv) (s : Load) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i => do
    let .inductDecl _ ll p start 1 false ← raw.decls[i]? | none
    let it ← raw.indTypes[start.toNat]?
    let k ← form raw s it ll.toNat p.toNat
    if i == 0 && (k == .sequence || k == .indexed) then none
    else if i > 0 && (k == .singleton || k == .unary) then none
    else
      let s := register (s.allocMeta ll.toNat) it k ll.toNat p.toNat
      if !s.fits then some i else inductiveBudget raw s fuel (i + 1)

/-- Inference of telescopes with atomic binder types (sorts or variables)
allocates one free variable per binder and three parallel scratch arrays. -/
private def lambdaBudget (raw : RawEnv) (s : Load) (i : Nat) :
    Nat → UInt32 → Option Load
  | 0, _ => none
  | fuel + 1, v =>
    match raw.exprs[v.toNat]? with
    | some (.lam _ _ ty b) => do
      let a ← atom raw s [] ty
      let s := match a with
        | .sort u => (inferAtom s #[] (.sort u)).1
        | .bvar _ => s
      let s := (s.expr (1, i, 0, 0, [])).1
      lambdaBudget raw s (i + 1) fuel b
    | some (.bvar _) =>
      some { s with peak := max s.peak (s.used + if i >= 2 then 3 * i else 0) }
    | _ => none

private def atBoundary (raw : RawEnv) (s : Load) : Option Nat :=
  if !s.fits then some 0
  else if s.halted then none
  else
    let s := checkFirst raw s
    if !s.fits then some 0
    else if s.halted || s.cfg.cap - s.used >= 4096 then none
    else
      match raw.decls.getD 0 .quotDecl with
      | .inductDecl .. => inductiveBudget raw s 2 0
      | .thmDecl _ _ _ _ v =>
        if ((lambdaBudget raw s 0 raw.exprs.size v).getD s).fits then none else some 0
      | _ => none

end InitialArena

open InitialArena in
/-- Earliest modeled allocation failure, indexed by the number of preceding
declarations. Absence of an estimate still requires checking every declaration. -/
def arenaExhaustion (raw : IR.RawEnv) (arenaWords memoPow2 : Nat) : Option Nat :=
  if memoPow2 > 24 || raw.exprs.size > arenaWords then some 0
  else
    let cfg := layout raw arenaWords memoPow2
    if cfg.fixed + raw.names.size + raw.levels.size + raw.exprs.size > cfg.cap then some 0
    else atBoundary raw (load raw cfg)

end LambKernel.Kernel
