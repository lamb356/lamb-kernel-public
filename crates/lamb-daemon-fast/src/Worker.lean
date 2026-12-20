/- One trusted-local-input Lean process per document and import environment.
   The daemon sends EOF before replacing this process. No import initializer
   is run against two versions of the same module within one worker. -/
module
import Lean.Elab.Frontend
import Lean.Elab.Deriving.FromToJson
import Lean.Data.Json
import Lean.Compiler.NoncomputableAttr
import Lean.Server.InfoUtils
import Lean.Elab.Tactic.ElabTerm

open Lean Elab

namespace LambDaemon

structure Request where
  file : String
  moduleName : Array String
  source : String
  olean : Option String
  patch : Option (Array Nat)
  termReplay : Bool
  kernel : Bool
deriving FromJson

/- A slot is a term with an explicit expected type in a completed, diagnostic-free
   declaration. The current declaration must parse identically outside that term.
   The baseline remains immutable. A later unrelated edit goes to the ordinary
   incremental frontend with the *baseline* input and snapshots together. -/
structure Match where
  vars : Array Expr := #[]
  args : Array Expr := #[]

/-- Recover the substitution performed while closing the old proof. Local
    hypotheses can have become expressions (e.g. after a rewrite). Patterns
    never cross binders. The reconstructed proof is checked from scratch. -/
partial def bindPattern (p x : Expr) (m : Match) : Option Match := do
  let p := p.consumeMData
  let x := x.consumeMData
  match p with
  | .fvar .. =>
    if let some i := m.vars.idxOf? p then
      guard (m.args[i]? == some x)
      return m
    return { vars := m.vars.push p, args := m.args.push x }
  | .app f a =>
    let .app g b := x | none
    bindPattern a b (← bindPattern f g m)
  | .lit .. | .const .. | .sort .. =>
    guard (p == x)
    return m
  | _ => none

def findOccurrence (p body : Expr) (direct : Bool) : Option (Expr × Match × List Nat) := do
  let mut stack := #[(body, ([] : List Nat))]
  let mut found := none
  -- Retain a path rather than applying a whole-expression rewrite, which
  -- could also replace equal terms in unrelated parts of a shared proof.
  for _ in [:8192] do
    let some (e, path) := stack.back? | return ← found
    stack := stack.pop
    if path.length > 256 then return ← none
    if !e.isMData then
      if let some m := bindPattern p e {} then
        guard found.isNone
        found := some (e, m, path.reverse)
        if direct then return ← found
    match e with
    | .mdata _ t => stack := stack.push (t, 0 :: path)
    | .lam _ _ t _ => stack := stack.push (t, 1 :: path)
    | .letE _ _ v t _ =>
      guard (!direct)
      stack := (stack.push (v, 1 :: path)).push (t, 2 :: path)
    | .app f a =>
      guard (!direct)
      stack := (stack.push (f, 0 :: path)).push (a, 1 :: path)
    | .proj _ _ t => if !direct then stack := stack.push (t, 0 :: path)
    | _ => pure ()
  none

def plug? (e expected insert : Expr) (path : List Nat) : Option Expr := do
  match path with
  | [] =>
    guard (ExprStructEq.mk e == ExprStructEq.mk expected)
    return insert
  | i :: rest =>
    match e, i with
    | .mdata md t, 0 => return .mdata md (← plug? t expected insert rest)
    | .lam n a t bi, 1 => return .lam n a (← plug? t expected insert rest) bi
    | .letE n a v t nd, 1 => return .letE n a (← plug? v expected insert rest) t nd
    | .letE n a v t nd, 2 => return .letE n a v (← plug? t expected insert rest) nd
    | .app f a, 0 => return .app (← plug? f expected insert rest) a
    | .app f a, 1 => return .app f (← plug? a expected insert rest)
    | .proj n j t, 0 => return .proj n j (← plug? t expected insert rest)
    | _, _ => none

/- Delta transport. Preserve Name.str vs Name.num, levels and annotations.
   Binder names are anonymous in the canonical IR. Expression IDs are in
   postorder and may only refer to earlier expressions. -/
structure Wire where
  names : Array Json := #[.null]
  levels : Array Json := #[.null]
  exprs : Array Json := #[]
  nameIds : Std.HashMap Name Nat := {}
  levelIds : Std.HashMap Level Nat := {}
  exprIds : ExprStructMap Nat := {}

structure ProofContext where
  env : Kernel.Environment
  helper : Name
  vars : Array Expr
  args : Array Expr

/-- A later, independent bullet is replayed after every changed exact. -/
structure Continuation where
  goal : MVarId
  script : Syntax
  proof : Expr
  origDecl : MetavarDecl
  instType : Expr

structure Site where
  index : Nat
  before : Command.State
  parser : Parser.ModuleParserState
  tailBytes : Nat
  term : Syntax
  original : Expr
  tactic? : Option TacticInfo
  continuation? : Option Continuation := none
  ctx : ContextInfo
  lctx : LocalContext
  expected : Expr
  decl : ConstantInfo
  occurrence : Expr
  path : List Nat
  independent : Kernel.Environment
  subst : Match
  suffix : Array ConstantInfo
  hasSuffix : Bool
  proof? : Option ProofContext := none
  isolatedError : Bool := false

structure Document where
  header : HeaderSyntax
  init : Command.State
  previous? : Option IncrementalState
  sites : Array Site := #[]
  last? : Option Site := none
  templates : NameMap Wire := {}

partial def needsBody (stx : Syntax) : Bool :=
  stx.isMissing || stx.isOfKind `Lean.Parser.Term.hole ||
    stx.isOfKind `Lean.Parser.Term.syntheticHole ||
    stx.isOfKind `Lean.Parser.Term.byTactic || stx.getArgs.any needsBody

def plainRhs? (cmd : Syntax) : Option Syntax := do
  guard (cmd.isOfKind `Lean.Parser.Command.declaration)
  -- No attributes, visibility, safety or initialization modifiers.
  guard (cmd[0].getArgs.extract 1 |>.all (·.getNumArgs == 0))
  let d := cmd[1]
  guard (d.isOfKind `Lean.Parser.Command.theorem ||
    (d.isOfKind `Lean.Parser.Command.definition && d[2][1].getNumArgs == 1 &&
     d[4].getNumArgs == 0))
  guard (!needsBody d[2])
  let val := d[3]
  guard (val.isOfKind `Lean.Parser.Command.declValSimple)
  guard (val[2].getArgs.all (·.getNumArgs == 0) && val[3].getNumArgs == 0)
  return val[1]

/-- Ordinary expression nodes are the only syntax allowed in a new term.
    In particular, no tactic block, binder, hole or command can be introduced. -/
def basicNode (k : Name) : Bool :=
  k == `null || k == `num || k == `Lean.Parser.Term.app ||
  k == `Lean.Parser.Term.paren || k == `Lean.Parser.Term.hygienicLParen ||
  k == `hygieneInfo || k == `«term_/_» || k == `«term_+_» ||
  k == `«term_-_» || k == `«term_*_»

partial def ordinary (stx : Syntax) : Bool :=
  match stx with
  | .ident .. | .atom .. => true
  | .node _ k xs => basicNode k && xs.all ordinary
  | _ => false

/-- Descend only through ordinary sequences and bullets at the very end
    of a script. Closing a local branch can affect subsequent goals and
    even a definitionally equal replacement can change a later tactic. -/
partial def finalExact? (stx : Syntax) : Option Syntax := do
  if stx.isOfKind `Lean.Parser.Tactic.exact then return stx
  let k := stx.getKind
  guard (k == `null || k == `Lean.Parser.Term.byTactic || k == `Lean.cdot ||
     k == `Lean.Parser.Tactic.tacticSeq || k == `Lean.Parser.Tactic.tacticSeq1Indented)
  let next ← stx.getArgs.back?
  guard (next.getTailPos? == stx.getTailPos?)
  finalExact? next

/-- Only simple closing scripts can be replayed in a saved context. -/
partial def simpleContinuation (stx : Syntax) : Bool :=
  match stx with
  | .ident .. | .atom .. => true
  | .node _ k xs =>
    (basicNode k || k == `Lean.cdot || k == `Lean.cdotTk ||
     k == `Lean.Parser.Tactic.tacticSeq || k == `Lean.Parser.Tactic.tacticSeq1Indented ||
     k == `Lean.Parser.Tactic.intro || k == `Lean.Parser.Tactic.exact ||
     k == `Lean.Parser.Term.anonymousCtor || k == `Lean.Parser.Term.fun ||
     k == `Lean.Parser.Term.basicFun || k == `Lean.Parser.Term.hole) &&
    xs.all simpleContinuation
  | _ => false

/-- A binary split followed by two complete, focused bullets. No tactic
    combinator can surround the changed exact or the subsequent sequence. -/
def sibling? (rhs : Syntax) : Option (Syntax × Syntax) := do
  let seq := rhs[1]
  guard (seq.isOfKind `Lean.Parser.Tactic.tacticSeq &&
         seq[0].isOfKind `Lean.Parser.Tactic.tacticSeq1Indented)
  let parts := seq[0][0].getArgs.filter fun x => !(x.isOfKind `null && x.getNumArgs == 0)
  guard (parts.size == 3)
  let some split := parts[0]? | none
  let some left := parts[1]? | none
  let some right := parts[2]? | none
  guard (split.isOfKind `Lean.Parser.Tactic.constructor && left.isOfKind `Lean.cdot &&
    right.isOfKind `Lean.cdot && right.getTailPos? == rhs.getTailPos? &&
    simpleContinuation right)
  return (← finalExact? left, right)

/-- The later goal and its local declarations must already have fixed types
    and values before evaluating the changed exact. A syntactic test on the
    two tactic scripts alone cannot establish independence. -/
def continuation? (tree : InfoTree) (tac : TacticInfo) (script : Syntax) :
    Option Continuation := do
  let t? := tree.foldInfo (init := none) fun _ info found =>
    match info with
    | .ofTacticInfo t =>
      if t.stx.eqWithInfo script && t.elaborator == `Lean.Elab.Tactic.evalTacticCDot then
        some t
      else found
    | _ => found
  let some t := t? | none
  let [goal] := t.goalsBefore | none
  guard (t.goalsAfter.isEmpty)
  let m := tac.mctxBefore
  let some d := m.decls.find? goal | none
  let fixed := fun e =>
    let e' := (instantiateMVarsCore m e).1
    !e'.hasMVar && !e'.hasLevelMVar
  let instType := (instantiateMVarsCore m d.type).1
  guard (!instType.hasMVar && !instType.hasLevelMVar)
  for v in d.lctx.getFVars do
    let some decl := d.lctx.findFVar? v | none
    guard (fixed decl.type && decl.value?.all fixed)
  let proof := (instantiateMVarsCore t.mctxAfter (mkMVar goal)).1
  guard (!proof.hasMVar)
  return { goal, script, proof, origDecl := d, instType }

/-- The syntax of a reused suffix is fixed. Only ordinary typed definitions
    can follow an editable declaration, with no tactics or custom syntax. -/
partial def plainSuffix (stx : Syntax) : Bool :=
  match stx with
  | .ident .. | .atom .. => true
  | .node _ k xs =>
    (basicNode k || k == `Lean.Parser.Command.optDeclSig || k == `Lean.Parser.Term.typeSpec ||
     k == `Lean.Parser.Term.explicitBinder || k == `Lean.Parser.Term.proj ||
     k == `Lean.Parser.Term.let || k == `Lean.Parser.Term.letConfig ||
     k == `Lean.Parser.Term.letDecl || k == `Lean.Parser.Term.letIdDecl ||
     k == `Lean.Parser.Term.letId || k == `Lean.Parser.Term.letPatDecl ||
     k == `Lean.Parser.Term.tuple || k == `Lean.Parser.Term.fun ||
     k == `Lean.Parser.Term.basicFun || k == `fieldIdx || k == `termIfThenElse ||
     k == `«term_!=_» || k == `«term_==_» || k == `«term!_» ||
     k == `«term_%_» || k == `«term_×_») && xs.all plainSuffix
  | _ => false

def ordinaryCommand (stx : Syntax) : Bool :=
  let k := stx.getKind
  k == `Lean.Parser.Command.declaration || k == `Lean.Parser.Command.variable ||
  k == `Lean.Parser.Command.moduleDoc || k == `Lean.Parser.Command.namespace ||
  k == `Lean.Parser.Command.section || k == `Lean.Parser.Command.end ||
  k == `Lean.Parser.Command.eoi

def newConstant? (before after : Environment) : Option ConstantInfo := do
  let added := after.toKernelEnv.constants.foldStage2 (fun acc n c =>
    if (before.toKernelEnv.find? n).isSome then acc else acc.push c) #[]
  guard (added.size == 1)
  let c ← added[0]?
  guard (!c.isUnsafe && c.levelParams.isEmpty)
  match c with
  | .thmInfo .. => return c
  | .defnInfo d =>
    guard (d.safety == .safe && d.all.length ≤ 1)
    return c
  | _ => none

def addChecked? (kenv : Kernel.Environment) (opts : Options) (maxDepth : Nat)
    (c : ConstantInfo) : Option Kernel.Environment := do
  let hb := (Core.getMaxHeartbeats opts).toUSize
  let depth := maxDepth.toUSize
  let decl ← match c with
    | .defnInfo d => some (Declaration.defnDecl d)
    | .thmInfo t => some (.thmDecl t)
    | .opaqueInfo o => some (.opaqueDecl o)
    | _ => none
  (kenv.addDeclCore hb depth decl none).toOption

/-- Factor a terminal theorem into an ordinary, kernel-checked definition
    parameterized by the proof of a single goal. A fresh fvar followed by
    abstraction puts the hole at the right binder depth. The resulting
    definition only exists in this private replay environment. -/
def proofContext? (s : Site) : Option ProofContext := do
  guard (s.tactic?.isSome && !s.hasSuffix)
  let .thmInfo t := s.decl | none
  let helper := Name.str t.name "_lambProofContext"
  guard (s.independent.find? helper).isNone
  let vars := s.lctx.getFVars.filter (s.subst.vars.contains ·)
  guard (vars.size == s.subst.vars.size)
  let mut args := #[]
  for v in vars do
    let some (.cdecl ..) := s.lctx.findFVar? v | none
    let i ← s.subst.vars.idxOf? v
    args := args.push (← s.subst.args[i]?)
  let ty := s.lctx.mkForall vars s.expected
  guard (!ty.hasFVar && !ty.hasMVar && !ty.hasLooseBVars)
  let placeholder := mkFVar ⟨helper⟩
  let body ← plug? t.value s.occurrence (mkAppN placeholder args) s.path
  let defn := ConstantInfo.defnInfo {
    name := helper, levelParams := [], safety := .safe, hints := .abbrev,
    type := mkForall `proof .default ty t.type,
    value := mkLambda `proof .default ty (body.abstract #[placeholder]) }
  let env ← addChecked? s.independent s.ctx.options s.before.maxRecDepth defn
  return { env, helper, vars, args }

/-- The immutable part of the source suffix has no references to a changed
    declaration. Verify it in an environment without that declaration before
    reusing it. Any failure simply prevents this replay site from being used. -/
def separate? (before : Command.State) (decl : ConstantInfo) (suffix : Array ConstantInfo) :
    Option (Kernel.Environment × Array ConstantInfo) := do
  let mut env := before.env.toKernelEnv
  let mut dirty := #[decl.name]
  let mut replay := #[]
  for c in suffix.reverse do
    let refs := c.getUsedConstantsAsSet
    if dirty.any refs.contains then
      dirty := dirty.push c.name
      replay := replay.push c
    else
      env ← addChecked? env before.scopes.head!.opts before.maxRecDepth c
  return (env, replay)

/-- A failed RHS can cause additional errors when a later definition
    unfolds it. Check the entire dependency cone with the original value
    sealed behind an opaque declaration. If that fails, the ordinary
    frontend must collect any cascading diagnostics on a bad edit. -/
def isolatedError (s : Site) : Bool := Id.run do
  if s.suffix.isEmpty then return true
  let .defnInfo d := s.decl | return false
  let sealed := ConstantInfo.opaqueInfo {
    name := d.name, levelParams := d.levelParams, type := d.type,
    value := d.value, isUnsafe := false }
  let mut env := s.independent
  for c in #[sealed] ++ s.suffix do
    let some next := addChecked? env s.ctx.options s.before.maxRecDepth c | return false
    env := next
  return true

def makeSites (state : IncrementalState) : IO (Array Site) := do
  if !state.commandState.messages.toList.isEmpty || state.commandState.env.header.isModule then
    return #[]
  if !state.commands.all ordinaryCommand then return #[]
  let _ : Inhabited Language.Lean.CommandParsedSnapshot := ⟨state.initialSnap⟩
  let mut snaps := #[state.initialSnap]
  while let some next := snaps.back!.nextCmdSnap? do snaps := snaps.push next.get
  let mut sites := #[]
  let mut suffix := #[]
  -- Bound indexing and retained context. Never apply the term path to the
  -- first command, which would need to revalidate the header boundary.
  for j in [:min 32 (snaps.size - 1)] do
    let i := snaps.size - 1 - j
    let snap := snaps[i]!
    let cmd := snap.stx
    if cmd.isOfKind `Lean.Parser.Command.eoi || cmd.isOfKind `Lean.Parser.Command.end then continue
    let some rhs := plainRhs? cmd | break
    let prev := snaps[i-1]!
    let before := prev.elabSnap.resultSnap.get.cmdState
    let after := snap.elabSnap.resultSnap.get.cmdState
    let some decl := newConstant? before.env after.env | break
    let some value := decl.value? true | break
    let some tree := snap.elabSnap.infoTreeSnap.get.infoTree? | break
    let isScript := suffix.isEmpty && rhs.isOfKind `Lean.Parser.Term.byTactic
    let sibling := if isScript then sibling? rhs else none
    let exacts := if isScript then
        (finalExact? rhs).toArray ++ (sibling.map Prod.fst).toArray
      else #[]
    let targets := if ordinary rhs then #[(rhs, none)]
      else exacts.filterMap fun stx => if ordinary stx[1] then some (stx[1], some stx) else none
    for (term, tacticStx?) in targets do
      let (ti?, tac?) := tree.foldInfo (init := (none, none)) fun ctx info found =>
        match info with
        | .ofTermInfo ti =>
          if found.1.isNone && ctx.parentDecl? == some decl.name &&
             ti.stx.eqWithInfo term && ti.expectedType?.isSome then
            (some (ctx, ti), found.2)
          else found
        | .ofTacticInfo tac =>
          if tacticStx?.any (tac.stx.eqWithInfo ·) &&
             tac.elaborator == `Lean.Elab.Tactic.evalExact &&
             tac.goalsBefore.length == 1 && tac.goalsAfter.isEmpty then
            (found.1, some tac)
          else found
        | _ => found
      let some (ctx, ti) := ti? | continue
      if tacticStx?.isSome != tac?.isSome then continue
      let mut rest := none
      if let some (left, right) := sibling then
        if tacticStx?.any (left.eqWithInfo ·) then
          let some tactic := tac? | continue
          let some next := continuation? tree tactic right | continue
          rest := some next
      let some ty := ti.expectedType? | continue
      if !ctx.autoImplicits.isEmpty then continue
      -- Constructor arguments can leave *assigned* metavariables in the
      -- recorded expected type. It must be fixed before the edited exact
      -- and agree with the fully elaborated type.
      let fixed := match tac? with
        | some t => (instantiateMVarsCore t.mctxBefore ty).1
        | none => ty
      if fixed.hasMVar then continue
      -- A tactic restores the goal's exact instance scope via withContext.
      -- TermInfo alone has no such instance list. Decline reconstruction
      -- in contexts where resolution could depend on local instances.
      if tac?.isNone && !ti.lctx.getFVars.isEmpty then
        let decls := ti.lctx.getFVars.filterMap (ti.lctx.findFVar? ·)
        let insts ← ctx.runMetaM ti.lctx <|
          Meta.withLocalInstances decls.toList Meta.getLocalInstances
        if !insts.isEmpty then continue
      let (expr, expected) ← ctx.runMetaM ti.lctx do
        return (← instantiateMVars ti.expr, ← instantiateMVars ty)
      if expr.hasMVar || expected.hasMVar || expr.isFVar || !fixed.equal expected then continue
      let some (occurrence, subst, path) := findOccurrence expr value tac?.isNone | continue
      if expr.replaceFVars subst.vars subst.args != occurrence then continue
      -- Force initial pretty-printer setup on the existing expected type.
      -- No edited term, diagnostic, or verdict is stored here.
      if sites.isEmpty then
        let _ ← ctx.runMetaM ti.lctx (Meta.ppExpr expected)
      let some (independent, dependent) := separate? before decl suffix | continue
      let site : Site := {
        index := i, before, parser := prev.parserState,
        tailBytes := state.inputCtx.inputString.utf8ByteSize - snap.parserState.pos.byteIdx,
        term, original := expr, tactic? := tac?, continuation? := rest,
        ctx, lctx := ti.lctx, expected, decl, occurrence, path, independent, subst, suffix := dependent, hasSuffix := !suffix.isEmpty }
      sites := sites.push { site with proof? := proofContext? site, isolatedError := isolatedError site }
    if !cmd[1].isOfKind `Lean.Parser.Command.definition || !plainSuffix cmd[1][2] || !plainSuffix rhs then break
    suffix := suffix.push decl
  return sites

/-- A minimized command-line snapshot loses the syntax and parser state needed
    for reuse. Recovery from two different tokens can also produce the same
    syntax with different diagnostics. Keep the imported environment in both
    cases, but reparse all commands on the next edit. -/
partial def reusable (snap : Language.Lean.CommandParsedSnapshot) : Bool :=
  if snap.stx.isMissing || snap.diagnostics.msgLog.hasErrors then false
  else match snap.nextCmdSnap? with
    | none => true
    | some next => reusable next.get

/-- Measure actual reused elaboration tasks, excluding the terminal command.
    Task identity is telemetry only. Lean decides reuse and checks the edit. -/
partial def reused (old new : Language.Lean.CommandParsedSnapshot) (count := 0) : Nat :=
  match old.nextCmdSnap?, new.nextCmdSnap? with
  | some prev, some next =>
    if unsafe ptrEq old.elabSnap.resultSnap.task new.elabSnap.resultSnap.task then
      reused prev.get next.get (count + 1)
    else count
  | _, _ => count

def diagnostics (msgs : MessageLog) : IO (Array Json) := do
  let mut out := #[]
  for msg in msgs.toList do
    unless msg.isSilent do
      out := out.push <| Json.mkObj [
        ("file", toJson msg.fileName), ("line", toJson msg.pos.line),
        ("column", toJson msg.pos.column), ("end", toJson msg.endPos),
        ("severity", toJson msg.severity), ("message", toJson (← msg.data.toString))]
  return out

abbrev Put := StateT Wire Option

partial def putName (n : Name) : Put Nat := do
  if n.isAnonymous then return 0
  if let some i := (← get).nameIds[n]? then return i
  let row ← match n with
    | .anonymous => failure
    | .str p s => pure (Json.arr #[toJson (← putName p), toJson s])
    | .num p j => pure (Json.arr #[toJson (← putName p), toJson j])
  let i := (← get).names.size
  modify fun st => { st with names := st.names.push row, nameIds := st.nameIds.insert n i }
  return i

partial def putLevel (u : Level) : Put Nat := do
  if u == .zero then return 0
  if let some i := (← get).levelIds[u]? then return i
  let row ← match u with
    | .zero | .mvar .. => failure
    | .succ a => pure #[1, ← putLevel a]
    | .max a b => pure #[2, ← putLevel a, ← putLevel b]
    | .imax a b => pure #[3, ← putLevel a, ← putLevel b]
    | .param n => pure #[4, ← putName n]
  let i := (← get).levels.size
  modify fun st => { st with levels := st.levels.push (toJson row), levelIds := st.levelIds.insert u i }
  return i

def binderIndex : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

partial def putExpr (e : Expr) : Put Nat := do
  if let some i := (← get).exprIds[ExprStructEq.mk e]? then return i
  let row ← match e with
    | .fvar .. | .mvar .. => failure
    | .mdata _ a => return ← putExpr a
    | .bvar i => pure (toJson #[0, i])
    | .sort u => pure (toJson #[1, ← putLevel u])
    | .const n ls => pure (toJson (#[2, ← putName n] ++ (← ls.mapM putLevel).toArray))
    | .app f a => pure (toJson #[3, ← putExpr f, ← putExpr a])
    | .lam _ a b bi => pure (toJson #[4, binderIndex bi, ← putExpr a, ← putExpr b])
    | .forallE _ a b bi => pure (toJson #[5, binderIndex bi, ← putExpr a, ← putExpr b])
    | .letE _ t v b nd => pure (toJson #[6, if nd then 1 else 0, ← putExpr t, ← putExpr v, ← putExpr b])
    | .lit (.natVal n) => pure (Json.arr #[toJson 7, toJson (toString n)])
    | .lit (.strVal s) => pure (Json.arr #[toJson 8, toJson s])
    | .proj n i a => pure (toJson #[9, ← putName n, i, ← putExpr a])
  let i := (← get).exprs.size
  guard (i < 16384)
  modify fun st => { st with exprs := st.exprs.push row, exprIds := st.exprIds.insert ⟨e⟩ i }
  return i

def putDecl (c : ConstantInfo) : Put Json := do
  let n ← putName c.name
  let ps ← c.levelParams.mapM putName
  let ty ← putExpr c.type
  let some v := c.value? true | failure
  let val ← putExpr v
  let (tag, hint, height) ← match c with
    | .defnInfo d => do
      guard (d.safety == .safe && d.all.length ≤ 1)
      match d.hints with
      | .opaque => pure (1, 0, 0)
      | .abbrev => pure (1, 1, 0)
      | .regular h => pure (1, 2, h.toNat)
    | .thmInfo .. => pure (2, 0, 0)
    | _ => failure
  return toJson (#[tag, n, ty, val, hint, height] ++ ps.toArray)

/-- If the replacement adds a new reference, send its actual definition
    from the same environment. Larger closures require a fresh slice. -/
def delta? (s : Site) (initial : Wire) (decl : ConstantInfo) : Option Json := do
  let before := s.decl.getUsedConstantsAsSet
  let after := decl.getUsedConstantsAsSet
  let mut pending := #[]
  for n in after do
    if !before.contains n then
      let some c := s.before.env.find? n | none
      guard (c.getUsedConstantsAsSet.isEmpty && c.isDefinition && !c.isUnsafe)
      pending := pending.push c
  let (decls, wire) ← ((pending.push decl).mapM putDecl).run initial
  return .arr #[toJson decl.name.toString,
    .arr (wire.names.extract initial.names.size),
    .arr (wire.levels.extract initial.levels.size),
    .arr (wire.exprs.extract initial.exprs.size), .arr decls]

/-- Install original declarations once. Both ends retain their postorder IDs.
    Subsequent requests transmit only newly elaborated nodes and fresh roots. -/
def makeTemplates (sites : Array Site) : NameMap Wire × Array Json := Id.run do
  let mut table : NameMap Wire := {}
  let mut out := #[]
  for site in sites do
    let name := site.decl.name
    if table.contains name then continue
    if out.size ≥ 16 then break
    let some (decl, st) := (putDecl site.decl).run {} | continue
    table := table.insert name st
    let packet := Json.arr #[.arr st.names, .arr st.levels, .arr st.exprs, .arr #[decl]]
    out := out.push (Json.arr #[toJson name.toString, packet])
  return (table, out)

def replacement? (s : Site) (old : String) (ctx : Parser.InputContext) :
    Option (Syntax × Option Syntax) := do
  let start ← s.term.getPos?
  let stop ← s.term.getTailPos?
  guard (start.byteIdx > 0 && ((start.prev old).get old).isWhitespace)
  guard (!(start.extract old stop).contains '\n')
  guard (stop == old.rawEndPos || stop.get old == '\n')
  let scope := s.before.scopes.head!
  let pmctx := { env := s.before.env, options := scope.opts,
                 currNamespace := scope.currNamespace, openDecls := scope.openDecls : Parser.ParserModuleContext }
  let st := (Parser.withPosition (Parser.termParser 0)).fn.run ctx pmctx (Parser.getTokenTable s.before.env)
    { Parser.mkParserState ctx.inputString with pos := start }
  guard (st.allErrors.isEmpty && st.stxStack.size == 1)
  let term := st.stxStack.back
  let endNew ← term.getTailPos?
  guard (ordinary term && term.getPos? == some start)
  guard (!(start.extract ctx.inputString endNew).contains '\n')
  guard (stop.extract old old.rawEndPos == endNew.extract ctx.inputString ctx.inputString.rawEndPos)
  return (term, s.tactic?.map (·.stx.setArg 1 term))

/-- Comparison for the retained sibling proof. The wire format omits
    binder names and expression metadata. In particular, Expr.eqv by itself
    would also ignore binder annotations, which the wire format retains. -/
def sameProof (a b : Expr) : Bool := Id.run do
  let mut work := [(a, b)]
  for _ in [:4096] do
    let (x, y) :: rest := work | return true
    work := rest
    let x := x.consumeMData
    let y := y.consumeMData
    if x.equal y then continue
    match x, y with
    | .app f u, .app g v => work := (f, g) :: (u, v) :: rest
    | .lam _ l p i, .lam _ r q j | .forallE _ l p i, .forallE _ r q j =>
      if i != j then return false
      work := (l, r) :: (p, q) :: rest
    | .letE _ l u p i, .letE _ r v q j =>
      if i != j then return false
      work := (l, r) :: (u, v) :: (p, q) :: rest
    | .proj n i u, .proj m j v =>
      if n != m || i != j then return false
      work := (u, v) :: rest
    | _, _ => return false
  return false

def isPureCoeWrapper (n : Name) : Bool :=
  n == `instCoeOTCOfCoeOut || n == `instCoeOTCOfCoeTC || n == `instCoeOTC ||
  n == `instCoeHTCOfCoeHeadOfCoeOTC || n == `instCoeHTCOfCoeOTC || n == `instCoeHTC ||
  n == `instCoeTCOfCoe || n == `instCoeTCOfCoe_1 || n == `instCoeTC ||
  n == `instCoeHTCTOfCoeTailOfCoeHTC || n == `instCoeHTCTOfCoeHTC || n == `instCoeHTCT ||
  n == `instCoeTOfCoeHTCT || n == `instCoeTOfCoeDep || n == `instCoeT ||
  n == `instCoeOutOfCoeFun || n == `instCoeOutOfCoeSort

def isInductHead (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => match env.find? c with | some (.inductInfo _) => true | _ => false
  | _ => false

def isClosedSrcInduct (env : Environment) (e : Expr) : Bool :=
  match e with
  | .const c [] =>
    c != `Nat && c != `Int && c != `Fin && c != `Subtype && c != `Option && c != `Thunk &&
    match env.find? c with | some (.inductInfo _) => true | _ => false
  | _ => false

/-- Prove via `Meta.instanceExtension`'s discrimination tree that no `CoeT`
    derivation exists from closed inductive `src` to `dst` in `env` when
    there are no local instances. Any unknown instance or non-inductive head
    fails closed and falls back to `Term.elabTermEnsuringType`. -/
def noCoePath? (src dst : Expr) : MetaM Bool := do
  let env ← getEnv
  unless isInductHead env dst && !dst.isSort && !dst.isForall &&
      !dst.hasMVar && !dst.hasLevelMVar &&
      !src.hasMVar && !src.hasLevelMVar && !src.hasFVar do
    return false
  unless (← Meta.getLocalInstances).isEmpty do
    return false
  let ext := Meta.instanceExtension.getState env
  let anyT ← Meta.mkFreshTypeMVar
  let anyU ← Meta.mkFreshTypeMVar
  let anyE ← Meta.mkFreshExprMVar anyT
  let allMatch := fun (cls a b : Expr) => ext.discrTree.getUnify (mkApp2 cls a b)
  let allMatch3 := fun (cls a e b : Expr) => ext.discrTree.getUnify (mkApp3 cls a e b)
  let checkNames := fun (arr : Array Meta.InstanceEntry) (ok : Name → Bool) =>
    arr.all fun ie => ie.globalName?.any ok
  let u1 := Level.zero
  let u2 := Level.zero
  let mk2 := fun n => mkConst n [u1, u2]
  -- Ensure `dst` has no unexpected incoming coercions.
  let dstOk := fun n => isPureCoeWrapper n ||
    n == `subtypeCoe || n == `Fin.coeToNat ||
    n == `instCoeTailIntOfIntCast || n == `instCoeTailNatOfNatCast ||
    n == `instCoeHTCTIntOfIntCast || n == `instCoeHTCTNatOfNatCast
  for cls in [`Coe, `CoeHead, `CoeDep, `CoeSort, `CoeFun, `CoeTC, `CoeOTC, `CoeHTC, `CoeHTCT, `CoeT, `CoeOut, `CoeTail] do
    let arr ← if cls == `CoeDep || cls == `CoeT then
        allMatch3 (mk2 cls) anyT anyE dst
      else if cls == `CoeFun then
        allMatch (mk2 cls) anyT (← Meta.mkFreshExprMVar (mkForall `x .default anyT (mkSort Level.one)))
      else
        allMatch (mk2 cls) anyT dst
    if cls == `CoeFun then
      -- CoeFun only targets forall types; dst is not a forall.
      continue
    if cls == `Coe || cls == `CoeHead || cls == `CoeDep || cls == `CoeSort then
      unless arr.isEmpty do return false
    else
      unless checkNames arr dstOk do return false
  -- Ensure `Option` is closed under `Coe`/`CoeTail` so `optionCoe` cannot escape to `dst`.
  let optTy := mkApp (mkConst `Option [Level.zero]) anyU
  let optOk := fun n => isPureCoeWrapper n || n == `optionCoe || n == `thunkCoe
  for cls in [`Coe, `CoeTail, `CoeTC, `CoeHTCT, `CoeT] do
    let arr ← if cls == `CoeT then
        allMatch3 (mk2 cls) optTy (← Meta.mkFreshExprMVar optTy) (← Meta.mkFreshTypeMVar)
      else
        allMatch (mk2 cls) optTy (← Meta.mkFreshTypeMVar)
    unless checkNames arr optOk do return false
  if dst.isAppOf `Option || dst.isAppOf `Thunk then
    return false
  -- Bounded BFS over concrete closed types reachable from `src`.
  let mut work := #[src]
  let mut visited : Array Expr := #[]
  for _ in [:4] do
    let some cur := work.back? | return true
    work := work.pop
    if visited.any (· == cur) then continue
    if cur == dst || (← Meta.isDefEq cur dst) then return false
    unless cur == mkSort Level.zero || isClosedSrcInduct env cur do return false
    visited := visited.push cur
    let outOk := fun (n : Name) =>
      if isPureCoeWrapper n || n == `optionCoe || n == `thunkCoe then true
      else if cur.isConstOf `Bool && (n == `boolToProp || n == `boolToSort) then true
      else if cur == mkSort Level.zero && n == `decPropToBool then true
      else false
    for cls in [`Coe, `CoeHead, `CoeTail, `CoeDep, `CoeOut, `CoeSort, `CoeTC, `CoeOTC, `CoeHTC, `CoeHTCT, `CoeT] do
      let arr ← if cls == `CoeDep || cls == `CoeT then
          allMatch3 (mk2 cls) cur (← Meta.mkFreshExprMVar cur) (← Meta.mkFreshTypeMVar)
        else
          allMatch (mk2 cls) cur (← Meta.mkFreshTypeMVar)
      unless checkNames arr outOk do return false
      for ie in arr do
        match ie.globalName? with
        | some `boolToProp | some `boolToSort =>
          let p := mkSort Level.zero
          if !visited.any (· == p) && !work.any (· == p) then work := work.push p
        | some `decPropToBool =>
          let b := mkConst `Bool
          if !visited.any (· == b) && !work.any (· == b) then work := work.push b
        | _ => pure ()
    let funArr ← allMatch (mk2 `CoeFun) cur (← Meta.mkFreshExprMVar (mkForall `x .default cur (mkSort Level.one)))
    unless funArr.isEmpty do return false
  return work.isEmpty

/-- Fast path for an unambiguous closed-constant identifier whose type cannot
    coerce to `expTy`. Produces the exact `Term.throwTypeMismatchError` diagnostic
    without running full `Coe*` synthesis backtracking. Returns `none` to fall back. -/
def fastTypeMismatch? (term : Syntax) (expTy : Expr) : TermElabM (Option (Expr × Expr × Expr)) := do
  if !term.isIdent || term.getId.isAnonymous then return none
  let expTy ← instantiateMVars expTy
  if expTy.hasMVar || expTy.hasLevelMVar || expTy.isSort || expTy.isForall then return none
  unless (← Meta.getLocalInstances).isEmpty do return none
  if ((← getLCtx).findFromUserName? term.getId).isSome then return none
  let saved ← saveState
  try
    let cands ← resolveGlobalName term.getId
    unless cands.length == 1 do
      saved.restore
      return none
    let e ← Term.elabTerm term none
    let cst ← getThe Core.State
    let mstate ← getThe Meta.State
    let tstate ← getThe Term.State
    let isClosedConst := match e with | .const _ [] => true | _ => false
    unless cst.messages.toList.isEmpty && mstate.postponed.isEmpty &&
        tstate.syntheticMVars.isEmpty && isClosedConst do
      saved.restore
      return none
    let ety ← Meta.inferType e
    if ety.hasMVar || ety.hasLevelMVar || ety.hasFVar then
      saved.restore
      return none
    if ← Meta.isDefEq ety expTy then
      saved.restore
      return none
    unless ← noCoePath? ety expTy do
      saved.restore
      return none
    return some (expTy, ety, e)
  catch _ =>
    saved.restore
    return none

/-- Run Lean's own elaborator (including the original tactic's assignment
    check) in the command scope and local context of the source expression. -/
def elaborate (s : Site) (ctx : Parser.InputContext) (term : Syntax) (tac? : Option Syntax) :
    IO (Option Expr × MessageLog × Option (IO Bool)) := do
  let run : TermElabM (Option Expr) := do
    try
      if let some tac := tac? then
        let some goal := s.tactic?.bind (·.goalsBefore.head?) | return none
        if term.isIdent && !term.getId.isAnonymous then
          let mismatch? ← goal.withContext do
            let gty ← goal.getType
            fastTypeMismatch? term gty
          if let some (expTy, ety, e) := mismatch? then
            goal.withContext <| withRef term <| Term.throwTypeMismatchError none expTy ety e
        let unsolved ← Tactic.run goal (withRef tac (Tactic.evalExact tac))
        unless unsolved.isEmpty do return none
        return some (← instantiateMVars (mkMVar goal))
      else
        if term.isIdent && !term.getId.isAnonymous then
          if let some (expTy, ety, e) ← fastTypeMismatch? term s.expected then
            withRef term <| Term.throwTypeMismatchError none expTy ety e
        let e ← Term.elabTermEnsuringType term s.expected
        Term.synthesizeSyntheticMVarsNoPostponing
        return some (← instantiateMVars e)
    catch ex =>
      logException ex
      return none
  let c := s.ctx
  let initHb ← IO.getNumHeartbeats
  let core : Core.Context := {
    fileName := ctx.fileName, fileMap := ctx.fileMap, options := c.options,
    currNamespace := c.currNamespace, openDecls := c.openDecls,
    initHeartbeats := initHb, maxRecDepth := s.before.maxRecDepth }
  let mctx := s.tactic?.map (·.mctxBefore) |>.getD c.mctx
  let options : Term.Context := { declName? := s.decl.name, errToSorry := false }
  let (e, st, metaState, ts) ← run.toIO core { env := s.before.env, ngen := c.ngen }
    { lctx := s.lctx } { mctx } options {}
  let some next := s.continuation? | return (e, st.messages, none)
  -- When the edited branch left the environment, traces, postponed/synthetic
  -- mvars, and the independent sibling goal declaration untouched (with >50%
  -- heartbeat headroom), its result is determined by `makeSites`.
  let endHb ← IO.getNumHeartbeats
  let maxHb := Core.getMaxHeartbeats c.options
  let siblingUnchanged :=
    (unsafe ptrEq st.env s.before.env) &&
    metaState.postponed.isEmpty &&
    ts.syntheticMVars.isEmpty &&
    st.traceState.traces.isEmpty &&
    !(metaState.mctx.eAssignment.contains next.goal) &&
    (match metaState.mctx.decls.find? next.goal with
     | some dNew =>
       (unsafe ptrEq dNew next.origDecl) &&
       (instantiateMVarsCore metaState.mctx dNew.type).1.equal next.instType
     | none => false) &&
    (maxHb == 0 || endHb - initHb < maxHb / 2)
  if siblingUnchanged then
    return (e, st.messages, none)
  -- Resume the exact resulting elaborator state, including the updated
  -- metavariable context. The Rust checker can process the provisional
  -- declaration during this work. Neither result can commit on its own.
  let replay : TermElabM Bool := do
    let unsolved ← Tactic.run next.goal (Tactic.evalTactic next.script)
    let proof ← instantiateMVars (mkMVar next.goal)
    return unsolved.isEmpty && sameProof proof next.proof
  let finish : IO Bool := do
    let (ok, after, _, _) ← replay.toIO core { st with messages := {} }
      { lctx := s.lctx } metaState options ts
    return ok && after.messages.toList.isEmpty
  return (e, st.messages, some finish)

def sameDefinition (env : Environment) (ty old new : Expr) : Bool := Id.run do
  if old == new then return true
  -- Test the context with an arbitrary variable to avoid computing the old
  -- closed value during definitional equality. No substitutions under binders.
  if new.find? (fun e => e.isLambda || e.isForall || e.isLet) |>.isSome then return false
  let body := new.replace fun part => if part == old then some (mkBVar 0) else none
  if !body.hasLooseBVars then return false
  let lhs := mkLambda `x .default ty (mkBVar 0)
  let rhs := mkLambda `x .default ty body
  return (Kernel.check env {} rhs).isOk && Kernel.isDefEqGuarded env {} lhs rhs

def rebuild? (site : Site) (e : Expr) : Option (Array ConstantInfo) := do
  let env := site.before.env
  guard (!e.hasMVar && !e.hasLooseBVars)
  guard (e.find? (fun t => t.isConstOf `sorryAx)).isNone
  guard (site.subst.vars.all fun v => e.containsFVar v.fvarId!)
  let insert := e.replaceFVars site.subst.vars site.subst.args
  guard (!insert.hasFVar && !insert.hasMVar)
  let value ← site.decl.value? true
  let newValue ← plug? value site.occurrence insert site.path
  guard (!newValue.hasLooseBVars && !newValue.hasFVar && !newValue.hasMVar)
  let changed ← match site.decl with
    | .thmInfo t => some (.thmInfo { t with value := newValue } : ConstantInfo)
    | .defnInfo d =>
      let height := getMaxHeight env newValue + 1
      guard (d.hints matches .regular ..)
      guard (!site.hasSuffix || (height == getMaxHeight env value + 1 &&
        sameDefinition env d.type value newValue))
      some (.defnInfo { d with value := newValue, hints := .regular height })
    | _ => none
  let original := site.decl.getUsedConstantsAsSet
  let current := changed.getUsedConstantsAsSet
  for n in original do guard (current.contains n)
  for n in current do
    if !original.contains n then
      let some c := env.find? n | none
      let .defnInfo d := c | none
      guard (d.safety == .safe && d.all.length ≤ 1 && !isNoncomputable env n &&
        c.getUsedConstantsAsSet.isEmpty)
  return #[changed] ++ site.suffix

/-- Check each fresh, closed proof by applying the checked context to it.
    Verify the beta substitution is structurally identical to the one
    used to reconstruct the complete declaration in rebuild?. The Rust
    kernel always receives and checks that complete declaration. -/
def compose? (s : Site) (e : Expr) : Option Unit := do
  let pc ← s.proof?
  let .thmInfo t := s.decl | none
  let p := s.lctx.mkLambda pc.vars e
  guard (!p.hasFVar && !p.hasMVar && !p.hasLooseBVars)
  let insert := e.replaceFVars s.subst.vars s.subst.args
  guard (ExprStructEq.mk (p.beta pc.args) == ExprStructEq.mk insert)
  let checked := ConstantInfo.thmInfo { t with value := mkApp (mkConst pc.helper) p }
  let _ ← addChecked? pc.env s.ctx.options s.before.maxRecDepth checked
  return ()

def recheck? (site : Site) (replay : Array ConstantInfo) : Option Unit := do
  let mut kenv := site.independent
  for c in replay do
    kenv ← addChecked? kenv site.ctx.options site.before.maxRecDepth c
  return ()

/-- Kernel acceptance alone cannot certify compilation. The same constants
    can move between proofs and executable positions, and Lean can generate
    new proof helpers. Run the complete definition command from its saved
    parser and command states. Require exactly the definition we rebuilt. -/
def compileDefinition (s : Site) (ctx : Parser.InputContext) :
    IO (Option DefinitionVal) := do
  let scopes := s.before.scopes.map fun sc => { sc with opts := Elab.async.set sc.opts false }
  let init : Frontend.State := {
    commandState := { s.before with messages := {}, snapshotTasks := #[], scopes }
    parserState := s.parser, cmdPos := s.parser.pos }
  let (_, state) ← (Frontend.processCommand { inputCtx := ctx }).run init
  let st := state.commandState
  let mut clean := st.messages.toList.isEmpty
  for task in st.snapshotTasks do
    for snap in task.get.getAll do
      if !snap.diagnostics.msgLog.toList.isEmpty then clean := false
  unless clean && state.parserState.pos.byteIdx + s.tailBytes == ctx.inputString.utf8ByteSize do
    return none
  let some (.defnInfo actual) := newConstant? s.before.env st.env | return none
  return some actual

def sameDeclaration (actual d : DefinitionVal) : Bool := Id.run do
  let .regular h := actual.hints | return false
  let .regular k := d.hints | return false
  return actual.name == d.name && h == k && sameProof actual.type d.type &&
    sameProof actual.value d.value

def send (out : IO.FS.Stream) (reply : Json) : IO Unit := do
  out.putStrLn ("LAMB/2 " ++ reply.compress)
  out.flush

def fast? (out : IO.FS.Stream) (doc : Document) (ctx : Parser.InputContext) (kernel : Bool) :
    IO (Option (Json × Option Document)) := do
  let some base := doc.previous? | return none
  if doc.sites.isEmpty then return none
  let t0 ← IO.monoNanosNow
  let old := base.inputCtx.inputString
  let restored := old == ctx.inputString
  let first := if restored then old.rawEndPos else old.firstDiffPos ctx.inputString
  let slot? := if restored then doc.last?
    else doc.sites.find? fun s =>
      s.term.getPos?.any (· ≤ first) && s.term.getTailPos?.any (first ≤ ·)
  let some s := slot? | return none
  let t1 ← IO.monoNanosNow
  let some (term, tac?) := (if restored then some (s.term, s.tactic?.map (·.stx))
      else replacement? s old ctx) | return none
  let t2 ← IO.monoNanosNow
  -- A byte-for-byte undo returns to this clean snapshot. Reuse only its
  -- elaborated term. Rebuild the declaration and run both requested
  -- kernel checks below, including the full transitive dependent set.
  -- For a closed, whole definition RHS, the command's checked value
  -- itself supplies the term. It must still survive reconstruction, the
  -- signature and dependency checks, and the suffix kernel replay.
  -- Single tokens keep the narrow diagnostic path on type errors.
  let direct := !restored && s.tactic?.isNone && s.subst.vars.isEmpty &&
    s.path.all (· == 0) && (s.decl matches .defnInfo ..) && !(term.isIdent || term.isOfKind `num)
  let compiled ← if direct then compileDefinition s ctx else pure none
  let (e?, msgs, finish?) ← if restored then pure (some s.original, ({} : MessageLog), none)
    else if direct then
      let some d := compiled | return none
      pure (some d.value.consumeMData, ({} : MessageLog), none)
    else elaborate s ctx term tac?
  let t3 ← IO.monoNanosNow
  -- Replay the independent sibling as soon as the first branch has
  -- its new assignment. Join it on *every* exit before the caller can
  -- reuse this process or report a diagnostic.
  let sibling ← if let some finish := finish? then
      pure (some (← IO.asTask finish))
    else pure none
  try
    let mut replay := #[]
    let diags ← diagnostics msgs
    if msgs.hasErrors then
      unless s.isolatedError do return none
      let [msg] := msgs.toList | return none
      if msg.isSilent || !(term.isIdent || term.isOfKind `num) then return none
      let ref := tac?.getD term
      let some a := ref.getPos? | return none
      let some b := ref.getTailPos? | return none
      unless msg.pos == ctx.fileMap.toPosition a &&
          msg.endPos == some (ctx.fileMap.toPosition b) do return none
      let some diag := diags[0]? | return none
      let .ok message := diag.getObjValAs? String "message" | return none
      -- A reconstruction can assign different user-visible metavariable
      -- numbers. Let the command frontend reproduce the entire diagnostic.
      if !message.startsWith "Type mismatch" || message.contains '?' then return none
    else
      if !msgs.toList.isEmpty then return none
      let some e := e? | return none
      let some cs := rebuild? s e | return none
      replay := cs
    let t4 ← IO.monoNanosNow
    if kernel && !msgs.hasErrors then
      let some decl := replay[0]? | return none
      let some initial := doc.templates.find? decl.name | return none
      let some result := delta? s initial decl | return none
      -- The Rust side can now check its own graph concurrently with
      -- addDeclCore. This is not a verdict. It awaits the final reply.
      send out (Json.mkObj [("pending", result)])
    let t5 ← IO.monoNanosNow
    let composed := !msgs.hasErrors && (e?.bind (compose? s)).isSome
    if !msgs.hasErrors && !composed && (recheck? s replay).isNone then return none
    let t6 ← IO.monoNanosNow
    if let some task := sibling then
      let .ok true := task.get | return none
    if !restored && !msgs.hasErrors then
      let some decl := replay[0]? | return none
      if let .defnInfo d := decl then
        let some actual ← (if direct then pure compiled else compileDefinition s ctx) | return none
        unless sameDeclaration actual d do return none
    let t7 ← IO.monoNanosNow
    let reply := Json.mkObj [
      ("accepted", toJson (!msgs.hasErrors)), ("cacheable", toJson true),
      ("diagnostics", .arr diags), ("commands", toJson (base.commands.size - 1)),
      ("imports_reused", toJson true), ("reused_commands", toJson s.index),
      ("delta", toJson (replay.map (·.name.toString))), ("dependencies", toJson (#[] : Array String)),
      ("checked_context", toJson composed),
      ("replay_ns", Json.mkObj [
        ("select", toJson (t1-t0)), ("parse", toJson (t2-t1)),
        ("elaborate", toJson (t3-t2)), ("rebuild_or_diagnose", toJson (t4-t3)),
        ("encode", toJson (t5-t4)), ("lean_kernel", toJson (t6-t5)),
        ("continuation", toJson (t7-t6))])]
    return some (reply, some { doc with last? := some s })
  finally
    if let some task := sibling then
      discard <| IO.wait task

/-- Reconstruct the complete current input. A one-line replacement keeps
    every line start up to the edit and shifts every subsequent one by
    the exact change in UTF-8 byte length. The final sentinel is the EOF
    position even for a file without a trailing newline. -/
def patchInput? (req : Request) (doc : Document) : Option Parser.InputContext := do
  let base := (← doc.previous?).inputCtx
  let old := base.inputString
  let #[a, b, size] ← req.patch | none
  guard (base.fileName == req.file && old.utf8ByteSize == size && a ≤ b && b ≤ size)
  if a == 0 && b == 0 && req.source.isEmpty then return base
  let start : String.Pos.Raw := ⟨a⟩
  let stop : String.Pos.Raw := ⟨b⟩
  guard (a == 0 || ((start.prev old).get old) == '\n')
  guard (b == size || stop.get old == '\n')
  guard (!req.source.contains '\n' && !req.source.contains '\r' &&
    !(start.extract old stop).contains '\n')
  let input := (String.Pos.Raw.extract old 0 start) ++ req.source ++ (stop.extract old old.rawEndPos)
  let mut positions := base.fileMap.positions
  for i in [:positions.size] do
    let p := positions[i]!
    if i + 1 == positions.size then
      positions := positions.set! i input.rawEndPos
    else if p.byteIdx > b then
      positions := positions.set! i ⟨p.byteIdx - (b - a) + req.source.utf8ByteSize⟩
  return .mk input req.file (fileMap := {source := input, positions})

def check (out : IO.FS.Stream) (req : Request) (old : Option Document) : IO (Json × Option Document) := do
  if req.termReplay then
    if let some doc := old then
      try
        if let some ctx := patchInput? req doc then
          if let some reply ← fast? out doc ctx req.kernel then return reply
      catch _ => pure ()
    return (Json.mkObj [("declined", toJson true)], old)
  -- The command-line frontend handles this directive before parsing imports.
  let source := if let some tail := req.source.dropPrefix? "#lang" then
      let stop := tail.find '\n'
      if (tail.sliceTo stop).trimAscii == "lean4" then (tail.sliceFrom stop).copy else req.source
    else req.source
  let ctx := Parser.mkInputContext source req.file
  let (header, parser, msgs) ← Parser.parseHeader ctx
  if !msgs.hasErrors && old.any (!header.raw.eqWithInfo ·.header.raw) then
    return (Json.mkObj [("restart", toJson true)], none)
  let mut init? := old.map (·.init)
  let mut msgs := msgs
  let mut deps := #[]
  if !msgs.hasErrors && init?.isNone then
    let opts := Elab.async.set {} true
    let mainModule := req.moduleName.foldl Name.mkStr Name.anonymous
    -- Required by Lean's frontend for modules with 'initialize' declarations.
    unsafe Lean.enableInitializersExecution
    let (env, headerMsgs) ← processHeader header opts msgs ctx
      (leakEnv := true) (mainModule := mainModule)
    msgs := headerMsgs
    init? := some (Command.mkState env headerMsgs opts)
    deps := env.header.regions.map (·.filePath.toString)
  if msgs.hasErrors then
    return (Json.mkObj [
      ("accepted", toJson false), ("cacheable", toJson false),
      ("diagnostics", toJson (← diagnostics msgs)), ("commands", toJson 0),
      ("imports_reused", toJson false), ("reused_commands", toJson 0)], none)
  let some init := init? | throw <| IO.userError "missing import environment"
  let previous? := old.bind (·.previous?)
  let state ← IO.processCommandsIncrementally ctx parser init previous?
  let reusedCount := previous?.map (reused ·.initialSnap state.initialSnap) |>.getD 0
  let messages := init.messages ++ state.commandState.messages
  let accepted := !messages.hasErrors
  if accepted then
    if let some path := req.olean then
      writeModule state.commandState.env path (writeIR := false)
  let reply := Json.mkObj [
    ("accepted", toJson accepted), ("cacheable", toJson true),
    ("diagnostics", toJson (← diagnostics messages)), ("commands", toJson (state.commands.size - 1)),
    ("imports_reused", toJson old.isSome), ("reused_commands", toJson reusedCount),
    ("dependencies", toJson deps)]
  let previous? := if reusable state.initialSnap then some state else none
  let sites ← if accepted && messages.toList.isEmpty && previous?.isSome then
      try makeSites state catch _ => pure #[]
    else pure #[]
  let (templates, packets) := if req.kernel then makeTemplates sites else ({}, #[])
  return (reply.setObjVal! "templates" (.arr packets), some { header, init, previous?, sites, templates })

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  send output <| Json.mkObj [
    ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("worker_source", toJson "__LAMB_WORKER_SOURCE_SHA256__"),
    ("worker_pid", toJson (toString (← IO.Process.getPID))),
    ("search_path", toJson ((← searchPathRef.get).map (·.toString)))]
  let mut doc := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    try
      let req ← IO.ofExcept <| Json.parse line >>= fromJson? (α := Request)
      let (_, (reply, next)) ← IO.FS.withIsolatedStreams (check output req doc)
      send output reply
      doc := next
    catch e =>
      send output <| Json.mkObj [("error", toJson e.toString)]
      break

end LambDaemon

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  LambDaemon.run
