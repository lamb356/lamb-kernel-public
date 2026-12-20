import Lean.Elab.Tactic.BuiltinTactic
import Lean.ToExpr
import LambKernel.IR.Decode

/-!
Validate the prelude used by literal typing, conversion and reduction before
loading any declarations. The shared table is generated from Prelude.table.
It describes terms and dependencies, independently of the input's table layout.
Only primitive roots are required. A helper with a user-defined meaning outside
a primitive's dependency closure is an ordinary declaration.
-/

namespace LambKernel.Kernel
open LambKernel.IR

namespace Prelude

private abbrev Row := Char × List Nat

private structure Templates where
  children : Array (List (Nat × RawName)) := #[[]]
  nodes : Array Row := #[('?', [])]
  digits : Array String := #[]
  rules : Array Row := #[]
  guards : Array (Nat × Nat) := #[]
  standard : Array (Nat × Nat × Bool) := #[]

/- Read only the compile-time ASCII template. Using the IR reader here keeps
   string operations in this path free of additional foundational axioms. -/
private def split (sep : Char) : List Char → List Char → List (List Char) → List (List Char)
  | [], [], acc => acc.reverse
  | [], word, acc => (word.reverse :: acc).reverse
  | c :: cs, word, acc =>
    if c == sep then split sep cs [] (word.reverse :: acc)
    else split sep cs (c :: word) acc

private def number (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

private def addRow (t : Templates) (line : List Char) : Templates :=
  match split ' ' line [] [] with
  | [['n'], parent, kind :: seg] =>
    let key := if kind == 'n' then RawName.num 0 (UInt64.ofNat (number seg))
               else RawName.str 0 (String.ofList seg)
    let edge := (t.children.size, key)
    let trie := t.children.modify (number parent) (fun es => edge :: es)
    { t with children := trie.push [] }
  | [['k'], digits] =>
    { t with digits := t.digits.push (String.ofList digits)
             nodes := t.nodes.push ('k', [t.digits.size]) }
  | [['R'], name] => { t with guards := t.guards.push (number name, 0) }
  | [['R'], name, cond] => { t with guards := t.guards.push (number name, number cond) }
  | [['V'], name, rule, q] =>
    { t with standard := t.standard.push (number name, number rule, number q == 1) }
  | [tag] :: fields =>
    let row := (tag, fields.map number)
    if tag == 'I' || tag == 'D' || tag == 'A' || tag == 'P' then
      { t with rules := t.rules.push row }
    else { t with nodes := t.nodes.push row }
  | _ => t

private def parseTemplates : Templates :=
  let bytes := (include_str "Prelude.table").toUTF8
  let chars := (decodeUtf8Loop bytes bytes.size bytes.size 0 []).getD []
  (split '\n' chars [] []).foldl addRow {}

/- Elaborate immutable data once, so both the native checker and Lean's
kernel can evaluate a guard without decoding the entire ASCII table on
every reduction. Small list blocks also bound the compiler's stack.
The elaborator constructs data terms only. No theorem is generated here. -/
open Lean in
local instance quoteName : ToExpr RawName where
  toTypeExpr := mkConst ``RawName
  toExpr
    | .anon => mkConst ``RawName.anon
    | .str p seg => mkApp2 (mkConst ``RawName.str) (toExpr p) (toExpr seg)
    | .num p n => mkApp2 (mkConst ``RawName.num) (toExpr p) (toExpr n)

open Lean Elab in
private def quoteBlocks {α : Type} [ToExpr α] (xs : Array α) : Tactic.TacticM Expr := do
  let mut blocks := #[]
  for i in [:xs.size:64] do
    let tag ← Term.mkAuxName `block
    let block := xs.extract i (i + 64)
    let term ← Meta.mkAuxDefinition tag (toTypeExpr (List α)) (toExpr block.toList)
    blocks := blocks.push term
  let all ← Meta.mkListLit (toTypeExpr (List α)) blocks.toList
  let rows := mkApp2 (mkConst ``List.flatten [.zero]) (toTypeExpr α) all
  return mkApp2 (mkConst ``List.toArray [.zero]) (toTypeExpr α) rows

open Lean Elab Tactic in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private def templates : Templates := by
  run_tac
    let t := parseTemplates
    let data := mkApp6 (mkConst ``Templates.mk) (← quoteBlocks t.children)
      (← quoteBlocks t.nodes) (toExpr t.digits) (← quoteBlocks t.rules)
      (toExpr t.guards) (toExpr t.standard)
    (← getMainGoal).assign data
    replaceMainGoal []

-- Check every entry against the independent direct parse at build time.
#guard templates.children == parseTemplates.children &&
  templates.nodes == parseTemplates.nodes && templates.digits == parseTemplates.digits &&
  templates.rules == parseTemplates.rules && templates.guards == parseTemplates.guards &&
  templates.standard == parseTemplates.standard

/-- Match individual segments. A string containing a dot or a numeral can
    never impersonate a multicomponent or numerically indexed kernel name. -/
private def lookup (name : RawName) : List (Nat × RawName) → Nat
  | [] => 0
  | (code, key) :: rest =>
    let same := match name, key with
      | .str _ a, .str _ b => a == b
      | .num _ a, .num _ b => a == b
      | _, _ => false
    if same then code else lookup name rest

private def symbols (raw : RawEnv) : Array Nat :=
  raw.names.foldl (fun ids name =>
    match name with
    | .anon => ids.push 0
    | .str p _ | .num p _ =>
      let parent := ids.getD p.toNat 0
      if p != 0 && parent == 0 then ids.push 0
      else ids.push (lookup name (templates.children.getD parent []))) #[]

private def foldSlice (xs : Array α) (step : β → α → β) : Nat → Nat → β → β
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < xs.size then foldSlice xs step rem (i + 1) (step acc xs[i])
    else acc

/-- One-based declaration indices. Duplicate bindings cannot witness any rule.
    Constructors and mutual definition items also introduce names. -/
private def bindDecl (raw : RawEnv) (ids : Array Nat) (i : Nat)
    (acc : Array Nat) (decl : RawDecl) : Array Nat :=
  let bind := fun (a : Array Nat) (n : UInt32) =>
    let id := ids.getD n.toNat 0
    if id == 0 then a
    else a.modify id (fun old => if old == 0 then i else raw.decls.size + 1)
  match decl with
  | .axiomDecl n .. | .defDecl n .. | .thmDecl n .. | .opaqueDecl n .. => bind acc n
  | .inductDecl _ _ _ start len _ =>
    foldSlice raw.indTypes (fun a t =>
      foldSlice raw.indCtors (fun b c => bind b c.name)
        t.ctorLen.toNat t.ctorStart.toNat (bind a t.name)) len.toNat start.toNat acc
  | .mutualDefDecl start len =>
    foldSlice raw.mutDefs (fun a d => bind a d.name) len.toNat start.toNat acc
  | .quotDecl => acc

private structure Context where
  raw : RawEnv
  ids : Array Nat
  bound : Array Nat
  params : Nat := 0

private def context (raw : RawEnv) : Context :=
  let ids := symbols raw
  let init := Array.replicate templates.children.size 0
  let (_, bound) := raw.decls.foldl (fun (i, acc) d => (i + 1, bindDecl raw ids i acc d)) (1, init)
  { raw, ids, bound }

/-- Level parameters are local to a declaration and matched by ordinal. -/
private def sameName (raw : RawEnv) : Nat → UInt32 → UInt32 → Bool
  | 0, _, _ => false
  | fuel + 1, i, j =>
    if i == j then true
    else match raw.names.getD i.toNat .anon, raw.names.getD j.toNat .anon with
      | .str p s, .str q t => s == t && sameName raw fuel p q
      | .num p m, .num q n => m == n && sameName raw fuel p q
      | _, _ => false

private def level (c : Context) : Nat → Nat → UInt32 → Bool
  | 0, _, _ => false
  | fuel + 1, pat, actual =>
    match templates.nodes.getD pat ('?', []), c.raw.levels.getD actual.toNat .zero with
    | ('z', []), .zero => true
    | ('p', [i]), .param n =>
      sameName c.raw c.raw.names.size n (c.raw.nameLists.getD (c.params + i) 0)
    | ('s', [a]), .succ x => level c fuel a x
    | ('m', [a, b]), .max x y | ('i', [a, b]), .imax x y =>
      level c fuel a x && level c fuel b y
    | _, _ => false

private def levels (c : Context) (fuel : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | u :: us, i =>
    level c fuel u (c.raw.levelLists.getD i 0) && levels c fuel us (i + 1)

/-- Follow only strict subterms of the template, so the template's own node
    count suffices as recursion fuel irrespective of the input DAG's depth. -/
private def expr (c : Context) : Nat → Nat → UInt32 → Bool
  | 0, _, _ => false
  | fuel + 1, pat, actual =>
    match templates.nodes.getD pat ('?', []), c.raw.exprs.getD actual.toNat (.bvar 0) with
    | ('v', [i]), .bvar j => i == j.toNat
    | ('t', [u]), .sort l => level c fuel u l
    | ('c', id :: us), .const n start len =>
      c.ids.getD n.toNat 0 == id && len.toNat == us.length && levels c fuel us start.toNat
    | ('a', [a, b]), .app x y | ('l', [a, b]), .lam _ _ x y
    | ('f', [a, b]), .forallE _ _ x y => expr c fuel a x && expr c fuel b y
    | ('e', [nd, a, b, d]), .letE _ nonDep ty val body =>
      (nd == 1) == nonDep && expr c fuel a ty && expr c fuel b val && expr c fuel d body
    | ('k', [i]), .litNat digits => templates.digits.getD i "" == digits
    | ('j', [id, field, s]), .proj n i x =>
      c.ids.getD n.toNat 0 == id && i.toNat == field && expr c fuel s x
    | _, _ => false

/-- A dependency references a particular earlier rule, including its own
    dependencies. Variant definitions from separate preludes cannot be mixed. -/
private def prior (seen : Array Nat) (index : Nat) (deps : List Nat) : Bool :=
  deps.all fun d =>
    let i := seen.getD d 0
    i != 0 && i < index

private def ctors (c : Context) (seen : Array Nat) (index : Nat) :
    Nat → Nat → List Nat → Bool
  | 0, _, deps => prior seen index deps
  | rem + 1, i, name :: ty :: rest =>
    let ctor := c.raw.indCtors.getD i (.mk 0 0)
    c.ids.getD ctor.name.toNat 0 == name && c.bound.getD name 0 == index &&
      expr c templates.nodes.size ty ctor.ty && ctors c seen index rem (i + 1) rest
  | _, _, _ => false

private def matchInduct (c : Context) (seen : Array Nat) (index name ty : Nat)
    (numParams start : UInt32) (args : List Nat) : Bool :=
  match args with
  | params :: recName :: count :: rest =>
    let t := c.raw.indTypes.getD start.toNat (.mk 0 0 0 0)
    numParams.toNat == params && c.bound.getD recName 0 == 0 &&
      c.ids.getD t.name.toNat 0 == name && t.ctorLen.toNat == count &&
      expr c templates.nodes.size ty t.ty && ctors c seen index count t.ctorStart.toNat rest
  | _ => false

private def matchesDecl (c : Context) (seen : Array Nat) (index : Nat) (rule : Row) : Bool :=
  match rule, c.raw.decls.getD (index - 1) .quotDecl with
  | ('I', name :: arity :: ty :: args), .inductDecl s l p start 1 false =>
    l.toNat == arity &&
      matchInduct { c with params := s.toNat } seen index name ty p start args
  | ('D', _ :: arity :: ty :: val :: deps), .defDecl _ s l a b _ .safe =>
    let ctx := { c with params := s.toNat }
    l.toNat == arity && prior seen index deps &&
      expr ctx templates.nodes.size ty a && expr ctx templates.nodes.size val b
  | ('A', _ :: arity :: ty :: deps), .axiomDecl _ s l a false
  | ('P', _ :: arity :: ty :: deps), .axiomDecl _ s l a false
  | ('P', _ :: arity :: ty :: deps), .thmDecl _ s l a _ =>
    l.toNat == arity && prior seen index deps &&
      expr { c with params := s.toNat } templates.nodes.size ty a
  | _, _ => false

private def markCtors : Nat → List Nat → Array Bool → Array Bool
  | rem + 1, name :: _ :: rest, good => markCtors rem rest (good.setIfInBounds name true)
  | _, _, good => good

private def mark (rule : Row) (good : Array Bool) : Array Bool :=
  match rule with
  | ('I', _ :: _ :: _ :: _ :: _ :: count :: rest) => markCtors count rest good
  | _ => good

private def checkRule (c : Context) (state : Array Nat × Array Bool) (rule : Row) :
    Array Nat × Array Bool :=
  let (seen, good) := state
  let name := rule.2.headD 0
  let i := c.bound.getD name 0
  if i != 0 && i <= c.raw.decls.size && matchesDecl c seen i rule then
    (seen.push i, mark rule (good.setIfInBounds name true))
  else (seen.push 0, good)

/-- Only safe axioms may be counted as standard assumptions. A declaration
    with the right spelling must also have the canonical type and dependencies. -/
private def standardAxiom (c : Context) (seen : Array Nat) (guard : Nat × Nat × Bool) : Bool :=
  let (name, rule, needQuot) := guard
  let i := c.bound.getD name 0
  if i == 0 then true
  else if i > c.raw.decls.size then false
  else match c.raw.decls.getD (i - 1) .quotDecl with
    | .axiomDecl _ _ _ _ false =>
      seen.getD rule 0 == i && (!needQuot ||
        foldSlice c.raw.decls (fun found d => found || match d with
          | .quotDecl => true
          | _ => false) (i - 1) 0 false)
    | _ => true

private def check (raw : RawEnv) : Bool :=
  let c := context raw
  let init := (#[0], Array.replicate templates.children.size false)
  let (seen, good) := templates.rules.foldl (checkRule c) init
  templates.standard.all (standardAxiom c seen) &&
  templates.guards.foldl (fun ok (name, cond) =>
    ok && (c.bound.getD name 0 == 0 || good.getD name false ||
      (cond != 0 && c.bound.getD cond 0 == 0))) true

end Prelude

/-- Check primitive identities in a wire-validated environment before any
    declaration or reduction result can enter the kernel's caches. -/
def validPrelude (raw : RawEnv) : Bool :=
  let relevant := raw.names.foldl (fun found n => found ||
    match n with
    | .str 0 seg => seg == "Nat" || seg == "Bool" || seg == "String" ||
        seg == "propext" || seg == "Classical" || seg == "Quot"
    | _ => false) false
  !relevant || Prelude.check raw

end LambKernel.Kernel
