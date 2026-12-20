import LambKernel.Kernel.CheckInduct

/-!
Executable regressions for typed iota and projection rules. The blocks pass
through the same binder parsing, rule generation and structural checks as
declarations. We check WHNF directly even with ill-typed arguments so an
earlier failure in type inference cannot mask an unchecked reduction.
-/

namespace LambKernel.Proofs.TypedCases

open LambKernel.Kernel LambKernel.Calculus LambKernel.IR LambKernel.Arena

abbrev Block := List (KName × KExpr × List (KName × KExpr))

/-- Use an isolated arena for the examples and install each checked block. -/
def addBlock (st : ArenaKernelState) (raw : Block) (params := 0) (lp : List KName := []) :
    Except ErrorKind ArenaKernelState := do
  checkIndPreconditions st lp false raw
  let (spec, metas, st1) ← checkInductBody st lp params raw
  if !checkIndSpecWFBool st1 spec then throw .invalidInduct
  return { st1 with env := st1.env.addInduct spec
                    declTable := declTableInsertMany st1.declTable spec.toDecls
                    indMetas := metas ++ st1.indMetas }

def reduces (st : ArenaKernelState) (e expected : KExpr) (G : KCtx := []) : Bool :=
  match whnf 256 true st G e with
  | .error _ => false
  | .ok (w, st') => w == expected && !st'.usedNatPrim

def checked (st : ArenaKernelState) (e : KExpr) : Bool :=
  match inferType 256 st [] e with
  | .error _ => false
  | .ok _ => true

def nm (s : String) := KName.str .anon s
def con (s : String) := KExpr.const (nm s) []
def typ := KExpr.sort (.succ .zero)
def prp := KExpr.sort .zero
def one := KLevel.succ .zero
def un := con "U"
def mk := con "u"
def pi (A B : KExpr) := KExpr.forallE .anon .default A B
def lam (A e : KExpr) := KExpr.lam .anon .default A e
def recApp (s : String) (args : List KExpr) (ls : List KLevel := [one]) :=
  KExpr.mkApps (.const (.str (nm s) "rec") ls) args

def withUnit : Except ErrorKind ArenaKernelState := do
  let st ← initArenaKernelState (Array.replicate 1024 0) { memoPow2 := 0 }
  addBlock st [(nm "U", typ, [(nm "u", un)])]

/-- The Unit minor has type motive mk. In particular an arbitrary minor
must not reduce when the motive is the constantly false proposition. -/
def unitCases : Except ErrorKind (List Bool) := do
  let st ← withUnit
  let e := recApp "U" [lam un un, mk, mk]
  let bad := recApp "U" [lam un un, prp, mk]
  let bad0 := recApp "U" [lam un falseTy, prp, mk] [.zero]
  let f := recApp "U" [lam un (pi un un), lam un (.bvar 0), mk, mk]
  let b := recApp "U" [lam un un, .bvar 0, mk]
  let motiveTy := pi un (.sort (.param (nm "u_1")))
  return [st.env.recRules.map KRecRule.argTys == [[motiveTy, .app (.bvar 0) mk]],
    checked st e, reduces st e mk, !checked st bad, reduces st bad bad,
    !checked st bad0, reduces st bad0 bad0, checked st f, reduces st f mk,
    reduces st b (.bvar 0) [un]]

def withBool : Except ErrorKind ArenaKernelState := do
  let st ← withUnit
  addBlock st [(nm "B", typ, [(nm "tt", con "B"), (nm "ff", con "B")])]

/-- Indexed equations use their constructor return indices, including
when they match only by conversion. -/
def indexedCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let b := con "B"; let t := con "tt"; let f := con "ff"
  let i := con "I"; let c := con "i"
  let st ← addBlock st [(nm "I", pi b typ, [(nm "i", pi b (.app i (.bvar 0)))])]
  let motive := lam b (lam (.app i (.bvar 0)) b)
  let minor := lam b (.bvar 0)
  let good := recApp "I" [motive, minor, t, .app c t]
  let bad := recApp "I" [motive, minor, f, .app c t]
  let conv := recApp "I" [motive, minor, .app (lam b (.bvar 0)) t, .app c t]
  let invalidField := recApp "I" [motive, minor, mk, .app c mk]
  return [checked st good, reduces st good t, !checked st bad, reduces st bad bad,
    checked st conv, reduces st conv t, !checked st invalidField, reduces st invalidField invalidField]

/-- A K-like reduction accepts a proof variable at the required index. -/
def kLikeCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let b := con "B"; let t := con "tt"; let f := con "ff"
  let p := con "R"; let pc := con "r"
  let st ← addBlock st [(nm "R", pi b prp, [(nm "r", .app p t)])]
  let motive := lam b (lam (.app p (.bvar 0)) un)
  let good := recApp "R" [motive, mk, t, pc]
  let bad := recApp "R" [motive, mk, f, pc]
  let badProof := recApp "R" [motive, mk, t, mk]
  let varProof := recApp "R" [motive, mk, t, .bvar 0]
  return [checked st good, reduces st good mk, !checked st bad, reduces st bad bad,
    !checked st badProof, reduces st badProof badProof, reduces st varProof mk [.app p t]]

/-- Pack.{u} (A : Type u) (B : A → Type u) stores a : A and b : B a.
Even projection zero has to check the second field. -/
def withPack : Except ErrorKind ArenaKernelState := do
  let st ← withUnit
  let u := nm "uLvl"
  let uv := KLevel.param u
  let tyU := KExpr.sort (.succ uv)
  let s := KExpr.const (nm "Pack") [uv]
  let params := fun body => pi tyU (pi (pi (.bvar 0) tyU) body)
  let ty := params tyU
  let cty := params (pi (.bvar 1) (pi (.app (.bvar 1) (.bvar 0)) (KExpr.mkApps s [.bvar 3, .bvar 2])))
  addBlock st [(nm "Pack", ty, [(nm "pack", cty)])] 2 [u]

def pack (v w : KExpr) (ls : List KLevel) : KExpr :=
  KExpr.mkApps (.const (nm "pack") ls) [un, lam un un, v, w]

def projectionCases : Except ErrorKind (List Bool) := do
  let st ← withPack
  let valid := pack mk mk [.zero]
  let invalid := pack mk prp [.zero]
  let invalidFirst := pack prp mk [.zero]
  let levelBad := pack mk mk [one]
  let pj := fun i x => KExpr.proj (nm "Pack") i x
  return [checked st (pj 0 valid), checked st (pj 1 valid),
    reduces st (pj 0 valid) mk, reduces st (pj 1 valid) mk,
    !checked st (pj 0 invalid), reduces st (pj 0 invalid) (pj 0 invalid),
    reduces st (pj 1 invalidFirst) (pj 1 invalidFirst),
    reduces st (pj 1 levelBad) (pj 1 levelBad)]

/-- Parameters in the constructor and the recursor may match by conversion. -/
def dependentIotaCases : Except ErrorKind (List Bool) := do
  let st ← withPack
  let fam := lam un un
  let valid := pack mk mk [.zero]
  let invalid := pack mk prp [.zero]
  let packU := KExpr.mkApps (.const (nm "Pack") [.zero]) [un, fam]
  let e := recApp "Pack" [un, fam, lam packU un, lam un (lam un (.bvar 0)), valid] [one,.zero]
  let bad := recApp "Pack" [un, fam, lam packU un, lam un (lam un (.bvar 0)), invalid] [one,.zero]
  let other := KExpr.mkApps (.const (nm "pack") [.zero])
    [.app (lam typ (.bvar 0)) un, fam, mk, mk]
  let conv := recApp "Pack" [un, fam, lam packU un, lam un (lam un (.bvar 0)), other] [one,.zero]
  return [checked st e, reduces st e mk,
    !checked st bad, reduces st bad bad, checked st conv, reduces st conv mk]

/-- Retain accessible proof fields and exclude witnesses, including proof
fields whose types require recovering the hidden witness. -/
def propCases : Except ErrorKind (List Bool) := do
  let st ← withUnit
  let p := con "P"
  let st ← addBlock st [(nm "P", prp, [(nm "pf", p)])]
  let s := con "Hidden"
  let st ← addBlock st [(nm "Hidden", prp, [(nm "hide", pi un (pi p s))])]
  let hidden := KExpr.mkApps (con "hide") [mk, con "pf"]
  let pj := fun i => KExpr.proj (nm "Hidden") i hidden
  let n := con "N"
  let st ← addBlock st [(nm "N", pi (KExpr.sort (.succ .zero)) prp,
    [(nm "introN", pi typ (pi (.bvar 0) (.app n (.bvar 1))))])] 1
  let st ← addBlock st [(nm "D", prp,
    [(nm "hideD", pi prp (pi (.bvar 0) (con "D")))])]
  return [!checked st (pj 0), reduces st (pj 0) (pj 0), checked st (pj 1),
    reduces st (pj 1) (con "pf"), (findProjRule (nm "N") 0 st.env.projRules).isNone,
    (findProjRule (nm "D") 0 st.env.projRules).isNone,
    (findProjRule (nm "D") 1 st.env.projRules).isNone]

/-- Binary constructors give two induction hypotheses. -/
def recursiveCases : Except ErrorKind (List Bool) := do
  let st ← withUnit
  let tree := con "Tree"
  let leaf := con "leaf"
  let st ← addBlock st [(nm "Tree", typ,
    [(nm "leaf", tree), (nm "node", pi tree (pi tree tree))])]
  let node := fun x y => KExpr.mkApps (con "node") [x, y]
  let motive := lam tree un
  let minor := lam tree (lam tree (lam un (lam un (.bvar 0))))
  let e := recApp "Tree" [motive, mk, minor, node leaf (node leaf leaf)]
  let wrong := recApp "Tree" [motive, mk, minor, node mk leaf]
  return [checked st e, reduces st e mk, !checked st wrong, reduces st wrong wrong]

/-- Indices passed to recursive calls depend on earlier fields. -/
def indexedRecursiveCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let b := con "B"; let t := con "tt"; let f := con "ff"
  let i := con "Ix"; let base := con "base"
  let step := fun j x => KExpr.mkApps (con "step") [j, x]
  let st ← addBlock st [(nm "Ix", pi b typ, [(nm "base", .app i t),
    (nm "step", pi b (pi (.app i (.bvar 0)) (.app i f)))])]
  let motive := lam b (lam (.app i (.bvar 0)) b)
  let minor := lam b (lam (.app i (.bvar 0)) (lam b (.bvar 0)))
  let term := step f (step t base)
  let good := recApp "Ix" [motive, t, minor, f, term]
  let bad := recApp "Ix" [motive, t, minor, t, term]
  return [checked st good, reduces st good t, !checked st bad, reduces st bad bad]

/-- Higher-order recursive fields place induction hypotheses under binders. -/
def functionFieldCases : Except ErrorKind (List Bool) := do
  let st ← withUnit
  let w := con "W"; let leaf := con "leaf"
  let st ← addBlock st [(nm "W", typ,
    [(nm "leaf", w), (nm "branch", pi (pi un w) w)])]
  let branch := KExpr.app (con "branch") (lam un leaf)
  let minor := lam (pi un w) (lam (pi un un) (.app (.bvar 0) mk))
  let good := recApp "W" [lam w un, mk, minor, branch]
  let bad := recApp "W" [lam w un, mk, minor, .app (con "branch") (lam un mk)]
  return [checked st good, reduces st good mk, !checked st bad, reduces st bad bad]

/-- A constructor of A may call B.rec, and vice versa. -/
def mutualCases : Except ErrorKind (List Bool) := do
  let st ← withUnit
  let a := con "A"; let b := con "B"
  let st ← addBlock st [(nm "A", typ, [(nm "ca", pi b a)]),
                   (nm "B", typ, [(nm "cb", b), (nm "via", pi a b)])]
  let stepCase := fun t => lam t (lam un (.bvar 0))
  let run := fun x => recApp "A" [lam a un, lam b un, stepCase b, mk, stepCase a, x]
  let good := run (.app (con "ca") (.app (con "via") (.app (con "ca") (con "cb"))))
  let bad := run (.app (con "ca") mk)
  return [checked st good, reduces st good mk, !checked st bad, reduces st bad bad]

def passes (x : Except ErrorKind (List Bool)) : Bool :=
  match x with
  | .ok checks => checks.all id
  | .error _ => false

#guard passes unitCases
#guard passes indexedCases
#guard passes kLikeCases
#guard passes projectionCases
#guard passes dependentIotaCases
#guard passes propCases
#guard passes recursiveCases
#guard passes indexedRecursiveCases
#guard passes functionFieldCases
#guard passes mutualCases

/-! ### Nested recursors -/

def listOf (a : KExpr) := KExpr.app (.const (nm "L") [.zero]) a
def emptyList (a : KExpr) := KExpr.app (.const (nm "nil") [.zero]) a
def cell (a x xs : KExpr) := KExpr.mkApps (.const (nm "cons") [.zero]) [a, x, xs]

/-- A universe-polymorphic list used at the concrete level zero. -/
def withList : Except ErrorKind ArenaKernelState := do
  let st ← withBool
  let u := KLevel.param (nm "u")
  let a := KExpr.sort (.succ u)
  let l := KExpr.const (nm "L") [u]
  let nilTy := pi a (.app l (.bvar 0))
  let consTy := pi a (pi (.bvar 0) (pi (.app l (.bvar 1)) (.app l (.bvar 2))))
  addBlock st [(nm "L", pi a a, [(nm "nil", nilTy), (nm "cons", consTy)])] 1 [nm "u"]

def auxName (n : String) (i : Nat) := KName.str (nm n) ("rec_" ++ toString i)
def auxRec (n : String) (i : Nat) (args : List KExpr) :=
  KExpr.mkApps (.const (auxName n i) [one]) args

/-- Mutual families share the outer constructors but need distinct
specializations and different minor premises. -/
def nestedMutualCases : Except ErrorKind (List Bool) := do
  let st ← withList
  let a := con "A"; let d := con "D"; let b := con "B"
  let t := con "tt"; let f := con "ff"
  let st ← addBlock st [(nm "A", typ, [(nm "ca", pi (listOf a) a)]),
    (nm "D", typ, [(nm "cd", pi (listOf d) d)])]
  let node := fun x => lam (listOf x) (lam b (.bvar 0))
  let cons := fun x => lam x (lam (listOf x) (lam b (lam b (.bvar 1))))
  let args := [lam a b, lam d b, lam (listOf a) b, lam (listOf d) b,
    node a, node d, t, cons a, f, cons d]
  let first := auxRec "A" 1 (args ++ [emptyList a])
  let second := auxRec "A" 2 (args ++ [emptyList d])
  let mismatch := auxRec "A" 1 (args ++ [emptyList d])
  let child := KExpr.app (con "cd") (emptyList d)
  let term := KExpr.app (con "cd") (cell d child (emptyList d))
  let tree := recApp "D" (args ++ [term])
  return [checked st first, reduces st first t, checked st second, reduces st second f,
    !checked st mismatch, reduces st mismatch mismatch, checked st tree, reduces st tree f,
    (st.env.lookup (auxName "D" 1)).isNone, (st.env.lookup (auxName "A" 3)).isNone]

/-- The uniform parameter is referenced under an earlier field and a Pi
binder. An induction hypothesis goes from the tree to the list and back. -/
def nestedParamCases : Except ErrorKind (List Bool) := do
  let st ← withList
  let tree := con "T"
  let atIdx := fun i => KExpr.app tree (.bvar i)
  let leafTy := pi typ (pi (.bvar 0) (atIdx 1))
  let branchTy := pi typ (pi un (pi (pi un (listOf (atIdx 2))) (atIdx 2)))
  let st ← addBlock st [(nm "T", pi typ typ, [(nm "leaf", leafTy), (nm "branch", branchTy)])] 1
  let t := KExpr.app tree un
  let l := listOf t
  let leaf := KExpr.mkApps (con "leaf") [un, mk]
  let list := cell t leaf (emptyList t)
  let branch := KExpr.mkApps (con "branch") [un, mk, lam un list]
  let node := lam un (lam (pi un l) (lam (pi un un) (.app (.bvar 0) mk)))
  let cons := lam t (lam l (lam un (lam un (.bvar 1))))
  let args := [un, lam t un, lam l un, lam un (.bvar 0), node, mk, cons]
  let good := recApp "T" (args ++ [branch])
  let bad := auxRec "T" 1 (args ++ [cell t mk (emptyList t)])
  let badMinor := auxRec "T" 1 (args.set 5 prp ++ [emptyList t])
  return [checked st good, reduces st good mk, !checked st bad, reduces st bad bad,
    !checked st badMinor, reduces st badMinor badMinor]

/-- The outer family has an index. Its specialized constructor fixes that
index on the left of the equation and supplies the recursive tree field. -/
def nestedIndexedCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let v := con "V"; let b := con "B"; let t := con "tt"; let f := con "ff"
  let ctor := pi typ (pi b (pi (.bvar 1) (KExpr.mkApps v [.bvar 2, .bvar 1])))
  let st ← addBlock st [(nm "V", pi typ (pi b typ), [(nm "c", ctor)])] 1
  let x := con "X"; let leaf := con "leaf"
  let vx := KExpr.app v x
  let fld := KExpr.app vx (.bvar 0)
  let st ← addBlock st [(nm "X", typ, [(nm "leaf", x), (nm "via", pi b (pi fld x))])]
  let mot := lam b (lam fld b)
  let minor := lam b (lam fld (lam b (.bvar 0)))
  let step := lam b (lam x (lam b (.bvar 0)))
  let args := [lam x b, mot, t, minor, step]
  let major := KExpr.mkApps (con "c") [x, f, leaf]
  let good := recApp "X" (args ++ [KExpr.mkApps (con "via") [f, major]])
  let aux := auxRec "X" 1 (args ++ [f, major])
  let bad := auxRec "X" 1 (args ++ [t, major])
  return [checked st good, reduces st good t, checked st aux, reduces st aux t,
    !checked st bad, reduces st bad bad]

/-- The first field discovers a list of lists. The next two fields share
the second motive up to conversion. The inner list is discovered last. -/
def nestedOrderCases : Except ErrorKind (List Bool) := do
  let st ← withList
  let a := con "A"; let d := con "D"; let b := con "B"
  let la := listOf a; let lla := listOf la; let ld := listOf d
  let ld' := listOf (.app (lam typ (.bvar 0)) d)
  let st ← addBlock st [(nm "A", typ, [(nm "ca", pi lla a)]),
    (nm "D", typ, [(nm "cd", pi ld (pi ld' d))])]
  let node := lam lla (lam b (.bvar 0))
  let node' := lam ld (lam ld (lam b (lam b (.bvar 1))))
  let cons := fun x => lam x (lam (listOf x) (lam b (lam b (.bvar 1))))
  let args := [lam a b, lam d b, lam lla b, lam ld b, lam la b,
    node, node', con "tt", cons la, con "ff", cons d, con "ff", cons a]
  let major := KExpr.app (con "ca") (cell la (emptyList a) (emptyList la))
  let tree := recApp "A" (args ++ [major])
  let first := auxRec "A" 1 (args ++ [emptyList la])
  let second := auxRec "A" 2 (args ++ [emptyList d])
  let third := auxRec "A" 3 (args ++ [emptyList a])
  return [checked st first, reduces st first (con "tt"), checked st second, reduces st second (con "ff"),
    checked st third, reduces st third (con "ff"), checked st tree, reduces st tree (con "ff"),
    (st.env.lookup (auxName "A" 4)).isNone]

def failsBlock (st : ArenaKernelState) (raw : Block) (expected : ErrorKind) : Bool :=
  match addBlock st raw with
  | .error e => e == expected
  | .ok _ => false

/-- Fail closed on collisions, negative uses exposed by specialization,
local parameters escaping their telescope and forged auxiliary metadata. -/
def nestedRejectionCases : Except ErrorKind (List Bool) := do
  let st ← withList
  let t := con "T"; let b := con "B"; let neg := con "Neg"; let dep := con "Dep"
  let nt := pi typ (pi (pi (.bvar 0) un) (.app neg (.bvar 1)))
  let st ← addBlock st [(nm "Neg", pi typ typ, [(nm "neg", nt)])] 1
  let dt := pi b (pi typ (pi (.bvar 0) (KExpr.mkApps dep [.bvar 2, .bvar 1])))
  let st ← addBlock st [(nm "Dep", pi b (pi typ typ), [(nm "dep", dt)])] 2
  let fld := KExpr.mkApps dep [.bvar 0, t]
  let raw := fun dom => [(nm "T", typ, [(nm "intro", pi dom t)])]
  let (sp, _, s) ← checkInductBody st [] 0 (raw (listOf t))
  let [target] := sp.nestedRecs | throw .invalidInduct
  let forged := { target with ctors := [⟨nm "u", un⟩] }
  let collision := [(nm "T", typ, [(auxName "T" 1, pi (listOf t) t)])]
  let taken := { st with unsafeNames := [(auxName "T" 1, KSafety.unsafeDecl)] }
  return [checkIndSpecWFBool s sp, !checkNestedRecWFBool s.env sp forged,
    !checkNestedRecWFBool s.env sp { target with recTy := .bvar 0 },
    !checkNestedRecWFBool s.env sp { target with isKLike := true },
    sp.etaRules.isEmpty, failsBlock st collision .alreadyDeclared,
    failsBlock taken (raw (listOf t)) .alreadyDeclared,
    failsBlock st (raw (listOf (.app neg t))) .invalidInduct,
    failsBlock st [(nm "T", typ, [(nm "intro", pi b (pi fld t))])] .invalidInduct,
    failsBlock st (raw (pi b fld)) .invalidInduct]

/-- A nested Prop recursor has more than one motive even when its source
family has a single constructor. Its target universe stays at Prop. -/
def nestedPropCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let w := con "W"; let p := con "P"
  let wty := pi prp (pi (.bvar 0) (.app w (.bvar 1)))
  let st ← addBlock st [(nm "W", pi prp prp, [(nm "pack", wty)])] 1
  let raw := [(nm "P", prp, [(nm "intro", pi (.app w p) p)])]
  let (sp, _, s) ← checkInductBody st [] 0 raw
  let [root] := sp.types | throw .invalidInduct
  let [aux] := sp.nestedRecs | throw .invalidInduct
  let st ← addBlock st raw
  let lifted := KExpr.const (auxName "P" 1) [one]
  return [checkIndSpecWFBool s sp, !root.allowsLargeElim, !aux.allowsLargeElim,
    !root.isKLike, !aux.isKLike, root.recLParams.isEmpty, aux.recLParams.isEmpty,
    checked st (.const (auxName "P" 1) []), !checked st lifted, sp.projRules.length == 1]

/-- A safe block committed after an unsafe one must not erase the shadow
state's outer-family metadata. No shadow declarations reach the safe state. -/
def nestedShadowCases : Except ErrorKind (List Bool) := do
  let safe ← withBool
  let shadow ← withList
  let raw := [(nm "Z", typ, [])]
  let (spec, _, _) ← checkInductBody safe [] 0 raw
  let safe ← addBlock safe raw
  let sh := syncShadowState shadow safe [] false (some spec)
  let t := con "T"
  let sh' ← addBlock sh [(nm "T", typ, [(nm "intro", pi (listOf t) t)])]
  return [(safe.env.lookup (nm "L")).isNone, (safe.env.lookup (nm "Z")).isSome,
    (sh'.env.lookup (nm "L")).isSome, (sh'.env.lookup (nm "Z")).isSome,
    (sh'.env.lookup (auxName "T" 1)).isSome]

#guard passes nestedMutualCases
#guard passes nestedParamCases
#guard passes nestedIndexedCases
#guard passes nestedOrderCases
#guard passes nestedRejectionCases
#guard passes nestedPropCases
#guard passes nestedShadowCases

/-! ### Recursion on abstract structures -/

/-- A recursor can use projections of an abstract record, including the
zero-field case. Invalid major premises and minors still block reduction. -/
def etaMajorCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let b := con "B"; let pair := con "Pair"; let t := con "tt"
  let st ← addBlock st [(nm "Pair", typ, [(nm "pair", pi b (pi b pair))])]
  let minor := lam b (lam b (.bvar 1))
  let good := recApp "Pair" [lam pair b, minor, .bvar 0]
  let bad := recApp "Pair" [lam pair b, t, .bvar 0]
  let q := con "q"
  let st := stAddSingleDecl st (.opaqueDecl (nm "q") [] un mk) none
  let unit := recApp "U" [lam un b, t, q]
  let wrong := recApp "U" [lam un b, t, .bvar 0]
  return [checked st (lam pair good), reduces st good (.proj (nm "Pair") 0 (.bvar 0)) [pair],
    !checked st (lam un good), reduces st good good [un],
    !checked st (lam pair bad), reduces st bad bad [pair], checked st unit, reduces st unit t,
    !checked st (lam b wrong), reduces st wrong wrong [b]]

/-- The second projection has a type depending on the first projection.
Eta expansion must also check the outer universe instantiation. -/
def etaDependentCases : Except ErrorKind (List Bool) := do
  let st ← withPack
  let fam := lam un un
  let packU := KExpr.mkApps (.const (nm "Pack") [.zero]) [un, fam]
  let args := [un, fam, lam packU un, lam un (lam un (.bvar 0)), .bvar 0]
  let good := recApp "Pack" args [one, .zero]
  let wrong := recApp "Pack" args [one, one]
  return [checked st (lam packU good), reduces st good (.proj (nm "Pack") 1 (.bvar 0)) [packU],
    !checked st (lam packU wrong), reduces st wrong wrong [packU]]

/-- The nested eliminator specializes Box to T A. Recovering parameters
by simply taking a prefix of the eliminator's arguments would give A. -/
def etaNestedCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let b := con "B"; let t := con "T"; let box := con "Box"
  let boxCtor := pi typ (pi b (pi (.bvar 1) (.app box (.bvar 2))))
  let st ← addBlock st [(nm "Box", pi typ typ, [(nm "box", boxCtor)])] 1
  let leafTy := pi typ (.app t (.bvar 0))
  let nodeTy := pi typ (pi (.app box (.app t (.bvar 0))) (.app t (.bvar 1)))
  let st ← addBlock st [(nm "T", pi typ typ, [(nm "leaf", leafTy), (nm "node", nodeTy)])] 1
  let tu := KExpr.app t un
  let boxed := KExpr.app box tu
  let minor := lam b (lam tu (lam b (.bvar 2)))
  let args := [un, lam tu b, lam boxed b, con "tt", lam boxed (lam b (.bvar 0)), minor]
  let app := auxRec "T" 1 (args ++ [.bvar 0])
  let expected := KExpr.proj (nm "Box") 0 (.bvar 0)
  let tree := recApp "T" (args ++ [KExpr.mkApps (con "node") [un, .bvar 0]])
  let bad := KExpr.app box un
  return [checked st (lam boxed app), reduces st app expected [boxed],
    checked st (lam boxed tree), reduces st tree expected [boxed],
    !checked st (lam bad app), reduces st app app [bad]]

/-- Recursive families and proofs get no structure eta rule. -/
def etaExcludedCases : Except ErrorKind (List Bool) := do
  let st ← withBool
  let b := con "B"; let t := con "tt"; let p := con "P"
  let st ← addBlock st [(nm "P", prp, [(nm "pf", p)])]
  let s := con "S"; let r := con "R"
  let st ← addBlock st [(nm "S", prp, [(nm "s", pi p s)])]
  let st ← addBlock st [(nm "R", typ, [(nm "next", pi r r)])]
  let proof := recApp "S" [lam s b, lam p t, .bvar 0]
  let recursor := recApp "R" [lam r b, lam r (lam b t), .bvar 0]
  return [checked st (lam s proof), reduces st proof proof [s],
    checked st (lam r recursor), reduces st recursor recursor [r]]

#guard passes etaMajorCases
#guard passes etaDependentCases
#guard passes etaNestedCases
#guard passes etaExcludedCases

end LambKernel.Proofs.TypedCases
