import LambKernel.IR.Decode

/-!
Core Lean 4 dependent type theory calculus (`KName`, `KLevel`, `KExpr`, `KDecl`,
`KEnv`, `KCtx`, `WellTyped`, `DefEq`, `EnvWF`, `EnvExtends`, `RealizesSafeDecls`,
`safeAxioms`, `IsStandardLeanAxiom`, `falseTy`) in pure core Lean v4.34.0.
Zero Mathlib, zero `sorry`, zero custom axioms.
-/

namespace LambKernel.Calculus

open LambKernel.IR

/-- Hierarchical Lean 4 kernel name. -/
inductive KName where
  | anon
  | str (parent : KName) (seg : String)
  | num (parent : KName) (n : Nat)
  deriving Repr, DecidableEq

/-- Lean 4 universe level expression. -/
inductive KLevel where
  | zero
  | succ (u : KLevel)
  | max (u v : KLevel)
  | imax (u v : KLevel)
  | param (n : KName)
  deriving Repr, DecidableEq

/-- Binder info annotation. -/
inductive KBinderInfo where
  | default
  | implicit
  | strictImplicit
  | instImplicit
  deriving Repr, DecidableEq

/-- Declaration safety level. -/
inductive KSafety where
  | safe
  | unsafeDecl
  | partialDecl
  deriving Repr, DecidableEq

/-- Reducibility hint. -/
inductive KHint where
  | opaqueHint
  | abbrevHint
  | regular (height : Nat)
  deriving Repr, DecidableEq

/-- Core Lean 4 kernel expression (de Bruijn indexed). -/
inductive KExpr where
  | bvar (idx : Nat)
  | sort (u : KLevel)
  | const (name : KName) (levels : List KLevel)
  | app (fn arg : KExpr)
  | lam (name : KName) (bi : KBinderInfo) (ty body : KExpr)
  | forallE (name : KName) (bi : KBinderInfo) (ty body : KExpr)
  | letE (name : KName) (nonDep : Bool) (ty val body : KExpr)
  | litNat (n : Nat)
  | litStr (s : String)
  | proj (typeName : KName) (fieldIdx : Nat) (structExpr : KExpr)
  deriving Repr, DecidableEq

/-- Local typing context (index 0 is innermost binder). -/
abbrev KCtx := List KExpr

/-! ### Standard Names and Expressions -/

def propextName : KName := .str .anon "propext"
def quotName : KName := .str .anon "Quot"
def quotMkName : KName := .str quotName "mk"
def quotLiftName : KName := .str quotName "lift"
def quotIndName : KName := .str quotName "ind"
def quotSoundName : KName := .str quotName "sound"
def classicalChoiceName : KName := .str (.str .anon "Classical") "choice"
def natName : KName := .str .anon "Nat"
def natZeroName : KName := .str natName "zero"
def natSuccName : KName := .str natName "succ"
def natAddName : KName := .str natName "add"
def natSubName : KName := .str natName "sub"
def natMulName : KName := .str natName "mul"
def natPowName : KName := .str natName "pow"
def natDivName : KName := .str natName "div"
def natModName : KName := .str natName "mod"
def natBeqName : KName := .str natName "beq"
def natBleName : KName := .str natName "ble"
/-- Internal evidence for non-foundational reductions. No wire name can
denote this marker, including an ordinary declaration named Nat.__kernel_prim.
Raw numeric name components are strictly smaller than UInt64.size. -/
def natPrimAxiomName : KName := .num .anon UInt64.size
def boolName : KName := .str .anon "Bool"
def boolTrueName : KName := .str boolName "true"
def boolFalseName : KName := .str boolName "false"
def stringName : KName := .str .anon "String"
def stringMkName : KName := .str stringName "mk"
def charName : KName := .str .anon "Char"
def charOfNatName : KName := .str charName "ofNat"
def listName : KName := .str .anon "List"
def listNilName : KName := .str listName "nil"
def listConsName : KName := .str listName "cons"
def eqName : KName := .str .anon "Eq"
def eqReflName : KName := .str eqName "refl"
def iffName : KName := .str .anon "Iff"
def nonemptyName : KName := .str .anon "Nonempty"

/-- Canonical false type `forall (P : Prop), P`. -/
def falseTy : KExpr :=
  .forallE (.str .anon "P") .default (.sort .zero) (.bvar 0)

/-- The three standard Lean 4 foundational axioms. -/
def IsStandardLeanAxiom (n : KName) : Prop :=
  n = propextName \/ n = quotSoundName \/ n = classicalChoiceName

/-! ### Universe Level Operations -/

/-- Impredicative max on natural universe levels. -/
def imaxNat (a b : Nat) : Nat :=
  if b == 0 then 0 else Nat.max a b

/-- Evaluate a `KLevel` under a parameter assignment `v : KName -> Nat`. -/
def KLevel.eval (v : KName -> Nat) : KLevel -> Nat
  | .zero => 0
  | .succ u => u.eval v + 1
  | .max u w => Nat.max (u.eval v) (w.eval v)
  | .imax u w => imaxNat (u.eval v) (w.eval v)
  | .param n => v n

/-- Semantic universe inequality `u <= v` for all valuations. -/
def KLevel.leq (u v : KLevel) : Prop :=
  forall val : KName -> Nat, u.eval val <= v.eval val

/-- Semantic universe equivalence `u == v` for all valuations. -/
def KLevel.equiv (u v : KLevel) : Prop :=
  forall val : KName -> Nat, u.eval val = v.eval val

/-- Lookup parameter `n` in parallel lists `(ps, us)`. -/
def lookupLevelParam (n : KName) : List KName -> List KLevel -> KLevel
  | p :: ps, u :: us => if p == n then u else lookupLevelParam n ps us
  | _, _ => .param n

/-- Substitute level parameters `ps` with `us` in a `KLevel`. -/
def KLevel.subst (ps : List KName) (us : List KLevel) : KLevel -> KLevel
  | .zero => .zero
  | .succ u => .succ (u.subst ps us)
  | .max u w => .max (u.subst ps us) (w.subst ps us)
  | .imax u w => .imax (u.subst ps us) (w.subst ps us)
  | .param n => lookupLevelParam n ps us

/-- Update a level valuation `v` with bindings `ps |-> ns`. -/
def bindLevelVal (v : KName -> Nat) : List KName -> List Nat -> KName -> Nat
  | p :: ps, n :: ns => fun k => if p == k then n else bindLevelVal v ps ns k
  | _, _ => v

theorem lookupLevelParam_eval (v : KName -> Nat) (n : KName) :
    forall ps us, (lookupLevelParam n ps us).eval v =
      bindLevelVal v ps (us.map (KLevel.eval v)) n
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, u :: us => by
    unfold lookupLevelParam bindLevelVal
    by_cases h : p == n
    . simp [h]
    . simp [h, lookupLevelParam_eval v n ps us]

theorem KLevel.eval_subst (v : KName -> Nat) (ps : List KName)
    (us : List KLevel) :
    forall l : KLevel, (l.subst ps us).eval v =
      l.eval (bindLevelVal v ps (us.map (KLevel.eval v)))
  | .zero => rfl
  | .succ u => by simp [KLevel.subst, KLevel.eval, KLevel.eval_subst v ps us u]
  | .max u w => by
    simp [KLevel.subst, KLevel.eval, KLevel.eval_subst v ps us u, KLevel.eval_subst v ps us w]
  | .imax u w => by
    simp [KLevel.subst, KLevel.eval, KLevel.eval_subst v ps us u, KLevel.eval_subst v ps us w]
  | .param n => lookupLevelParam_eval v n ps us

/-! ### Expression Lifting, Substitution, and Closedness -/

/-- Lift de Bruijn indices `>= cutoff` by `shift`. -/
def KExpr.lift (shift cutoff : Nat) : KExpr -> KExpr
  | .bvar i => if i < cutoff then .bvar i else .bvar (i + shift)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (f.lift shift cutoff) (a.lift shift cutoff)
  | .lam n bi ty body =>
    .lam n bi (ty.lift shift cutoff) (body.lift shift (cutoff + 1))
  | .forallE n bi ty body =>
    .forallE n bi (ty.lift shift cutoff) (body.lift shift (cutoff + 1))
  | .letE n nd ty val body =>
    .letE n nd (ty.lift shift cutoff) (val.lift shift cutoff)
      (body.lift shift (cutoff + 1))
  | .litNat k => .litNat k
  | .litStr s => .litStr s
  | .proj tn i s => .proj tn i (s.lift shift cutoff)

/-- Substitute `arg` for de Bruijn index `depth` in `e`. -/
def KExpr.subst : KExpr -> Nat -> KExpr -> KExpr
  | .bvar i, depth, arg =>
    if i < depth then .bvar i
    else if i == depth then arg.lift depth 0
    else .bvar (i - 1)
  | .sort u, _, _ => .sort u
  | .const n us, _, _ => .const n us
  | .app f a, depth, arg => .app (f.subst depth arg) (a.subst depth arg)
  | .lam n bi ty body, depth, arg =>
    .lam n bi (ty.subst depth arg) (body.subst (depth + 1) arg)
  | .forallE n bi ty body, depth, arg =>
    .forallE n bi (ty.subst depth arg) (body.subst (depth + 1) arg)
  | .letE n nd ty val body, depth, arg =>
    .letE n nd (ty.subst depth arg) (val.subst depth arg)
      (body.subst (depth + 1) arg)
  | .litNat k, _, _ => .litNat k
  | .litStr s, _, _ => .litStr s
  | .proj tn i s, depth, arg => .proj tn i (s.subst depth arg)

/-- Substitute level parameters `ps |-> us` across an expression. -/
def KExpr.substLevels (ps : List KName) (us : List KLevel) : KExpr -> KExpr
  | .bvar i => .bvar i
  | .sort u => .sort (u.subst ps us)
  | .const n ls => .const n (ls.map (KLevel.subst ps us))
  | .app f a => .app (f.substLevels ps us) (a.substLevels ps us)
  | .lam n bi ty body =>
    .lam n bi (ty.substLevels ps us) (body.substLevels ps us)
  | .forallE n bi ty body =>
    .forallE n bi (ty.substLevels ps us) (body.substLevels ps us)
  | .letE n nd ty val body =>
    .letE n nd (ty.substLevels ps us) (val.substLevels ps us)
      (body.substLevels ps us)
  | .litNat k => .litNat k
  | .litStr s => .litStr s
  | .proj tn i s => .proj tn i (s.substLevels ps us)

/-- Exact loose de Bruijn variable range (`0` iff closed). -/
def KExpr.looseBVarRange : KExpr -> Nat
  | .bvar i => i + 1
  | .sort _ => 0
  | .const _ _ => 0
  | .app f a => Nat.max f.looseBVarRange a.looseBVarRange
  | .lam _ _ ty body => Nat.max ty.looseBVarRange (body.looseBVarRange - 1)
  | .forallE _ _ ty body => Nat.max ty.looseBVarRange (body.looseBVarRange - 1)
  | .letE _ _ ty val body =>
    Nat.max (Nat.max ty.looseBVarRange val.looseBVarRange) (body.looseBVarRange - 1)
  | .litNat _ => 0
  | .litStr _ => 0
  | .proj _ _ s => s.looseBVarRange

/-- Boolean closedness test (`looseBVarRange == 0`). -/
def KExpr.isClosed (e : KExpr) : Bool :=
  e.looseBVarRange == 0

/-- Left-associated application `((f a_0) a_1) ...`. -/
def KExpr.mkApps (f : KExpr) : List KExpr -> KExpr
  | [] => f
  | a :: as => (KExpr.app f a).mkApps as

/-- Check that all level parameters in `l` belong to `lp`. -/
def KLevel.paramsIn (lp : List KName) : KLevel -> Bool
  | .zero => true
  | .succ u => u.paramsIn lp
  | .max u w => u.paramsIn lp && w.paramsIn lp
  | .imax u w => u.paramsIn lp && w.paramsIn lp
  | .param n => listContains n lp

/-- Check that all universe level parameters in `e` belong to `lp`. -/
def KExpr.levelsIn (lp : List KName) : KExpr -> Bool
  | .bvar _ => true
  | .sort u => u.paramsIn lp
  | .const _ us => us.all (KLevel.paramsIn lp)
  | .app f a => f.levelsIn lp && a.levelsIn lp
  | .lam _ _ ty body => ty.levelsIn lp && body.levelsIn lp
  | .forallE _ _ ty body => ty.levelsIn lp && body.levelsIn lp
  | .letE _ _ ty val body => ty.levelsIn lp && val.levelsIn lp && body.levelsIn lp
  | .litNat _ => true
  | .litStr _ => true
  | .proj _ _ s => s.levelsIn lp

/-- Simultaneous de Bruijn substitution of `args` starting at `depth`. -/
def KExpr.substMany : KExpr -> Nat -> List KExpr -> KExpr
  | .bvar i, depth, args =>
    if i < depth then .bvar i
    else if i - depth < args.length then
      (args.getD (i - depth) (.bvar 0)).lift depth 0
    else .bvar (i - args.length)
  | .sort u, _, _ => .sort u
  | .const n us, _, _ => .const n us
  | .app f a, depth, args => .app (f.substMany depth args) (a.substMany depth args)
  | .lam n bi ty body, depth, args =>
    .lam n bi (ty.substMany depth args) (body.substMany (depth + 1) args)
  | .forallE n bi ty body, depth, args =>
    .forallE n bi (ty.substMany depth args) (body.substMany (depth + 1) args)
  | .letE n nd ty val body, depth, args =>
    .letE n nd (ty.substMany depth args) (val.substMany depth args)
      (body.substMany (depth + 1) args)
  | .litNat k, _, _ => .litNat k
  | .litStr s, _, _ => .litStr s
  | .proj tn i s, depth, args => .proj tn i (s.substMany depth args)

/-- Substitute a list of arguments `[a_0, ..., a_{k-1}]` simultaneously for `bvar 0..k-1`. -/
def KExpr.substList (args : List KExpr) (e : KExpr) : KExpr :=
  e.substMany 0 args

/-! ### Declarations, Reduction Rules, and Kernel Environment -/

/-- A constant declaration residing in `KEnv`. -/
inductive KDecl where
  | axiomDecl (name : KName) (lparams : List KName) (ty : KExpr)
  | defDecl (name : KName) (lparams : List KName) (ty val : KExpr) (hints : KHint)
  | thmDecl (name : KName) (lparams : List KName) (ty val : KExpr)
  | opaqueDecl (name : KName) (lparams : List KName) (ty val : KExpr)
  | quotDecl (name : KName) (lparams : List KName) (ty : KExpr)
  | indDecl (name : KName) (lparams : List KName) (ty : KExpr)
  | ctorDecl (name indName : KName) (lparams : List KName) (ty : KExpr)
  | recDecl (name indName : KName) (lparams : List KName) (ty : KExpr)
  deriving Repr, DecidableEq

def KDecl.name : KDecl -> KName
  | .axiomDecl n _ _ => n
  | .defDecl n _ _ _ _ => n
  | .thmDecl n _ _ _ => n
  | .opaqueDecl n _ _ _ => n
  | .quotDecl n _ _ => n
  | .indDecl n _ _ => n
  | .ctorDecl n _ _ _ => n
  | .recDecl n _ _ _ => n

def KDecl.lparams : KDecl -> List KName
  | .axiomDecl _ lp _ => lp
  | .defDecl _ lp _ _ _ => lp
  | .thmDecl _ lp _ _ => lp
  | .opaqueDecl _ lp _ _ => lp
  | .quotDecl _ lp _ => lp
  | .indDecl _ lp _ => lp
  | .ctorDecl _ _ lp _ => lp
  | .recDecl _ _ lp _ => lp

def KDecl.ty : KDecl -> KExpr
  | .axiomDecl _ _ t => t
  | .defDecl _ _ t _ _ => t
  | .thmDecl _ _ t _ => t
  | .opaqueDecl _ _ t _ => t
  | .quotDecl _ _ t => t
  | .indDecl _ _ t => t
  | .ctorDecl _ _ _ t => t
  | .recDecl _ _ _ t => t

/-- Iota reduction rule for an inductive recursor. -/
structure KRecRule where
  recName : KName
  ctorName : KName
  lparams : List KName
  /-- Domains in substitution order. Domain i may refer to slots 0 through i-1.
  A constructor supplies the indices of its result, so indices occupy no slots. -/
  argTys : KCtx
  numFields : Nat := 0
  lhs : KExpr
  rhs : KExpr
  isKLike : Bool := false
  deriving Repr, DecidableEq

/-- Structure projection reduction rule (`proj i (ctor params fields) === fields[i]`). -/
structure KProjRule where
  typeName : KName
  ctorName : KName
  lparams : List KName
  numParams : Nat
  numFields : Nat
  fieldIdx : Nat
  /-- Constructor parameter and field domains in substitution order. -/
  argTys : KCtx
  fieldTy : KExpr
  deriving Repr, DecidableEq

/-- Structure eta rule (`ctor params (proj 0 s) ... === s`). -/
structure KStructEtaRule where
  typeName : KName
  ctorName : KName
  lparams : List KName
  numParams : Nat
  numFields : Nat
  deriving Repr, DecidableEq

/-- Kernel declaration environment with reduction rules. -/
structure KEnv where
  decls : List KDecl
  recRules : List KRecRule
  projRules : List KProjRule
  etaRules : List KStructEtaRule
  hasQuot : Bool
  deriving Repr, DecidableEq

def KEnv.empty : KEnv :=
  { decls := [], recRules := [], projRules := [], etaRules := [], hasQuot := false }

/-- Lookup a declaration by constant name (first match wins). -/
def KEnv.lookup (E : KEnv) (n : KName) : Option KDecl :=
  E.decls.find? (fun d => d.name == n)

/-- Check that every constant and projection type in `e` is declared in `E`. -/
def KExpr.usesOnly (E : KEnv) : KExpr -> Bool
  | .bvar _ => true
  | .sort _ => true
  | .const n _ => (E.lookup n).isSome
  | .app f a => f.usesOnly E && a.usesOnly E
  | .lam _ _ ty body => ty.usesOnly E && body.usesOnly E
  | .forallE _ _ ty body => ty.usesOnly E && body.usesOnly E
  | .letE _ _ ty val body => ty.usesOnly E && val.usesOnly E && body.usesOnly E
  | .litNat _ => true
  | .litStr _ => true
  | .proj tn _ s => (E.lookup tn).isSome && s.usesOnly E

/-- Lookup an unfoldable constant (`def` or `thm`) for delta reduction. -/
def KEnv.lookupUnfoldable (E : KEnv) (n : KName) : Option (Prod (List KName) KExpr) :=
  match E.lookup n with
  | some (.defDecl _ lp _ val _) => some (lp, val)
  | some (.thmDecl _ lp _ val) => some (lp, val)
  | _ => none

/-- Predicate: `n` is declared as an axiom in `E`. -/
def IsAxiomIn (E : KEnv) (n : KName) : Prop :=
  exists lp ty, E.lookup n = some (.axiomDecl n lp ty)

/-- Monotonic environment extension preorder. -/
def EnvExtends (E1 E2 : KEnv) : Prop :=
  (forall n d, E1.lookup n = some d -> E2.lookup n = some d) /\
  (forall r, Membership.mem E1.recRules r -> Membership.mem E2.recRules r) /\
  (forall p, Membership.mem E1.projRules p -> Membership.mem E2.projRules p) /\
  (forall e, Membership.mem E1.etaRules e -> Membership.mem E2.etaRules e) /\
  (E1.hasQuot = true -> E2.hasQuot = true)

theorem env_extends_refl (E : KEnv) : EnvExtends E E :=
  .intro (fun _ _ h => h) (.intro (fun _ h => h) (.intro (fun _ h => h) (.intro (fun _ h => h) (fun h => h))))

theorem env_extends_trans {E1 E2 E3 : KEnv}
    (h12 : EnvExtends E1 E2) (h23 : EnvExtends E2 E3) :
    EnvExtends E1 E3 :=
  .intro (fun n d h => h23.1 n d (h12.1 n d h))
    (.intro (fun r h => h23.2.1 r (h12.2.1 r h))
      (.intro (fun p h => h23.2.2.1 p (h12.2.2.1 p h))
        (.intro (fun e h => h23.2.2.2.1 e (h12.2.2.2.1 e h))
          (fun h => h23.2.2.2.2 (h12.2.2.2.2 h)))))

/-! ### Canonical Standard Types (Quotient, Eq, Iff, Nonempty, Standard Axioms) -/

/-- Canonical `Quot` type: `forall {a : Sort u}, (a -> a -> Prop) -> Sort u`. -/
def quotTypeExpr (u : KName) : KExpr :=
  let su := KExpr.sort (.param u)
  let rTy := KExpr.forallE .anon .default (.bvar 0)
    (.forallE .anon .default (.bvar 1) (.sort .zero))
  .forallE (.str .anon "a") .implicit su
    (.forallE (.str .anon "r") .default rTy su)

/-- Canonical `Quot.mk` type: `forall {a : Sort u} (r : a -> a -> Prop), a -> Quot r`. -/
def quotMkTypeExpr (u : KName) : KExpr :=
  let su := KExpr.sort (.param u)
  let rTy := KExpr.forallE .anon .default (.bvar 0)
    (.forallE .anon .default (.bvar 1) (.sort .zero))
  let qApp := KExpr.app (.app (.const quotName [.param u]) (.bvar 1)) (.bvar 0)
  .forallE (.str .anon "a") .implicit su
    (.forallE (.str .anon "r") .default rTy
      (.forallE .anon .default (.bvar 1) (qApp.lift 1 0)))

/-- The relation and compatibility argument of a quotient lift in an open context. -/
def quotRelType (A : KExpr) : KExpr :=
  .forallE .anon .default A (.forallE .anon .default (A.lift 1 0) (.sort .zero))

def quotCompatType (v : KLevel) (A r B f : KExpr) : KExpr :=
  .forallE .anon .default A
    (.forallE .anon .default (A.lift 1 0)
      (.forallE .anon .default (.app (.app (r.lift 2 0) (.bvar 1)) (.bvar 0))
        (KExpr.mkApps (.const eqName [v])
          [B.lift 3 0, .app (f.lift 3 0) (.bvar 2), .app (f.lift 3 0) (.bvar 1)])))

/-- Canonical `Quot.lift` type (for `u`, `v`). -/
def quotLiftTypeExpr (u v : KName) : KExpr :=
  let su := KExpr.sort (.param u)
  let sv := KExpr.sort (.param v)
  let rTy := KExpr.forallE .anon .default (.bvar 0)
    (.forallE .anon .default (.bvar 1) (.sort .zero))
  let fTy := KExpr.forallE .anon .default (.bvar 2) (.bvar 1)
  let eqApp := KExpr.mkApps (.const eqName [.param v])
    [.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)]
  let hTy := KExpr.forallE .anon .default (.bvar 3)
    (.forallE .anon .default (.bvar 4)
      (.forallE .anon .default (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
        eqApp))
  let qApp := KExpr.app (.app (.const quotName [.param u]) (.bvar 4)) (.bvar 3)
  .forallE (.str .anon "a") .implicit su
    (.forallE (.str .anon "r") .implicit rTy
      (.forallE (.str .anon "b") .implicit sv
        (.forallE (.str .anon "f") .default fTy
          (.forallE (.str .anon "h") .default hTy
            (.forallE .anon .default qApp (.bvar 3))))))

/-- Canonical `Quot.ind` type (for `u`). -/
def quotIndTypeExpr (u : KName) : KExpr :=
  let su := KExpr.sort (.param u)
  let rTy := KExpr.forallE .anon .default (.bvar 0)
    (.forallE .anon .default (.bvar 1) (.sort .zero))
  let qApp := KExpr.app (.app (.const quotName [.param u]) (.bvar 1)) (.bvar 0)
  let bTy := KExpr.forallE .anon .default qApp (.sort .zero)
  let mkApp := KExpr.mkApps (.const quotMkName [.param u]) [.bvar 3, .bvar 2, .bvar 0]
  let hTy := KExpr.forallE .anon .default (.bvar 2) (.app (.bvar 1) mkApp)
  .forallE (.str .anon "a") .implicit su
    (.forallE (.str .anon "r") .implicit rTy
      (.forallE (.str .anon "b") .implicit bTy
        (.forallE .anon .default hTy
          (.forallE (.str .anon "q") .default (qApp.lift 2 0)
            (.app (.bvar 2) (.bvar 0))))))

/-- Canonical `propext` type: `forall (a b : Prop), Iff a b -> Eq Prop a b`. -/
def propextTypeExpr : KExpr :=
  let iffApp := KExpr.mkApps (.const iffName []) [.bvar 1, .bvar 0]
  let eqApp := KExpr.mkApps (.const eqName [.succ .zero])
    [.sort .zero, .bvar 2, .bvar 1]
  .forallE (.str .anon "a") .implicit (.sort .zero)
    (.forallE (.str .anon "b") .implicit (.sort .zero)
      (.forallE .anon .default iffApp eqApp))

/-- Canonical `Quot.sound` type: `forall {a} {r} {x y}, r x y -> Eq (Quot r) (Quot.mk r x) (Quot.mk r y)`. -/
def quotSoundTypeExpr (u : KName) : KExpr :=
  let su := KExpr.sort (.param u)
  let rTy := KExpr.forallE .anon .default (.bvar 0)
    (.forallE .anon .default (.bvar 1) (.sort .zero))
  let qApp := KExpr.app (.app (.const quotName [.param u]) (.bvar 4)) (.bvar 3)
  let mkX := KExpr.mkApps (.const quotMkName [.param u]) [.bvar 4, .bvar 3, .bvar 2]
  let mkY := KExpr.mkApps (.const quotMkName [.param u]) [.bvar 4, .bvar 3, .bvar 1]
  let eqApp := KExpr.mkApps (.const eqName [.param u]) [qApp, mkX, mkY]
  .forallE (.str .anon "a") .implicit su
    (.forallE (.str .anon "r") .implicit rTy
      (.forallE (.str .anon "x") .implicit (.bvar 1)
        (.forallE (.str .anon "y") .implicit (.bvar 2)
          (.forallE .anon .default (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) eqApp))))

/-- Canonical `Classical.choice` type: `forall {a : Sort u}, Nonempty a -> a`. -/
def classicalChoiceTypeExpr (u : KName) : KExpr :=
  .forallE (.str .anon "a") .implicit (.sort (.param u))
    (.forallE .anon .default (.app (.const nonemptyName [.param u]) (.bvar 0)) (.bvar 1))

/-- Predicate: `n` is declared as an inductive type in `E`. -/
def HasIndDecl (E : KEnv) (n : KName) : Prop :=
  exists lp ty, E.lookup n = some (.indDecl n lp ty)

/-- Predicate: `Nat` inductive and its `zero`/`succ` constructors are declared in `E`. -/
def HasNatInd (E : KEnv) : Prop :=
  HasIndDecl E natName /\
  (exists lp ty, E.lookup natZeroName = some (.ctorDecl natZeroName natName lp ty)) /\
  (exists lp ty, E.lookup natSuccName = some (.ctorDecl natSuccName natName lp ty))

/-- Alpha-equivalence on `KExpr` (ignores binder names, binder infos, `nonDep`). -/
def KExpr.alphaEq : KExpr -> KExpr -> Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 us1, .const n2 us2 => n1 == n2 && us1 == us2
  | .app f1 a1, .app f2 a2 => f1.alphaEq f2 && a1.alphaEq a2
  | .lam _ _ t1 b1, .lam _ _ t2 b2 => t1.alphaEq t2 && b1.alphaEq b2
  | .forallE _ _ t1 b1, .forallE _ _ t2 b2 => t1.alphaEq t2 && b1.alphaEq b2
  | .letE _ _ t1 v1 b1, .letE _ _ t2 v2 b2 =>
    t1.alphaEq t2 && v1.alphaEq v2 && b1.alphaEq b2
  | .litNat k1, .litNat k2 => k1 == k2
  | .litStr s1, .litStr s2 => s1 == s2
  | .proj tn1 i1 s1, .proj tn2 i2 s2 => tn1 == tn2 && i1 == i2 && s1.alphaEq s2
  | _, _ => false

/-- Exact kernel evaluation of binary `Nat` literal operations. -/
def evalNatBinOp (op : KName) (a b : Nat) : Option KExpr :=
  if op == natAddName then some (.litNat (a + b))
  else if op == natSubName then some (.litNat (a - b))
  else if op == natMulName then some (.litNat (a * b))
  else if op == natPowName then some (.litNat (a ^ b))
  else if op == natDivName then some (.litNat (a / b))
  else if op == natModName then some (.litNat (a % b))
  else if op == natBeqName then
    some (.const (if a == b then boolTrueName else boolFalseName) [])
  else if op == natBleName then
    some (.const (if a <= b then boolTrueName else boolFalseName) [])
  else none

/-- Expand a list of `Char` into `List.cons Char (Char.ofNat cp) ...`. -/
def expandCharsExpr : List Char -> KExpr
  | [] => .app (.const listNilName [.zero]) (.const charName [])
  | c :: cs =>
    let ch := .app (.const charOfNatName []) (.litNat c.toNat)
    .app (.app (.app (.const listConsName [.zero]) (.const charName [])) ch)
      (expandCharsExpr cs)

/-- Expand a string literal into `String.mk (List.cons ...)`. -/
def expandStrLitExpr (s : String) : KExpr :=
  .app (.const stringMkName []) (expandCharsExpr s.toList)

/-- Standard Lean axioms must carry their canonical types (up to alpha-equivalence). -/
def StdAxiomHasValidType (E : KEnv) (name : KName) (lparams : List KName)
    (ty : KExpr) : Prop :=
  (name = propextName ->
    lparams = [] /\ ty.alphaEq propextTypeExpr = true /\
    HasIndDecl E eqName /\ HasIndDecl E iffName) /\
  (name = quotSoundName ->
    exists u, lparams = [u] /\ ty.alphaEq (quotSoundTypeExpr u) = true /\
    E.hasQuot = true /\ HasIndDecl E eqName) /\
  (name = classicalChoiceName ->
    exists u, lparams = [u] /\ ty.alphaEq (classicalChoiceTypeExpr u) = true /\
    HasIndDecl E nonemptyName)

/-! ### Mutual Typing (`WellTyped`) and Definitional Equality (`DefEq`) -/

/-- Lift all types in a context `G` or check list of expressions against context `argTys`. -/
inductive ArgsMatchCtx (WT : KCtx -> KExpr -> KExpr -> Prop) (G : KCtx) :
    KCtx -> List KExpr -> Prop where
  | nil : ArgsMatchCtx WT G [] []
  | cons {ty a : KExpr} {tys : KCtx} {args : List KExpr} :
      ArgsMatchCtx WT G tys args ->
      WT G a (KExpr.substList args ty) ->
      ArgsMatchCtx WT G (ty :: tys) (a :: args)

/-- Pair each substitution argument with its instantiated domain. Callers
also require equal lengths, so zipping cannot silently drop an obligation. -/
def ruleArgChecks (lp : List KName) (us : List KLevel) (args : List KExpr) (tys : KCtx) :
    List (KExpr × KExpr) :=
  (args.zip tys).map fun p => (p.1, KExpr.substList args (p.2.substLevels lp us))

mutual

/-- Typing judgment `E; G |- e : T`. -/
inductive WellTyped (E : KEnv) : KCtx -> KExpr -> KExpr -> Prop where
  | sort {G : KCtx} {u : KLevel} :
      WellTyped E G (.sort u) (.sort (.succ u))
  | bvar {G : KCtx} {i : Nat} {T : KExpr} :
      G[i]? = some T ->
      WellTyped E G (.bvar i) (T.lift (i + 1) 0)
  | const {G : KCtx} {n : KName} {d : KDecl} {us : List KLevel} :
      E.lookup n = some d ->
      us.length = d.lparams.length ->
      WellTyped E G (.const n us) (d.ty.substLevels d.lparams us)
  | app {G : KCtx} {f a A B : KExpr} {n : KName} {bi : KBinderInfo} :
      WellTyped E G f (.forallE n bi A B) ->
      WellTyped E G a A ->
      WellTyped E G (.app f a) (B.subst 0 a)
  | lam {G : KCtx} {n : KName} {bi : KBinderInfo} {A b B : KExpr} {u : KLevel} :
      WellTyped E G A (.sort u) ->
      WellTyped E (A :: G) b B ->
      WellTyped E G (.lam n bi A b) (.forallE n bi A B)
  | forallE {G : KCtx} {n : KName} {bi : KBinderInfo} {A B : KExpr} {u v : KLevel} :
      WellTyped E G A (.sort u) ->
      WellTyped E (A :: G) B (.sort v) ->
      WellTyped E G (.forallE n bi A B) (.sort (.imax u v))
  | letE {G : KCtx} {n : KName} {nd : Bool} {A v b B : KExpr} {u : KLevel} :
      WellTyped E G A (.sort u) ->
      WellTyped E G v A ->
      b.usesOnly E = true ->
      WellTyped E G (b.subst 0 v) B ->
      WellTyped E G (.letE n nd A v b) B
  | litNat {G : KCtx} {k : Nat} :
      HasNatInd E ->
      WellTyped E G (.litNat k) (.const natName [])
  | litStr {G : KCtx} {s : String} :
      HasIndDecl E stringName ->
      WellTyped E G (.litStr s) (.const stringName [])
  | proj {G : KCtx} {tn : KName} {i : Nat} {s indTy fieldTy : KExpr}
      {p : KProjRule} {us : List KLevel} {params : List KExpr} :
      Membership.mem E.projRules p ->
      p.typeName = tn ->
      p.fieldIdx = i ->
      us.length = p.lparams.length ->
      params.length = p.numParams ->
      indTy = KExpr.mkApps (.const tn us) params ->
      fieldTy = KExpr.substList
        (params ++ (List.range i).map (fun j => .proj tn j s))
        (p.fieldTy.substLevels p.lparams us) ->
      WellTyped E G s indTy ->
      WellTyped E G (.proj tn i s) fieldTy
  | conv {G : KCtx} {e T1 T2 : KExpr} {u : KLevel} :
      WellTyped E G e T1 ->
      DefEq E G T1 T2 ->
      WellTyped E G T2 (.sort u) ->
      WellTyped E G e T2

/-- Definitional equality / conversion judgment `E; G |- e1 === e2`. -/
inductive DefEq (E : KEnv) : KCtx -> KExpr -> KExpr -> Prop where
  | refl {G : KCtx} {e : KExpr} :
      DefEq E G e e
  | symm {G : KCtx} {e1 e2 : KExpr} :
      DefEq E G e1 e2 -> DefEq E G e2 e1
  | trans {G : KCtx} {e1 e2 e3 : KExpr} :
      DefEq E G e1 e2 -> DefEq E G e2 e3 -> DefEq E G e1 e3
  | sortCongr {G : KCtx} {u v : KLevel} :
      u.equiv v -> DefEq E G (.sort u) (.sort v)
  | constCongr {G : KCtx} {n : KName} {us vs : List KLevel} :
      us.length = vs.length ->
      (forall i, i < us.length -> (us.getD i .zero).equiv (vs.getD i .zero)) ->
      DefEq E G (.const n us) (.const n vs)
  | appCongr {G : KCtx} {f1 f2 a1 a2 : KExpr} :
      DefEq E G f1 f2 -> DefEq E G a1 a2 ->
      DefEq E G (.app f1 a1) (.app f2 a2)
  | lamCongr {G : KCtx} {n1 n2 : KName} {bi1 bi2 : KBinderInfo}
      {A1 A2 b1 b2 : KExpr} :
      DefEq E G A1 A2 -> DefEq E (A1 :: G) b1 b2 ->
      DefEq E G (.lam n1 bi1 A1 b1) (.lam n2 bi2 A2 b2)
  | forallCongr {G : KCtx} {n1 n2 : KName} {bi1 bi2 : KBinderInfo}
      {A1 A2 b1 b2 : KExpr} :
      DefEq E G A1 A2 -> DefEq E (A1 :: G) b1 b2 ->
      DefEq E G (.forallE n1 bi1 A1 b1) (.forallE n2 bi2 A2 b2)
  | letCongr {G : KCtx} {n1 n2 : KName} {nd1 nd2 : Bool}
      {A1 A2 v1 v2 b1 b2 : KExpr} :
      DefEq E G A1 A2 -> DefEq E G v1 v2 ->
      WellTyped E G v1 A1 ->
      DefEq E (A1 :: G) b1 b2 ->
      DefEq E G (.letE n1 nd1 A1 v1 b1) (.letE n2 nd2 A2 v2 b2)
  | projCongr {G : KCtx} {tn : KName} {i : Nat} {s1 s2 : KExpr} :
      DefEq E G s1 s2 ->
      DefEq E G (.proj tn i s1) (.proj tn i s2)
  | beta {G : KCtx} {n : KName} {bi : KBinderInfo} {A body arg : KExpr} :
      WellTyped E G arg A ->
      DefEq E G (.app (.lam n bi A body) arg) (body.subst 0 arg)
  | zeta {G : KCtx} {n : KName} {nd : Bool} {A val body : KExpr} :
      DefEq E G (.letE n nd A val body) (body.subst 0 val)
  | delta {G : KCtx} {n : KName} {lp : List KName} {val : KExpr} {us : List KLevel} :
      E.lookupUnfoldable n = some (lp, val) ->
      us.length = lp.length ->
      val.isClosed = true ->
      DefEq E G (.const n us) (val.substLevels lp us)
  | iota {G : KCtx} {r : KRecRule} {us : List KLevel} {args : List KExpr} :
      Membership.mem E.recRules r ->
      us.length = r.lparams.length ->
      args.length = r.argTys.length ->
      (∀ q, q ∈ ruleArgChecks r.lparams us args r.argTys → WellTyped E G q.1 q.2) ->
      DefEq E G
        (KExpr.substList args (r.lhs.substLevels r.lparams us))
        (KExpr.substList args (r.rhs.substLevels r.lparams us))
  | quotLift {G : KCtx} {u v : KLevel} {A r B f h a : KExpr} :
      E.hasQuot = true ->
      WellTyped E G a A ->
      HasIndDecl E eqName ->
      WellTyped E G A (.sort u) ->
      WellTyped E G r (quotRelType A) ->
      WellTyped E G B (.sort v) ->
      WellTyped E G f (.forallE .anon .default A (B.lift 1 0)) ->
      WellTyped E G h (quotCompatType v A r B f) ->
      DefEq E G
        (KExpr.mkApps (.const quotLiftName [u, v])
          [A, r, B, f, h, KExpr.mkApps (.const quotMkName [u]) [A, r, a]])
        (.app f a)
  | projReduce {G : KCtx} {p : KProjRule} {us : List KLevel}
      {params fields : List KExpr} {val : KExpr} :
      Membership.mem E.projRules p ->
      us.length = p.lparams.length ->
      params.length = p.numParams ->
      fields.length = p.numFields ->
      fields[p.fieldIdx]? = some val ->
      (params ++ fields).length = p.argTys.length ->
      (∀ q, q ∈ ruleArgChecks p.lparams us (params ++ fields) p.argTys → WellTyped E G q.1 q.2) ->
      DefEq E G
        (.proj p.typeName p.fieldIdx (KExpr.mkApps (.const p.ctorName us) (params ++ fields)))
        val
  | natZero {G : KCtx} :
      HasNatInd E ->
      DefEq E G (.const natZeroName []) (.litNat 0)
  | natSucc {G : KCtx} {k : Nat} :
      HasNatInd E ->
      DefEq E G (.app (.const natSuccName []) (.litNat k)) (.litNat (k + 1))
  | natBinOp {G : KCtx} {op : KName} {a b : Nat} {res : KExpr} :
      IsAxiomIn E natPrimAxiomName ->
      HasNatInd E ->
      evalNatBinOp op a b = some res ->
      DefEq E G (.app (.app (.const op []) (.litNat a)) (.litNat b)) res
  | strExpand {G : KCtx} {s : String} :
      IsAxiomIn E natPrimAxiomName ->
      HasIndDecl E stringName ->
      DefEq E G (.litStr s) (expandStrLitExpr s)
  | proofIrrel {G : KCtx} {P a b : KExpr} :
      WellTyped E G P (.sort .zero) ->
      WellTyped E G a P ->
      WellTyped E G b P ->
      DefEq E G a b
  | funEta {G : KCtx} {n : KName} {bi : KBinderInfo} {f A B : KExpr} :
      WellTyped E G f (.forallE n bi A B) ->
      DefEq E G (.lam n bi A (.app (f.lift 1 0) (.bvar 0))) f
  | structEta {G : KCtx} {e : KStructEtaRule} {us : List KLevel}
      {params : List KExpr} {s : KExpr} :
      Membership.mem E.etaRules e ->
      us.length = e.lparams.length ->
      params.length = e.numParams ->
      WellTyped E G s (KExpr.mkApps (.const e.typeName us) params) ->
      DefEq E G
        (KExpr.mkApps (.const e.ctorName us)
          (params ++ (List.range e.numFields).map (fun i => .proj e.typeName i s)))
        s

end

/-! ### Core Inductive & Quotient Specifications (for `EnvWF`) -/

/-- Constructor entry inside an inductive block specification. -/
structure KIndCtorSpec where
  name : KName
  ty : KExpr
  deriving Repr, DecidableEq

/-- Single inductive type inside a (possibly mutual) inductive block. -/
structure KIndTypeSpec where
  name : KName
  ty : KExpr
  level : KLevel
  ctors : List KIndCtorSpec
  recName : KName
  recLParams : List KName
  recTy : KExpr
  isProp : Bool
  allowsLargeElim : Bool
  isKLike : Bool
  deriving Repr, DecidableEq

/-- Full (mutual / nested) inductive declaration block specification. -/
structure KIndSpec where
  lparams : List KName
  numParams : Nat
  types : List KIndTypeSpec
  recRules : List KRecRule
  projRules : List KProjRule
  etaRules : List KStructEtaRule
  isNested : Bool := false
  /-- Specialized recursors for existing outer inductives. Only their
  recursors are new declarations. The types and constructors are references. -/
  nestedRecs : List KIndTypeSpec := []
  deriving Repr, DecidableEq

/-- Does `name` occur free in expression `e`? -/
def KExpr.mentionsConst (target : KName) : KExpr -> Bool
  | .bvar _ => false
  | .sort _ => false
  | .const n _ => n == target
  | .app f a => f.mentionsConst target || a.mentionsConst target
  | .lam _ _ ty body => ty.mentionsConst target || body.mentionsConst target
  | .forallE _ _ ty body => ty.mentionsConst target || body.mentionsConst target
  | .letE _ _ ty val body =>
    ty.mentionsConst target || val.mentionsConst target || body.mentionsConst target
  | .litNat _ => false
  | .litStr _ => false
  | .proj _ _ s => s.mentionsConst target

/-- Does any inductive name from `inds` appear in `e`? -/
def KExpr.mentionsAny (inds : List KName) (e : KExpr) : Bool :=
  inds.any (fun n => e.mentionsConst n)

/-- Strict positivity predicate for a single constructor argument type. -/
def KStrictlyPosArg (inds : List KName) : KExpr -> Prop
  | .forallE _ _ dom cod =>
    dom.mentionsAny inds = false /\ KStrictlyPosArg inds cod
  | .app f a =>
    KStrictlyPosArg inds f /\ KStrictlyPosArg inds a
  | e =>
    e.mentionsAny inds = false \/
    exists n us, Membership.mem inds n /\ e = .const n us

/-- Strict positivity predicate for constructor types (supports recursive & nested fields). -/
def KStrictlyPos (inds : List KName) : KExpr -> Prop
  | .forallE _ _ dom cod =>
    KStrictlyPosArg inds dom /\ KStrictlyPos inds cod
  | .letE _ _ ty val body =>
    ty.mentionsAny inds = false /\ val.mentionsAny inds = false /\ KStrictlyPos inds body
  | e => e.mentionsAny inds = false \/ exists n us args, Membership.mem inds n /\ e = KExpr.mkApps (.const n us) args

/-- Well-formedness of a recursor iota rule. -/
def KRecRuleWF (spec : KIndSpec) (r : KRecRule) : Prop :=
  (exists t, Membership.mem (spec.types ++ spec.nestedRecs) t /\ r.recName = t.recName /\
    r.lparams = t.recLParams /\ (exists c, Membership.mem t.ctors c /\ r.ctorName = c.name) /\
    (r.isKLike = true -> t.isKLike = true /\ t.isProp = true)) /\
  r.lhs.looseBVarRange <= r.argTys.length /\
  r.rhs.looseBVarRange <= r.argTys.length

/-- Specializing an outer family introduces no copy of its original
type or constructors in the environment. -/
def KIndSpec.nestedDecls (spec : KIndSpec) : List KDecl :=
  spec.nestedRecs.map (fun t => .recDecl t.recName t.name t.recLParams t.recTy)

/-- Extract all declarations introduced by `spec : KIndSpec`. -/
def KIndSpec.toDecls (spec : KIndSpec) : List KDecl :=
  spec.types.foldr (fun t acc =>
    .indDecl t.name spec.lparams t.ty ::
    t.ctors.map (fun c => .ctorDecl c.name t.name spec.lparams c.ty) ++
    (.recDecl t.recName t.name t.recLParams t.recTy :: acc)) spec.nestedDecls

/-- Add an inductive block to `E`. -/
def KEnv.addInduct (E : KEnv) (spec : KIndSpec) : KEnv :=
  { decls := spec.toDecls ++ E.decls
    recRules := spec.recRules ++ E.recRules
    projRules := spec.projRules ++ E.projRules
    etaRules := spec.etaRules ++ E.etaRules
    hasQuot := E.hasQuot }

/-- A nested recursor reuses an existing inductive and its constructors.
Its telescope is closed over the levels of the new recursor and constants
of the extended environment. It cannot supply a proof-irrelevant K rule. -/
def KNestedRecWF (E : KEnv) (spec : KIndSpec) (t : KIndTypeSpec) : Prop :=
  spec.isNested = true ∧ t.isKLike = false ∧
  t.recTy.isClosed = true ∧ t.recTy.levelsIn t.recLParams = true ∧
  t.recTy.usesOnly (E.addInduct spec) = true ∧
  ∃ lp, E.lookup t.name = some (.indDecl t.name lp t.ty) ∧
    ∀ c ∈ t.ctors, E.lookup c.name = some (.ctorDecl c.name t.name lp c.ty)

/-- Well-formedness of a (mutual / nested) inductive block in `E`. -/
def KInductiveWF (E : KEnv) (spec : KIndSpec) : Prop :=
  Ne spec.types ([]) /\
  spec.lparams.Nodup /\
  let indNames := spec.types.map KIndTypeSpec.name
  (forall d, Membership.mem spec.toDecls d -> E.lookup d.name = none) /\
  (spec.toDecls.map KDecl.name).Nodup /\
  (forall t, Membership.mem spec.types t ->
    t.ty.isClosed = true /\
    (exists u, WellTyped E [] t.ty (.sort u)) /\
    (t.isProp = true -> t.level = .zero) /\
    (t.isKLike = true -> t.isProp = true /\ t.ctors.length = 1) /\
    (forall c, Membership.mem t.ctors c ->
      c.ty.isClosed = true /\
      KStrictlyPos indNames c.ty)) /\
  (forall r, Membership.mem spec.recRules r -> KRecRuleWF spec r /\
    r.lhs.usesOnly (E.addInduct spec) = true /\
    r.rhs.usesOnly (E.addInduct spec) = true) /\
  (forall p, Membership.mem spec.projRules p ->
    (exists t, Membership.mem spec.types t /\ p.typeName = t.name) /\
    p.fieldTy.usesOnly (E.addInduct spec) = true) /\
  (∀ t ∈ spec.nestedRecs, KNestedRecWF E spec t)

/-- Quotient admission specification (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`). -/
structure KQuotSpec where
  uParam : KName := .str .anon "u"
  vParam : KName := .str .anon "v"
  deriving Repr, DecidableEq

/-- Declarations introduced by `Quot`. -/
def KQuotSpec.toDecls (spec : KQuotSpec) : List KDecl :=
  [ .quotDecl quotName [spec.uParam] (quotTypeExpr spec.uParam),
    .quotDecl quotMkName [spec.uParam] (quotMkTypeExpr spec.uParam),
    .quotDecl quotLiftName [spec.uParam, spec.vParam] (quotLiftTypeExpr spec.uParam spec.vParam),
    .quotDecl quotIndName [spec.uParam] (quotIndTypeExpr spec.uParam) ]

/-- Add quotient declarations to `E`. -/
def KEnv.addQuot (E : KEnv) (spec : KQuotSpec) : KEnv :=
  { E with decls := spec.toDecls ++ E.decls, hasQuot := true }

/-- Quotient well-formedness precondition (distinct params, `Eq` declared, not already added). -/
def KQuotientWF (E : KEnv) (spec : KQuotSpec) : Prop :=
  Ne spec.uParam (spec.vParam) /\
  E.hasQuot = false /\
  HasIndDecl E eqName /\
  (forall d, Membership.mem spec.toDecls d -> E.lookup d.name = none)

/-! ### Well-Formed Kernel Environments (`EnvWF`) -/

/-- Inductive well-formedness of a Lean 4 kernel environment. -/
inductive EnvWF : KEnv -> Prop where
  | nil : EnvWF KEnv.empty
  | consAxiom {E : KEnv} {n : KName} {lp : List KName} {ty : KExpr} {u : KLevel} :
      EnvWF E ->
      E.lookup n = none ->
      lp.Nodup ->
      ty.isClosed = true ->
      WellTyped E [] ty (.sort u) ->
      StdAxiomHasValidType E n lp ty ->
      EnvWF { E with decls := .axiomDecl n lp ty :: E.decls }
  | consDef {E : KEnv} {n : KName} {lp : List KName} {ty val : KExpr}
      {hints : KHint} {u : KLevel} :
      EnvWF E ->
      E.lookup n = none ->
      lp.Nodup ->
      ty.isClosed = true ->
      val.isClosed = true ->
      val.levelsIn lp = true ->
      WellTyped E [] ty (.sort u) ->
      WellTyped E [] val ty ->
      EnvWF { E with decls := .defDecl n lp ty val hints :: E.decls }
  | consThm {E : KEnv} {n : KName} {lp : List KName} {ty val : KExpr} :
      EnvWF E ->
      E.lookup n = none ->
      lp.Nodup ->
      ty.isClosed = true ->
      val.isClosed = true ->
      val.levelsIn lp = true ->
      WellTyped E [] ty (.sort .zero) ->
      WellTyped E [] val ty ->
      EnvWF { E with decls := .thmDecl n lp ty val :: E.decls }
  | consOpaque {E : KEnv} {n : KName} {lp : List KName} {ty val : KExpr} {u : KLevel} :
      EnvWF E ->
      E.lookup n = none ->
      lp.Nodup ->
      ty.isClosed = true ->
      val.isClosed = true ->
      val.levelsIn lp = true ->
      WellTyped E [] ty (.sort u) ->
      WellTyped E [] val ty ->
      EnvWF { E with decls := .opaqueDecl n lp ty val :: E.decls }
  | consQuot {E : KEnv} {spec : KQuotSpec} :
      EnvWF E ->
      KQuotientWF E spec ->
      EnvWF (E.addQuot spec)
  | consInduct {E : KEnv} {spec : KIndSpec} :
      EnvWF E ->
      KInductiveWF E spec ->
      EnvWF (E.addInduct spec)

/-! ### Bridging `RawEnv` (`.lkir`) to `KEnv` -/

/-- Resolve `names[idx]` in `raw` to a tree `KName` with explicit fuel. -/
def resolveName (raw : RawEnv) : Nat -> UInt32 -> KName
  | 0, _ => .anon
  | fuel + 1, idx =>
    match raw.names.getD idx.toNat .anon with
    | .anon => .anon
    | .str p seg => .str (resolveName raw fuel p) seg
    | .num p v => .num (resolveName raw fuel p) v.toNat

theorem resolveName_ne_natPrim (raw : RawEnv) (fuel : Nat) (idx : UInt32) :
    resolveName raw fuel idx ≠ natPrimAxiomName := by
  cases fuel with
  | zero => intro h; cases h
  | succ n =>
    unfold resolveName natPrimAxiomName
    cases raw.names.getD idx.toNat .anon with
    | anon | str => intro h; cases h
    | num p v =>
      intro h
      injection h with _ he
      exact (Nat.ne_of_lt v.toNat_lt_size) he

theorem natPrim_not_standard : ¬ IsStandardLeanAxiom natPrimAxiomName := by
  rintro (h | h | h) <;> cases h

/-- Resolve `levels[idx]` in `raw` to a tree `KLevel` with explicit fuel. -/
def resolveLevel (raw : RawEnv) : Nat -> UInt32 -> KLevel
  | 0, _ => .zero
  | fuel + 1, idx =>
    match raw.levels.getD idx.toNat .zero with
    | .zero => .zero
    | .succ a => .succ (resolveLevel raw fuel a)
    | .max a b => .max (resolveLevel raw fuel a) (resolveLevel raw fuel b)
    | .imax a b => .imax (resolveLevel raw fuel a) (resolveLevel raw fuel b)
    | .param n => .param (resolveName raw raw.names.size n)

def convBinderInfo : IrBinderInfo -> KBinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

def convRedHints : IrRedHints -> KHint
  | .opaqueHint => .opaqueHint
  | .abbrevHint => .abbrevHint
  | .regular h => .regular h.toNat

/-- Parse decimal ASCII string into `Nat`. -/
def parseDecimalNat (s : String) : Nat :=
  s.toList.foldl (fun acc ch => acc * 10 + (ch.toNat - 48)) 0

/-- Resolve `exprs[idx]` in `raw` to a tree `KExpr` with explicit fuel. -/
def resolveExpr (raw : RawEnv) : Nat -> UInt32 -> KExpr
  | 0, _ => .bvar 0
  | fuel + 1, idx =>
    match raw.exprs.getD idx.toNat (.bvar 0) with
    | .bvar k => .bvar k.toNat
    | .sort u => .sort (resolveLevel raw raw.levels.size u)
    | .const n ls ll =>
      .const (resolveName raw raw.names.size n)
        ((raw.getLevelList ls ll).map (resolveLevel raw raw.levels.size))
    | .app f a => .app (resolveExpr raw fuel f) (resolveExpr raw fuel a)
    | .lam n bi ty b => .lam (resolveName raw raw.names.size n) (convBinderInfo bi) (resolveExpr raw fuel ty) (resolveExpr raw fuel b)
    | .forallE n bi ty b => .forallE (resolveName raw raw.names.size n) (convBinderInfo bi) (resolveExpr raw fuel ty) (resolveExpr raw fuel b)
    | .letE n nd ty v b => .letE (resolveName raw raw.names.size n) nd (resolveExpr raw fuel ty) (resolveExpr raw fuel v) (resolveExpr raw fuel b)
    | .litNat d => .litNat (parseDecimalNat d)
    | .litStr s => .litStr s
    | .proj tn i s => .proj (resolveName raw raw.names.size tn) i.toNat (resolveExpr raw fuel s)

/-- Collect names of all safe (`isUnsafe = false`) axioms in `raw`. -/
def safeAxioms (raw : RawEnv) : List KName :=
  raw.decls.toList.foldr (fun d acc =>
    match d with
    | .axiomDecl n _ _ _ false => resolveName raw raw.names.size n :: acc
    | _ => acc) []

/-- Helper: resolve a name and its level-parameter list in `raw`. -/
def resolveNamedParams (raw : RawEnv) (n ls ll : UInt32) : Prod KName (List KName) :=
  (resolveName raw raw.names.size n,
   (raw.getNameList ls ll).map (resolveName raw raw.names.size))

/-- Helper: inductive slice of a safe `inductDecl` is realized in `E`. -/
def RealizesSafeInduct (raw : RawEnv) (E : KEnv) (is il : UInt32) : Prop :=
  forall k, k < il.toNat ->
    let kn := resolveName raw raw.names.size (raw.indTypes.getD (is.toNat + k) (.mk 0 0 0 0)).name
    exists lp ty, E.lookup kn = some (.indDecl kn lp ty)

/-- Single safe declaration in `raw` is realized by `E`. -/
def RealizesSafeDecl (raw : RawEnv) (E : KEnv) : RawDecl -> Prop
  | .axiomDecl n ls ll ty false =>
    let p := resolveNamedParams raw n ls ll
    E.lookup p.1 = some (.axiomDecl p.1 p.2 (resolveExpr raw raw.exprs.size ty))
  | .defDecl n ls ll ty val h .safe =>
    let p := resolveNamedParams raw n ls ll
    E.lookup p.1 = some (.defDecl p.1 p.2 (resolveExpr raw raw.exprs.size ty) (resolveExpr raw raw.exprs.size val) (convRedHints h))
  | .thmDecl n ls ll ty val =>
    let p := resolveNamedParams raw n ls ll
    E.lookup p.1 = some (.thmDecl p.1 p.2 (resolveExpr raw raw.exprs.size ty) (resolveExpr raw raw.exprs.size val))
  | .opaqueDecl n ls ll ty val false =>
    let p := resolveNamedParams raw n ls ll
    E.lookup p.1 = some (.opaqueDecl p.1 p.2 (resolveExpr raw raw.exprs.size ty) (resolveExpr raw raw.exprs.size val))
  | .quotDecl => E.hasQuot = true
  | .inductDecl _ _ _ is il false => RealizesSafeInduct raw E is il
  | _ => True

/-- Every safe declaration in `raw` is realized in `E`. -/
def RealizesSafeDecls (raw : RawEnv) (E : KEnv) : Prop :=
  forall d, Membership.mem raw.decls.toList d -> RealizesSafeDecl raw E d

/-! ### Key Structural Lemmas -/

theorem defeq_refl (E : KEnv) (G : KCtx) (e : KExpr) : DefEq E G e e :=
  DefEq.refl

theorem defeq_symm {E : KEnv} {G : KCtx} {e1 e2 : KExpr}
    (h : DefEq E G e1 e2) : DefEq E G e2 e1 :=
  DefEq.symm h

theorem defeq_trans {E : KEnv} {G : KCtx} {e1 e2 e3 : KExpr}
    (h1 : DefEq E G e1 e2) (h2 : DefEq E G e2 e3) : DefEq E G e1 e3 :=
  DefEq.trans h1 h2

theorem welltyped_conv {E : KEnv} {G : KCtx} {e T1 T2 : KExpr} {u : KLevel}
    (h1 : WellTyped E G e T1) (hEq : DefEq E G T1 T2)
    (hT2 : WellTyped E G T2 (.sort u)) : WellTyped E G e T2 :=
  WellTyped.conv h1 hEq hT2

theorem env_wf_nil : EnvWF KEnv.empty :=
  EnvWF.nil

theorem env_wf_cons_axiom {E : KEnv} {n : KName} {lp : List KName}
    {ty : KExpr} {u : KLevel}
    (hWF : EnvWF E) (hFresh : E.lookup n = none) (hNodup : lp.Nodup)
    (hClosed : ty.isClosed = true) (hTy : WellTyped E [] ty (.sort u))
    (hStd : StdAxiomHasValidType E n lp ty) :
    EnvWF { E with decls := .axiomDecl n lp ty :: E.decls } :=
  EnvWF.consAxiom hWF hFresh hNodup hClosed hTy hStd

theorem env_wf_cons_def {E : KEnv} {n : KName} {lp : List KName}
    {ty val : KExpr} {hints : KHint} {u : KLevel}
    (hWF : EnvWF E) (hFresh : E.lookup n = none) (hNodup : lp.Nodup)
    (hTyCl : ty.isClosed = true) (hValCl : val.isClosed = true)
    (hValLv : val.levelsIn lp = true)
    (hTy : WellTyped E [] ty (.sort u)) (hVal : WellTyped E [] val ty) :
    EnvWF { E with decls := .defDecl n lp ty val hints :: E.decls } :=
  EnvWF.consDef hWF hFresh hNodup hTyCl hValCl hValLv hTy hVal

theorem env_wf_cons_thm {E : KEnv} {n : KName} {lp : List KName}
    {ty val : KExpr}
    (hWF : EnvWF E) (hFresh : E.lookup n = none) (hNodup : lp.Nodup)
    (hTyCl : ty.isClosed = true) (hValCl : val.isClosed = true)
    (hValLv : val.levelsIn lp = true)
    (hTy : WellTyped E [] ty (.sort .zero)) (hVal : WellTyped E [] val ty) :
    EnvWF { E with decls := .thmDecl n lp ty val :: E.decls } :=
  EnvWF.consThm hWF hFresh hNodup hTyCl hValCl hValLv hTy hVal

theorem env_wf_cons_opaque {E : KEnv} {n : KName} {lp : List KName}
    {ty val : KExpr} {u : KLevel}
    (hWF : EnvWF E) (hFresh : E.lookup n = none) (hNodup : lp.Nodup)
    (hTyCl : ty.isClosed = true) (hValCl : val.isClosed = true)
    (hValLv : val.levelsIn lp = true)
    (hTy : WellTyped E [] ty (.sort u)) (hVal : WellTyped E [] val ty) :
    EnvWF { E with decls := .opaqueDecl n lp ty val :: E.decls } :=
  EnvWF.consOpaque hWF hFresh hNodup hTyCl hValCl hValLv hTy hVal

end LambKernel.Calculus
