import LambKernelV2.CertKernel

/-!
# Verified `LAMBCERT2` Proof Checker Kernel (`CIC + Ind + Quot + Proj`)

Extends `LambKernelV2.Cert` (`CLevel`, `CExpr`, `levLeq`, `levEq`, `isZeroP`, `isPosP`,
`liftAt`, `substAt`, `loose`, `allParamsIn`, `instLevels`, `noDupNat`, `levEqList`, `CCtx`)
with single-inductive declarations (`D IN`), quotient axioms (`D QT`), projections (`ST PJ`),
iota reduction (`EQ IO`), quotient reduction (`EQ QR`), and projection reduction (`EQ PRJ`).

Soundness proofs live in `LambKernelV2.CertCIQProofs`.
Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.CertCIQ

open LambKernelV2.Cert

def exprHasPrim : CExpr → Bool
  | .litNat _ | .litStr _ => true
  | .app f a => exprHasPrim f || exprHasPrim a
  | .lam t b | .pi t b => exprHasPrim t || exprHasPrim b
  | .letE t v b => exprHasPrim t || exprHasPrim v || exprHasPrim b
  | .proj _ _ s => exprHasPrim s
  | _ => false

def exprNoPrim (e : CExpr) : Bool := !exprHasPrim e

def exprHasConst (nm : Nat) : CExpr → Bool
  | .const c _ => c == nm
  | .app f a => exprHasConst nm f || exprHasConst nm a
  | .lam t b | .pi t b => exprHasConst nm t || exprHasConst nm b
  | .letE t v b => exprHasConst nm t || exprHasConst nm v || exprHasConst nm b
  | .proj _ _ s => exprHasConst nm s
  | _ => false

def levLeqClosed (a b : CLevel) : Bool :=
  levLeq (a.size + b.size + 12) [] a b

def mkApps (f : CExpr) : List CExpr → CExpr
  | [] => f
  | a :: as => mkApps (.app f a) as

def getAppFnArgsAcc (e : CExpr) (acc : List CExpr) : CExpr × List CExpr :=
  match e with
  | .app f a => getAppFnArgsAcc f (a :: acc)
  | _ => (e, acc)

def getAppFnArgs (e : CExpr) : CExpr × List CExpr := getAppFnArgsAcc e []

def stripPis : Nat → CExpr → Option (List CExpr × CExpr)
  | 0, e => some ([], e)
  | n + 1, .pi d b => (stripPis n b).map fun (ds, r) => (d :: ds, r)
  | _, _ => none

def stripAllPis : CExpr → List CExpr × CExpr
  | .pi d b => let (ds, r) := stripAllPis b; (d :: ds, r)
  | e => ([], e)

def mkPis : List CExpr → CExpr → CExpr
  | [], r => r
  | d :: ds, r => .pi d (mkPis ds r)

def mkLams : List CExpr → CExpr → CExpr
  | [], r => r
  | d :: ds, r => .lam d (mkLams ds r)

def paramVarsAt (n offset : Nat) : List CExpr :=
  (List.range n).map fun k => .bvar (offset + (n - 1 - k))

def substListFrom (e : CExpr) (offset : Nat) : List CExpr → CExpr
  | [] => e
  | v :: vs => substListFrom (e.substAt (offset + vs.length) v) offset vs

def ctxPrefix : List CExpr → CCtx → CCtx
  | [], Γ => Γ
  | d :: ds, Γ => ctxPrefix ds ((d, none) :: Γ)

inductive CIQMode where
  | standardOnly
  | standardCiq
  | allowPrim
  deriving DecidableEq, Repr, Inhabited

def CIQMode.allowPrimBool : CIQMode → Bool
  | .allowPrim => true
  | _ => false

structure RecFieldInfo where
  tele : List CExpr
  idxArgs : List CExpr
  deriving DecidableEq, Repr, Inhabited

structure CtorMeta where
  nm : Nat
  ty : CExpr
  numFields : Nat
  fields : List CExpr
  idxArgs : List CExpr
  fieldSorts : List CLevel
  recInfo : List (Option RecFieldInfo)
  deriving DecidableEq, Repr, Inhabited

structure IndMeta where
  indNm : Nat
  lps : List Nat
  ty : CExpr
  numParams : Nat
  numIndices : Nat
  paramTys : List CExpr
  indexTys : List CExpr
  indLevel : CLevel
  ctors : List CtorMeta
  isRec : Bool
  recNm : Nat
  recTy : CExpr
  elimLvCount : Nat
  elimLvNm : Nat
  deriving DecidableEq, Repr, Inhabited

def IndMeta.recLps (im : IndMeta) : List Nat :=
  if im.elimLvCount = 1 then im.elimLvNm :: im.lps else im.lps

def IndMeta.elimLevel (im : IndMeta) : CLevel :=
  if im.elimLvCount = 1 then .param im.elimLvNm else .zero

structure QuotMeta where
  quotNm : Nat
  mkNm : Nat
  liftNm : Nat
  indNm : Nat
  eqNm : Nat
  deriving DecidableEq, Repr, Inhabited

inductive DeclEntry where
  | base (d : EnvDecl)
  | ind (im : IndMeta)
  | ctor (indNm ci : Nat) (d : EnvDecl)
  | recursor (indNm : Nat) (d : EnvDecl)
  deriving DecidableEq, Repr, Inhabited

def DeclEntry.toEnvDecl : DeclEntry → EnvDecl
  | .base d => d
  | .ind im => ⟨im.lps, im.ty, none, false, false⟩
  | .ctor _ _ d => d
  | .recursor _ d => d

structure CIQEnv where
  decls : Nat → Option DeclEntry
  quot : Option QuotMeta

def CIQEnv.envDecl (env : CIQEnv) (nm : Nat) : Option EnvDecl :=
  (env.decls nm).map DeclEntry.toEnvDecl

def CIQEnv.extend (env : CIQEnv) (nm : Nat) (e : DeclEntry) : CIQEnv :=
  { env with decls := fun k => if k = nm then some e else env.decls k }

def stripIndTy (ty : CExpr) (n m : Nat) : Option (List CExpr × List CExpr × CLevel) :=
  match stripPis n ty with
  | some (paramTys, rest) =>
    match stripPis m rest with
    | some (indexTys, .sort u) => some (paramTys, indexTys, u)
    | _ => none
  | none => none

def checkFieldPos (indNm : Nat) (lps : List Nat) (n m j : Nat) (A : CExpr) :
    Option (Option RecFieldInfo) :=
  if !exprHasConst indNm A then some none
  else
    let (bs, ret) := stripAllPis A
    if bs.any (exprHasConst indNm) then none
    else
      match getAppFnArgs ret with
      | (.const fn ls, allArgs) =>
        let r := bs.length
        let expectLs := lps.map CLevel.param
        let expectParams := paramVarsAt n (j + r)
        let idxs := allArgs.drop n
        if fn == indNm && ls == expectLs && allArgs.length == n + m &&
            allArgs.take n == expectParams && !idxs.any (exprHasConst indNm)
        then some (some ⟨bs, idxs⟩)
        else none
      | _ => none

def checkFieldsPos (indNm : Nat) (lps : List Nat) (n m j : Nat) :
    List CExpr → Option (List (Option RecFieldInfo))
  | [] => some []
  | A :: rest =>
    match checkFieldPos indNm lps n m j A, checkFieldsPos indNm lps n m (j + 1) rest with
    | some ri, some ris => some (ri :: ris)
    | _, _ => none

def checkFieldsCompat (u : CLevel) : List CLevel → Bool
  | [] => true
  | s :: rest => (isZeroP [] u || levLeqClosed s u) && checkFieldsCompat u rest

def checkSubsingletonFields (numFields : Nat) (idxArgs : List CExpr) (j : Nat) :
    List CLevel → Bool
  | [] => true
  | s :: rest =>
    (isZeroP [] s || idxArgs.contains (.bvar (numFields - 1 - j))) &&
      checkSubsingletonFields numFields idxArgs (j + 1) rest

def canLargeElim (indLevel : CLevel) (ctors : List CtorMeta) : Bool :=
  isPosP [] indLevel ||
    match ctors with
    | [] => true
    | [c] => checkSubsingletonFields c.numFields c.idxArgs 0 c.fieldSorts
    | _ => false

def buildIhBinders (ci f : Nat) :
    Nat → Nat → List CExpr → List (Option RecFieldInfo) → List CExpr × Nat
  | _, ihCnt, [], _ => ([], ihCnt)
  | _, ihCnt, _, [] => ([], ihCnt)
  | j, ihCnt, _ :: fs, none :: ris => buildIhBinders ci f (j + 1) ihCnt fs ris
  | j, ihCnt, _ :: fs, some ⟨bs, recIdxs⟩ :: ris =>
    let r := bs.length
    let liftTele q e := (e.liftAt (1 + ci) (q + j)).liftAt (f - j + ihCnt) q
    let bs' := (List.range r).zipWith (fun q b => liftTele q b) bs
    let recIdxs' := recIdxs.map (liftTele r)
    let mVar := CExpr.bvar (ci + f + ihCnt + r)
    let aVar := CExpr.bvar (f - 1 - j + ihCnt + r)
    let ihRet := mkApps mVar (recIdxs' ++ [mkApps aVar (paramVarsAt r 0)])
    let (rest, total) := buildIhBinders ci f (j + 1) (ihCnt + 1) fs ris
    (mkPis bs' ihRet :: rest, total)

def buildMinorType (im : IndMeta) (ci : Nat) (c : CtorMeta) : CExpr :=
  let n := im.numParams
  let f := c.numFields
  let indLs := im.lps.map CLevel.param
  let fields' := (List.range f).zipWith (fun j A => A.liftAt (1 + ci) j) c.fields
  let (ihs, nr) := buildIhBinders ci f 0 0 c.fields c.recInfo
  let idxArgs' := c.idxArgs.map (fun t => (t.liftAt (1 + ci) f).liftAt nr 0)
  let ctorApp := mkApps (.const c.nm indLs) (paramVarsAt n (1 + ci + f + nr) ++ paramVarsAt f nr)
  let minorRet := mkApps (.bvar (ci + f + nr)) (idxArgs' ++ [ctorApp])
  mkPis (fields' ++ ihs) minorRet

def expectedRecType (im : IndMeta) : CExpr :=
  let n := im.numParams
  let m := im.numIndices
  let C := im.ctors.length
  let indLs := im.lps.map CLevel.param
  let motiveMajor := mkApps (.const im.indNm indLs) (paramVarsAt n m ++ paramVarsAt m 0)
  let motiveTy := mkPis im.indexTys (.pi motiveMajor (.sort im.elimLevel))
  let minors := (List.range C).zipWith (fun ci c => buildMinorType im ci c) im.ctors
  let indexTys' := (List.range m).zipWith (fun k I => I.liftAt (1 + C) k) im.indexTys
  let majorDom := mkApps (.const im.indNm indLs) (paramVarsAt n (1 + C + m) ++ paramVarsAt m 0)
  let finalRet := mkApps (.bvar (C + m + 1)) (paramVarsAt m 1 ++ [.bvar 0])
  mkPis im.paramTys (.pi motiveTy (mkPis minors (mkPis indexTys' (.pi majorDom finalRet))))

def buildIotaIhs (im : IndMeta) (ls indLs : List CLevel)
    (params : List CExpr) (motive : CExpr) (minors : List CExpr) (fields : List CExpr) :
    Nat → List (Option RecFieldInfo) → List CExpr
  | _, [] => []
  | j, none :: ris => buildIotaIhs im ls indLs params motive minors fields (j + 1) ris
  | j, some ⟨bs, recIdxs⟩ :: ris =>
    let r := bs.length
    let vals := params ++ fields.take j
    let bs' := (List.range r).zipWith
      (fun q b => substListFrom (b.instLevels im.lps indLs) q vals) bs
    let rt' := recIdxs.map (fun t => substListFrom (t.instLevels im.lps indLs) r vals)
    let recPrefix := (params ++ [motive] ++ minors).map (·.liftAt r 0)
    let recMajor := mkApps (fields[j]!.liftAt r 0) (paramVarsAt r 0)
    let recCall := mkApps (.const im.recNm ls) (recPrefix ++ rt' ++ [recMajor])
    mkLams bs' recCall :: buildIotaIhs im ls indLs params motive minors fields (j + 1) ris

def findCtorIdx (nm : Nat) : Nat → List CtorMeta → Option (Nat × CtorMeta)
  | _, [] => none
  | ci, c :: cs => if c.nm == nm then some (ci, c) else findCtorIdx nm (ci + 1) cs

def expectedIotaRhs (im : IndMeta) (ls : List CLevel) (args : List CExpr) : Option CExpr :=
  let n := im.numParams
  let m := im.numIndices
  let C := im.ctors.length
  if ls.length != im.elimLvCount + im.lps.length then none
  else if args.length != n + 1 + C + m + 1 then none
  else
    let indLs := ls.drop im.elimLvCount
    let params := args.take n
    let motive := args[n]!
    let minors := (args.drop (n + 1)).take C
    let major := args[n + 1 + C + m]!
    match getAppFnArgs major with
    | (.const ctorNm ctorLs, ctorArgs) =>
      match findCtorIdx ctorNm 0 im.ctors with
      | some (ci, c) =>
        if ctorLs.length == im.lps.length && levEqList ctorLs indLs &&
            ctorArgs.length == n + c.numFields
        then
          let fields := ctorArgs.drop n
          let ihs := buildIotaIhs im ls indLs params motive minors fields 0 c.recInfo
          some (mkApps minors[ci]! (fields ++ ihs))
        else none
      | none => none
    | _ => none

def projFieldTypeBody (indNm : Nat) (s : CExpr) : Nat → Nat → CExpr → Option CExpr
  | 0, _, .pi dom _ => some dom
  | k + 1, j, .pi _ body => projFieldTypeBody indNm s k (j + 1) (body.substAt 0 (.proj indNm j s))
  | _, _, _ => none

def projFieldTypeParams : List CExpr → CExpr → Option CExpr
  | [], e => some e
  | p :: ps, .pi _ body => projFieldTypeParams ps (body.substAt 0 p)
  | _, _ => none

def projFieldType (ctorTy : CExpr) (params : List CExpr) (fld : Nat) (indNm : Nat) (s : CExpr) :
    Option CExpr :=
  (projFieldTypeParams params ctorTy).bind (projFieldTypeBody indNm s fld 0)

def quotTy : CExpr :=
  let u := CLevel.param 0
  .pi (.sort u) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (.sort u))

def quotMkTy (quotNm : Nat) : CExpr :=
  let u := CLevel.param 0
  .pi (.sort u) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
    (.pi (.bvar 1) (mkApps (.const quotNm [u]) [.bvar 2, .bvar 1])))

def quotLiftTy (quotNm eqNm : Nat) : CExpr :=
  let u := CLevel.param 0
  let v := CLevel.param 1
  let eqBody := mkApps (.const eqNm [v]) [.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)]
  let hTy := .pi (.bvar 3) (.pi (.bvar 4) (.pi (mkApps (.bvar 4) [.bvar 1, .bvar 0]) eqBody))
  .pi (.sort u) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
    (.pi (.sort v) (.pi (.pi (.bvar 2) (.bvar 1))
      (.pi hTy (.pi (mkApps (.const quotNm [u]) [.bvar 4, .bvar 3]) (.bvar 3))))))

def quotIndTy (quotNm mkNm : Nat) : CExpr :=
  let u := CLevel.param 0
  let qTy2 := mkApps (.const quotNm [u]) [.bvar 1, .bvar 0]
  let mkApp := mkApps (.const mkNm [u]) [.bvar 3, .bvar 2, .bvar 0]
  let hTy := .pi (.bvar 2) (.app (.bvar 1) mkApp)
  .pi (.sort u) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
    (.pi (.pi qTy2 (.sort .zero))
      (.pi hTy (.pi (mkApps (.const quotNm [u]) [.bvar 3, .bvar 2]) (.app (.bvar 2) (.bvar 0))))))

def isValidEqInd (env : CIQEnv) (eqNm : Nat) : Bool :=
  match env.decls eqNm with
  | some (.ind im) =>
    match im.lps, im.ctors with
    | [p], [refl] =>
      let u := CLevel.param p
      im.numParams == 2 && im.numIndices == 1 && im.elimLvCount == 1 &&
        isZeroP [] im.indLevel &&
        im.ty == .pi (.sort u) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) &&
        refl.numFields == 0 &&
        refl.ty == .pi (.sort u) (.pi (.bvar 0) (mkApps (.const eqNm [u]) [.bvar 1, .bvar 0, .bvar 0]))
    | _, _ => false
  | _ => false

def extendQuotEnv (env : CIQEnv) (q : QuotMeta) : CIQEnv :=
  let e1 := env.extend q.quotNm (.base ⟨[0], quotTy, none, false, false⟩)
  let e2 := e1.extend q.mkNm (.base ⟨[0], quotMkTy q.quotNm, none, false, false⟩)
  let e3 := e2.extend q.liftNm (.base ⟨[0, 1], quotLiftTy q.quotNm q.eqNm, none, false, false⟩)
  let e4 := e3.extend q.indNm (.base ⟨[0], quotIndTy q.quotNm q.mkNm, none, false, false⟩)
  { e4 with quot := some q }

def extendIndCtors (env : CIQEnv) (im : IndMeta) : Nat → List CtorMeta → CIQEnv
  | _, [] => env
  | ci, c :: cs =>
    extendIndCtors (env.extend c.nm (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩))
      im (ci + 1) cs

def extendIndEnv (env : CIQEnv) (im : IndMeta) : CIQEnv :=
  let e1 := env.extend im.indNm (.ind im)
  let e2 := extendIndCtors e1 im 0 im.ctors
  e2.extend im.recNm (.recursor im.indNm ⟨im.recLps, im.recTy, none, false, false⟩)

mutual
  inductive HasTypeCIQ (env : CIQEnv) : CCtx → CExpr → CExpr → Prop where
    | var {Γ i ty ov} : Γ[i]? = some (ty, ov) → HasTypeCIQ env Γ (.bvar i) (ty.liftAt (i + 1) 0)
    | sort {Γ l} : HasTypeCIQ env Γ (.sort l) (.sort (.succ l))
    | const {Γ nm d ls} :
        env.envDecl nm = some d → d.lps.length = ls.length →
        HasTypeCIQ env Γ (.const nm ls) (d.ty.instLevels d.lps ls)
    | app {Γ f a A A' B} :
        HasTypeCIQ env Γ f (.pi A B) → HasTypeCIQ env Γ a A' → DefEqCIQ env Γ A' A →
        HasTypeCIQ env Γ (.app f a) (B.substAt 0 a)
    | lam {Γ A l b B} :
        HasTypeCIQ env Γ A (.sort l) → HasTypeCIQ env ((A, none) :: Γ) b B →
        HasTypeCIQ env Γ (.lam A b) (.pi A B)
    | pi {Γ A B l1 l2} :
        HasTypeCIQ env Γ A (.sort l1) → HasTypeCIQ env ((A, none) :: Γ) B (.sort l2) →
        HasTypeCIQ env Γ (.pi A B) (.sort (.imax l1 l2))
    | letE {Γ A l v T' b B} :
        HasTypeCIQ env Γ A (.sort l) → HasTypeCIQ env Γ v T' → DefEqCIQ env Γ T' A →
        HasTypeCIQ env ((A, some v) :: Γ) b B →
        HasTypeCIQ env Γ (.letE A v b) (B.substAt 0 v)
    | projPos {Γ indNm im ctor fld s T ls params fieldTy} :
        env.decls indNm = some (.ind im) →
        im.ctors = [ctor] → im.isRec = false → im.numIndices = 0 →
        fld < ctor.numFields → ls.length = im.lps.length → params.length = im.numParams →
        HasTypeCIQ env Γ s T → DefEqCIQ env Γ T (mkApps (.const indNm ls) params) →
        projFieldType (ctor.ty.instLevels im.lps ls) params fld indNm s = some fieldTy →
        (∀ ρ, (im.indLevel.inst im.lps ls).eval ρ ≥ 1) →
        HasTypeCIQ env Γ (.proj indNm fld s) fieldTy
    | projProp {Γ indNm im ctor fld s T ls params fieldTy fs} :
        env.decls indNm = some (.ind im) →
        im.ctors = [ctor] → im.isRec = false → im.numIndices = 0 →
        fld < ctor.numFields → ls.length = im.lps.length → params.length = im.numParams →
        HasTypeCIQ env Γ s T → DefEqCIQ env Γ T (mkApps (.const indNm ls) params) →
        projFieldType (ctor.ty.instLevels im.lps ls) params fld indNm s = some fieldTy →
        HasTypeCIQ env Γ fieldTy (.sort fs) → (∀ ρ, fs.eval ρ = 0) →
        HasTypeCIQ env Γ (.proj indNm fld s) fieldTy
    | conv {Γ e T T'} : HasTypeCIQ env Γ e T → DefEqCIQ env Γ T T' → HasTypeCIQ env Γ e T'

  inductive DefEqCIQ (env : CIQEnv) : CCtx → CExpr → CExpr → Prop where
    | refl {Γ e} : DefEqCIQ env Γ e e
    | symm {Γ a b} : DefEqCIQ env Γ a b → DefEqCIQ env Γ b a
    | trans {Γ a b c} : DefEqCIQ env Γ a b → DefEqCIQ env Γ b c → DefEqCIQ env Γ a c
    | sortEq {Γ l1 l2} : (∀ ρ, l1.eval ρ = l2.eval ρ) → DefEqCIQ env Γ (.sort l1) (.sort l2)
    | constEq {Γ nm d ls1 ls2} :
        env.envDecl nm = some d → d.lps.length = ls1.length → LevEqAll ls1 ls2 →
        DefEqCIQ env Γ (.const nm ls1) (.const nm ls2)
    | beta {Γ d b a} : DefEqCIQ env Γ (.app (.lam d b) a) (b.substAt 0 a)
    | zeta {Γ t v b} : DefEqCIQ env Γ (.letE t v b) (b.substAt 0 v)
    | deltaLocal {Γ i ty v} :
        Γ[i]? = some (ty, some v) → DefEqCIQ env Γ (.bvar i) (v.liftAt (i + 1) 0)
    | deltaConst {Γ nm d v ls} :
        env.envDecl nm = some d → d.safe = true → d.isPrim = false → d.val = some v →
        d.lps.length = ls.length → DefEqCIQ env Γ (.const nm ls) (v.instLevels d.lps ls)
    | iota {Γ recNm indNm im d ls args rhs} :
        env.decls recNm = some (.recursor indNm d) →
        env.decls indNm = some (.ind im) →
        im.recNm = recNm →
        expectedIotaRhs im ls args = some rhs →
        DefEqCIQ env Γ (mkApps (.const recNm ls) args) rhs
    | quotRed {Γ q lu lv α rel β f h a} :
        env.quot = some q →
        DefEqCIQ env Γ
          (mkApps (.const q.liftNm [lu, lv])
            [α, rel, β, f, h, mkApps (.const q.mkNm [lu]) [α, rel, a]])
          (.app f a)
    | projRed {Γ indNm im ctor fld ctorNm ls args rhs} :
        env.decls indNm = some (.ind im) →
        im.ctors = [ctor] → im.isRec = false → im.numIndices = 0 →
        ctor.nm = ctorNm → fld < ctor.numFields →
        ls.length = im.lps.length → args.length = im.numParams + ctor.numFields →
        ((∀ ρ, (im.indLevel.inst im.lps ls).eval ρ ≥ 1) ∨
          (∃ fs, ctor.fieldSorts[fld]? = some fs ∧ ∀ ρ, (fs.inst im.lps ls).eval ρ = 0)) →
        args[im.numParams + fld]? = some rhs →
        DefEqCIQ env Γ (.proj indNm fld (mkApps (.const ctorNm ls) args)) rhs
    | etaLeft {Γ fn dom b} :
        DefEqCIQ env ((dom, none) :: Γ) (.app (fn.liftAt 1 0) (.bvar 0)) b →
        DefEqCIQ env Γ fn (.lam dom b)
    | etaRight {Γ dom b fn} :
        DefEqCIQ env ((dom, none) :: Γ) b (.app (fn.liftAt 1 0) (.bvar 0)) →
        DefEqCIQ env Γ (.lam dom b) fn
    | congApp {Γ f1 f2 a1 a2} :
        DefEqCIQ env Γ f1 f2 → DefEqCIQ env Γ a1 a2 → DefEqCIQ env Γ (.app f1 a1) (.app f2 a2)
    | congLam {Γ d1 d2 b1 b2} :
        DefEqCIQ env Γ d1 d2 → DefEqCIQ env ((d1, none) :: Γ) b1 b2 →
        DefEqCIQ env Γ (.lam d1 b1) (.lam d2 b2)
    | congPi {Γ d1 d2 c1 c2} :
        DefEqCIQ env Γ d1 d2 → DefEqCIQ env ((d1, none) :: Γ) c1 c2 →
        DefEqCIQ env Γ (.pi d1 c1) (.pi d2 c2)
    | congLet {Γ t1 t2 v1 v2 b1 b2} :
        DefEqCIQ env Γ t1 t2 → DefEqCIQ env Γ v1 v2 →
        DefEqCIQ env ((t1, some v1) :: Γ) b1 b2 →
        DefEqCIQ env Γ (.letE t1 v1 b1) (.letE t2 v2 b2)
    | proofIrrel {Γ t1 t2 P1 P2 l} :
        HasTypeCIQ env Γ t1 P1 → HasTypeCIQ env Γ t2 P2 → DefEqCIQ env Γ P1 P2 →
        HasTypeCIQ env Γ P1 (.sort l) → (∀ ρ, l.eval ρ = 0) → DefEqCIQ env Γ t1 t2
end

def FieldSortsValid (env : CIQEnv) (indNm : Nat) (u : CLevel) (n : Nat) :
    CCtx → List CExpr → List CLevel → Prop
  | _, [], [] => True
  | Γ, A :: As, s :: Ss =>
    HasTypeCIQ env Γ A (.sort s) ∧
    (isZeroP [] u = true ∨ ∀ ρ, s.eval ρ ≤ u.eval ρ) ∧
    FieldSortsValid env indNm u n ((A, none) :: Γ) As Ss
  | _, _, _ => False

def ValidCtorSpec (env : CIQEnv) (im : IndMeta) (c : CtorMeta) : Prop :=
  exprNoPrim c.ty = true ∧ c.ty.loose = 0 ∧ c.ty.allParamsIn im.lps = true ∧
  (∃ s, HasTypeCIQ env [] c.ty (.sort s)) ∧
  stripPis (im.numParams + c.numFields) c.ty =
    some (im.paramTys ++ c.fields,
      mkApps (.const im.indNm (im.lps.map .param))
        (paramVarsAt im.numParams c.numFields ++ c.idxArgs)) ∧
  c.idxArgs.length = im.numIndices ∧
  c.idxArgs.any (exprHasConst im.indNm) = false ∧
  checkFieldsPos im.indNm im.lps im.numParams im.numIndices 0 c.fields = some c.recInfo ∧
  c.fieldSorts.length = c.numFields ∧
  FieldSortsValid env im.indNm im.indLevel im.numParams (ctxPrefix im.paramTys []) c.fields c.fieldSorts

def ValidIndSpec (env : CIQEnv) (im : IndMeta) : Prop :=
  let envI := env.extend im.indNm (.base ⟨im.lps, im.ty, none, false, false⟩)
  im.lps.Nodup ∧
  (im.indNm :: im.recNm :: im.ctors.map (·.nm)).Nodup ∧
  env.decls im.indNm = none ∧ env.decls im.recNm = none ∧
  (∀ c ∈ im.ctors, env.decls c.nm = none) ∧
  exprNoPrim im.ty = true ∧ im.ty.loose = 0 ∧ im.ty.allParamsIn im.lps = true ∧
  exprHasConst im.indNm im.ty = false ∧
  (∃ s, HasTypeCIQ env [] im.ty (.sort s)) ∧
  stripIndTy im.ty im.numParams im.numIndices = some (im.paramTys, im.indexTys, im.indLevel) ∧
  (∀ c ∈ im.ctors, ValidCtorSpec envI im c) ∧
  im.isRec = im.ctors.any (fun c => c.recInfo.any Option.isSome) ∧
  (if im.elimLvCount = 1 then canLargeElim im.indLevel im.ctors = true ∧ im.elimLvNm ∉ im.lps
   else im.elimLvCount = 0 ∧ im.elimLvNm = 0) ∧
  im.recTy = expectedRecType im ∧
  exprNoPrim im.recTy = true ∧ im.recTy.loose = 0 ∧ im.recTy.allParamsIn im.recLps = true

def ValidQuotSpec (env : CIQEnv) (q : QuotMeta) : Prop :=
  env.quot = none ∧
  isValidEqInd env q.eqNm = true ∧
  [q.quotNm, q.mkNm, q.liftNm, q.indNm].Nodup ∧
  env.decls q.quotNm = none ∧ env.decls q.mkNm = none ∧
  env.decls q.liftNm = none ∧ env.decls q.indNm = none

def ValidPureDeclCIQ (env : CIQEnv) (d : EnvDecl) : Prop :=
  d.isPrim = false ∧ d.lps.Nodup ∧ exprNoPrim d.ty = true ∧ d.ty.loose = 0 ∧
  d.ty.allParamsIn d.lps = true ∧ (∃ l, HasTypeCIQ env [] d.ty (.sort l)) ∧
  (∀ v, d.val = some v → exprNoPrim v = true ∧ v.loose = 0 ∧
    v.allParamsIn d.lps = true ∧ HasTypeCIQ env [] v d.ty)

def ValidPureNoProjDecl (env : CIQEnv) (d : EnvDecl) : Prop :=
  d.isPrim = false ∧ d.lps.Nodup ∧ d.ty.isPure = true ∧ d.ty.loose = 0 ∧
  d.ty.allParamsIn d.lps = true ∧ (∃ l, HasTypeCIQ env [] d.ty (.sort l)) ∧
  (∀ v, d.val = some v → v.isPure = true ∧ v.loose = 0 ∧
    v.allParamsIn d.lps = true ∧ HasTypeCIQ env [] v d.ty)

inductive StepRec2 where
  | bv (i ty : Nat) | so (l : Nat) | cn (nm : Nat) (ls : List Nat)
  | ap (fs as ae : Nat) | lm (de ds bs : Nat) | pi (de ds cs : Nat)
  | lt (te ve ts vs veq bs : Nat) | cv (inS eqId : Nat)
  | pj (indNm fld structS structTyEq fieldSortS : Nat)
  | pr (k e ty : Nat)
  deriving Repr

inductive EqRec2 where
  | rf (e : Nat) | sy (eq : Nat) | tr (e1 e2 : Nat) | sl (l1 l2 : Nat)
  | cl (nm : Nat) (ls1 ls2 : List Nat) | bt (d b a : Nat) | zt (t v b : Nat)
  | dl (i : Nat) | dc (nm : Nat) (ls : List Nat) | el (fn dom beq : Nat)
  | er (d b fn beq : Nat) | ca (fe ae : Nat) | clm (de be : Nat)
  | cpi (de ce : Nat) | clt (te ve be : Nat) | pf (d1 d2 teq s0 : Nat)
  | io (recNm : Nat) (ls args : List Nat)
  | qr (liftNm lu lv alpha rel beta f h aVal : Nat)
  | prj (indNm fld ctorNm : Nat) (ls args : List Nat)
  | pr (k lhs rhs : Nat)
  deriving Repr

structure CtorDeclRec where
  nm : Nat
  ty : Nat
  tyS : Nat
  numFields : Nat
  deriving Repr

inductive DeclRec2 where
  | ax (nm ty tys : Nat) (lps : List Nat)
  | df (nm ty val tys vals veq : Nat) (safe : Bool) (lps : List Nat)
  | th (nm ty val tys vals veq : Nat) (lps : List Nat)
  | op (nm ty val tys vals veq : Nat) (lps : List Nat)
  | ind (indNm ty tyS numParams numIndices : Nat) (isUnsafe : Bool)
        (lps : List Nat) (ctors : List CtorDeclRec)
        (recNm recTy elimLvCount elimLvNm : Nat)
  | qt (quotNm mkNm liftNm indNm eqNm : Nat)
  | pr (k nm ty : Nat) (lps : List Nat)
  deriving Repr

structure CertHeader2 where
  irSha : String
  compatLean4 : Bool
  nNames : Nat
  nLevels : Nat
  nExprs : Nat
  nDecls : Nat
  nSteps : Nat
  nEqs : Nat
  nPrim : Nat
  nCiq : Nat
  deriving Repr

structure Cert2 where
  header : CertHeader2
  nmCount : Nat
  lv : Array CLevel
  ex : Array CExpr
  hasProjExpr : Bool
  hasPrimExpr : Bool
  steps : Array StepRec2
  eqs : Array EqRec2
  decls : Array DeclRec2
  endLines : Nat
  totalLines : Nat
  deriving Repr

structure CertStats2 where
  pureDecls : Nat := 0
  ciqDecls : Nat := 0
  ciqSteps : Nat := 0
  ciqEqs : Nat := 0
  primDecls : Nat := 0
  primSteps : Nat := 0
  primEqs : Nat := 0
  usedAxioms : List Nat := []
  deriving Repr

inductive ValidEnvCIQ : CIQEnv → List DeclRec2 → Prop where
  | nil {env} : ValidEnvCIQ env []
  | base {env nm d r rs} :
      env.decls nm = none → ValidPureDeclCIQ env d →
      ValidEnvCIQ (env.extend nm (.base d)) rs →
      ValidEnvCIQ env (r :: rs)
  | ind {env im r rs} :
      ValidIndSpec env im →
      ValidEnvCIQ (extendIndEnv env im) rs →
      ValidEnvCIQ env (r :: rs)
  | qt {env q r rs} :
      ValidQuotSpec env q →
      ValidEnvCIQ (extendQuotEnv env q) rs →
      ValidEnvCIQ env (r :: rs)

inductive ValidPureOnlyEnv : CIQEnv → List DeclRec2 → Prop where
  | nil {env} : ValidPureOnlyEnv env []
  | cons {env nm d r rs} :
      env.decls nm = none → ValidPureNoProjDecl env d →
      ValidPureOnlyEnv (env.extend nm (.base d)) rs →
      ValidPureOnlyEnv env (r :: rs)

def getEx2 (ap noProj : Bool) (c : Cert2) (lps : List Nat) (i : Nat) : Option CExpr :=
  c.ex[i]?.bind fun e =>
    let ok := if ap then true else if noProj then e.isPure else exprNoPrim e
    if ok && e.allParamsIn lps then some e else none

def getLv2 (c : Cert2) (lps : List Nat) (i : Nat) : Option CLevel :=
  c.lv[i]?.bind fun l => if l.allParamsIn lps then some l else none

def getLvs2 (c : Cert2) (lps : List Nat) : List Nat → Option (List CLevel)
  | [] => some []
  | i :: is => match getLv2 c lps i, getLvs2 c lps is with
    | some l, some rest => some (l :: rest)
    | _, _ => none

def getExs2 (ap noProj : Bool) (c : Cert2) (lps : List Nat) : List Nat → Option (List CExpr)
  | [] => some []
  | i :: is => match getEx2 ap noProj c lps i, getExs2 ap noProj c lps is with
    | some e, some rest => some (e :: rest)
    | _, _ => none

abbrev MemoEntry := Nat × CCtx × CExpr × CExpr

structure Memo2 where
  st : Array (Option MemoEntry)
  eq : Array (Option MemoEntry)
  gen : Nat

def Memo2.putSt (m : Memo2) (sid : Nat) (Γ : CCtx) (e T : CExpr) : Memo2 :=
  { m with st := m.st.setIfInBounds sid (some (m.gen, Γ, e, T)) }

def Memo2.putEq (m : Memo2) (eid : Nat) (Γ : CCtx) (a b : CExpr) : Memo2 :=
  { m with eq := m.eq.setIfInBounds eid (some (m.gen, Γ, a, b)) }

def Memo2.nextGen (m : Memo2) : Memo2 := { m with gen := m.gen + 1 }

abbrev StepFn := CCtx → Nat → Memo2 → Option (CExpr × CExpr × Memo2)

def checkStepRec2 (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat)
    (stGo eqGo : StepFn) (Γ : CCtx) (sid : Nat) (m : Memo2) (r : StepRec2) :
    Option (CExpr × CExpr × Memo2) :=
  match r with
  | .bv i ti => match getEx2 ap noProj c lps ti, Γ[i]? with
    | some ty, some (u, _) => if u.liftAt (i + 1) 0 = ty then some (.bvar i, ty, m) else none
    | _, _ => none
  | .so li => (getLv2 c lps li).map fun l => (.sort l, .sort (.succ l), m)
  | .cn nm lsi => match env.envDecl nm, getLvs2 c lps lsi with
    | some d, some ls =>
      if d.lps.length = ls.length then some (.const nm ls, d.ty.instLevels d.lps ls, m) else none
    | _, _ => none
  | .ap fs as ae =>
    if fs < sid && as < sid then
      match stGo Γ fs m with
      | some (fn, .pi A B, m1) => match stGo Γ as m1 with
        | some (a, A', m2) => match eqGo Γ ae m2 with
          | some (q1, q2, m3) =>
            if A' = q1 && q2 = A then some (.app fn a, B.substAt 0 a, m3) else none
          | none => none
        | none => none
      | _ => none
    else none
  | .lm di ds bs =>
    if ds < sid && bs < sid then
      match getEx2 ap noProj c lps di, stGo Γ ds m with
      | some de, some (d1, .sort _, m1) =>
        if de = d1 then (stGo ((de, none) :: Γ) bs m1).map fun (b, B, m2) => (.lam de b, .pi de B, m2)
        else none
      | _, _ => none
    else none
  | .pi di ds cs =>
    if ds < sid && cs < sid then
      match getEx2 ap noProj c lps di, stGo Γ ds m with
      | some de, some (d1, .sort l1, m1) =>
        if de = d1 then match stGo ((de, none) :: Γ) cs m1 with
          | some (ce, .sort l2, m2) => some (.pi de ce, .sort (.imax l1 l2), m2)
          | _ => none
        else none
      | _, _ => none
    else none
  | .lt ti vi ts vs veq bs =>
    if ts < sid && vs < sid && bs < sid then
      match getEx2 ap noProj c lps ti, getEx2 ap noProj c lps vi, stGo Γ ts m with
      | some te, some ve, some (t1, .sort _, m1) => match stGo Γ vs m1 with
        | some (v1, T', m2) => match eqGo Γ veq m2 with
          | some (q1, q2, m3) =>
            if te = t1 && ve = v1 && T' = q1 && q2 = te then
              (stGo ((te, some ve) :: Γ) bs m3).map fun (b, B, m4) => (.letE te ve b, B.substAt 0 ve, m4)
            else none
          | none => none
        | none => none
      | _, _, _ => none
    else none
  | .cv inS eqId =>
    if inS < sid then
      match stGo Γ inS m with
      | some (e, T, m1) => match eqGo Γ eqId m1 with
        | some (q1, q2, m2) => if T = q1 then some (e, q2, m2) else none
        | none => none
      | none => none
    else none
  | .pj indNm fld structS structTyEq fieldSortS =>
    if noProj || !(structS < sid) then none
    else match env.decls indNm with
    | some (.ind im) =>
      match im.ctors with
      | [ctor] =>
        if !im.isRec && im.numIndices = 0 && fld < ctor.numFields then
          match stGo Γ structS m with
          | some (s, T, m1) => match eqGo Γ structTyEq m1 with
            | some (q1, q2, m2) =>
              if T = q1 then
                match getAppFnArgs q2 with
                | (.const cNm ls, params) =>
                  if cNm = indNm && ls.length = im.lps.length && params.length = im.numParams then
                    match projFieldType (ctor.ty.instLevels im.lps ls) params fld indNm s with
                    | some fieldTy =>
                      if isPosP [] (im.indLevel.inst im.lps ls) then
                        some (.proj indNm fld s, fieldTy, m2)
                      else if fieldSortS < sid then
                        match stGo Γ fieldSortS m2 with
                        | some (ft1, .sort fs, m3) =>
                          if ft1 = fieldTy && isZeroP [] fs then
                            some (.proj indNm fld s, fieldTy, m3)
                          else none
                        | _ => none
                      else none
                    | none => none
                  else none
                | _ => none
              else none
            | none => none
          | none => none
        else none
      | _ => none
    | _ => none
  | .pr _ ei ti =>
    if ap then match getEx2 true false c lps ei, getEx2 true false c lps ti with
      | some e, some t => some (e, t, m) | _, _ => none
    else none

def checkEqRec2A (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat)
    (eqGo : StepFn) (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec2) :
    Option (CExpr × CExpr × Memo2) :=
  match r with
  | .rf ei => (getEx2 ap noProj c lps ei).map fun e => (e, e, m)
  | .sy q => if q < eid then (eqGo Γ q m).map fun (a, b, m1) => (b, a, m1) else none
  | .tr q1 q2 => if q1 < eid && q2 < eid then
      match eqGo Γ q1 m with
      | some (a, b1, m1) => match eqGo Γ q2 m1 with
        | some (b2, d, m2) => if b1 = b2 then some (a, d, m2) else none
        | none => none
      | none => none else none
  | .sl i1 i2 => match getLv2 c lps i1, getLv2 c lps i2 with
    | some l1, some l2 => if levEq l1 l2 then some (.sort l1, .sort l2, m) else none
    | _, _ => none
  | .cl nm is1 is2 => match env.envDecl nm, getLvs2 c lps is1, getLvs2 c lps is2 with
    | some d, some l1, some l2 =>
      if d.lps.length = l1.length && levEqList l1 l2 then some (.const nm l1, .const nm l2, m) else none
    | _, _, _ => none
  | .bt di bi ai => match getEx2 ap noProj c lps di, getEx2 ap noProj c lps bi, getEx2 ap noProj c lps ai with
    | some d, some b, some a => some (.app (.lam d b) a, b.substAt 0 a, m) | _, _, _ => none
  | .zt ti vi bi => match getEx2 ap noProj c lps ti, getEx2 ap noProj c lps vi, getEx2 ap noProj c lps bi with
    | some t, some v, some b => some (.letE t v b, b.substAt 0 v, m) | _, _, _ => none
  | .dl i => match Γ[i]? with | some (_, some v) => some (.bvar i, v.liftAt (i + 1) 0, m) | _ => none
  | .dc nm lsi => match env.envDecl nm, getLvs2 c lps lsi with
    | some d, some ls => match d.val with
      | some v => if d.safe && !d.isPrim && d.lps.length = ls.length
          then some (.const nm ls, v.instLevels d.lps ls, m) else none
      | none => none
    | _, _ => none
  | .io recNm lsi argsi =>
    if noProj then none
    else match env.decls recNm, getLvs2 c lps lsi, getExs2 ap false c lps argsi with
    | some (.recursor indNm _), some ls, some args =>
      match env.decls indNm with
      | some (.ind im) =>
        if im.recNm = recNm then
          (expectedIotaRhs im ls args).map fun rhs => (mkApps (.const recNm ls) args, rhs, m)
        else none
      | _ => none
    | _, _, _ => none
  | .qr liftNm lui lvi ai ri bi fi hi avi =>
    if noProj then none
    else match env.quot, getLv2 c lps lui, getLv2 c lps lvi,
        getEx2 ap false c lps ai, getEx2 ap false c lps ri, getEx2 ap false c lps bi,
        getEx2 ap false c lps fi, getEx2 ap false c lps hi, getEx2 ap false c lps avi with
    | some q, some lu, some lv, some α, some rel, some β, some f, some h, some av =>
      if q.liftNm = liftNm then
        some (mkApps (.const q.liftNm [lu, lv])
          [α, rel, β, f, h, mkApps (.const q.mkNm [lu]) [α, rel, av]], .app f av, m)
      else none
    | _, _, _, _, _, _, _, _, _ => none
  | .prj indNm fld ctorNm lsi argsi =>
    if noProj then none
    else match env.decls indNm, getLvs2 c lps lsi, getExs2 ap false c lps argsi with
    | some (.ind im), some ls, some args =>
      match im.ctors with
      | [ctor] =>
        if !im.isRec && im.numIndices = 0 && ctor.nm = ctorNm && fld < ctor.numFields &&
            ls.length = im.lps.length && args.length = im.numParams + ctor.numFields &&
            (isPosP [] (im.indLevel.inst im.lps ls) ||
              match ctor.fieldSorts[fld]? with
              | some fs => isZeroP [] (fs.inst im.lps ls)
              | none => false) then
          match args[im.numParams + fld]? with
          | some rhs => some (.proj indNm fld (mkApps (.const ctorNm ls) args), rhs, m)
          | none => none
        else none
      | _ => none
    | _, _, _ => none
  | _ => none

def checkEqRec2B (ap noProj : Bool) (c : Cert2) (lps : List Nat)
    (stGo eqGo : StepFn) (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec2) :
    Option (CExpr × CExpr × Memo2) :=
  match r with
  | .el fi di beq => if beq < eid then
      match getEx2 ap noProj c lps fi, getEx2 ap noProj c lps di with
      | some fn, some dom => match eqGo ((dom, none) :: Γ) beq m with
        | some (l, r, m1) => if l = .app (fn.liftAt 1 0) (.bvar 0) then some (fn, .lam dom r, m1) else none
        | none => none
      | _, _ => none else none
  | .er di bi fi beq => if beq < eid then
      match getEx2 ap noProj c lps di, getEx2 ap noProj c lps bi, getEx2 ap noProj c lps fi with
      | some dom, some b, some fn => match eqGo ((dom, none) :: Γ) beq m with
        | some (l, r, m1) => if l = b && r = .app (fn.liftAt 1 0) (.bvar 0) then some (.lam dom b, fn, m1) else none
        | none => none
      | _, _, _ => none else none
  | .ca fe ae => if fe < eid && ae < eid then
      match eqGo Γ fe m with
      | some (f1, f2, m1) => match eqGo Γ ae m1 with
        | some (a1, a2, m2) => some (.app f1 a1, .app f2 a2, m2) | none => none
      | none => none else none
  | .clm de be => if de < eid && be < eid then
      match eqGo Γ de m with
      | some (d1, d2, m1) =>
        (eqGo ((d1, none) :: Γ) be m1).map fun (b1, b2, m2) => (.lam d1 b1, .lam d2 b2, m2)
      | none => none else none
  | .cpi de ce => if de < eid && ce < eid then
      match eqGo Γ de m with
      | some (d1, d2, m1) =>
        (eqGo ((d1, none) :: Γ) ce m1).map fun (c1, c2, m2) => (.pi d1 c1, .pi d2 c2, m2)
      | none => none else none
  | .clt te ve be => if te < eid && ve < eid && be < eid then
      match eqGo Γ te m with
      | some (t1, t2, m1) => match eqGo Γ ve m1 with
        | some (v1, v2, m2) =>
          (eqGo ((t1, some v1) :: Γ) be m2).map fun (b1, b2, m3) => (.letE t1 v1 b1, .letE t2 v2 b2, m3)
        | none => none
      | none => none else none
  | .pf d1 d2 teq s0 => if teq < eid then
      match stGo Γ d1 m with
      | some (t1, P1, m1) => match stGo Γ d2 m1 with
        | some (t2, P2, m2) => match eqGo Γ teq m2 with
          | some (q1, q2, m3) => match stGo Γ s0 m3 with
            | some (p0, .sort l, m4) =>
              if P1 = q1 && P2 = q2 && P1 = p0 && levEq l .zero then some (t1, t2, m4) else none
            | _ => none
          | none => none
        | none => none
      | none => none else none
  | .pr _ li ri => if ap then match getEx2 true false c lps li, getEx2 true false c lps ri with
      | some l, some r => some (l, r, m) | _, _ => none else none
  | _ => none

mutual
  def checkStep2 (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat) :
      Nat → CCtx → Nat → Memo2 → Option (CExpr × CExpr × Memo2)
    | 0, _, _, _ => none
    | f + 1, Γ, sid, m =>
      match m.st[sid]?.join with
      | some (g, Γ', e, T) =>
        if g = m.gen && Γ' = Γ then some (e, T, m)
        else match c.steps[sid]? with
          | some r => (checkStepRec2 ap noProj c env lps
              (checkStep2 ap noProj c env lps f) (checkEq2 ap noProj c env lps f) Γ sid m r).map
              fun (e', T', m') => (e', T', m'.putSt sid Γ e' T')
          | none => none
      | none => match c.steps[sid]? with
        | some r => (checkStepRec2 ap noProj c env lps
            (checkStep2 ap noProj c env lps f) (checkEq2 ap noProj c env lps f) Γ sid m r).map
            fun (e', T', m') => (e', T', m'.putSt sid Γ e' T')
        | none => none

  def checkEq2 (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (lps : List Nat) :
      Nat → CCtx → Nat → Memo2 → Option (CExpr × CExpr × Memo2)
    | 0, _, _, _ => none
    | f + 1, Γ, eid, m =>
      match m.eq[eid]?.join with
      | some (g, Γ', a, b) =>
        if g = m.gen && Γ' = Γ then some (a, b, m)
        else match c.eqs[eid]? with
          | some r =>
            let res := match r with
              | .rf _ | .sy _ | .tr .. | .sl .. | .cl .. | .bt .. | .zt .. | .dl _
              | .dc .. | .io .. | .qr .. | .prj .. =>
                checkEqRec2A ap noProj c env lps (checkEq2 ap noProj c env lps f) Γ eid m r
              | _ =>
                checkEqRec2B ap noProj c lps (checkStep2 ap noProj c env lps f)
                  (checkEq2 ap noProj c env lps f) Γ eid m r
            res.map fun (a', b', m') => (a', b', m'.putEq eid Γ a' b')
          | none => none
      | none => match c.eqs[eid]? with
        | some r =>
          let res := match r with
            | .rf _ | .sy _ | .tr .. | .sl .. | .cl .. | .bt .. | .zt .. | .dl _
            | .dc .. | .io .. | .qr .. | .prj .. =>
              checkEqRec2A ap noProj c env lps (checkEq2 ap noProj c env lps f) Γ eid m r
            | _ =>
              checkEqRec2B ap noProj c lps (checkStep2 ap noProj c env lps f)
                (checkEq2 ap noProj c env lps f) Γ eid m r
          res.map fun (a', b', m') => (a', b', m'.putEq eid Γ a' b')
        | none => none
end

def checkTypeRec2 (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (fuel : Nat) (lps : List Nat)
    (tyi tys : Nat) (reqProp : Bool) (m : Memo2) : Option (CExpr × Memo2) :=
  match getEx2 ap noProj c lps tyi, checkStep2 ap noProj c env lps fuel [] tys m with
  | some ty, some (t1, .sort l, m1) =>
    if ty.loose = 0 && ty = t1 && (!reqProp || levEq l .zero) then some (ty, m1) else none
  | _, _ => none

def checkValRec2 (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (fuel : Nat) (lps : List Nat)
    (ty : CExpr) (vali vals veq : Nat) (m : Memo2) : Option (CExpr × Memo2) :=
  match getEx2 ap noProj c lps vali, checkStep2 ap noProj c env lps fuel [] vals m with
  | some v, some (v1, T', m1) =>
    match checkEq2 ap noProj c env lps fuel [] veq m1 with
    | some (q1, q2, m2) =>
      if v.loose = 0 && v = v1 && T' = q1 && q2 = ty then some (v, m2) else none
    | none => none
  | _, _ => none

def extractPiSorts (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (stepFuel : Nat)
    (lps : List Nat) : Nat → CCtx → Nat → Nat → Memo2 → Option (List (CExpr × CLevel) × Memo2)
  | 0, _, _, _, m => some ([], m)
  | _, _, _, 0, _ => none
  | k + 1, Γ, sid, wFuel + 1, m =>
    match c.steps[sid]? with
    | some (.cv inS _) =>
      if inS < sid then extractPiSorts ap noProj c env stepFuel lps (k + 1) Γ inS wFuel m
      else none
    | some (.pi di ds cs) =>
      if ds < sid && cs < sid then
        match getEx2 ap noProj c lps di, checkStep2 ap noProj c env lps stepFuel Γ ds m with
        | some de, some (d1, .sort l1, m1) =>
          if de = d1 then
            match extractPiSorts ap noProj c env stepFuel lps k ((de, none) :: Γ) cs wFuel m1 with
            | some (rest, m2) => some ((de, l1) :: rest, m2)
            | none => none
          else none
        | _, _ => none
      else none
    | _ => none

def checkCtorDecl (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel)
    (cr : CtorDeclRec) (mem : Memo2) : Option (CtorMeta × Memo2) :=
  match checkTypeRec2 ap noProj c env fuel lps cr.ty cr.tyS false mem with
  | some (ctorTy, mem1) =>
    match stripPis (n + cr.numFields) ctorTy with
    | some (allDoms, ret) =>
      let (retFn, retArgs) := getAppFnArgs ret
      let idxArgs := retArgs.drop n
      if allDoms.take n = paramTys &&
          retFn = .const indNm (lps.map .param) &&
          retArgs.length = n + m &&
          retArgs.take n = paramVarsAt n cr.numFields &&
          !idxArgs.any (exprHasConst indNm) then
        let fields := allDoms.drop n
        match checkFieldsPos indNm lps n m 0 fields with
        | some recInfo =>
          match extractPiSorts ap noProj c env fuel lps (n + cr.numFields) [] cr.tyS (c.steps.size + 1) mem1 with
          | some (pairs, mem2) =>
            if pairs.map Prod.fst = allDoms then
              let fieldSorts := (pairs.drop n).map Prod.snd
              if fieldSorts.length = cr.numFields && checkFieldsCompat indLevel fieldSorts then
                some (⟨cr.nm, ctorTy, cr.numFields, fields, idxArgs, fieldSorts, recInfo⟩, mem2)
              else none
            else none
          | none => none
        | none => none
      else none
    | none => none
  | none => none

def checkCtorDecls (ap noProj : Bool) (c : Cert2) (env : CIQEnv) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel) :
    List CtorDeclRec → Memo2 → Option (List CtorMeta × Memo2)
  | [], mem => some ([], mem)
  | cr :: crs, mem =>
    match checkCtorDecl ap noProj c env fuel indNm lps n m paramTys indLevel cr mem with
    | some (cm, mem1) =>
      (checkCtorDecls ap noProj c env fuel indNm lps n m paramTys indLevel crs mem1).map
        fun (rest, mem2) => (cm :: rest, mem2)
    | none => none

def extendIndArray (a : Array (Option DeclEntry)) (im : IndMeta) :
    Nat → List CtorMeta → Array (Option DeclEntry)
  | _, [] => a
  | ci, c :: cs =>
    extendIndArray (a.setIfInBounds c.nm (some (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩)))
      im (ci + 1) cs

def checkDecl2 (mode : CIQMode) (c : Cert2) (envArr : Array (Option DeclEntry)) (quot : Option QuotMeta)
    (fuel : Nat) (st : CertStats2) (mem : Memo2) (r : DeclRec2) :
    Option (Array (Option DeclEntry) × Option QuotMeta × CertStats2 × Memo2) :=
  let ap := mode.allowPrimBool
  let noProj := mode == .standardOnly
  let env : CIQEnv := ⟨fun k => envArr[k]?.join, quot⟩
  let okHead nm lps := nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone
  match r with
  | .ax nm tyi tys lps =>
    if okHead nm lps then (checkTypeRec2 ap noProj c env fuel lps tyi tys false mem).map fun (ty, mem1) =>
      (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)), quot,
        { st with pureDecls := st.pureDecls + 1, usedAxioms := nm :: st.usedAxioms }, mem1.nextGen)
    else none
  | .df nm tyi vali tys vals veq safe lps =>
    if okHead nm lps then match checkTypeRec2 ap noProj c env fuel lps tyi tys false mem with
      | some (ty, mem1) => (checkValRec2 ap noProj c env fuel lps ty vali vals veq mem1).map fun (v, mem2) =>
        (envArr.setIfInBounds nm (some (.base ⟨lps, ty, if safe then some v else none, safe, false⟩)),
          quot, { st with pureDecls := st.pureDecls + 1 }, mem2.nextGen)
      | none => none
    else none
  | .th nm tyi vali tys vals veq lps =>
    if okHead nm lps then match checkTypeRec2 ap noProj c env fuel lps tyi tys true mem with
      | some (ty, mem1) => (checkValRec2 ap noProj c env fuel lps ty vali vals veq mem1).map fun (_, mem2) =>
        (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)),
          quot, { st with pureDecls := st.pureDecls + 1 }, mem2.nextGen)
      | none => none
    else none
  | .op nm tyi vali tys vals veq lps =>
    if okHead nm lps then match checkTypeRec2 ap noProj c env fuel lps tyi tys false mem with
      | some (ty, mem1) => (checkValRec2 ap noProj c env fuel lps ty vali vals veq mem1).map fun (_, mem2) =>
        (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)),
          quot, { st with pureDecls := st.pureDecls + 1 }, mem2.nextGen)
      | none => none
    else none
  | .ind indNm tyi tyS n m isUnsafe lps ctors recNm recTyi elimLvCount elimLvNm =>
    let allNames := indNm :: recNm :: ctors.map (·.nm)
    if noProj || isUnsafe || !noDupNat lps || !noDupNat allNames ||
        !allNames.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone) then none
    else match checkTypeRec2 ap false c env fuel lps tyi tyS false mem with
      | some (indTy, mem1) =>
        if exprHasConst indNm indTy then none
        else match stripIndTy indTy n m with
        | some (paramTys, indexTys, indLevel) =>
          let envI := env.extend indNm (.base ⟨lps, indTy, none, false, false⟩)
          match checkCtorDecls ap false c envI fuel indNm lps n m paramTys indLevel ctors mem1.nextGen with
          | some (ctorMetas, mem2) =>
            let elimOk := if elimLvCount = 1 then
                canLargeElim indLevel ctorMetas && elimLvNm < c.nmCount && !lps.contains elimLvNm
              else elimLvCount = 0 && elimLvNm = 0
            if !elimOk then none
            else
              let isRec := ctorMetas.any (fun cm => cm.recInfo.any Option.isSome)
              let recLps := if elimLvCount = 1 then elimLvNm :: lps else lps
              match getEx2 ap false c recLps recTyi with
              | some recTy =>
                let im : IndMeta := ⟨indNm, lps, indTy, n, m, paramTys, indexTys, indLevel,
                  ctorMetas, isRec, recNm, recTy, elimLvCount, elimLvNm⟩
                if recTy.loose = 0 && recTy = expectedRecType im then
                  let a1 := envArr.setIfInBounds indNm (some (.ind im))
                  let a2 := extendIndArray a1 im 0 ctorMetas
                  let a3 := a2.setIfInBounds recNm (some (.recursor indNm ⟨recLps, recTy, none, false, false⟩))
                  some (a3, quot, { st with ciqDecls := st.ciqDecls + 1 }, mem2.nextGen)
                else none
              | none => none
          | none => none
        | none => none
      | none => none
  | .qt quotNm mkNm liftNm indNm eqNm =>
    let allNames := [quotNm, mkNm, liftNm, indNm]
    if noProj || quot.isSome || !isValidEqInd env eqNm || !noDupNat allNames ||
        !allNames.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone) then none
    else
      let q : QuotMeta := ⟨quotNm, mkNm, liftNm, indNm, eqNm⟩
      let a1 := envArr.setIfInBounds quotNm (some (.base ⟨[0], quotTy, none, false, false⟩))
      let a2 := a1.setIfInBounds mkNm (some (.base ⟨[0], quotMkTy quotNm, none, false, false⟩))
      let a3 := a2.setIfInBounds liftNm (some (.base ⟨[0, 1], quotLiftTy quotNm eqNm, none, false, false⟩))
      let a4 := a3.setIfInBounds indNm (some (.base ⟨[0], quotIndTy quotNm mkNm, none, false, false⟩))
      some (a4, some q, { st with ciqDecls := st.ciqDecls + 1 }, mem.nextGen)
  | .pr _ nm tyi lps =>
    if ap && okHead nm lps then (getEx2 true false c lps tyi).map fun ty =>
      (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, true⟩)), quot,
        { st with primDecls := st.primDecls + 1 }, mem.nextGen)
    else none

def checkDecls2 (mode : CIQMode) (c : Cert2) (fuel : Nat)
    (envArr : Array (Option DeclEntry)) (quot : Option QuotMeta)
    (st : CertStats2) (mem : Memo2) : List DeclRec2 → Option CertStats2
  | [] => some st
  | r :: rs =>
    match checkDecl2 mode c envArr quot fuel st mem r with
    | some (env1, q1, st1, mem1) => checkDecls2 mode c fuel env1 q1 st1 mem1 rs
    | none => none

def isPrimStep2 : StepRec2 → Bool | .pr .. => true | _ => false
def isCiqStep2 : StepRec2 → Bool | .pj .. => true | _ => false
def isPrimEq2 : EqRec2 → Bool | .pr .. => true | _ => false
def isCiqEq2 : EqRec2 → Bool | .io .. | .qr .. | .prj .. => true | _ => false
def isPrimDecl2 : DeclRec2 → Bool | .pr .. => true | _ => false
def isCiqDecl2 : DeclRec2 → Bool | .ind .. | .qt .. => true | _ => false

def checkCertCIQStats (mode : CIQMode) (c : Cert2) : Option CertStats2 :=
  let h := c.header
  let countsOk := h.nNames == c.nmCount && h.nLevels == c.lv.size &&
    h.nExprs == c.ex.size && h.nDecls == c.decls.size &&
    h.nSteps == c.steps.size && h.nEqs == c.eqs.size && c.endLines == c.totalLines
  let ps := c.steps.foldl (fun n s => if isPrimStep2 s then n + 1 else n) 0
  let cs := c.steps.foldl (fun n s => if isCiqStep2 s then n + 1 else n) 0
  let pe := c.eqs.foldl (fun n q => if isPrimEq2 q then n + 1 else n) 0
  let ce := c.eqs.foldl (fun n q => if isCiqEq2 q then n + 1 else n) 0
  let pd := c.decls.foldl (fun n d => if isPrimDecl2 d then n + 1 else n) 0
  let cd := c.decls.foldl (fun n d => if isCiqDecl2 d then n + 1 else n) 0
  let anyPrim := c.hasPrimExpr || ps > 0 || pe > 0 || pd > 0
  let actualCiq := cd + cs + ce
  let flagsOk := match mode with
    | .standardOnly => h.nPrim == 0 && h.nCiq == 0 && !anyPrim && actualCiq == 0 && !c.hasProjExpr
    | .standardCiq => h.nPrim == 0 && !anyPrim && h.nCiq == actualCiq
    | .allowPrim => (h.nPrim > 0 || !anyPrim) && (h.nPrim == 0 || anyPrim) && h.nCiq == actualCiq
  if !(countsOk && flagsOk) then none
  else
    let envArr := Array.replicate c.nmCount none
    let mem : Memo2 := ⟨Array.replicate c.steps.size none, Array.replicate c.eqs.size none, 0⟩
    checkDecls2 mode c (c.steps.size + c.eqs.size + 1) envArr none
      { ciqSteps := cs, ciqEqs := ce, primSteps := ps, primEqs := pe } mem c.decls.toList

def checkCertCIQ (mode : CIQMode) (c : Cert2) : Bool := (checkCertCIQStats mode c).isSome

end LambKernelV2.CertCIQ
