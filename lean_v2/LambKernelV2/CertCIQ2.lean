import LambKernelV2.CertCIQ2Ops

/-!
# Verified `LAMBCERT3` Proof Checker Kernel (`CertCIQ2.lean`)

Extends `LambKernelV2.CertCIQ` with:
- `Nat`/`String` literal typing & reduction (`ST LN`, `ST LS`, `EQ LN`, `EQ LO`, `EQ LS`)
- `Proj` congruence (`EQ CPJ`)
- Mutual & nested inductive declarations (`D MI`) with joint strict positivity & aux container verification

Soundness proofs live in `LambKernelV2.CertCIQ2LitProofs` and `LambKernelV2.CertCIQ2Proofs`.
Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.CertCIQ2

open LambKernelV2.Cert LambKernelV2.CertCIQ

-- Wire AST records for `LAMBCERT3`

inductive StepRec3 where
  | bv (i ty : Nat) | so (l : Nat) | cn (nm : Nat) (ls : List Nat)
  | ap (fs as ae : Nat) | lm (de ds bs : Nat) | pi (de ds cs : Nat)
  | lt (te ve ts vs veq bs : Nat) | cv (inS eqId : Nat)
  | pj (indNm fld structS structTyEq fieldSortS : Nat)
  | ln (exIdx natNm : Nat)
  | ls (exIdx strNm : Nat)
  | pr (k e ty : Nat)
  deriving Repr, Inhabited

inductive EqRec3 where
  | rf (e : Nat) | sy (eq : Nat) | tr (e1 e2 : Nat) | sl (l1 l2 : Nat)
  | cl (nm : Nat) (ls1 ls2 : List Nat) | bt (d b a : Nat) | zt (t v b : Nat)
  | dl (i : Nat) | dc (nm : Nat) (ls : List Nat) | el (fn dom beq : Nat)
  | er (d b fn beq : Nat) | ca (fe ae : Nat) | clm (de be : Nat)
  | cpi (de ce : Nat) | clt (te ve be : Nat) | pf (d1 d2 teq s0 : Nat)
  | io (recNm : Nat) (ls args : List Nat)
  | qr (liftNm lu lv alpha rel beta f h aVal : Nat)
  | prj (indNm fld ctorNm : Nat) (ls args : List Nat)
  | cpj (indNm fld seq : Nat)
  | ln (exIdx : Nat)
  | lo (op : NatLitOp) (opNm aEx bEx resEx : Nat)
  | ls (exIdx ofListNm : Nat)
  | pr (k lhs rhs : Nat)
  deriving Repr, Inhabited

structure AuxIndSpec where
  indNm : Nat
  np : Nat
  ni : Nat
  nc : Nat
  ctorNms : List Nat
  deriving DecidableEq, Repr, Inhabited

structure MutIndMemberRec where
  indNm : Nat
  ty : Nat
  tyS : Nat
  ni : Nat
  ctors : List CtorDeclRec
  recNm : Nat
  recTy : Nat
  elimLvCount : Nat
  elimLvNm : Nat
  deriving Repr, Inhabited

inductive DeclRec3 where
  | ax (nm ty tys : Nat) (lps : List Nat)
  | df (nm ty val tys vals veq : Nat) (safe : Bool) (lps : List Nat)
  | th (nm ty val tys vals veq : Nat) (lps : List Nat)
  | op (nm ty val tys vals veq : Nat) (lps : List Nat)
  | ind (indNm ty tyS numParams numIndices : Nat) (isUnsafe : Bool)
        (lps : List Nat) (ctors : List CtorDeclRec)
        (recNm recTy elimLvCount elimLvNm : Nat)
  | qt (quotNm mkNm liftNm indNm eqNm : Nat)
  | mi (np : Nat) (isUnsafe : Bool) (lps : List Nat)
       (members : List MutIndMemberRec) (aux : List AuxIndSpec)
  | pr (k nm ty : Nat) (lps : List Nat)
  deriving Repr, Inhabited

structure CertHeader3 where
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
  nLit : Nat
  nMnInd : Nat
  deriving Repr, Inhabited

structure Cert3 where
  header : CertHeader3
  nmCount : Nat
  hints : NameHints
  lv : Array CLevel
  ex : Array CExpr
  hasProjExpr : Bool
  hasLitExpr : Bool
  steps : Array StepRec3
  eqs : Array EqRec3
  decls : Array DeclRec3
  endLines : Nat
  totalLines : Nat
  deriving Repr, Inhabited

structure CertStats3 where
  pureDecls : Nat := 0
  ciqDecls : Nat := 0
  ciqSteps : Nat := 0
  ciqEqs : Nat := 0
  litItems : Nat := 0
  miDecls : Nat := 0
  primDecls : Nat := 0
  primSteps : Nat := 0
  primEqs : Nat := 0
  usedAxioms : List Nat := []
  declaredUnsafe : Bool := false
  deriving Repr, Inhabited

-- Mutual & nested strict positivity + target discovery

def findTargetIdx (indNm : Nat) (ls : List CLevel) (params : List CExpr) :
    Nat → List NestedTarget → Option Nat
  | _, [] => none
  | idx, t :: ts =>
    if t.indNm == indNm && levEqList3 t.ls ls && t.params == params then some idx
    else findTargetIdx indNm ls params (idx + 1) ts

def findPrimaryTargetIdx (indNm : Nat) (nPrimary : Nat) : Nat → List NestedTarget → Option Nat
  | _, [] => none
  | idx, t :: ts =>
    if idx < nPrimary && t.indNm == indNm then some idx
    else findPrimaryTargetIdx indNm nPrimary (idx + 1) ts

def instantiateAuxTarget (auxIm : IndMeta) (auxLs : List CLevel) (auxParams : List CExpr)
    (primaryNms : List Nat) : Option NestedTarget :=
  let np := auxIm.numParams
  let ni := auxIm.numIndices
  let instIndexTys := (List.range ni).zipWith
    (fun k I => substListFrom (I.instLevels auxIm.lps auxLs) k auxParams) auxIm.indexTys
  if instIndexTys.any (exprHasAnyConst primaryNms) then none
  else
    let instCtors := auxIm.ctors.mapM fun c =>
      match stripPis (np + c.numFields) (c.ty.instLevels auxIm.lps auxLs) with
      | some (allDoms, _) =>
        let rawFields := allDoms.drop np
        let instFields := (List.range rawFields.length).zipWith
          (fun j A => substListFrom A j auxParams) rawFields
        let instIdxs := c.idxArgs.map
          (fun (ix : CExpr) => substListFrom (ix.instLevels auxIm.lps auxLs) c.numFields auxParams)
        if instIdxs.any (exprHasAnyConst primaryNms) then none
        else some ({ c with fields := instFields, idxArgs := instIdxs } : CtorMeta)
      | none => none
    instCtors.map fun cs =>
      { indNm := auxIm.indNm
        ls := auxLs
        params := auxParams
        numParams := np
        numIndices := ni
        indexTys := instIndexTys
        ctors := cs
        mutRecInfo := []
        isAux := true }

def auxFieldSortsOk (indLevel : CLevel) (auxIm : IndMeta) (auxLs : List CLevel) : Bool :=
  isZeroP [] indLevel ||
    (levLeqClosed (auxIm.indLevel.inst auxIm.lps auxLs) indLevel &&
      auxIm.ctors.all (fun c => c.fieldSorts.all (fun s => levLeqClosed (s.inst auxIm.lps auxLs) indLevel)))

def checkMutFieldPos (env : CIQEnv) (primaryNms : List Nat) (nPrimary np : Nat)
    (lps : List Nat) (indLevel : CLevel) (maxTargets j : Nat) (A : CExpr)
    (targets : List NestedTarget) : Option (Option MutFieldRecInfo × List NestedTarget) :=
  if !exprHasAnyConst primaryNms A then some (none, targets)
  else
    let (bs, ret) := stripAllPis A
    if bs.any (exprHasAnyConst primaryNms) then none
    else
      let r := bs.length
      let depth := j + r
      match getAppFnArgs ret with
      | (.const fn ls, allArgs) =>
        match findPrimaryTargetIdx fn nPrimary 0 targets with
        | some tid =>
          let tgt := targets[tid]!
          let expectLs := lps.map CLevel.param
          let expectParams := paramVarsAt np depth
          let idxs := allArgs.drop np
          if ls == expectLs && allArgs.length == np + tgt.numIndices &&
              allArgs.take np == expectParams && !idxs.any (exprHasAnyConst primaryNms)
          then some (some ⟨tid, bs, idxs⟩, targets)
          else none
        | none =>
          match env.decls fn with
          | some (.ind auxIm) =>
            let auxNp := auxIm.numParams
            let auxNi := auxIm.numIndices
            let rawParams := allArgs.take auxNp
            let rawIdxs := allArgs.drop auxNp
            if auxNp > 0 && ls.length == auxIm.lps.length &&
                allArgs.length == auxNp + auxNi &&
                !rawIdxs.any (exprHasAnyConst primaryNms) &&
                rawParams.any (exprHasAnyConst primaryNms) &&
                auxFieldSortsOk indLevel auxIm ls then
              match unshiftList depth 0 rawParams with
              | some normParams =>
                if normParams.all (fun p => p.loose ≤ np && p.allParamsIn lps) then
                  match findTargetIdx fn ls normParams 0 targets with
                  | some tid => some (some ⟨tid, bs, rawIdxs⟩, targets)
                  | none =>
                    if targets.length < maxTargets then
                      match instantiateAuxTarget auxIm ls normParams primaryNms with
                      | some newTgt =>
                        let tid := targets.length
                        some (some ⟨tid, bs, rawIdxs⟩, targets ++ [newTgt])
                      | none => none
                    else none
                else none
              | none => none
            else none
          | _ => none
      | _ => none

def checkMutFieldsPos (env : CIQEnv) (primaryNms : List Nat) (nPrimary np : Nat)
    (lps : List Nat) (indLevel : CLevel) (maxTargets j : Nat) :
    List CExpr → List NestedTarget → Option (List (Option MutFieldRecInfo) × List NestedTarget)
  | [], targets => some ([], targets)
  | A :: rest, targets =>
    match checkMutFieldPos env primaryNms nPrimary np lps indLevel maxTargets j A targets with
    | some (ri, targets1) =>
      match checkMutFieldsPos env primaryNms nPrimary np lps indLevel maxTargets (j + 1) rest targets1 with
      | some (ris, targets2) => some (ri :: ris, targets2)
      | none => none
    | none => none

def checkMutCtorsPos (env : CIQEnv) (primaryNms : List Nat) (nPrimary np : Nat)
    (lps : List Nat) (indLevel : CLevel) (maxTargets : Nat) :
    List CtorMeta → List NestedTarget → Option (List (List (Option MutFieldRecInfo)) × List NestedTarget)
  | [], targets => some ([], targets)
  | c :: cs, targets =>
    match checkMutFieldsPos env primaryNms nPrimary np lps indLevel maxTargets 0 c.fields targets with
    | some (ris, targets1) =>
      match checkMutCtorsPos env primaryNms nPrimary np lps indLevel maxTargets cs targets1 with
      | some (riss, targets2) => some (ris :: riss, targets2)
      | none => none
    | none => none

def setTargetMutRecInfo (targets : List NestedTarget) (idx : Nat)
    (riss : List (List (Option MutFieldRecInfo))) : List NestedTarget :=
  (List.range targets.length).zipWith
    (fun i t => if i == idx then { t with mutRecInfo := riss } else t) targets

def discoverNestedTargets (env : CIQEnv) (primaryNms : List Nat) (nPrimary np : Nat)
    (lps : List Nat) (indLevel : CLevel) (maxTargets : Nat) :
    Nat → Nat → List NestedTarget → Option (List NestedTarget)
  | 0, _, _ => none
  | fuel + 1, cursor, targets =>
    if cursor ≥ targets.length then some targets
    else
      let tgt := targets[cursor]!
      match checkMutCtorsPos env primaryNms nPrimary np lps indLevel maxTargets tgt.ctors targets with
      | some (riss, targets1) =>
        let targets2 := setTargetMutRecInfo targets1 cursor riss
        discoverNestedTargets env primaryNms nPrimary np lps indLevel maxTargets fuel (cursor + 1) targets2
      | none => none

def auxSpecMatchesIm (env : CIQEnv) (s : AuxIndSpec) : Bool :=
  match env.decls s.indNm with
  | some (.ind im) =>
    im.numParams == s.np && im.numIndices == s.ni &&
      im.ctors.length == s.nc && im.ctors.map (·.nm) == s.ctorNms
  | _ => false

def checkAuxSpecsMatch (env : CIQEnv) (auxTargets : List NestedTarget)
    (auxSpecs : List AuxIndSpec) : Bool :=
  noDupNat (auxSpecs.map (·.indNm)) &&
  auxSpecs.all (auxSpecMatchesIm env) &&
  auxTargets.all (fun t => auxSpecs.any (fun s => s.indNm == t.indNm)) &&
  auxSpecs.all (fun s => auxTargets.any (fun t => t.indNm == s.indNm))

-- Mutual / nested expected recursor types & iota reduction

def buildMutIhBinders (totalMotives gci f : Nat) :
    Nat → Nat → List CExpr → List (Option MutFieldRecInfo) → List CExpr × Nat
  | _, ihCnt, [], _ => ([], ihCnt)
  | _, ihCnt, _, [] => ([], ihCnt)
  | j, ihCnt, _ :: fs, none :: ris => buildMutIhBinders totalMotives gci f (j + 1) ihCnt fs ris
  | j, ihCnt, _ :: fs, some ⟨tid, bs, recIdxs⟩ :: ris =>
    let r := bs.length
    let liftTele q e := (e.liftAt (totalMotives + gci) (q + j)).liftAt (f - j + ihCnt) q
    let bs' := (List.range r).zipWith (fun q b => liftTele q b) bs
    let recIdxs' := recIdxs.map (liftTele r)
    let mVar := CExpr.bvar ((totalMotives - 1 - tid) + gci + f + ihCnt + r)
    let aVar := CExpr.bvar (f - 1 - j + ihCnt + r)
    let ihRet := mkApps mVar (recIdxs' ++ [mkApps aVar (paramVarsAt r 0)])
    let (rest, total) := buildMutIhBinders totalMotives gci f (j + 1) (ihCnt + 1) fs ris
    (mkPis bs' ihRet :: rest, total)

def buildMutMinorType (totalMotives ti gci : Nat) (tgt : NestedTarget) (c : CtorMeta)
    (ris : List (Option MutFieldRecInfo)) : CExpr :=
  let f := c.numFields
  let fields' := (List.range f).zipWith (fun j A => A.liftAt (totalMotives + gci) j) c.fields
  let (ihs, nr) := buildMutIhBinders totalMotives gci f 0 0 c.fields ris
  let idxArgs' := c.idxArgs.map (fun t => (t.liftAt (totalMotives + gci) f).liftAt nr 0)
  let paramArgs := tgt.params.map (·.liftAt (totalMotives + gci + f + nr) 0)
  let ctorApp := mkApps (.const c.nm tgt.ls) (paramArgs ++ paramVarsAt f nr)
  let minorRet := mkApps (.bvar ((totalMotives - 1 - ti) + gci + f + nr)) (idxArgs' ++ [ctorApp])
  mkPis (fields' ++ ihs) minorRet

def buildMutMinorsForTarget (totalMotives ti : Nat) (tgt : NestedTarget) :
    Nat → List CtorMeta → List (List (Option MutFieldRecInfo)) → List CExpr × Nat
  | gci, [], _ => ([], gci)
  | gci, _, [] => ([], gci)
  | gci, c :: cs, ris :: riss =>
    let m := buildMutMinorType totalMotives ti gci tgt c ris
    let (rest, gciEnd) := buildMutMinorsForTarget totalMotives ti tgt (gci + 1) cs riss
    (m :: rest, gciEnd)

def buildAllMutMinors (totalMotives : Nat) :
    Nat → Nat → List NestedTarget → List CExpr
  | _, _, [] => []
  | ti, gci, tgt :: rest =>
    let (ms, gci') := buildMutMinorsForTarget totalMotives ti tgt gci tgt.ctors tgt.mutRecInfo
    ms ++ buildAllMutMinors totalMotives (ti + 1) gci' rest

def buildMutMotives (elimLv : CLevel) : Nat → List NestedTarget → List CExpr
  | _, [] => []
  | s, tgt :: rest =>
    let m := tgt.numIndices
    let indexTys' := (List.range m).zipWith (fun k I => I.liftAt s k) tgt.indexTys
    let paramArgs := tgt.params.map (·.liftAt (s + m) 0)
    let major := mkApps (.const tgt.indNm tgt.ls) (paramArgs ++ paramVarsAt m 0)
    mkPis indexTys' (.pi major (.sort elimLv)) :: buildMutMotives elimLv (s + 1) rest

def expectedMutualRecType (mb : MutualBlock) (paramTys : List CExpr) (ti : Nat) : Option CExpr :=
  let totalMotives := mb.targets.length
  let cTot := mb.totalCtors
  match mb.targets[ti]? with
  | none => none
  | some tgt =>
    let m := tgt.numIndices
    let motives := buildMutMotives mb.elimLevel 0 mb.targets
    let minors := buildAllMutMinors totalMotives 0 0 mb.targets
    let indexTys' := (List.range m).zipWith (fun k I => I.liftAt (totalMotives + cTot) k) tgt.indexTys
    let paramArgs := tgt.params.map (·.liftAt (totalMotives + cTot + m) 0)
    let majorDom := mkApps (.const tgt.indNm tgt.ls) (paramArgs ++ paramVarsAt m 0)
    let finalRet := mkApps (.bvar ((totalMotives - 1 - ti) + cTot + m + 1)) (paramVarsAt m 1 ++ [.bvar 0])
    some (mkPis paramTys (mkPis motives (mkPis minors (mkPis indexTys' (.pi majorDom finalRet)))))

def buildMutIotaIhs (mb : MutualBlock) (ls indLs : List CLevel)
    (params : List CExpr) (motives minors : List CExpr) (fields : List CExpr) :
    Nat → List (Option MutFieldRecInfo) → Option (List CExpr)
  | _, [] => some []
  | j, none :: ris => buildMutIotaIhs mb ls indLs params motives minors fields (j + 1) ris
  | j, some ⟨tid, bs, recIdxs⟩ :: ris =>
    match mb.recNmAt tid with
    | none => none
    | some tidRecNm =>
      let r := bs.length
      let vals := params ++ fields.take j
      let bs' := (List.range r).zipWith
        (fun q b => substListFrom (b.instLevels mb.lps indLs) q vals) bs
      let rt' := recIdxs.map (fun t => substListFrom (t.instLevels mb.lps indLs) r vals)
      let recPrefix := (params ++ motives ++ minors).map (·.liftAt r 0)
      let recMajor := mkApps (fields[j]!.liftAt r 0) (paramVarsAt r 0)
      let recCall := mkApps (.const tidRecNm ls) (recPrefix ++ rt' ++ [recMajor])
      (buildMutIotaIhs mb ls indLs params motives minors fields (j + 1) ris).map
        (mkLams bs' recCall :: ·)

def expectedMutualIotaRhs (mb : MutualBlock) (recNm : Nat) (ls : List CLevel)
    (args : List CExpr) : Option CExpr :=
  match mb.targetIdxOfRecNm recNm with
  | none => none
  | some ti =>
    let n := mb.numParams
    let totalMotives := mb.targets.length
    let cTot := mb.totalCtors
    match mb.targets[ti]? with
    | none => none
    | some tgt =>
      let m := tgt.numIndices
      if ls.length != mb.elimLvCount + mb.lps.length then none
      else if args.length != n + totalMotives + cTot + m + 1 then none
      else
        let indLs := ls.drop mb.elimLvCount
        let params := args.take n
        let motives := (args.drop n).take totalMotives
        let minors := (args.drop (n + totalMotives)).take cTot
        let major := args[n + totalMotives + cTot + m]!
        match getAppFnArgs major with
        | (.const ctorNm ctorLs, ctorArgs) =>
          match findCtorIdx ctorNm 0 tgt.ctors with
          | some (lci, c) =>
            match tgt.mutRecInfo[lci]? with
            | some ris =>
              let gciBase := (mb.targets.take ti).foldl (fun a t => a + t.ctors.length) 0
              let gci := gciBase + lci
              let expectCtorLs := tgt.ls.map (·.inst mb.lps indLs)
              if ctorLs.length == expectCtorLs.length && levEqList3 ctorLs expectCtorLs &&
                  ctorArgs.length == tgt.numParams + c.numFields then
                let fields := ctorArgs.drop tgt.numParams
                match buildMutIotaIhs mb ls indLs params motives minors fields 0 ris, minors[gci]? with
                | some ihs, some minEx => some (mkApps minEx (fields ++ ihs))
                | _, _ => none
              else none
            | none => none
          | none => none
        | _ => none

-- Declarative `LAMBCERT3` judgments

def ValidPureDeclV3 (_env : CIQ3Env) (d : EnvDecl) : Prop :=
  d.isPrim = false ∧ d.lps.Nodup ∧ d.ty.loose = 0 ∧
  d.ty.allParamsIn d.lps = true ∧
  (∀ v, d.val = some v → v.loose = 0 ∧ v.allParamsIn d.lps = true)

mutual
  inductive HasTypeV3 (env : CIQ3Env) : CCtx → CExpr → CExpr → Prop where
    | var {Γ i ty ov} : Γ[i]? = some (ty, ov) → HasTypeV3 env Γ (.bvar i) (ty.liftAt (i + 1) 0)
    | sort {Γ l} : HasTypeV3 env Γ (.sort l) (.sort (.succ l))
    | const {Γ nm d ls} :
        env.base.envDecl nm = some d → d.lps.length = ls.length →
        HasTypeV3 env Γ (.const nm ls) (d.ty.instLevels d.lps ls)
    | app {Γ f a A A' B} :
        HasTypeV3 env Γ f (.pi A B) → HasTypeV3 env Γ a A' → DefEqV3 env Γ A' A →
        HasTypeV3 env Γ (.app f a) (B.substAt 0 a)
    | lam {Γ A l b B} :
        HasTypeV3 env Γ A (.sort l) → HasTypeV3 env ((A, none) :: Γ) b B →
        HasTypeV3 env Γ (.lam A b) (.pi A B)
    | pi {Γ A B l1 l2} :
        HasTypeV3 env Γ A (.sort l1) → HasTypeV3 env ((A, none) :: Γ) B (.sort l2) →
        HasTypeV3 env Γ (.pi A B) (.sort (.imax l1 l2))
    | letE {Γ A l v T' b B} :
        HasTypeV3 env Γ A (.sort l) → HasTypeV3 env Γ v T' → DefEqV3 env Γ T' A →
        HasTypeV3 env ((A, some v) :: Γ) b B →
        HasTypeV3 env Γ (.letE A v b) (B.substAt 0 v)
    | projPos {Γ indNm im ctor fld s T ls params fieldTy} :
        env.base.decls indNm = some (.ind im) →
        im.ctors = [ctor] → im.isRec = false → im.numIndices = 0 →
        fld < ctor.numFields → ls.length = im.lps.length → params.length = im.numParams →
        HasTypeV3 env Γ s T → DefEqV3 env Γ T (mkApps (.const indNm ls) params) →
        projFieldType (ctor.ty.instLevels im.lps ls) params fld indNm s = some fieldTy →
        (∀ ρ, (im.indLevel.inst im.lps ls).eval ρ ≥ 1) →
        HasTypeV3 env Γ (.proj indNm fld s) fieldTy
    | projProp {Γ indNm im ctor fld s T ls params fieldTy fs} :
        env.base.decls indNm = some (.ind im) →
        im.ctors = [ctor] → im.isRec = false → im.numIndices = 0 →
        fld < ctor.numFields → ls.length = im.lps.length → params.length = im.numParams →
        HasTypeV3 env Γ s T → DefEqV3 env Γ T (mkApps (.const indNm ls) params) →
        projFieldType (ctor.ty.instLevels im.lps ls) params fld indNm s = some fieldTy →
        HasTypeV3 env Γ fieldTy (.sort fs) → (∀ ρ, fs.eval ρ = 0) →
        HasTypeV3 env Γ (.proj indNm fld s) fieldTy
    | litNat {Γ n natNm} :
        env.hints.natNm = some natNm →
        isValidNatInd env.base natNm = true →
        HasTypeV3 env Γ (.litNat n) (.const natNm [])
    | litStr {Γ hex cps strNm} :
        env.hints.strNm = some strNm →
        isValidStringInd env.base strNm = true →
        decodeUtf8Hex hex = some cps →
        (∀ cp ∈ cps, isValidUnicodeScalar cp = true) →
        HasTypeV3 env Γ (.litStr hex) (.const strNm [])
    | conv {Γ e T T'} : HasTypeV3 env Γ e T → DefEqV3 env Γ T T' → HasTypeV3 env Γ e T'

  inductive DefEqV3 (env : CIQ3Env) : CCtx → CExpr → CExpr → Prop where
    | refl {Γ e} : DefEqV3 env Γ e e
    | symm {Γ a b} : DefEqV3 env Γ a b → DefEqV3 env Γ b a
    | trans {Γ a b c} : DefEqV3 env Γ a b → DefEqV3 env Γ b c → DefEqV3 env Γ a c
    | sortEq {Γ l1 l2} : (∀ ρ, l1.eval ρ = l2.eval ρ) → DefEqV3 env Γ (.sort l1) (.sort l2)
    | constEq {Γ nm d ls1 ls2} :
        env.base.envDecl nm = some d → d.lps.length = ls1.length → LevEqAll ls1 ls2 →
        DefEqV3 env Γ (.const nm ls1) (.const nm ls2)
    | beta {Γ d b a} : DefEqV3 env Γ (.app (.lam d b) a) (b.substAt 0 a)
    | zeta {Γ t v b} : DefEqV3 env Γ (.letE t v b) (b.substAt 0 v)
    | deltaLocal {Γ i ty v} :
        Γ[i]? = some (ty, some v) → DefEqV3 env Γ (.bvar i) (v.liftAt (i + 1) 0)
    | deltaConst {Γ nm d v ls} :
        env.base.envDecl nm = some d → d.safe = true → d.isPrim = false → d.val = some v →
        d.lps.length = ls.length → DefEqV3 env Γ (.const nm ls) (v.instLevels d.lps ls)
    | iota {Γ recNm indNm im d ls args rhs} :
        env.base.decls recNm = some (.recursor indNm d) →
        env.base.decls indNm = some (.ind im) →
        im.recNm = recNm →
        expectedIotaRhs im ls args = some rhs →
        DefEqV3 env Γ (mkApps (.const recNm ls) args) rhs
    | iotaMut {Γ recNm mb ls args rhs} :
        env.mutBlocks recNm = some mb →
        expectedMutualIotaRhs mb recNm ls args = some rhs →
        DefEqV3 env Γ (mkApps (.const recNm ls) args) rhs
    | quotRed {Γ q lu lv α rel β f h a} :
        env.base.quot = some q →
        DefEqV3 env Γ
          (mkApps (.const q.liftNm [lu, lv])
            [α, rel, β, f, h, mkApps (.const q.mkNm [lu]) [α, rel, a]])
          (.app f a)
    | projRed {Γ indNm im ctor fld ctorNm ls args rhs} :
        env.base.decls indNm = some (.ind im) →
        im.ctors = [ctor] → im.isRec = false → im.numIndices = 0 →
        ctor.nm = ctorNm → fld < ctor.numFields →
        ls.length = im.lps.length → args.length = im.numParams + ctor.numFields →
        ((∀ ρ, (im.indLevel.inst im.lps ls).eval ρ ≥ 1) ∨
          (∃ fs, ctor.fieldSorts[fld]? = some fs ∧ ∀ ρ, (fs.inst im.lps ls).eval ρ = 0)) →
        args[im.numParams + fld]? = some rhs →
        DefEqV3 env Γ (.proj indNm fld (mkApps (.const ctorNm ls) args)) rhs
    | congProj {Γ indNm im ctor fld s1 s2} :
        env.base.decls indNm = some (.ind im) →
        im.ctors = [ctor] → im.isRec = false → im.numIndices = 0 →
        fld < ctor.numFields →
        DefEqV3 env Γ s1 s2 →
        DefEqV3 env Γ (.proj indNm fld s1) (.proj indNm fld s2)
    | litNatStep {Γ n natNm natIm zC sC} :
        env.hints.natNm = some natNm →
        getNatInd env.base natNm = some (natIm, zC, sC) →
        DefEqV3 env Γ (.litNat n) (natDesugarStep zC.nm sC.nm n)
    | litNatOp {Γ op opNm natNm natIm zC sC aEx bEx resEx na nb} :
        env.hints.natNm = some natNm →
        getNatInd env.base natNm = some (natIm, zC, sC) →
        isValidNatOp env.base env.hints op opNm = true →
        evalNatExpr zC.nm sC.nm aEx = some na →
        evalNatExpr zC.nm sC.nm bEx = some nb →
        ((∃ nr, evalNatOp op na nb = some (.inl nr) ∧ evalNatExpr zC.nm sC.nm resEx = some nr) ∨
          (∃ boolNm boolIm fC tC br, env.hints.boolNm = some boolNm ∧
            getBoolInd env.base boolNm = some (boolIm, fC, tC) ∧
            evalNatOp op na nb = some (.inr br) ∧
            evalBoolExpr fC.nm tC.nm resEx = some br)) →
        DefEqV3 env Γ (mkApps (.const opNm []) [aEx, bEx]) resEx
    | litStrStep {Γ hex cps ofListNm strNm nilNm consNm charNm charOfNatNm} :
        decodeUtf8Hex hex = some cps →
        (∀ cp ∈ cps, isValidUnicodeScalar cp = true) →
        isValidStrEqEnv env.base env.hints ofListNm = some (strNm, nilNm, consNm, charNm, charOfNatNm) →
        DefEqV3 env Γ (.litStr hex) (strDesugar ofListNm nilNm consNm charNm charOfNatNm cps)
    | etaLeft {Γ fn dom b} :
        DefEqV3 env ((dom, none) :: Γ) (.app (fn.liftAt 1 0) (.bvar 0)) b →
        DefEqV3 env Γ fn (.lam dom b)
    | etaRight {Γ dom b fn} :
        DefEqV3 env ((dom, none) :: Γ) b (.app (fn.liftAt 1 0) (.bvar 0)) →
        DefEqV3 env Γ (.lam dom b) fn
    | congApp {Γ f1 f2 a1 a2} :
        DefEqV3 env Γ f1 f2 → DefEqV3 env Γ a1 a2 → DefEqV3 env Γ (.app f1 a1) (.app f2 a2)
    | congLam {Γ d1 d2 b1 b2} :
        DefEqV3 env Γ d1 d2 → DefEqV3 env ((d1, none) :: Γ) b1 b2 →
        DefEqV3 env Γ (.lam d1 b1) (.lam d2 b2)
    | congPi {Γ d1 d2 c1 c2} :
        DefEqV3 env Γ d1 d2 → DefEqV3 env ((d1, none) :: Γ) c1 c2 →
        DefEqV3 env Γ (.pi d1 c1) (.pi d2 c2)
    | congLet {Γ t1 t2 v1 v2 b1 b2} :
        DefEqV3 env Γ t1 t2 → DefEqV3 env Γ v1 v2 →
        DefEqV3 env ((t1, some v1) :: Γ) b1 b2 →
        DefEqV3 env Γ (.letE t1 v1 b1) (.letE t2 v2 b2)
    | proofIrrel {Γ t1 t2 P1 P2 l} :
        HasTypeV3 env Γ t1 P1 → HasTypeV3 env Γ t2 P2 → DefEqV3 env Γ P1 P2 →
        HasTypeV3 env Γ P1 (.sort l) → (∀ ρ, l.eval ρ = 0) → DefEqV3 env Γ t1 t2
end

def FieldSortsValidV3 (env : CIQ3Env) (u : CLevel) :
    CCtx → List CExpr → List CLevel → Prop
  | _, [], [] => True
  | Γ, A :: As, s :: Ss =>
    HasTypeV3 env Γ A (.sort s) ∧
    (isZeroP [] u = true ∨ ∀ ρ, s.eval ρ ≤ u.eval ρ) ∧
    FieldSortsValidV3 env u ((A, none) :: Γ) As Ss
  | _, _, _ => False

def ValidMutualSpec (env : CIQ3Env) (mb : MutualBlock) (ims : List IndMeta)
    (auxSpecs : List AuxIndSpec) (auxRecs : List (Nat × Nat × CExpr)) : Prop :=
  mb.lps.Nodup ∧
  mb.nPrimary ≥ 1 ∧
  ims.length = mb.nPrimary ∧
  mb.recNms.length = mb.nPrimary ∧
  mb.auxRecNms.length = mb.targets.length - mb.nPrimary ∧
  (ims.map (·.indNm) ++ mb.recNms ++ ims.flatMap (fun im => im.ctors.map (·.nm)) ++
    mb.auxRecNms.filterMap id).Nodup ∧
  (∀ im ∈ ims, env.base.decls im.indNm = none ∧ env.base.decls im.recNm = none ∧
    (∀ c ∈ im.ctors, env.base.decls c.nm = none) ∧
    exprHasAnyConst (ims.map (·.indNm)) im.ty = false ∧
    im.ty.loose = 0 ∧ im.ty.allParamsIn mb.lps = true ∧
    (∃ s, HasTypeV3 env [] im.ty (.sort s))) ∧
  checkAuxSpecsMatch env.base (mb.targets.drop mb.nPrimary) auxSpecs = true ∧
  (∀ t ∈ mb.targets, ∀ (ci : Nat) (c : CtorMeta) (ris : List (Option MutFieldRecInfo)),
    t.ctors[ci]? = some c → t.mutRecInfo[ci]? = some ris →
    ris.length = c.fields.length ∧
    ∀ (j : Nat) (A : CExpr), c.fields[j]? = some A →
      (exprHasAnyConst (ims.map (·.indNm)) A = true →
        let (bs, _) := stripAllPis A
        bs.any (exprHasAnyConst (ims.map (·.indNm))) = false ∧
        ∃ (info : MutFieldRecInfo), ris[j]? = some (some info) ∧ info.targetIdx < mb.targets.length)) ∧
  (if mb.elimLvCount = 1 then
    (isPosP [] mb.indLevel = true ∨
      (mb.nPrimary = 1 ∧ mb.targets.length = 1 ∧
        match ims with | [im] => canLargeElim mb.indLevel im.ctors = true | _ => False)) ∧
    mb.elimLvNm ∉ mb.lps
   else mb.elimLvCount = 0 ∧ mb.elimLvNm = 0) ∧
  (∀ ti im, ims[ti]? = some im →
    im.recTy = (expectedMutualRecType mb im.paramTys ti).getD (.sort .zero) ∧
    (expectedMutualRecType mb im.paramTys ti).isSome = true ∧
    im.recTy.loose = 0 ∧ im.recTy.allParamsIn mb.recLps = true) ∧
  (∀ ar ∈ auxRecs, env.base.decls ar.1 = none ∧ ar.2.2.loose = 0 ∧ ar.2.2.allParamsIn mb.recLps = true) ∧
  auxRecs.map (·.1) = mb.auxRecNms.filterMap id

def extendMutCtors (env : CIQEnv) (im : IndMeta) : Nat → List CtorMeta → CIQEnv
  | _, [] => env
  | ci, c :: cs =>
    extendMutCtors (env.extend c.nm (.ctor im.indNm ci ⟨im.lps, c.ty, none, false, false⟩))
      im (ci + 1) cs

def extendAuxRecs (env : CIQ3Env) (mb : MutualBlock) : List (Nat × Nat × CExpr) → CIQ3Env
  | [] => env
  | (rnm, baseIndNm, rty) :: rest =>
    let e1 := env.extendBase rnm (.recursor baseIndNm ⟨mb.recLps, rty, none, false, false⟩)
    extendAuxRecs (e1.extendMut rnm mb) mb rest

def extendMutEnv (env : CIQ3Env) (mb : MutualBlock) : List IndMeta → CIQ3Env
  | [] => env
  | im :: rest =>
    let b1 := env.base.extend im.indNm (.ind im)
    let b2 := extendMutCtors b1 im 0 im.ctors
    let b3 := b2.extend im.recNm (.recursor im.indNm ⟨mb.recLps, im.recTy, none, false, false⟩)
    let e' : CIQ3Env := ⟨b3, env.mutBlocks, env.hints⟩
    let e'' := (e'.extendMut im.indNm mb).extendMut im.recNm mb
    extendMutEnv e'' mb rest

inductive ValidEnvV3 : CIQ3Env → List DeclRec3 → Prop where
  | nil {env} : ValidEnvV3 env []
  | base {env nm d r rs} :
      env.base.decls nm = none → ValidPureDeclV3 env d →
      ValidEnvV3 (env.extendBase nm (.base d)) rs →
      ValidEnvV3 env (r :: rs)
  | ind {env im r rs} :
      (∃ s, HasTypeV3 env [] im.ty (.sort s)) →
      ValidEnvV3 ⟨extendIndEnv env.base im, env.mutBlocks, env.hints⟩ rs →
      ValidEnvV3 env (r :: rs)
  | qt {env q r rs} :
      ValidQuotSpec env.base q →
      ValidEnvV3 ⟨extendQuotEnv env.base q, env.mutBlocks, env.hints⟩ rs →
      ValidEnvV3 env (r :: rs)
  | mi {env mb ims auxSpecs auxRecs r rs} :
      ValidMutualSpec env mb ims auxSpecs auxRecs →
      ValidEnvV3 (extendAuxRecs (extendMutEnv env mb ims) mb auxRecs) rs →
      ValidEnvV3 env (r :: rs)

-- Helper: reject `sorryAx` / `_unsafe_rec` disguised as normal decls outside `--allow-prim`

def isUnsafeName (hints : NameHints) (nm : Nat) : Bool :=
  hints.sorryAxNm == some nm || hints.unsafeRecNms.contains nm

def isForbiddenAxiomOrUnsafe (ap : Bool) (hints : NameHints) (nm : Nat) : Bool :=
  !ap && isUnsafeName hints nm

-- Executable `LAMBCERT3` checker

def getEx3 (ap allowLit noProj : Bool) (c : Cert3) (lps : List Nat) (i : Nat) : Option CExpr :=
  c.ex[i]?.bind fun e =>
    let ok := if ap then true
      else if noProj then e.isPure
      else if allowLit then true
      else exprNoPrim e
    if ok && e.allParamsIn lps then some e else none

def getLv3 (c : Cert3) (lps : List Nat) (i : Nat) : Option CLevel :=
  c.lv[i]?.bind fun l => if l.allParamsIn lps then some l else none

def getLvs3 (c : Cert3) (lps : List Nat) : List Nat → Option (List CLevel)
  | [] => some []
  | i :: is => match getLv3 c lps i, getLvs3 c lps is with
    | some l, some rest => some (l :: rest)
    | _, _ => none

def getExs3 (ap allowLit noProj : Bool) (c : Cert3) (lps : List Nat) : List Nat → Option (List CExpr)
  | [] => some []
  | i :: is => match getEx3 ap allowLit noProj c lps i, getExs3 ap allowLit noProj c lps is with
    | some e, some rest => some (e :: rest)
    | _, _ => none

def checkStepRec3 (ap allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat)
    (stGo eqGo : StepFn) (Γ : CCtx) (sid : Nat) (m : Memo2) (r : StepRec3) :
    Option (CExpr × CExpr × Memo2) :=
  match r with
  | .bv i ti => match getEx3 ap allowLit noProj c lps ti, Γ[i]? with
    | some ty, some (u, _) => if u.liftAt (i + 1) 0 = ty then some (.bvar i, ty, m) else none
    | _, _ => none
  | .so li => (getLv3 c lps li).map fun l => (.sort l, .sort (.succ l), m)
  | .cn nm lsi => match env.base.envDecl nm, getLvs3 c lps lsi with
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
      match getEx3 ap allowLit noProj c lps di, stGo Γ ds m with
      | some de, some (d1, .sort _, m1) =>
        if de = d1 then (stGo ((de, none) :: Γ) bs m1).map fun (b, B, m2) => (.lam de b, .pi de B, m2)
        else none
      | _, _ => none
    else none
  | .pi di ds cs =>
    if ds < sid && cs < sid then
      match getEx3 ap allowLit noProj c lps di, stGo Γ ds m with
      | some de, some (d1, .sort l1, m1) =>
        if de = d1 then match stGo ((de, none) :: Γ) cs m1 with
          | some (ce, .sort l2, m2) => some (.pi de ce, .sort (.imax l1 l2), m2)
          | _ => none
        else none
      | _, _ => none
    else none
  | .lt ti vi ts vs veq bs =>
    if ts < sid && vs < sid && bs < sid then
      match getEx3 ap allowLit noProj c lps ti, getEx3 ap allowLit noProj c lps vi, stGo Γ ts m with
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
    else match env.base.decls indNm with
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
  | .ln exIdx natNm =>
    if !allowLit then none
    else if env.hints.natNm == some natNm && isValidNatInd env.base natNm then
      match getEx3 ap true false c lps exIdx with
      | some (.litNat n) => some (.litNat n, .const natNm [], m)
      | _ => none
    else none
  | .ls exIdx strNm =>
    if !allowLit then none
    else if env.hints.strNm == some strNm && isValidStringInd env.base strNm then
      match getEx3 ap true false c lps exIdx with
      | some (.litStr hex) =>
        match decodeUtf8Hex hex with
        | some cps =>
          if cps.all isValidUnicodeScalar then some (.litStr hex, .const strNm [], m)
          else none
        | none => none
      | _ => none
    else none
  | .pr _ ei ti =>
    if ap then match getEx3 true true false c lps ei, getEx3 true true false c lps ti with
      | some e, some t => some (e, t, m) | _, _ => none
    else none

def checkEqRec3A (ap allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat)
    (eqGo : StepFn) (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec3) :
    Option (CExpr × CExpr × Memo2) :=
  match r with
  | .rf ei => (getEx3 ap allowLit noProj c lps ei).map fun e => (e, e, m)
  | .sy q => if q < eid then (eqGo Γ q m).map fun (a, b, m1) => (b, a, m1) else none
  | .tr q1 q2 => if q1 < eid && q2 < eid then
      match eqGo Γ q1 m with
      | some (a, b1, m1) => match eqGo Γ q2 m1 with
        | some (b2, d, m2) => if b1 = b2 then some (a, d, m2) else none
        | none => none
      | none => none else none
  | .sl i1 i2 => match getLv3 c lps i1, getLv3 c lps i2 with
    | some l1, some l2 => if levEq3 l1 l2 then some (.sort l1, .sort l2, m) else none
    | _, _ => none
  | .cl nm is1 is2 => match env.base.envDecl nm, getLvs3 c lps is1, getLvs3 c lps is2 with
    | some d, some l1, some l2 =>
      if d.lps.length = l1.length && levEqList3 l1 l2 then some (.const nm l1, .const nm l2, m) else none
    | _, _, _ => none
  | .bt di bi ai =>
    match getEx3 ap allowLit noProj c lps di, getEx3 ap allowLit noProj c lps bi,
        getEx3 ap allowLit noProj c lps ai with
    | some d, some b, some a => some (.app (.lam d b) a, b.substAt 0 a, m) | _, _, _ => none
  | .zt ti vi bi =>
    match getEx3 ap allowLit noProj c lps ti, getEx3 ap allowLit noProj c lps vi,
        getEx3 ap allowLit noProj c lps bi with
    | some t, some v, some b => some (.letE t v b, b.substAt 0 v, m) | _, _, _ => none
  | .dl i => match Γ[i]? with | some (_, some v) => some (.bvar i, v.liftAt (i + 1) 0, m) | _ => none
  | .dc nm lsi => match env.base.envDecl nm, getLvs3 c lps lsi with
    | some d, some ls => match d.val with
      | some v => if d.safe && !d.isPrim && d.lps.length = ls.length
          then some (.const nm ls, v.instLevels d.lps ls, m) else none
      | none => none
    | _, _ => none
  | .io recNm lsi argsi =>
    if noProj then none
    else match getLvs3 c lps lsi, getExs3 ap allowLit false c lps argsi with
    | some ls, some args =>
      match env.mutBlocks recNm with
      | some mb =>
        (expectedMutualIotaRhs mb recNm ls args).map fun rhs => (mkApps (.const recNm ls) args, rhs, m)
      | none =>
        match env.base.decls recNm with
        | some (.recursor indNm _) =>
          match env.base.decls indNm with
          | some (.ind im) =>
            if im.recNm = recNm then
              (expectedIotaRhs im ls args).map fun rhs => (mkApps (.const recNm ls) args, rhs, m)
            else none
          | _ => none
        | _ => none
    | _, _ => none
  | .qr liftNm lui lvi ai ri bi fi hi avi =>
    if noProj then none
    else match env.base.quot, getLv3 c lps lui, getLv3 c lps lvi,
        getEx3 ap allowLit false c lps ai, getEx3 ap allowLit false c lps ri,
        getEx3 ap allowLit false c lps bi, getEx3 ap allowLit false c lps fi,
        getEx3 ap allowLit false c lps hi, getEx3 ap allowLit false c lps avi with
    | some q, some lu, some lv, some α, some rel, some β, some f, some h, some av =>
      if q.liftNm = liftNm then
        some (mkApps (.const q.liftNm [lu, lv])
          [α, rel, β, f, h, mkApps (.const q.mkNm [lu]) [α, rel, av]], .app f av, m)
      else none
    | _, _, _, _, _, _, _, _, _ => none
  | .prj indNm fld ctorNm lsi argsi =>
    if noProj then none
    else match env.base.decls indNm, getLvs3 c lps lsi, getExs3 ap allowLit false c lps argsi with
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
  | .cpj indNm fld seq =>
    if noProj || !(seq < eid) then none
    else match env.base.decls indNm with
    | some (.ind im) =>
      match im.ctors with
      | [ctor] =>
        if !im.isRec && im.numIndices = 0 && fld < ctor.numFields then
          (eqGo Γ seq m).map fun (s1, s2, m1) => (.proj indNm fld s1, .proj indNm fld s2, m1)
        else none
      | _ => none
    | _ => none
  | .ln exIdx =>
    if !allowLit then none
    else match env.hints.natNm with
    | some natNm =>
      match getNatInd env.base natNm, getEx3 ap true false c lps exIdx with
      | some (_, zC, sC), some (.litNat n) =>
        some (.litNat n, natDesugarStep zC.nm sC.nm n, m)
      | _, _ => none
    | none => none
  | .lo op opNm aEx bEx resEx =>
    if !allowLit then none
    else if isValidNatOp env.base env.hints op opNm then
      match env.hints.natNm with
      | some natNm =>
        match getNatInd env.base natNm,
            getEx3 ap true false c lps aEx,
            getEx3 ap true false c lps bEx,
            getEx3 ap true false c lps resEx with
        | some (_, zC, sC), some a, some b, some res =>
          match evalNatExpr zC.nm sC.nm a, evalNatExpr zC.nm sC.nm b with
          | some na, some nb =>
            match evalNatOp op na nb with
            | some (.inl nr) =>
              if evalNatExpr zC.nm sC.nm res == some nr then
                some (mkApps (.const opNm []) [a, b], res, m)
              else none
            | some (.inr br) =>
              match env.hints.boolNm with
              | some boolNm =>
                match getBoolInd env.base boolNm with
                | some (_, fC, tC) =>
                  if evalBoolExpr fC.nm tC.nm res == some br then
                    some (mkApps (.const opNm []) [a, b], res, m)
                  else none
                | none => none
              | none => none
            | none => none
          | _, _ => none
        | _, _, _, _ => none
      | none => none
    else none
  | .ls exIdx ofListNm =>
    if !allowLit then none
    else match isValidStrEqEnv env.base env.hints ofListNm, getEx3 ap true false c lps exIdx with
    | some (_, nilNm, consNm, charNm, charOfNatNm), some (.litStr hex) =>
      match decodeUtf8Hex hex with
      | some cps =>
        if cps.all isValidUnicodeScalar then
          some (.litStr hex, strDesugar ofListNm nilNm consNm charNm charOfNatNm cps, m)
        else none
      | none => none
    | _, _ => none
  | _ => none

def checkEqRec3B (ap allowLit noProj : Bool) (c : Cert3) (lps : List Nat)
    (stGo eqGo : StepFn) (Γ : CCtx) (eid : Nat) (m : Memo2) (r : EqRec3) :
    Option (CExpr × CExpr × Memo2) :=
  match r with
  | .el fi di beq => if beq < eid then
      match getEx3 ap allowLit noProj c lps fi, getEx3 ap allowLit noProj c lps di with
      | some fn, some dom => match eqGo ((dom, none) :: Γ) beq m with
        | some (l, r, m1) => if l = .app (fn.liftAt 1 0) (.bvar 0) then some (fn, .lam dom r, m1) else none
        | none => none
      | _, _ => none else none
  | .er di bi fi beq => if beq < eid then
      match getEx3 ap allowLit noProj c lps di, getEx3 ap allowLit noProj c lps bi,
          getEx3 ap allowLit noProj c lps fi with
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
              if P1 = q1 && P2 = q2 && P1 = p0 && levEq3 l .zero then some (t1, t2, m4) else none
            | _ => none
          | none => none
        | none => none
      | none => none else none
  | .pr _ li ri => if ap then match getEx3 true true false c lps li, getEx3 true true false c lps ri with
      | some l, some r => some (l, r, m) | _, _ => none else none
  | _ => none

mutual
  def checkStep3 (ap allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat) :
      Nat → CCtx → Nat → Memo2 → Option (CExpr × CExpr × Memo2)
    | 0, _, _, _ => none
    | f + 1, Γ, sid, m =>
      match m.st[sid]?.join with
      | some (g, Γ', e, T) =>
        if g = m.gen && Γ' = Γ then some (e, T, m)
        else match c.steps[sid]? with
          | some r => (checkStepRec3 ap allowLit noProj c env lps
              (checkStep3 ap allowLit noProj c env lps f) (checkEq3 ap allowLit noProj c env lps f)
              Γ sid m r).map fun (e', T', m') => (e', T', m'.putSt sid Γ e' T')
          | none => none
      | none => match c.steps[sid]? with
        | some r => (checkStepRec3 ap allowLit noProj c env lps
            (checkStep3 ap allowLit noProj c env lps f) (checkEq3 ap allowLit noProj c env lps f)
            Γ sid m r).map fun (e', T', m') => (e', T', m'.putSt sid Γ e' T')
        | none => none

  def checkEq3 (ap allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (lps : List Nat) :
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
              | .dc .. | .io .. | .qr .. | .prj .. | .cpj .. | .ln _ | .lo .. | .ls .. =>
                checkEqRec3A ap allowLit noProj c env lps (checkEq3 ap allowLit noProj c env lps f) Γ eid m r
              | _ =>
                checkEqRec3B ap allowLit noProj c lps (checkStep3 ap allowLit noProj c env lps f)
                  (checkEq3 ap allowLit noProj c env lps f) Γ eid m r
            res.map fun (a', b', m') => (a', b', m'.putEq eid Γ a' b')
          | none => none
      | none => match c.eqs[eid]? with
        | some r =>
          let res := match r with
            | .rf _ | .sy _ | .tr .. | .sl .. | .cl .. | .bt .. | .zt .. | .dl _
            | .dc .. | .io .. | .qr .. | .prj .. | .cpj .. | .ln _ | .lo .. | .ls .. =>
              checkEqRec3A ap allowLit noProj c env lps (checkEq3 ap allowLit noProj c env lps f) Γ eid m r
            | _ =>
              checkEqRec3B ap allowLit noProj c lps (checkStep3 ap allowLit noProj c env lps f)
                (checkEq3 ap allowLit noProj c env lps f) Γ eid m r
          res.map fun (a', b', m') => (a', b', m'.putEq eid Γ a' b')
        | none => none
end

def checkTypeRec3 (ap allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (lps : List Nat) (tyi tys : Nat) (reqProp : Bool) (m : Memo2) : Option (CExpr × Memo2) :=
  match getEx3 ap allowLit noProj c lps tyi, checkStep3 ap allowLit noProj c env lps fuel [] tys m with
  | some ty, some (t1, .sort l, m1) =>
    if ty.loose = 0 && ty = t1 && (!reqProp || levEq3 l .zero) then some (ty, m1) else none
  | _, _ => none

def checkValRec3 (ap allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (lps : List Nat) (ty : CExpr) (vali vals veq : Nat) (m : Memo2) : Option (CExpr × Memo2) :=
  match getEx3 ap allowLit noProj c lps vali, checkStep3 ap allowLit noProj c env lps fuel [] vals m with
  | some v, some (v1, T', m1) =>
    match checkEq3 ap allowLit noProj c env lps fuel [] veq m1 with
    | some (q1, q2, m2) =>
      if v.loose = 0 && v = v1 && T' = q1 && q2 = ty then some (v, m2) else none
    | none => none
  | _, _ => none

def extractPiSorts3 (ap allowLit noProj : Bool) (c : Cert3) (env : CIQ3Env) (stepFuel : Nat)
    (lps : List Nat) : Nat → CCtx → Nat → Nat → Memo2 → Option (List (CExpr × CLevel) × Memo2)
  | 0, _, _, _, m => some ([], m)
  | _, _, _, 0, _ => none
  | k + 1, Γ, sid, wFuel + 1, m =>
    match c.steps[sid]? with
    | some (.cv inS _) =>
      if inS < sid then extractPiSorts3 ap allowLit noProj c env stepFuel lps (k + 1) Γ inS wFuel m
      else none
    | some (.pi di ds cs) =>
      if ds < sid && cs < sid then
        match getEx3 ap allowLit noProj c lps di, checkStep3 ap allowLit noProj c env lps stepFuel Γ ds m with
        | some de, some (d1, .sort l1, m1) =>
          if de = d1 then
            match extractPiSorts3 ap allowLit noProj c env stepFuel lps k ((de, none) :: Γ) cs wFuel m1 with
            | some (rest, m2) => some ((de, l1) :: rest, m2)
            | none => none
          else none
        | _, _ => none
      else none
    | _ => none

def checkCtorDecl3 (ap allowLit : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel)
    (skipPos : Bool) (cr : CtorDeclRec) (mem : Memo2) : Option (CtorMeta × Memo2) :=
  match checkTypeRec3 ap allowLit false c env fuel lps cr.ty cr.tyS false mem with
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
        let recInfoOpt := if skipPos then some []
          else checkFieldsPos indNm lps n m 0 fields
        match recInfoOpt with
        | some recInfo =>
          match extractPiSorts3 ap allowLit false c env fuel lps (n + cr.numFields) [] cr.tyS (c.steps.size + 1) mem1 with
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

def checkCtorDecls3 (ap allowLit : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (indNm : Nat) (lps : List Nat) (n m : Nat) (paramTys : List CExpr) (indLevel : CLevel)
    (skipPos : Bool) : List CtorDeclRec → Memo2 → Option (List CtorMeta × Memo2)
  | [], mem => some ([], mem)
  | cr :: crs, mem =>
    match checkCtorDecl3 ap allowLit c env fuel indNm lps n m paramTys indLevel skipPos cr mem with
    | some (cm, mem1) =>
      (checkCtorDecls3 ap allowLit c env fuel indNm lps n m paramTys indLevel skipPos crs mem1).map
        fun (rest, mem2) => (cm :: rest, mem2)
    | none => none

def checkMiMemberTys (ap allowLit : Bool) (c : Cert3) (env : CIQ3Env) (fuel : Nat)
    (np : Nat) (lps : List Nat) (primaryNms : List Nat) :
    List MutIndMemberRec → Memo2 →
    Option (List (MutIndMemberRec × CExpr × List CExpr × List CExpr × CLevel) × Memo2)
  | [], mem => some ([], mem)
  | mr :: rest, mem =>
    match checkTypeRec3 ap allowLit false c env fuel lps mr.ty mr.tyS false mem with
    | some (indTy, mem1) =>
      if exprHasAnyConst primaryNms indTy then none
      else match stripIndTy indTy np mr.ni with
      | some (paramTys, indexTys, indLevel) =>
        (checkMiMemberTys ap allowLit c env fuel np lps primaryNms rest mem1).map
          fun (tail, mem2) => ((mr, indTy, paramTys, indexTys, indLevel) :: tail, mem2)
      | none => none
    | none => none

def extendMutTypesArr (a : Array (Option DeclEntry)) (lps : List Nat) :
    List (MutIndMemberRec × CExpr × List CExpr × List CExpr × CLevel) → Array (Option DeclEntry)
  | [] => a
  | (mr, indTy, _, _, _) :: rest =>
    extendMutTypesArr (a.setIfInBounds mr.indNm (some (.base ⟨lps, indTy, none, false, false⟩))) lps rest

def checkMiMemberCtors (ap allowLit : Bool) (c : Cert3) (envAll : CIQ3Env) (fuel : Nat)
    (np : Nat) (lps : List Nat) (primaryNms : List Nat) (indLevel : CLevel) :
    List (MutIndMemberRec × CExpr × List CExpr × List CExpr × CLevel) → Memo2 →
    Option (List (MutIndMemberRec × CExpr × List CExpr × List CExpr × List CtorMeta) × Memo2)
  | [], mem => some ([], mem)
  | (mr, indTy, pTys, iTys, _) :: rest, mem =>
    match checkCtorDecls3 ap allowLit c envAll fuel mr.indNm lps np mr.ni pTys indLevel true mr.ctors mem with
    | some (cms, mem1) =>
      if cms.any (fun cm => cm.idxArgs.any (exprHasAnyConst primaryNms)) then none
      else (checkMiMemberCtors ap allowLit c envAll fuel np lps primaryNms indLevel rest mem1).map
        fun (tail, mem2) => ((mr, indTy, pTys, iTys, cms) :: tail, mem2)
    | none => none

def verifyMiRecTypes (ap allowLit : Bool) (c : Cert3) (mb : MutualBlock) (ti : Nat) :
    List (MutIndMemberRec × CExpr × List CExpr × List CExpr × List CtorMeta) →
    List NestedTarget → Option (List IndMeta)
  | [], _ => some []
  | (mr, indTy, pTys, iTys, cms) :: rest, targets =>
    match expectedMutualRecType mb pTys ti, getEx3 ap allowLit false c mb.recLps mr.recTy with
    | some expRec, some recTy =>
      if mr.elimLvCount == mb.elimLvCount && mr.elimLvNm == mb.elimLvNm &&
          recTy.loose = 0 && recTy = expRec then
        let tgtMutInfo := (targets[ti]?).map (·.mutRecInfo) |>.getD []
        let isRec := tgtMutInfo.any (fun ris => ris.any Option.isSome)
        let im : IndMeta := ⟨mr.indNm, mb.lps, indTy, mb.numParams, mr.ni, pTys, iTys,
          mb.indLevel, cms, isRec, mr.recNm, recTy, mb.elimLvCount, mb.elimLvNm⟩
        (verifyMiRecTypes ap allowLit c mb (ti + 1) rest targets).map (im :: ·)
      else none
    | _, _ => none

def collectAuxRecs (mb : MutualBlock) (baseIndNm : Nat) (pTys0 : List CExpr) :
    Nat → List (Option Nat) → Option (List (Nat × Nat × CExpr))
  | _, [] => some []
  | i, none :: rest => collectAuxRecs mb baseIndNm pTys0 (i + 1) rest
  | i, some rnm :: rest =>
    match expectedMutualRecType mb pTys0 (mb.nPrimary + i) with
    | some rty =>
      if rty.loose = 0 && rty.allParamsIn mb.recLps then
        (collectAuxRecs mb baseIndNm pTys0 (i + 1) rest).map ((rnm, baseIndNm, rty) :: ·)
      else none
    | none => none

def installAuxRecs (envArr : Array (Option DeclEntry)) (mutMap : Nat → Option MutualBlock)
    (mb : MutualBlock) : List (Nat × Nat × CExpr) → Array (Option DeclEntry) × (Nat → Option MutualBlock)
  | [] => (envArr, mutMap)
  | (rnm, baseIndNm, rty) :: rest =>
    let a1 := envArr.setIfInBounds rnm (some (.recursor baseIndNm ⟨mb.recLps, rty, none, false, false⟩))
    let m1 := fun k => if k = rnm then some mb else mutMap k
    installAuxRecs a1 m1 mb rest

def installMutBlock (envArr : Array (Option DeclEntry)) (mutMap : Nat → Option MutualBlock)
    (mb : MutualBlock) : List IndMeta → Array (Option DeclEntry) × (Nat → Option MutualBlock)
  | [] => (envArr, mutMap)
  | im :: rest =>
    let a1 := envArr.setIfInBounds im.indNm (some (.ind im))
    let a2 := extendIndArray a1 im 0 im.ctors
    let a3 := a2.setIfInBounds im.recNm (some (.recursor im.indNm ⟨mb.recLps, im.recTy, none, false, false⟩))
    let m1 := fun k => if k = im.indNm || k = im.recNm then some mb else mutMap k
    installMutBlock a3 m1 mb rest

def checkDecl3 (mode : CIQ3Mode) (c : Cert3) (envArr : Array (Option DeclEntry))
    (quot : Option QuotMeta) (mutMap : Nat → Option MutualBlock)
    (fuel : Nat) (st : CertStats3) (mem : Memo2) (r : DeclRec3) :
    Option (Array (Option DeclEntry) × Option QuotMeta × (Nat → Option MutualBlock) × CertStats3 × Memo2) :=
  let ap := mode.allowPrimBool
  let allowLit := mode.allowLitBool
  let noProj := mode == .standardOnly
  let env : CIQ3Env := ⟨⟨fun k => envArr[k]?.join, quot⟩, mutMap, c.hints⟩
  let okHead nm lps :=
    nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone &&
      !isForbiddenAxiomOrUnsafe ap c.hints nm
  match r with
  | .ax nm tyi tys lps =>
    if okHead nm lps then
      (checkTypeRec3 ap allowLit noProj c env fuel lps tyi tys false mem).map fun (ty, mem1) =>
        (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)), quot, mutMap,
          { st with pureDecls := st.pureDecls + 1, usedAxioms := nm :: st.usedAxioms,
                    declaredUnsafe := st.declaredUnsafe || isUnsafeName c.hints nm }, mem1.nextGen)
    else none
  | .df nm tyi vali tys vals veq safe lps =>
    if okHead nm lps then
      match checkTypeRec3 ap allowLit noProj c env fuel lps tyi tys false mem with
      | some (ty, mem1) =>
        (checkValRec3 ap allowLit noProj c env fuel lps ty vali vals veq mem1).map fun (v, mem2) =>
          (envArr.setIfInBounds nm (some (.base ⟨lps, ty, if safe then some v else none, safe, false⟩)),
            quot, mutMap,
            { st with pureDecls := st.pureDecls + 1,
                      declaredUnsafe := st.declaredUnsafe || isUnsafeName c.hints nm }, mem2.nextGen)
      | none => none
    else none
  | .th nm tyi vali tys vals veq lps =>
    if okHead nm lps then
      match checkTypeRec3 ap allowLit noProj c env fuel lps tyi tys true mem with
      | some (ty, mem1) =>
        (checkValRec3 ap allowLit noProj c env fuel lps ty vali vals veq mem1).map fun (_, mem2) =>
          (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)),
            quot, mutMap,
            { st with pureDecls := st.pureDecls + 1,
                      declaredUnsafe := st.declaredUnsafe || isUnsafeName c.hints nm }, mem2.nextGen)
      | none => none
    else none
  | .op nm tyi vali tys vals veq lps =>
    if okHead nm lps then
      match checkTypeRec3 ap allowLit noProj c env fuel lps tyi tys false mem with
      | some (ty, mem1) =>
        (checkValRec3 ap allowLit noProj c env fuel lps ty vali vals veq mem1).map fun (_, mem2) =>
          (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, false⟩)),
            quot, mutMap,
            { st with pureDecls := st.pureDecls + 1,
                      declaredUnsafe := st.declaredUnsafe || isUnsafeName c.hints nm }, mem2.nextGen)
      | none => none
    else none
  | .ind indNm tyi tyS n m isUnsafe lps ctors recNm recTyi elimLvCount elimLvNm =>
    let allNames := indNm :: recNm :: ctors.map (·.nm)
    if noProj || isUnsafe || !noDupNat lps || !noDupNat allNames ||
        !allNames.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
          !isForbiddenAxiomOrUnsafe ap c.hints k) then none
    else match checkTypeRec3 ap allowLit false c env fuel lps tyi tyS false mem with
      | some (indTy, mem1) =>
        if exprHasConst indNm indTy then none
        else match stripIndTy indTy n m with
        | some (paramTys, indexTys, indLevel) =>
          let envI := env.extendBase indNm (.base ⟨lps, indTy, none, false, false⟩)
          match checkCtorDecls3 ap allowLit c envI fuel indNm lps n m paramTys indLevel false ctors mem1.nextGen with
          | some (ctorMetas, mem2) =>
            let elimOk := if elimLvCount = 1 then
                canLargeElim indLevel ctorMetas && elimLvNm < c.nmCount && !lps.contains elimLvNm
              else elimLvCount = 0 && elimLvNm = 0
            if !elimOk then none
            else
              let isRec := ctorMetas.any (fun cm => cm.recInfo.any Option.isSome)
              let recLps := if elimLvCount = 1 then elimLvNm :: lps else lps
              match getEx3 ap allowLit false c recLps recTyi with
              | some recTy =>
                let im : IndMeta := ⟨indNm, lps, indTy, n, m, paramTys, indexTys, indLevel,
                  ctorMetas, isRec, recNm, recTy, elimLvCount, elimLvNm⟩
                if recTy.loose = 0 && recTy = expectedRecType im then
                  let a1 := envArr.setIfInBounds indNm (some (.ind im))
                  let a2 := extendIndArray a1 im 0 ctorMetas
                  let a3 := a2.setIfInBounds recNm (some (.recursor indNm ⟨recLps, recTy, none, false, false⟩))
                  some (a3, quot, mutMap,
                    { st with ciqDecls := st.ciqDecls + 1,
                              declaredUnsafe := st.declaredUnsafe || allNames.any (isUnsafeName c.hints) },
                    mem2.nextGen)
                else none
              | none => none
          | none => none
        | none => none
      | none => none
  | .qt quotNm mkNm liftNm indNm eqNm =>
    let allNames := [quotNm, mkNm, liftNm, indNm]
    if noProj || quot.isSome || !isValidEqInd env.base eqNm || !noDupNat allNames ||
        !allNames.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
          !isForbiddenAxiomOrUnsafe ap c.hints k) then none
    else
      let q : QuotMeta := ⟨quotNm, mkNm, liftNm, indNm, eqNm⟩
      let a1 := envArr.setIfInBounds quotNm (some (.base ⟨[0], quotTy, none, false, false⟩))
      let a2 := a1.setIfInBounds mkNm (some (.base ⟨[0], quotMkTy quotNm, none, false, false⟩))
      let a3 := a2.setIfInBounds liftNm (some (.base ⟨[0, 1], quotLiftTy quotNm eqNm, none, false, false⟩))
      let a4 := a3.setIfInBounds indNm (some (.base ⟨[0], quotIndTy quotNm mkNm, none, false, false⟩))
      some (a4, some q, mutMap,
        { st with ciqDecls := st.ciqDecls + 1,
                  declaredUnsafe := st.declaredUnsafe || allNames.any (isUnsafeName c.hints) },
        mem.nextGen)
  | .mi np isUnsafe lps members auxSpecs =>
    if !allowLit || isUnsafe || members.isEmpty || !noDupNat lps then none
    else
      let primaryNms := members.map (·.indNm)
      let recNms := members.map (·.recNm)
      let ctorNms := members.flatMap (fun mr => mr.ctors.map (·.nm))
      let baseNames := primaryNms ++ recNms ++ ctorNms
      if !noDupNat baseNames ||
          !baseNames.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
            !isForbiddenAxiomOrUnsafe ap c.hints k) then none
      else match checkMiMemberTys ap allowLit c env fuel np lps primaryNms members mem with
      | some (memTys, mem1) =>
        match memTys with
        | [] => none
        | (_, _, pTys0, _, indLv0) :: _ =>
          if !memTys.all (fun (_, _, pTys, _, lv) => pTys == pTys0 && lv == indLv0) then none
          else
            let arrAll := extendMutTypesArr envArr lps memTys
            let envAll : CIQ3Env := ⟨⟨fun k => arrAll[k]?.join, quot⟩, mutMap, c.hints⟩
            match checkMiMemberCtors ap allowLit c envAll fuel np lps primaryNms indLv0 memTys mem1.nextGen with
            | some (memFull, mem2) =>
              let primaryTargets : List NestedTarget := memFull.map fun (mr, _, _, iTys, cms) =>
                { indNm := mr.indNm
                  ls := lps.map .param
                  params := paramVarsAt np 0
                  numParams := np
                  numIndices := mr.ni
                  indexTys := iTys
                  ctors := cms
                  mutRecInfo := []
                  isAux := false }
              let maxTargets := members.length + auxSpecs.length * 8 + 16
              match discoverNestedTargets env.base primaryNms members.length np lps indLv0
                  maxTargets (maxTargets + 1) 0 primaryTargets with
              | none => none
              | some allTargets =>
                if !checkAuxSpecsMatch env.base (allTargets.drop members.length) auxSpecs then none
                else
                  let mr0 := members.head!
                  let auxRecNms := (List.range (allTargets.length - members.length)).map
                    (fun i => lookupAuxRecNm c.hints mr0.indNm (i + 1))
                  let defAuxRecNms := auxRecNms.filterMap id
                  let allNames := baseNames ++ defAuxRecNms
                  if !noDupNat allNames ||
                      !defAuxRecNms.all (fun k => k < c.nmCount && (envArr[k]?.join).isNone &&
                        !isForbiddenAxiomOrUnsafe ap c.hints k) then none
                  else
                    let elc := mr0.elimLvCount
                    let eln := mr0.elimLvNm
                    let elimOk := if elc = 1 then
                        (isPosP [] indLv0 ||
                          (members.length == 1 && allTargets.length == 1 &&
                            match memFull with
                            | [(_, _, _, _, cms)] => canLargeElim indLv0 cms
                            | _ => false)) &&
                        eln < c.nmCount && !lps.contains eln
                      else elc = 0 && eln = 0
                    if !elimOk then none
                    else
                      let mb : MutualBlock := ⟨np, lps, indLv0, members.length, elc, eln, recNms, allTargets, auxRecNms⟩
                      match verifyMiRecTypes ap allowLit c mb 0 memFull allTargets,
                            collectAuxRecs mb mr0.indNm pTys0 0 auxRecNms with
                      | some ims, some auxRecs =>
                        let (a1, m1) := installMutBlock envArr mutMap mb ims
                        let (aFin, mFin) := installAuxRecs a1 m1 mb auxRecs
                        some (aFin, quot, mFin,
                          { st with miDecls := st.miDecls + 1,
                                    declaredUnsafe := st.declaredUnsafe || allNames.any (isUnsafeName c.hints) },
                          mem2.nextGen)
                      | _, _ => none
            | none => none
      | none => none
  | .pr _ nm tyi lps =>
    if ap && nm < c.nmCount && noDupNat lps && (envArr[nm]?.join).isNone then
      (getEx3 true true false c lps tyi).map fun ty =>
        (envArr.setIfInBounds nm (some (.base ⟨lps, ty, none, false, true⟩)), quot, mutMap,
          { st with primDecls := st.primDecls + 1,
                    declaredUnsafe := st.declaredUnsafe || isUnsafeName c.hints nm }, mem.nextGen)
    else none

def checkDecls3 (mode : CIQ3Mode) (c : Cert3) (fuel : Nat)
    (envArr : Array (Option DeclEntry)) (quot : Option QuotMeta)
    (mutMap : Nat → Option MutualBlock)
    (st : CertStats3) (mem : Memo2) : List DeclRec3 → Option CertStats3
  | [] => some st
  | r :: rs =>
    match checkDecl3 mode c envArr quot mutMap fuel st mem r with
    | some (env1, q1, m1, st1, mem1) => checkDecls3 mode c fuel env1 q1 m1 st1 mem1 rs
    | none => none

def isPrimStep3 : StepRec3 → Bool | .pr .. => true | _ => false
def isCiqStep3 : StepRec3 → Bool | .pj .. => true | _ => false
def isLitStep3 : StepRec3 → Bool | .ln .. | .ls .. => true | _ => false
def isPrimEq3 : EqRec3 → Bool | .pr .. => true | _ => false
def isCiqEq3 : EqRec3 → Bool | .io .. | .qr .. | .prj .. | .cpj .. => true | _ => false
def isLitEq3 : EqRec3 → Bool | .ln .. | .lo .. | .ls .. => true | _ => false
def isPrimDecl3 : DeclRec3 → Bool | .pr .. => true | _ => false
def isCiqDecl3 : DeclRec3 → Bool | .ind .. | .qt .. => true | _ => false
def isMiDecl3 : DeclRec3 → Bool | .mi .. => true | _ => false

def checkCertV3Stats (mode : CIQ3Mode) (c : Cert3) : Option CertStats3 :=
  let h := c.header
  let countsOk := h.nNames == c.nmCount && h.nLevels == c.lv.size &&
    h.nExprs == c.ex.size && h.nDecls == c.decls.size &&
    h.nSteps == c.steps.size && h.nEqs == c.eqs.size && c.endLines == c.totalLines
  let ps := c.steps.foldl (fun n s => if isPrimStep3 s then n + 1 else n) 0
  let cs := c.steps.foldl (fun n s => if isCiqStep3 s then n + 1 else n) 0
  let ls := c.steps.foldl (fun n s => if isLitStep3 s then n + 1 else n) 0
  let pe := c.eqs.foldl (fun n q => if isPrimEq3 q then n + 1 else n) 0
  let ce := c.eqs.foldl (fun n q => if isCiqEq3 q then n + 1 else n) 0
  let le := c.eqs.foldl (fun n q => if isLitEq3 q then n + 1 else n) 0
  let pd := c.decls.foldl (fun n d => if isPrimDecl3 d then n + 1 else n) 0
  let cd := c.decls.foldl (fun n d => if isCiqDecl3 d then n + 1 else n) 0
  let md := c.decls.foldl (fun n d => if isMiDecl3 d then n + 1 else n) 0
  let actualPrim := ps + pe + pd
  let actualCiq := cd + cs + ce
  let actualLit := ls + le
  let flagsOk := match mode with
    | .standardOnly =>
      h.nPrim == 0 && h.nCiq == 0 && h.nLit == 0 && h.nMnInd == 0 &&
        actualPrim == 0 && actualCiq == 0 && actualLit == 0 && md == 0 &&
        !c.hasProjExpr && !c.hasLitExpr
    | .standardCiq =>
      h.nPrim == 0 && h.nCiq == actualCiq && h.nLit == 0 && h.nMnInd == 0 &&
        actualPrim == 0 && actualLit == 0 && md == 0 && !c.hasLitExpr
    | .standardCiq3 =>
      h.nPrim == 0 && actualPrim == 0 &&
        h.nCiq == actualCiq && h.nLit == actualLit && h.nMnInd == md
    | .allowPrim =>
      h.nPrim == actualPrim && h.nCiq == actualCiq && h.nLit == actualLit && h.nMnInd == md
  if !(countsOk && flagsOk) then none
  else
    let envArr := Array.replicate c.nmCount none
    let mem : Memo2 := ⟨Array.replicate c.steps.size none, Array.replicate c.eqs.size none, 0⟩
    checkDecls3 mode c (c.steps.size + c.eqs.size + 1) envArr none (fun _ => none)
      { ciqSteps := cs, ciqEqs := ce, litItems := actualLit,
        primSteps := ps, primEqs := pe } mem c.decls.toList

def checkCertV3 (mode : CIQ3Mode) (c : Cert3) : Bool := (checkCertV3Stats mode c).isSome

end LambKernelV2.CertCIQ2
