import LambKernel.Kernel.CheckInductBase

/-!
Recursor generation, executable admission and its proof for mutual and
nested inductive blocks. Original and specialized families share a
telescope of parameters, motives and minors. Each recursor then takes
its own indices and major premise.
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.IR
open LambKernel.Calculus

/-! ### De Bruijn Recursor, Iota Rule, Projection & Eta Builders -/

def wrapForalls (binders : List KBinder) (body : KExpr) : KExpr :=
  binders.foldr (fun b acc => .forallE b.name b.bi b.ty acc) body

def wrapLams (binders : List KBinder) (body : KExpr) : KExpr :=
  binders.foldr (fun b acc => .lam b.name b.bi b.ty acc) body

def bvarsRev (count offset : Nat) : List KExpr :=
  (List.range count).map (fun i => .bvar (offset + (count - 1 - i)))

def bvarsFwd (count offset : Nat) : List KExpr :=
  (List.range count).map (fun i => .bvar (offset + i))

/-- Instantiate an inductive or one of its constructors under extra binders. -/
def FamilyInstance.apply (inst : FamilyInstance) (n : KName) (depth : Nat)
    (args : List KExpr) : KExpr :=
  KExpr.mkApps (.const n inst.levels) (inst.params.map (fun p => p.lift depth 0) ++ args)

def buildMotiveType (indName : KName) (inst : FamilyInstance)
    (idxBinders : List KBinder) (motiveSort : KExpr) : KExpr :=
  let X := idxBinders.length
  let majorTy := inst.apply indName X (bvarsRev X 0)
  wrapForalls idxBinders (.forallE .anon .default majorTy motiveSort)

def buildIhType (numMotives numFields : Nat) (rf : RecFieldInfo) : KExpr :=
  let B := rf.binders.length
  let liftF := numFields - rf.fieldIdx
  let shiftExpr (depth : Nat) (e : KExpr) : KExpr :=
    (e.lift numMotives (rf.fieldIdx + depth)).lift liftF depth
  let binders' := (rf.binders.zipIdx).map (fun p => { p.1 with ty := shiftExpr p.2 p.1.ty })
  let fApplied := KExpr.mkApps (.bvar (B + numFields - 1 - rf.fieldIdx)) (bvarsRev B 0)
  let tidxs' := rf.targetIndices.map (shiftExpr B)
  let mot := KExpr.bvar (B + numFields + numMotives - 1 - rf.targetIdx)
  wrapForalls binders' (.app (KExpr.mkApps mot tidxs') fApplied)

def buildMinorType (numMotives : Nat) (inst : FamilyInstance)
    (c : ParsedCtorInfo) : KExpr :=
  let F := c.fields.length
  let ctorVal := inst.apply c.name (F + numMotives) (bvarsRev F 0)
  let retIdxs := c.retIndices.map (fun e => e.lift numMotives F)
  let baseRet : KExpr := .app (KExpr.mkApps (.bvar (F + numMotives - 1 - c.indIdx)) retIdxs) ctorVal
  let withIhs :=
    (c.recFields.zipIdx).foldr (fun p acc =>
      .forallE .anon .default ((buildIhType numMotives F p.1).lift p.2 0) acc)
      (baseRet.lift c.recFields.length 0)
  let fBinders := (c.fields.zipIdx).map (fun p => { p.1 with ty := p.1.ty.lift numMotives p.2 })
  wrapForalls fBinders withIhs

def buildRecType (paramBinders : List KBinder) (motiveTys minorTys : List KExpr)
    (indName : KName) (inst : FamilyInstance) (indIdx : Nat) (idxBinders : List KBinder) :
    KExpr :=
  let M := motiveTys.length
  let N := minorTys.length
  let X := idxBinders.length
  let majorTy := inst.apply indName (X + M + N) (bvarsRev X 0)
  let motApp := .app (KExpr.mkApps (.bvar (1 + X + N + M - 1 - indIdx)) (bvarsRev X 1)) (.bvar 0)
  let idxBinders' := (idxBinders.zipIdx).map (fun p => { p.1 with ty := p.1.ty.lift (M + N) p.2 })
  let withIdxs := wrapForalls idxBinders' (.forallE .anon .default majorTy motApp)
  let withMinors :=
    (minorTys.zipIdx).foldr (fun p acc => .forallE .anon .default (p.1.lift p.2 0) acc) withIdxs
  let withMotives :=
    (motiveTys.zipIdx).foldr (fun p acc => .forallE .anon .implicit (p.1.lift p.2 0) acc) withMinors
  wrapForalls paramBinders withMotives

def reindexForSubstList (numParams numFields baseField : Nat) : Nat -> KExpr -> KExpr
  | cutoff, .bvar k =>
    if k < cutoff then .bvar k
    else
      let rel := k - cutoff
      if rel < numFields then .bvar (cutoff + baseField + (numFields - 1 - rel))
      else if rel < numFields + numParams then
        .bvar (cutoff + (numParams - 1 - (rel - numFields)))
      else .bvar k
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | cutoff, .app f a =>
    .app (reindexForSubstList numParams numFields baseField cutoff f)
      (reindexForSubstList numParams numFields baseField cutoff a)
  | cutoff, .lam n bi t b =>
    .lam n bi (reindexForSubstList numParams numFields baseField cutoff t)
      (reindexForSubstList numParams numFields baseField (cutoff + 1) b)
  | cutoff, .forallE n bi t b =>
    .forallE n bi (reindexForSubstList numParams numFields baseField cutoff t)
      (reindexForSubstList numParams numFields baseField (cutoff + 1) b)
  | cutoff, .letE n nd t v b =>
    .letE n nd (reindexForSubstList numParams numFields baseField cutoff t)
      (reindexForSubstList numParams numFields baseField cutoff v)
      (reindexForSubstList numParams numFields baseField (cutoff + 1) b)
  | _, .litNat k => .litNat k
  | _, .litStr s => .litStr s
  | cutoff, .proj tn i s => .proj tn i (reindexForSubstList numParams numFields baseField cutoff s)

/-- Read the parameter, motive and minor domains from the generated
recursor type. A Pi binder at depth i sees the preceding slots in reverse
order, while substitution into a rule uses application order. -/
def recPrefixDomains : Nat → Nat → KExpr → KCtx
  | n + 1, i, .forallE _ _ ty body =>
    reindexForSubstList i 0 0 0 ty :: recPrefixDomains n (i + 1) body
  | _, _, _ => []

/-- A constructor field may depend on parameters and earlier fields.
The recursor inserts motives and minors between those two groups. -/
def fieldDomains (numParams baseField : Nat) (fields : List KBinder) : KCtx :=
  fields.zipIdx.map fun p => reindexForSubstList numParams p.2 baseField 0 p.1.ty

def buildIhRhs (numParams baseField : Nat)
    (recNames : List KName) (recLvls : List KLevel) (rf : RecFieldInfo) : KExpr :=
  let B := rf.binders.length
  let tgtRec := recNames.getD rf.targetIdx .anon
  let prefixBvars := bvarsFwd baseField B
  let tidxs := rf.targetIndices.map (reindexForSubstList numParams rf.fieldIdx baseField B)
  let fApp := KExpr.mkApps (.bvar (B + baseField + rf.fieldIdx)) (bvarsRev B 0)
  let call := KExpr.mkApps (.const tgtRec recLvls) (prefixBvars ++ tidxs ++ [fApp])
  let binders' :=
    (rf.binders.zipIdx).map (fun p =>
      { p.1 with ty := reindexForSubstList numParams rf.fieldIdx baseField p.2 p.1.ty })
  wrapLams binders' call

/-- The constructor fixes the concrete indices on the LHS. They are matched
by conversion and are never independent arguments of the semantic equation.
For K-like rules the sole additional argument is a proof at those indices. -/
def buildRecRule (numParams numMotives : Nat) (prefixTys : KCtx) (t : KIndTypeSpec)
    (recNames : List KName) (inst : FamilyInstance) (minorIdx : Nat) (c : ParsedCtorInfo) : KRecRule :=
  let base := prefixTys.length
  let F := c.fields.length
  let recLvls := t.recLParams.map KLevel.param
  let params := inst.params.map (reindexForSubstList numParams 0 0 0)
  let fields := bvarsFwd F base
  let indices := c.retIndices.map (reindexForSubstList numParams F base 0)
  let minor := KExpr.bvar (numParams + numMotives + minorIdx)
  let head := KExpr.mkApps (.const t.recName recLvls) (bvarsFwd base 0 ++ indices)
  if t.isKLike then
    let majorTy := KExpr.mkApps (.const t.name inst.levels) (params ++ indices)
    { recName := t.recName, ctorName := c.name, lparams := t.recLParams
      argTys := prefixTys ++ [majorTy], isKLike := true
      lhs := .app head (.bvar base), rhs := minor }
  else
    let majorCtor := KExpr.mkApps (.const c.name inst.levels) (params ++ fields)
    let ihs := c.recFields.map (buildIhRhs numParams base recNames recLvls)
    { recName := t.recName, ctorName := c.name, lparams := t.recLParams
      argTys := prefixTys ++ fieldDomains numParams base c.fields, numFields := F
      lhs := .app head majorCtor, rhs := KExpr.mkApps minor (fields ++ ihs) }

def chooseMotiveParam (lp : List KName) : Nat -> Nat -> KName
  | 0, k => .str .anon ("u_" ++ toString k)
  | fuel + 1, k =>
    let cand := KName.str .anon ("u_" ++ toString k)
    if lp.contains cand then chooseMotiveParam lp fuel (k + 1) else cand

/-- A proof-irrelevant structure cannot expose data. A later proof field
is available only if its type does not mention a hidden field. The field
type has already been reindexed into substitution order. -/
private def usesHiddenSlot (hidden : List Nat) : Nat → KExpr → Bool
  | d, .bvar i => d ≤ i && hidden.contains (i - d)
  | d, .app f a => usesHiddenSlot hidden d f || usesHiddenSlot hidden d a
  | d, .lam _ _ t b | d, .forallE _ _ t b =>
    usesHiddenSlot hidden d t || usesHiddenSlot hidden (d + 1) b
  | d, .letE _ _ t v b =>
    usesHiddenSlot hidden d t || usesHiddenSlot hidden d v || usesHiddenSlot hidden (d + 1) b
  | d, .proj _ _ s => usesHiddenSlot hidden d s
  | _, _ => false

private def proofProjections (isProof : List Bool) (ps : List KProjRule) : List KProjRule :=
  let step (acc : List Nat × List KProjRule) (p : KProjRule) :=
    if isProof.getD p.fieldIdx false && !usesHiddenSlot acc.1 0 p.fieldTy then
      (acc.1, p :: acc.2)
    else ((p.numParams + p.fieldIdx) :: acc.1, acc.2)
  (ps.foldl step ([], [])).2.reverse

def buildProjRules (indName : KName) (lp : List KName) (params : List KBinder)
    (indIsProp : Bool) (c : ParsedCtorInfo) : List KProjRule :=
  let P := params.length
  let fields := fieldDomains P P c.fields
  let tys := fieldDomains 0 0 params ++ fields
  let rules := fields.zipIdx.map (fun p =>
    { typeName := indName, ctorName := c.name, lparams := lp
      numParams := P, numFields := fields.length, fieldIdx := p.2
      argTys := tys, fieldTy := p.1 : KProjRule })
  if indIsProp then proofProjections c.fieldIsProp rules else rules

def buildIndTypeSpecs (paramBinders : List KBinder) (inst : FamilyInstance)
    (recLP : List KName) (motiveTys minorTys : List KExpr)
    (parsedInds : List ParsedIndInfo) (parsedCtors : List ParsedCtorInfo)
    (allowsLarge isKLike : Bool) : List KIndTypeSpec :=
  (parsedInds.zipIdx).map (fun p =>
    let pi := p.1
    let myCtors := (parsedCtors.filter (fun c => c.indIdx == p.2)).map
      (fun c => { name := c.name, ty := c.ty : KIndCtorSpec })
    { name := pi.name, ty := pi.ty, level := pi.sortLevel, ctors := myCtors
      recName := KName.str pi.name "rec", recLParams := recLP
      recTy := buildRecType paramBinders motiveTys minorTys pi.name inst p.2 pi.indices
      isProp := pi.isProp, allowsLargeElim := allowsLarge, isKLike := isKLike })

/-- Only a specialized recursor is declared. The original type and
constructor declarations are retained for the ownership check. -/
def buildNestedSpecs (paramBinders : List KBinder) (recLP : List KName)
    (motiveTys minorTys : List KExpr) (parsedInds : List ParsedIndInfo)
    (aux : List NestedIndInfo) (allowsLarge : Bool) : List KIndTypeSpec :=
  aux.zipIdx.map fun (a, i) =>
    { name := a.key.name, ty := a.ty, level := a.sortLevel
      ctors := a.ctors.map (fun c => { name := c.name, ty := c.ty })
      recName := nestedRecName parsedInds i, recLParams := recLP
      recTy := buildRecType paramBinders motiveTys minorTys a.key.name a.key.toFamilyInstance
        (parsedInds.length + i) a.indices
      isProp := levelEquiv a.sortLevel .zero, allowsLargeElim := allowsLarge, isKLike := false }

def buildIndAuxRules (lp : List KName) (params : List KBinder) (indIsProp isStruct : Bool)
    (parsedInds : List ParsedIndInfo) (parsedCtors : List ParsedCtorInfo) :
    Prod (List KProjRule) (List KStructEtaRule) :=
  let anyRec := parsedCtors.any (fun c => !c.recFields.isEmpty)
  let projs :=
    if isStruct then match parsedInds, parsedCtors with
      | [pi], [c] => buildProjRules pi.name lp params indIsProp c
      | _, _ => []
    else []
  let etas :=
    if isStruct && !indIsProp && !anyRec then match parsedInds, parsedCtors with
      | [pi], [c] =>
        [{ typeName := pi.name, ctorName := c.name, lparams := lp
           numParams := params.length, numFields := c.fields.length }]
      | _, _ => []
    else []
  (projs, etas)

/-- Only a single inductive may serve as an outer family. This table
is used exclusively for nested specialization. -/
def buildIndMetas (lp : List KName) (numParams : Nat)
    (parsedInds : List ParsedIndInfo) (parsedCtors : List ParsedCtorInfo)
    (allowsLarge isKLike isStruct isNested : Bool) : List IndMeta :=
  if parsedInds.length != 1 then [] else
  (parsedInds.zipIdx).map (fun p =>
    let pi := p.1
    let myCtors := (parsedCtors.filter (fun c => c.indIdx == p.2)).map
      (fun c => (c.name, (c.ty, c.fields.length)))
    { name := pi.name, lparams := lp, numParams := numParams, numIndices := pi.indices.length
      ctors := myCtors, isProp := pi.isProp, allowsLargeElim := allowsLarge
      isKLike := isKLike, isStruct := isStruct, isNested := isNested })

/-- All recursors have the same initial telescope. Read it once, before
each rule adds its own constructor fields. -/
def buildRecRules (P M : Nat) (types : List KIndTypeSpec)
    (ctors : List (FamilyInstance × ParsedCtorInfo)) : List KRecRule :=
  match types with
  | [] => []
  | first :: _ =>
    let prefixTys := recPrefixDomains (P + M + ctors.length) 0 first.recTy
    let recNames := types.map KIndTypeSpec.recName
    ctors.zipIdx.filterMap fun ((inst, c), i) =>
      types[c.indIdx]?.map fun t => buildRecRule P M prefixTys t recNames inst i c

def buildIndSpec (lp : List KName) (paramBinders : List KBinder) (indIsProp : Bool)
    (parsedInds : List ParsedIndInfo) (parsedCtors : List ParsedCtorInfo) (isNested : Bool)
    (aux : List NestedIndInfo := []) : Prod KIndSpec (List IndMeta) :=
  let P := paramBinders.length
  let inst : FamilyInstance := ⟨lp.map KLevel.param, bvarsRev P 0⟩
  let M := parsedInds.length + aux.length
  let ctors := parsedCtors.map (fun c => (inst, c)) ++
    aux.flatMap (fun a => a.ctors.map (fun c => (a.key.toFamilyInstance, c)))
  let N := ctors.length
  let allowsLarge := !indIsProp || (M == 1 && (N == 0 ||
    (N == 1 && match parsedCtors with | [c] => !c.nonPropNonIdx | _ => false)))
  let isKLike := indIsProp && M == 1 && N == 1 &&
    match parsedCtors with | [c] => c.fields.isEmpty | _ => false
  let (recLP, motiveSort) :=
    if allowsLarge then
      let um := chooseMotiveParam lp (lp.length + 2) 1; (um :: lp, KExpr.sort (.param um))
    else (lp, KExpr.sort .zero)
  let motiveTys := parsedInds.map (fun pi => buildMotiveType pi.name inst pi.indices motiveSort) ++
    aux.map (fun a => buildMotiveType a.key.name a.key.toFamilyInstance a.indices motiveSort)
  let minorTys := ctors.map (fun (family, c) => buildMinorType M family c)
  let types :=
    buildIndTypeSpecs paramBinders inst recLP motiveTys minorTys parsedInds parsedCtors allowsLarge isKLike
  let nestedRecs := buildNestedSpecs paramBinders recLP motiveTys minorTys parsedInds aux allowsLarge
  let recRules := buildRecRules P M (types ++ nestedRecs) ctors
  let isStruct := parsedCtors.length == 1 && match parsedInds with | [pi] => pi.indices.isEmpty | _ => false
  let (projRules, etaRules) := buildIndAuxRules lp paramBinders indIsProp isStruct parsedInds parsedCtors
  let metas := buildIndMetas lp P parsedInds parsedCtors allowsLarge isKLike isStruct isNested
  ({ lparams := lp, numParams := P, types, recRules, projRules, etaRules, isNested, nestedRecs }, metas)

def extractRawIndTypes (t : ResolvedTables) (s : Nat) :
    Nat -> List (Prod KName (Prod KExpr (List (Prod KName KExpr))))
  | 0 => []
  | rem + 1 =>
    let it := t.raw.indTypes.getD s (.mk 0 0 0 0)
    let ctors := (List.range it.ctorLen.toNat).map (fun ci =>
      let c := t.raw.indCtors.getD (it.ctorStart.toNat + ci) (.mk 0 0)
      (t.getName c.name, t.getExpr c.ty))
    (t.getName it.name, (t.getExpr it.ty, ctors)) :: extractRawIndTypes t (s + 1) rem

def collectIndBlockNames (rawTypes : List (Prod KName (Prod KExpr (List (Prod KName KExpr))))) :
    List KName :=
  rawTypes.foldr (fun it acc =>
    it.1 :: (it.2.2.map Prod.fst) ++ (.str it.1 "rec" :: acc)) []

def checkIndPreconditions (st : ArenaKernelState) (lp : List KName) (isUnsafe : Bool)
    (rawTypes : List (Prod KName (Prod KExpr (List (Prod KName KExpr))))) :
    Except ErrorKind Unit :=
  let allNames := collectIndBlockNames rawTypes
  if rawTypes.isEmpty then .error .invalidInduct
  else if !(listNodupBool lp) then .error .duplicateLevelParam
  else if !(listNodupBool allNames) || !(allNames.all (checkNotDeclared st)) then
    .error .alreadyDeclared
  else if !(rawTypes.all (fun it =>
      it.2.1.isClosed && checkExprLevelParams lp it.2.1 &&
      it.2.2.all (fun c => c.2.isClosed && checkExprLevelParams lp c.2))) then
    .error .unknownLevelParam
  else if isUnsafe then .ok ()
  else
    let allExprs := rawTypes.foldr (fun it acc => it.2.1 :: (it.2.2.map Prod.snd) ++ acc) []
    allExprs.foldlM (fun _ e => checkExprSafety st true [] e) ()

def parseIndTypesLoop (numParams : Nat) :
    Nat -> ArenaKernelState -> List KBinder -> Option KLevel ->
    List (Prod KName (Prod KExpr (List (Prod KName KExpr)))) -> List ParsedIndInfo ->
    Except ErrorKind (Prod (List KBinder) (Prod KLevel (Prod (List ParsedIndInfo) ArenaKernelState)))
  | _, st, pbs, some u, [], acc => .ok (pbs, (u, (acc.reverse, st)))
  | _, _, _, none, [], _ => .error .invalidInduct
  | kIdx, st, pbs, sharedU, (nm, (ty, ctors)) :: rest, acc =>
    match ensureSortTop st [] ty with
    | .error err => .error err
    | .ok (_, st1) =>
      match peelParamsLoop kIdx numParams 0 st1 [] ty pbs [] with
      | .error err => .error err
      | .ok (afterP, (pbs', (Gp, st2))) =>
        match peelIndicesLoop 256 st2 Gp afterP [] with
        | .error err => .error err
        | .ok (sLvl, (idxs, st3)) =>
          let uOk := match sharedU with | some u0 => levelEquiv sLvl u0 | none => true
          if !uOk then .error .invalidInduct
          else
            let uNext := sharedU.getD sLvl
            let isP := levelEquiv sLvl .zero
            let info : ParsedIndInfo :=
              { name := nm, ty := ty, indices := idxs
                sortLevel := if isP then .zero else sLvl, isProp := isP, rawCtors := ctors }
            parseIndTypesLoop numParams (kIdx + 1) st3 pbs' (some uNext) rest (info :: acc)

def checkNestedRecWFBool (E : KEnv) (spec : KIndSpec) (t : KIndTypeSpec) : Bool :=
  let d := E.lookup t.name
  let lp := (d.map KDecl.lparams).getD []
  spec.isNested && !t.isKLike && t.recTy.isClosed && t.recTy.levelsIn t.recLParams &&
  t.recTy.usesOnly (E.addInduct spec) &&
  decide (d = some (.indDecl t.name lp t.ty)) &&
  t.ctors.all (fun c => decide (E.lookup c.name = some (.ctorDecl c.name t.name lp c.ty)))

theorem checkNestedRecWFBool_sound {E : KEnv} {spec : KIndSpec} {t : KIndTypeSpec}
    (h : checkNestedRecWFBool E spec t = true) : KNestedRecWF E spec t := by
  simp only [checkNestedRecWFBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hk⟩, hc⟩, hl⟩, hu⟩, hd⟩, hcs⟩ := h
  exact ⟨hn, hk, hc, hl, hu, _, hd, hcs⟩

def checkRecRuleWFBool (spec : KIndSpec) (E' : KEnv) (r : KRecRule) : Bool :=
  (spec.types ++ spec.nestedRecs).any (fun t =>
    r.recName == t.recName && r.lparams == t.recLParams &&
    t.ctors.any (fun c => r.ctorName == c.name) &&
    (!r.isKLike || (t.isKLike && t.isProp))) &&
  decide (r.lhs.looseBVarRange <= r.argTys.length) &&
  decide (r.rhs.looseBVarRange <= r.argTys.length) &&
  r.lhs.usesOnly E' && r.rhs.usesOnly E'

def checkIndSpecWFBool (st : ArenaKernelState) (spec : KIndSpec) : Bool :=
  let indNames := spec.types.map KIndTypeSpec.name
  let E' := st.env.addInduct spec
  !(spec.types.isEmpty) &&
  listNodupBool spec.lparams &&
  spec.toDecls.all (fun d => (stLookup st d.name).isNone) &&
  listNodupBool (spec.toDecls.map KDecl.name) &&
  spec.types.all (fun t =>
    t.ty.isClosed &&
    (!t.isProp || t.level == .zero) &&
    (!t.isKLike || (t.isProp && t.ctors.length == 1)) &&
    t.ctors.all (fun c => c.ty.isClosed && isStrictlyPosBool indNames c.ty)) &&
  spec.recRules.all (checkRecRuleWFBool spec E') &&
  spec.projRules.all (fun p =>
    spec.types.any (fun t => p.typeName == t.name) && p.fieldTy.usesOnly E') &&
  spec.nestedRecs.all (checkNestedRecWFBool st.env spec)

def checkInductBody (st0 : ArenaKernelState) (lp : List KName) (numParams : Nat)
    (rawTypes : List (Prod KName (Prod KExpr (List (Prod KName KExpr))))) :
    Except ErrorKind (Prod KIndSpec (Prod (List IndMeta) ArenaKernelState)) :=
  match parseIndTypesLoop numParams 0 st0 [] none rawTypes [] with
  | .error err => .error err
  | .ok (paramBinders, (indU, (parsedInds, st1))) =>
    match parseConstructors st1 lp paramBinders indU parsedInds with
    | .error err => .error err
    | .ok (ctors, aux) =>
      let (spec, metas) := buildIndSpec lp paramBinders (levelEquiv indU .zero) parsedInds ctors
        (!aux.isEmpty) aux
      .ok (spec, (metas, st1))

def checkInductDecl (t : ResolvedTables) (r : CheckRunner)
    (ls ll np is il : UInt32) (isUnsafe : Bool) : Except ErrorKind CheckRunner :=
  let lp := t.getNameList ls ll
  let rawTypes := extractRawIndTypes t is.toNat il.toNat
  match checkIndPreconditions r.safe lp isUnsafe rawTypes with
  | .error err => .error err
  | .ok () =>
    if isUnsafe then
      match checkInductBody r.getShadow lp np.toNat rawTypes with
      | .error err => .error err
      | .ok (spec, (metas, sh1)) =>
        let sh2 :=
          { sh1 with env := sh1.env.addInduct spec
                     declTable := declTableInsertMany sh1.declTable spec.toDecls
                     indMetas := metas ++ sh1.indMetas }
        let uNames := (spec.toDecls.map KDecl.name).map (fun n => (n, KSafety.unsafeDecl))
        .ok (r.commitUnsafe sh2 uNames false 0)
    else
      match checkInductBody r.safe lp np.toNat rawTypes with
      | .error err => .error err
      | .ok (spec, (metas, st1)) =>
        if !(checkIndSpecWFBool st1 spec) then .error .invalidInduct
        else
          let st2 :=
            { st1 with env := st1.env.addInduct spec
                       declTable := declTableInsertMany st1.declTable spec.toDecls
                       indMetas := metas ++ st1.indMetas }
          .ok (r.syncSafe st2 [] false (some spec))

/-! ### Soundness Proof for `checkInductDecl` -/

private theorem peelParamsLoop_inv {kIdx : Nat} :
    forall {rem pIdx : Nat} {st st' : ArenaKernelState} {G G' : KCtx} {cur cur' : KExpr}
      {expected acc res : List KBinder},
      KernelStateInv st ->
      peelParamsLoop kIdx rem pIdx st G cur expected acc = .ok (cur', (res, (G', st'))) ->
      KernelStateInv st' /\ EnvExtends st.env st'.env
  | 0, _, _, _, _, _, _, _, _, _, _, hInv, hOk => by
    unfold peelParamsLoop at hOk; injection hOk with h1; injection h1 with _ h2
    injection h2 with _ h3; injection h3 with _ hs; subst hs
    exact .intro hInv (env_extends_refl _)
  | rem + 1, pIdx, st, st', G, G', cur, cur', expected, acc, res, hInv, hOk => by
    unfold peelParamsLoop at hOk
    cases hw : whnf defaultKernelFuel true st G cur with
    | error _ => rw [hw] at hOk; cases hOk
    | ok p1 =>
      rw [hw] at hOk; cases p1 with | mk w st1 =>
      have (.intro hI1 (.intro hE1 _)) := whnf_sound hInv hw
      cases w with
      | forallE nm bi dom body =>
        dsimp only at hOk
        by_cases hk0 : (kIdx == 0) = true
        . simp only [hk0, reduceIte] at hOk
          have (.intro hI2 hE2) := peelParamsLoop_inv hI1 hOk
          exact .intro hI2 (env_extends_trans hE1 hE2)
        . simp only [hk0, Bool.false_eq_true, reduceIte] at hOk
          cases he : expected[pIdx]? with
          | none => rw [he] at hOk; cases hOk
          | some eb =>
            rw [he] at hOk; dsimp only at hOk
            cases hd : isDefEq defaultKernelFuel st1 G dom eb.ty with
            | error _ => rw [hd] at hOk; cases hOk
            | ok p2 =>
              rw [hd] at hOk; cases p2 with | mk ok2 st2 =>
              cases ok2 with
              | false => cases hOk
              | true =>
                have (.intro hI2 (.intro hE2 _)) := defeq_sound hI1 hd
                have (.intro hI3 hE3) := peelParamsLoop_inv hI2 hOk
                exact .intro hI3 (env_extends_trans (env_extends_trans hE1 hE2) hE3)
      | _ => cases hOk

private theorem peelIndicesLoop_inv :
    forall {fuel : Nat} {st st' : ArenaKernelState} {G : KCtx} {cur : KExpr}
      {acc res : List KBinder} {lvl : KLevel},
      KernelStateInv st ->
      peelIndicesLoop fuel st G cur acc = .ok (lvl, (res, st')) ->
      KernelStateInv st' /\ EnvExtends st.env st'.env
  | 0, _, _, _, _, _, _, _, _, hOk => by unfold peelIndicesLoop at hOk; cases hOk
  | fuel + 1, st, st', G, cur, acc, res, lvl, hInv, hOk => by
    unfold peelIndicesLoop at hOk
    cases hw : whnf defaultKernelFuel true st G cur with
    | error _ => rw [hw] at hOk; cases hOk
    | ok p1 =>
      rw [hw] at hOk; cases p1 with | mk w st1 =>
      have (.intro hI1 (.intro hE1 _)) := whnf_sound hInv hw
      cases w with
      | forallE nm bi dom body =>
        have (.intro hI2 hE2) := peelIndicesLoop_inv hI1 hOk
        exact .intro hI2 (env_extends_trans hE1 hE2)
      | sort l =>
        injection hOk with h1; injection h1 with _ h2; injection h2 with _ hs; subst hs
        exact .intro hI1 hE1
      | _ => cases hOk

private theorem parseIndTypesLoop_sound {numParams : Nat} :
    forall {kIdx : Nat} {st st' : ArenaKernelState} {pbs pbs' : List KBinder}
      {sharedU : Option KLevel} {indU : KLevel}
      {rawTypes : List (Prod KName (Prod KExpr (List (Prod KName KExpr))))}
      {acc parsed : List ParsedIndInfo},
      KernelStateInv st ->
      (forall pi, Membership.mem acc pi -> exists u, WellTyped st.env [] pi.ty (.sort u)) ->
      parseIndTypesLoop numParams kIdx st pbs sharedU rawTypes acc = .ok (pbs', (indU, (parsed, st'))) ->
      KernelStateInv st' /\ EnvExtends st.env st'.env /\
      parsed.map ParsedIndInfo.name = acc.reverse.map ParsedIndInfo.name ++ rawTypes.map Prod.fst /\
      (forall pi, Membership.mem parsed pi -> exists u, WellTyped st'.env [] pi.ty (.sort u))
  | _, st, st', _, _, some u0, _, [], acc, _, hInv, hAcc, hOk => by
    unfold parseIndTypesLoop at hOk; injection hOk with h1; injection h1 with _ h2
    injection h2 with _ h3; injection h3 with hp hs; subst hp; subst hs
    refine .intro hInv (.intro (env_extends_refl _) (.intro (by simp) ?_))
    intro pi hMem; exact hAcc pi (List.mem_reverse.mp hMem)
  | _, _, _, _, _, none, _, [], _, _, _, _, hOk => by unfold parseIndTypesLoop at hOk; cases hOk
  | kIdx, st, st', pbs, pbs', sharedU, indU, (nm, (ty, ctors)) :: rest, acc, parsed, hInv, hAcc, hOk => by
    simp only [parseIndTypesLoop] at hOk
    cases hs : ensureSortTop st [] ty with
    | error _ => rw [hs] at hOk; cases hOk
    | ok p1 =>
      rw [hs] at hOk; cases p1 with | mk u st1 =>
      dsimp only at hOk
      have (.intro hI1 (.intro hE1 hWT1)) := ensureSortTop_sound hInv hs
      cases hp : peelParamsLoop kIdx numParams 0 st1 [] ty pbs [] with
      | error _ => rw [hp] at hOk; cases hOk
      | ok p2 =>
        rw [hp] at hOk; cases p2 with | mk afterP p2' =>
        cases p2' with | mk pbs1 p2'' => cases p2'' with | mk Gp st2 =>
        dsimp only at hOk
        have (.intro hI2 hE2) := peelParamsLoop_inv hI1 hp
        cases hi : peelIndicesLoop 256 st2 Gp afterP [] with
        | error _ => rw [hi] at hOk; cases hOk
        | ok p3 =>
          rw [hi] at hOk; cases p3 with | mk sLvl p3' => cases p3' with | mk idxs st3 =>
          dsimp only at hOk
          have (.intro hI3 hE3) := peelIndicesLoop_inv hI2 hi
          have hStep : parseIndTypesLoop numParams (kIdx + 1) st3 pbs1 (some (sharedU.getD sLvl)) rest
              ({ name := nm, ty := ty, indices := idxs,
                 sortLevel := if levelEquiv sLvl .zero = true then .zero else sLvl,
                 isProp := levelEquiv sLvl .zero, rawCtors := ctors } :: acc) =
              .ok (pbs', (indU, (parsed, st'))) := by
            cases sharedU with
            | none => simpa using hOk
            | some u0 =>
              cases hu : levelEquiv sLvl u0 with
              | false => simp [hu] at hOk
              | true => simpa [hu] using hOk
          have hE03 := env_extends_trans hE1 (env_extends_trans hE2 hE3)
          let newPi : ParsedIndInfo :=
            { name := nm, ty := ty, indices := idxs
              sortLevel := if levelEquiv sLvl .zero = true then .zero else sLvl
              isProp := levelEquiv sLvl .zero, rawCtors := ctors }
          have hAcc' : forall pi, Membership.mem (newPi :: acc) pi ->
              exists u', WellTyped st3.env [] pi.ty (.sort u') := by
            intro pi hMem
            cases hMem with
            | head => exact .intro u (wellTyped_mono (env_extends_trans hE2 hE3) hWT1)
            | tail _ hm =>
              have (.intro u' hw') := hAcc pi hm
              exact .intro u' (wellTyped_mono hE03 hw')
          have (.intro hI4 (.intro hE4 (.intro hNames hWT4))) :=
            parseIndTypesLoop_sound hI3 hAcc' hStep
          refine .intro hI4 (.intro (env_extends_trans hE03 hE4) (.intro ?_ hWT4))
          rw [hNames]; simp [newPi, List.reverse_cons, List.append_assoc]

private theorem checkIndSpecWFBool_sound {st : ArenaKernelState} {spec : KIndSpec}
    (hInv : KernelStateInv st)
    (hWT : forall t, Membership.mem spec.types t -> exists u, WellTyped st.env [] t.ty (.sort u))
    (hBool : checkIndSpecWFBool st spec = true) :
    KInductiveWF st.env spec := by
  unfold checkIndSpecWFBool at hBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at hBool
  obtain ⟨hBool, hNested⟩ := hBool
  have hFresh : forall d, Membership.mem spec.toDecls d -> st.env.lookup d.name = none := by
    intro d hd; have h0 := hBool.1.1.1.1.2 d hd
    rw [stLookup_eq hInv d.name] at h0; exact Option.isNone_iff_eq_none.mp h0
  have hTypes : forall t, Membership.mem spec.types t ->
      t.ty.isClosed = true /\ (exists u, WellTyped st.env [] t.ty (.sort u)) /\
      (t.isProp = true -> t.level = .zero) /\
      (t.isKLike = true -> t.isProp = true /\ t.ctors.length = 1) /\
      (forall c, Membership.mem t.ctors c ->
        c.ty.isClosed = true /\ KStrictlyPos (spec.types.map KIndTypeSpec.name) c.ty) := by
    intro t ht; have hT := hBool.1.1.2 t ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hT
    refine .intro hT.1.1.1 (.intro (hWT t ht) (.intro ?_ (.intro ?_ ?_)))
    . intro hp; cases hT.1.1.2 with | inl hf => rw [hp] at hf; cases hf | inr hl => exact hl
    . intro hk; cases hT.1.2 with | inl hf => rw [hk] at hf; cases hf | inr h => exact h
    . intro c hc; have hC := hT.2 c hc
      exact .intro hC.1 (isStrictlyPosBool_sound hC.2)
  have hRecs : forall r, Membership.mem spec.recRules r ->
      KRecRuleWF spec r /\
      r.lhs.usesOnly (st.env.addInduct spec) = true /\
      r.rhs.usesOnly (st.env.addInduct spec) = true := by
    intro r hr; have hR := hBool.1.2 r hr; unfold checkRecRuleWFBool at hR
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hR
    have (.intro t (.intro ht htc)) := hR.1.1.1.1
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at htc
    have (.intro c (.intro hc hcn)) := htc.1.2
    refine ⟨⟨⟨t, ht, htc.1.1.1, htc.1.1.2, ⟨c, hc, hcn⟩, ?_⟩,
      hR.1.1.1.2, hR.1.1.2⟩, hR.1.2, hR.2⟩
    intro hk; cases htc.2 with | inl hf => rw [hk] at hf; cases hf | inr hp => exact hp
  have hProjs : forall p, Membership.mem spec.projRules p ->
      (exists t, Membership.mem spec.types t /\ p.typeName = t.name) /\
      p.fieldTy.usesOnly (st.env.addInduct spec) = true := by
    intro p hp; have hP := hBool.2 p hp
    have (.intro t (.intro ht htn)) := List.any_eq_true.mp hP.1
    exact .intro (.intro t (.intro ht (beq_iff_eq.mp htn))) hP.2
  exact .intro hBool.1.1.1.1.1.1 (.intro (listNodupBool_sound hBool.1.1.1.1.1.2)
    (.intro hFresh (.intro (listNodupBool_sound hBool.1.1.1.2) (.intro hTypes
      ⟨hRecs, hProjs, fun t ht => checkNestedRecWFBool_sound (hNested t ht)⟩))))

private theorem indSpec_toDecls_noAxiom (spec : KIndSpec) :
    forall d, Membership.mem spec.toDecls d -> forall n lp ty, Ne d (.axiomDecl n lp ty) := by
  intro d hd n lp ty he
  rcases KIndSpec.mem_toDecls.mp hd with ⟨_, _, ht⟩ | hn
  · rcases ht with rfl | ⟨_, _, rfl⟩ | rfl <;> cases he
  · unfold KIndSpec.nestedDecls at hn
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn
    cases he

private theorem lookup_ind_in_toDecls {spec : KIndSpec} {t : KIndTypeSpec}
    (hNd : (spec.toDecls.map KDecl.name).Nodup)
    (ht : Membership.mem spec.types t) (E : KEnv) :
    (E.addInduct spec).lookup t.name = some (.indDecl t.name spec.lparams t.ty) := by
  have hm : KDecl.indDecl t.name spec.lparams t.ty ∈ spec.toDecls :=
    KIndSpec.mem_toDecls.mpr (.inl ⟨t, ht, .inl rfl⟩)
  exact KIndSpec.lookup_of_mem E hNd hm

private theorem extractRawIndTypes_names {t : ResolvedTables} :
    forall (s rem k : Nat), k < rem ->
      ((extractRawIndTypes t s rem).map Prod.fst).getD k .anon =
      t.getName (t.raw.indTypes.getD (s + k) (.mk 0 0 0 0)).name
  | _, 0, _, hk => by omega
  | s, rem + 1, 0, _ => by simp [extractRawIndTypes]
  | s, rem + 1, k + 1, hk => by
    simp only [extractRawIndTypes, List.map_cons, List.getD_cons_succ]
    have h1 := extractRawIndTypes_names (t := t) (s + 1) rem k (by omega)
    have hAdd : s + 1 + k = s + (k + 1) := by omega
    rw [hAdd] at h1; exact h1

private theorem mem_of_map_getD {A : Type} (xs : List A) (d : A) (k : Nat) (hk : k < xs.length) :
    Membership.mem xs (xs.getD k d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

theorem checkInductDecl_sound {raw : RawEnv} (hWF : RawEnvWF raw) {r r' : CheckRunner}
    {ls ll np is il : UInt32} {isU : Bool}
    (hDWF : RawDeclEntryWF raw (.inductDecl ls ll np is il isU))
    (hInv : KernelStateInv r.safe)
    (hOk : checkInductDecl (mkResolvedTables raw) r ls ll np is il isU = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
    RealizesSafeDecl raw r'.safe.env (.inductDecl ls ll np is il isU) := by
  unfold checkInductDecl at hOk; dsimp only at hOk
  cases hp : checkIndPreconditions r.safe _ isU _ with
  | error _ => rw [hp] at hOk; cases hOk
  | ok u0 =>
    rw [hp] at hOk; cases u0
    cases isU with
    | true =>
      simp only [reduceIte] at hOk
      cases hb : checkInductBody r.getShadow _ np.toNat _ with
      | error _ => rw [hb] at hOk; cases hOk
      | ok p1 =>
        rw [hb] at hOk; cases p1 with | mk spec p2 => cases p2 with | mk metas sh1 =>
        injection hOk with hr; subst hr
        exact .intro (commitUnsafe_inv hInv).1 (.intro (commitUnsafe_inv hInv).2 trivial)
    | false =>
      simp only [Bool.false_eq_true, reduceIte] at hOk
      cases hb : checkInductBody r.safe _ np.toNat _ with
      | error _ => rw [hb] at hOk; cases hOk
      | ok p1 =>
        rw [hb] at hOk; cases p1 with | mk spec p2 => cases p2 with | mk metas st1 =>
        dsimp only at hOk
        split at hOk; · cases hOk
        rename_i hSpecB0
        have hSpecB : checkIndSpecWFBool st1 spec = true := by
          cases h0 : checkIndSpecWFBool st1 spec <;> simp_all
        injection hOk with hr; subst hr
        unfold checkInductBody at hb
        cases hPi : parseIndTypesLoop np.toNat 0 r.safe [] none _ [] with
        | error _ => rw [hPi] at hb; cases hb
        | ok pA =>
          rw [hPi] at hb; cases pA with | mk pbs pA1 => cases pA1 with | mk indU pA2 =>
          cases pA2 with | mk parsedInds st1' =>
          dsimp only at hb
          have (.intro hI1 (.intro hE1 (.intro hNames hWT1))) :=
            parseIndTypesLoop_sound hInv (fun _ h => by cases h) hPi
          cases hCs : parseConstructors st1' ((mkResolvedTables raw).getNameList ls ll)
              pbs indU parsedInds with
          | error _ => rw [hCs] at hb; cases hb
          | ok pB =>
            rw [hCs] at hb; cases pB with | mk parsedCtors aux =>
            dsimp only at hb
            injection hb with hEqB; injection hEqB with hSpecEq hEqB2
            injection hEqB2 with _ hSt1Eq; subst hSt1Eq
            have hMemZip : forall (xs : List ParsedIndInfo) (start : Nat) (x : ParsedIndInfo) (k : Nat),
                Membership.mem (xs.zipIdx start) (x, k) -> Membership.mem xs x := by
              intro xs; induction xs with
              | nil => intro _ _ _ h; cases h
              | cons y ys ih =>
                intro start x k h; simp only [List.zipIdx_cons, List.mem_cons] at h
                cases h with
                | inl he => injection he with hxy _; subst hxy; exact List.Mem.head _
                | inr ht => exact List.Mem.tail _ (ih (start + 1) x k ht)
            have hSpecWT : forall t, Membership.mem spec.types t ->
                exists u, WellTyped st1'.env [] t.ty (.sort u) := by
              intro t ht; rw [<- hSpecEq] at ht
              unfold buildIndSpec buildIndTypeSpecs at ht; dsimp only at ht
              simp only [List.mem_map] at ht
              rcases ht with ⟨⟨pi, idx⟩, hMemZ, hEqT⟩
              rw [<- hEqT]; exact hWT1 pi (hMemZip parsedInds 0 pi idx hMemZ)
            have hIWF := checkIndSpecWFBool_sound hI1 hSpecWT hSpecB
            have hWF' := env_wf_cons_inductive hI1.envWF hIWF
            have hExtI := inductive_env_extends hIWF
            have hTbl' : DeclTableSound (st1'.env.addInduct spec)
                (declTableInsertMany st1'.declTable spec.toDecls) :=
              declTable_insertMany_sound hI1.declTableSnd spec.toDecls
            refine .intro {
              bumpInv := hI1.bumpInv, stackInv := hI1.stackInv, internInv := hI1.internInv
              levelInv := hI1.levelInv, exprInv := hI1.exprInv, envTblInv := hI1.envTblInv
              whnfMemoInv := hI1.whnfMemoInv, whnfMemoSnd := hI1.whnfMemoSnd
              defEqMemoInv := hI1.defEqMemoInv, defEqMemoSnd := hI1.defEqMemoSnd
              inferMemoInv := hI1.inferMemoInv, inferMemoSnd := hI1.inferMemoSnd
              envWF := hWF', declTableSnd := hTbl'
              whnfCacheSnd := whnfCache_mono hExtI hI1.whnfCacheSnd
              defEqCacheSnd := defEqCache_mono hExtI hI1.defEqCacheSnd
              inferCacheSnd := inferCache_mono hExtI hI1.inferCacheSnd
              natPrimOk := fun h => isAxiomIn_mono hExtI (hI1.natPrimOk h)
              axiomsTracked := fun ax hAx =>
                axiomsTracked_prepend_nonAxioms hI1 (indSpec_toDecls_noAxiom spec) ax hAx
            } (.intro (env_extends_trans hE1 hExtI) ?_)
            intro k hk
            have hNameMap : spec.types.map KIndTypeSpec.name =
                (extractRawIndTypes (mkResolvedTables raw) is.toNat il.toNat).map Prod.fst := by
              rw [<- hSpecEq]; unfold buildIndSpec buildIndTypeSpecs; dsimp only
              rw [List.map_map]
              have hZip : (parsedInds.zipIdx.map (fun x => x.1.name)) = parsedInds.map ParsedIndInfo.name := by
                have hGen : forall (xs : List ParsedIndInfo) (start : Nat),
                    (xs.zipIdx start).map (fun x => x.1.name) = xs.map ParsedIndInfo.name := by
                  intro xs; induction xs with
                  | nil => intro _; rfl
                  | cons x xs ih => intro start; simp [List.zipIdx_cons, ih]
                exact hGen parsedInds 0
              exact (List.map_congr_left (fun _ _ => rfl)).trans
                (hZip.trans (by simpa using hNames))
            have hLenRaw : (extractRawIndTypes (mkResolvedTables raw) is.toNat il.toNat).length = il.toNat := by
              have hG : forall s rem, (extractRawIndTypes (mkResolvedTables raw) s rem).length = rem := by
                intro s rem; induction rem generalizing s with
                | zero => rfl
                | succ m ih => simp [extractRawIndTypes, ih]
              exact hG is.toNat il.toNat
            have hLenSpec : spec.types.length = il.toNat := by
              have := congrArg List.length hNameMap; simp [hLenRaw] at this; exact this
            have hLtSpec : k < spec.types.length := by omega
            let defTk : KIndTypeSpec :=
              { name := .anon, ty := .sort .zero, level := .zero,
                ctors := [], recName := .anon, recLParams := [], recTy := .sort .zero,
                isProp := false, allowsLargeElim := false, isKLike := false }
            let tk := spec.types.getD k defTk
            have hTkMem : Membership.mem spec.types tk := mem_of_map_getD spec.types _ k hLtSpec
            have hTkName : tk.name =
                resolveName raw raw.names.size (raw.indTypes.getD (is.toNat + k) (.mk 0 0 0 0)).name := by
              have hGet : (spec.types.map KIndTypeSpec.name).getD k .anon = tk.name := by
                simp only [tk, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hLtSpec, Option.map_some, Option.getD_some]
              rw [<- hGet, hNameMap, extractRawIndTypes_names is.toNat il.toNat k hk]
              have hItWF := hWF.declsWF.2.1 (is.toNat + k) (by have := hDWF.2.2; omega)
              exact resolved_getName_eq hWF hItWF.2.1
            have hLk := lookup_ind_in_toDecls hIWF.2.2.2.1 hTkMem st1'.env
            rw [hTkName] at hLk
            exact .intro spec.lparams (.intro tk.ty hLk)

end LambKernel.Kernel
