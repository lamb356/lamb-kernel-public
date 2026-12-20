import LambKernel.Kernel.Infer
import LambKernel.Calculus.InductiveRules
import LambKernel.Calculus.QuotientRules

/-!
Shared runner state, preconditions and constructor parsing for the inductive
checker. Nested occurrences are collected in first-occurrence order. Expanding
their specialized constructors can discover further nested occurrences.
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.IR
open LambKernel.Calculus

/-- Default fuel for `whnf` / `isDefEq` / `inferType` (lazy knot-tying). -/
def defaultKernelFuel : Nat := 4096

/-- Pre-resolved O(N) tables for a validated `RawEnv`. -/
structure ResolvedTables where
  raw : RawEnv
  knames : Array KName
  klevels : Array KLevel
  kexprs : Array KExpr

def mkResolvedTables (raw : RawEnv) : ResolvedTables :=
  let kn := resolveAllNames raw
  let kl := resolveAllLevels raw kn
  let ke := resolveAllExprs raw kn kl
  { raw := raw, knames := kn, klevels := kl, kexprs := ke }

def ResolvedTables.getName (t : ResolvedTables) (idx : UInt32) : KName :=
  t.knames.getD idx.toNat .anon

def ResolvedTables.getExpr (t : ResolvedTables) (idx : UInt32) : KExpr :=
  t.kexprs.getD idx.toNat (.bvar 0)

def ResolvedTables.getNameList (t : ResolvedTables) (s len : UInt32) : List KName :=
  (t.raw.getNameList s len).map t.getName

theorem resolved_getName_eq {raw : RawEnv} (hWF : RawEnvWF raw) {idx : UInt32}
    (hLt : idx.toNat < raw.names.size) :
    (mkResolvedTables raw).getName idx = resolveName raw raw.names.size idx :=
  resolveAllNames_eq raw hWF idx hLt

theorem resolved_getExpr_eq {raw : RawEnv} (hWF : RawEnvWF raw) {idx : UInt32}
    (hLt : idx.toNat < raw.exprs.size) :
    (mkResolvedTables raw).getExpr idx = resolveExpr raw raw.exprs.size idx :=
  resolveAllExprs_eq raw hWF idx hLt

theorem resolved_getNameList_eq {raw : RawEnv} (hWF : RawEnvWF raw) {s len : UInt32}
    (hBnd : s.toNat + len.toNat <= raw.nameLists.size) :
    (mkResolvedTables raw).getNameList s len =
      (raw.getNameList s len).map (resolveName raw raw.names.size) := by
  unfold ResolvedTables.getNameList RawEnv.getNameList
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  simp only [Function.comp_apply]
  exact resolved_getName_eq hWF (hWF.nameListsWF (s.toNat + k) (by omega)).2

/-! ### Basic Decidable Predicates & Soundness Lemmas -/

def listNodupBool : List KName -> Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupBool xs

theorem listNodupBool_sound : forall {xs : List KName}, listNodupBool xs = true -> xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold listNodupBool at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodupBool_sound h.2⟩
    intro hMem
    have hC : xs.contains x = true := List.contains_iff_mem.mpr hMem
    rw [hC] at h; cases h.1

def checkNotDeclared (st : ArenaKernelState) (n : KName) : Bool :=
  (stLookup st n).isNone &&
  !(st.unsafeNames.any (fun p => p.1 == n)) &&
  (n != natPrimAxiomName)

theorem checkNotDeclared_sound {st : ArenaKernelState} (hInv : KernelStateInv st)
    {n : KName} (h : checkNotDeclared st n = true) :
    st.env.lookup n = none /\ n != natPrimAxiomName := by
  unfold checkNotDeclared at h
  simp only [Bool.and_eq_true] at h
  rw [stLookup_eq hInv n] at h
  exact .intro (Option.isNone_iff_eq_none.mp h.1.1) h.2

def isSorryAxName (n : KName) : Bool :=
  n == .str .anon "sorryAx"

def lookupUnsafeSafety (u : List (Prod KName KSafety)) (n : KName) : Option KSafety :=
  match u.find? (fun p => p.1 == n) with
  | some p => some p.2
  | none => none

def checkExprSafetyRec (u : List (Prod KName KSafety)) (forbidPartial : Bool)
    (allowSelf : List KName) : KExpr -> Except ErrorKind Unit
  | .bvar _ | .sort _ | .litNat _ | .litStr _ => .ok ()
  | .const n _ =>
    if allowSelf.contains n then .ok ()
    else match lookupUnsafeSafety u n with
    | some .unsafeDecl => .error .unsafeInSafe
    | some .partialDecl => if forbidPartial then .error .partialInSafe else .ok ()
    | _ => .ok ()
  | .app f a =>
    match checkExprSafetyRec u forbidPartial allowSelf f with
    | .error err => .error err
    | .ok () => checkExprSafetyRec u forbidPartial allowSelf a
  | .lam _ _ t b | .forallE _ _ t b =>
    match checkExprSafetyRec u forbidPartial allowSelf t with
    | .error err => .error err
    | .ok () => checkExprSafetyRec u forbidPartial allowSelf b
  | .letE _ _ t v b =>
    match checkExprSafetyRec u forbidPartial allowSelf t with
    | .error err => .error err
    | .ok () =>
      match checkExprSafetyRec u forbidPartial allowSelf v with
      | .error err => .error err
      | .ok () => checkExprSafetyRec u forbidPartial allowSelf b
  | .proj _ _ s => checkExprSafetyRec u forbidPartial allowSelf s

def checkExprSafety (st : ArenaKernelState) (forbidPartial : Bool)
    (allowSelf : List KName) (e : KExpr) : Except ErrorKind Unit :=
  if st.unsafeNames.isEmpty then .ok ()
  else checkExprSafetyRec st.unsafeNames forbidPartial allowSelf e

def checkStdAxiomType (st : ArenaKernelState) (n : KName) (lp : List KName) (ty : KExpr) : Bool :=
  if n == propextName then
    lp.isEmpty && ty.alphaEq propextTypeExpr &&
    hasIndDeclBool st eqName && hasIndDeclBool st iffName
  else if n == quotSoundName then
    match lp with
    | [u] => ty.alphaEq (quotSoundTypeExpr u) && st.env.hasQuot && hasIndDeclBool st eqName
    | _ => false
  else if n == classicalChoiceName then
    match lp with
    | [u] => ty.alphaEq (classicalChoiceTypeExpr u) && hasIndDeclBool st nonemptyName
    | _ => false
  else true

theorem checkStdAxiomType_sound {st : ArenaKernelState} (hInv : KernelStateInv st)
    {n : KName} {lp : List KName} {ty : KExpr} (h : checkStdAxiomType st n lp ty = true) :
    StdAxiomHasValidType st.env n lp ty := by
  unfold checkStdAxiomType at h
  refine .intro (fun hP => ?_) (.intro (fun hQ => ?_) (fun hC => ?_))
  . subst hP; simp only [beq_self_eq_true, reduceIte, Bool.and_eq_true, List.isEmpty_iff] at h
    exact .intro h.1.1.1 (.intro h.1.1.2
      (.intro (hasIndDeclBool_sound hInv h.1.2) (hasIndDeclBool_sound hInv h.2)))
  . subst hQ
    have hNe : (quotSoundName == propextName) = false := by decide
    simp only [hNe, Bool.false_eq_true, reduceIte, beq_self_eq_true] at h
    cases lp with
    | nil => cases h
    | cons u rest =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        simp only [Bool.and_eq_true] at h
        exact .intro u (.intro rfl (.intro h.1.1 (.intro h.1.2 (hasIndDeclBool_sound hInv h.2))))
  . subst hC
    have hNe1 : (classicalChoiceName == propextName) = false := by decide
    have hNe2 : (classicalChoiceName == quotSoundName) = false := by decide
    simp only [hNe1, hNe2, Bool.false_eq_true, reduceIte, beq_self_eq_true] at h
    cases lp with
    | nil => cases h
    | cons u rest =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        simp only [Bool.and_eq_true] at h
        exact .intro u (.intro rfl (.intro h.1 (hasIndDeclBool_sound hInv h.2)))

/-! ### Syntactic Strict Positivity Checker (`KStrictlyPos`) -/

def isStrictlyPosArgBool (inds : List KName) : KExpr -> Bool
  | .forallE _ _ dom cod => !(dom.mentionsAny inds) && isStrictlyPosArgBool inds cod
  | .app f a => isStrictlyPosArgBool inds f && isStrictlyPosArgBool inds a
  | .const n _ => !(KExpr.mentionsAny inds (.const n [])) || inds.contains n
  | e => !(e.mentionsAny inds)

def isStrictlyPosTargetBool (inds : List KName) (e : KExpr) : Bool :=
  if !(e.mentionsAny inds) then true
  else match (splitAppSpine e).1 with
    | .const n _ => inds.contains n
    | _ => false

def isStrictlyPosBool (inds : List KName) : KExpr -> Bool
  | .forallE _ _ dom cod => isStrictlyPosArgBool inds dom && isStrictlyPosBool inds cod
  | .letE _ _ ty val body =>
    !(ty.mentionsAny inds) && !(val.mentionsAny inds) && isStrictlyPosBool inds body
  | e => isStrictlyPosTargetBool inds e

theorem isStrictlyPosArgBool_sound {inds : List KName} :
    forall {e : KExpr}, isStrictlyPosArgBool inds e = true -> KStrictlyPosArg inds e
  | .forallE _ _ dom cod, h => by
    unfold isStrictlyPosArgBool at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .intro h.1 (isStrictlyPosArgBool_sound h.2)
  | .app f a, h => by
    unfold isStrictlyPosArgBool at h; simp only [Bool.and_eq_true] at h
    exact .intro (isStrictlyPosArgBool_sound h.1) (isStrictlyPosArgBool_sound h.2)
  | .const n us, h => by
    unfold isStrictlyPosArgBool at h; simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    cases h with
    | inl h0 => exact Or.inl (by unfold KExpr.mentionsAny KExpr.mentionsConst at h0 |-; exact h0)
    | inr hm => exact Or.inr (.intro n (.intro us (.intro (List.contains_iff_mem.mp hm) rfl)))
  | .bvar _, h | .sort _, h | .lam _ _ _ _, h | .letE _ _ _ _ _, h
  | .litNat _, h | .litStr _, h | .proj _ _ _, h => by
    unfold isStrictlyPosArgBool at h; simp only [Bool.not_eq_true'] at h; exact Or.inl h

private theorem isStrictlyPosTargetBool_sound {inds : List KName} {e : KExpr}
    (h : isStrictlyPosTargetBool inds e = true) :
    e.mentionsAny inds = false \/
    exists n us args, Membership.mem inds n /\ e = KExpr.mkApps (.const n us) args := by
  unfold isStrictlyPosTargetBool at h
  split at h
  . rename_i hN; simp only [Bool.not_eq_true'] at hN; exact Or.inl hN
  . have hSp := mkApps_splitAppSpine e
    cases hs : (splitAppSpine e).1 with
    | const n us =>
      rw [hs] at h hSp
      exact Or.inr (.intro n (.intro us (.intro (splitAppSpine e).2
        (.intro (List.contains_iff_mem.mp h) hSp.symm))))
    | _ => rw [hs] at h; cases h

theorem isStrictlyPosBool_sound {inds : List KName} :
    forall {e : KExpr}, isStrictlyPosBool inds e = true -> KStrictlyPos inds e
  | .forallE _ _ dom cod, h => by
    unfold isStrictlyPosBool at h; simp only [Bool.and_eq_true] at h
    exact .intro (isStrictlyPosArgBool_sound h.1) (isStrictlyPosBool_sound h.2)
  | .letE _ _ ty val body, h => by
    unfold isStrictlyPosBool at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .intro h.1.1 (.intro h.1.2 (isStrictlyPosBool_sound h.2))
  | .bvar _, h | .sort _, h | .const _ _, h | .app _ _, h | .lam _ _ _ _, h
  | .litNat _, h | .litStr _, h | .proj _ _ _, h =>
    isStrictlyPosTargetBool_sound h

/-! ### Runner State & Top-Level Typing Helpers -/

structure CheckRunner where
  safe : ArenaKernelState
  shadow : ArenaKernelState
  hasUnsafe : Bool
  rawAxiomsCount : Nat
  declsChecked : Nat

def initCheckRunner (st : ArenaKernelState) : CheckRunner :=
  { safe := st, shadow := st, hasUnsafe := false, rawAxiomsCount := 0, declsChecked := 0 }

def CheckRunner.getShadow (r : CheckRunner) : ArenaKernelState :=
  if r.hasUnsafe then r.shadow else r.safe

def declTableInsertMany (tbl : DeclTable) (ds : List KDecl) : DeclTable :=
  ds.foldr (fun d acc => declTableInsert acc d) tbl

def syncShadowState (sh st' : ArenaKernelState) (extraDecls : List KDecl)
    (addQuot : Bool) (spec : Option KIndSpec) : ArenaKernelState :=
  let sh1 := match spec with
    | some sp =>
      -- Import the newly checked block without dropping older unsafe metadata.
      let names := sp.types.map KIndTypeSpec.name
      let added := st'.indMetas.takeWhile (fun (m : IndMeta) => names.contains m.name)
      { sh with env := sh.env.addInduct sp
                declTable := declTableInsertMany sh.declTable sp.toDecls
                indMetas := added ++ sh.indMetas }
    | none =>
      if addQuot then
        let qs : KQuotSpec := {}
        { sh with env := sh.env.addQuot qs
                  declTable := declTableInsertMany sh.declTable qs.toDecls }
      else
        { sh with env := { sh.env with decls := extraDecls ++ sh.env.decls }
                  declTable := declTableInsertMany sh.declTable extraDecls }
  { sh1 with usedNatPrim := st'.usedNatPrim, hasSorryAx := st'.hasSorryAx }

def CheckRunner.syncSafe (r : CheckRunner) (st' : ArenaKernelState)
    (extraDecls : List KDecl) (addQuot : Bool) (spec : Option KIndSpec) : CheckRunner :=
  let sh' := if !r.hasUnsafe then r.shadow else syncShadowState r.shadow st' extraDecls addQuot spec
  { r with safe := st', shadow := sh', declsChecked := r.declsChecked + 1 }

def CheckRunner.commitUnsafe (r : CheckRunner) (sh' : ArenaKernelState)
    (newUnsafe : List (Prod KName KSafety)) (sorryHit : Bool) (axInc : Nat) : CheckRunner :=
  { safe :=
      { r.safe with unsafeNames := newUnsafe ++ r.safe.unsafeNames
                    hasSorryAx := r.safe.hasSorryAx || sorryHit }
    shadow :=
      { sh' with unsafeNames := newUnsafe ++ sh'.unsafeNames
                 hasSorryAx := sh'.hasSorryAx || sorryHit }
    hasUnsafe := true
    rawAxiomsCount := r.rawAxiomsCount + axInc
    declsChecked := r.declsChecked + 1 }

def ensureSortTop (st : ArenaKernelState) (G : KCtx) (e : KExpr) :
    Except ErrorKind (Prod KLevel ArenaKernelState) :=
  ensureSortOps (kernelOps defaultKernelFuel) st G e

theorem ensureSortTop_sound {st st' : ArenaKernelState} {G : KCtx} {e : KExpr} {u : KLevel}
    (hInv : KernelStateInv st) (hOk : ensureSortTop st G e = .ok (u, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env G e (.sort u) :=
  ensureSortOps_sound (kernelOps_sound defaultKernelFuel) hInv hOk

def checkValHasType (st : ArenaKernelState) (val ty : KExpr) :
    Except ErrorKind ArenaKernelState :=
  match inferType defaultKernelFuel st [] val with
  | .error err => .error err
  | .ok (vty, st1) =>
    match isDefEq defaultKernelFuel st1 [] vty ty with
    | .error err => .error err
    | .ok (false, _) => .error .declTypeMismatch
    | .ok (true, st2) => .ok st2

theorem checkValHasType_sound {st st' : ArenaKernelState} {val ty : KExpr} {u : KLevel}
    (hInv : KernelStateInv st) (hTy : WellTyped st.env [] ty (.sort u))
    (hOk : checkValHasType st val ty = .ok st') :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ WellTyped st'.env [] val ty := by
  unfold checkValHasType at hOk
  cases hi : inferType defaultKernelFuel st [] val with
  | error err => rw [hi] at hOk; cases hOk
  | ok p1 =>
    rw [hi] at hOk; cases p1 with | mk vty st1 =>
    dsimp only at hOk
    have (.intro hI1 (.intro hE1 hWT1)) := infer_sound hInv hi
    cases hd : isDefEq defaultKernelFuel st1 [] vty ty with
    | error err => rw [hd] at hOk; cases hOk
    | ok p2 =>
      rw [hd] at hOk; cases p2 with | mk eqOk st2 =>
      cases eqOk with
      | false => cases hOk
      | true =>
        have (.intro hI2 (.intro hE2 hDE2)) := defeq_sound hI1 hd
        injection hOk with hs; subst hs
        have hE := env_extends_trans hE1 hE2
        exact .intro hI2 (.intro hE
          (WellTyped.conv (wellTyped_mono hE2 hWT1) hDE2 (wellTyped_mono hE hTy)))

theorem declTable_insertMany_sound {E : KEnv} {tbl : DeclTable}
    (hS : DeclTableSound E tbl) :
    forall (ds : List KDecl),
      DeclTableSound { E with decls := ds ++ E.decls } (declTableInsertMany tbl ds)
  | [] => hS
  | d :: rest =>
    declTable_insert_sound (d := d) (declTable_insertMany_sound hS rest)

theorem commitUnsafe_inv {r : CheckRunner} {sh' : ArenaKernelState}
    {us : List (Prod KName KSafety)} {hs : Bool} {ai : Nat}
    (hInv : KernelStateInv r.safe) :
    KernelStateInv (r.commitUnsafe sh' us hs ai).safe /\
    EnvExtends r.safe.env (r.commitUnsafe sh' us hs ai).safe.env :=
  .intro {
    bumpInv := hInv.bumpInv, stackInv := hInv.stackInv, internInv := hInv.internInv
    levelInv := hInv.levelInv, exprInv := hInv.exprInv, envTblInv := hInv.envTblInv
    whnfMemoInv := hInv.whnfMemoInv, whnfMemoSnd := hInv.whnfMemoSnd
    defEqMemoInv := hInv.defEqMemoInv, defEqMemoSnd := hInv.defEqMemoSnd
    inferMemoInv := hInv.inferMemoInv, inferMemoSnd := hInv.inferMemoSnd
    envWF := hInv.envWF, declTableSnd := hInv.declTableSnd
    whnfCacheSnd := hInv.whnfCacheSnd, defEqCacheSnd := hInv.defEqCacheSnd
    inferCacheSnd := hInv.inferCacheSnd
    natPrimOk := hInv.natPrimOk, axiomsTracked := hInv.axiomsTracked
  } (env_extends_refl _)

theorem axiomsTracked_prepend_nonAxioms {st : ArenaKernelState} {ds : List KDecl}
    (hInv : KernelStateInv st)
    (hNoAx : forall d, Membership.mem ds d -> forall n lp ty, Ne d (.axiomDecl n lp ty)) :
    forall ax, IsAxiomIn { st.env with decls := ds ++ st.env.decls } ax ->
      Membership.mem st.usedAxioms ax := by
  induction ds with
  | nil => exact hInv.axiomsTracked
  | cons d rest ih =>
    intro ax (.intro lp (.intro ty hL))
    unfold KEnv.lookup at hL; dsimp only at hL
    rw [List.cons_append, List.find?_cons] at hL
    cases he : (d.name == ax) with
    | true =>
      rw [he] at hL; dsimp only at hL; injection hL with hEq
      exact absurd hEq (hNoAx d (List.Mem.head _) ax lp ty)
    | false =>
      rw [he] at hL; dsimp only at hL
      exact ih (fun d' hd => hNoAx d' (List.Mem.tail _ hd)) ax (.intro lp (.intro ty hL))

/-! ### Inductive Checking Structures & Positivity / Universe Helpers -/

structure KBinder where
  name : KName
  bi : KBinderInfo
  ty : KExpr

/-- A concrete instance of a family, in the context of the uniform
parameters of the inductive being checked. -/
structure FamilyInstance where
  levels : List KLevel
  params : List KExpr

structure NestedKey extends FamilyInstance where
  name : KName

structure RecFieldInfo where
  fieldIdx : Nat
  binders : List KBinder
  targetIdx : Nat
  targetIndices : List KExpr

structure ParsedCtorInfo where
  indIdx : Nat
  name : KName
  ty : KExpr
  fields : List KBinder
  recFields : List RecFieldInfo
  retIndices : List KExpr
  nonPropNonIdx : Bool
  fieldIsProp : List Bool

/-- One auxiliary motive and its constructor minors. `ty` is the
original declaration type. The index and field binders are specialized. -/
structure NestedIndInfo where
  key : NestedKey
  ty : KExpr
  indices : List KBinder
  ctors : List ParsedCtorInfo
  sortLevel : KLevel

structure ParsedIndInfo where
  name : KName
  ty : KExpr
  indices : List KBinder
  sortLevel : KLevel
  isProp : Bool
  rawCtors : List (Prod KName KExpr)

def exprMentionsAnyWhnf : Nat -> ArenaKernelState -> KCtx -> KExpr -> List KName ->
    Except ErrorKind (Prod Bool ArenaKernelState)
  | 0, _, _, _, _ => .error .stackOverflow
  | fuel + 1, st, G, e, targets =>
    if !(e.mentionsAny targets) then .ok (false, st)
    else match whnf defaultKernelFuel true st G e with
    | .error err => .error err
    | .ok (w, st1) =>
      if !(w.mentionsAny targets) then .ok (false, st1)
      else match w with
      | .const n _ => .ok (targets.contains n, st1)
      | .app f a =>
        match exprMentionsAnyWhnf fuel st1 G f targets with
        | .error err => .error err
        | .ok (true, st2) => .ok (true, st2)
        | .ok (false, st2) => exprMentionsAnyWhnf fuel st2 G a targets
      | .lam _ _ ty body | .forallE _ _ ty body =>
        match exprMentionsAnyWhnf fuel st1 G ty targets with
        | .error err => .error err
        | .ok (true, st2) => .ok (true, st2)
        | .ok (false, st2) => exprMentionsAnyWhnf fuel st2 (ty :: G) body targets
      | .letE _ _ ty val body =>
        match exprMentionsAnyWhnf fuel st1 G ty targets with
        | .error err => .error err
        | .ok (true, st2) => .ok (true, st2)
        | .ok (false, st2) =>
          match exprMentionsAnyWhnf fuel st2 G val targets with
          | .error err => .error err
          | .ok (true, st3) => .ok (true, st3)
          | .ok (false, st3) => exprMentionsAnyWhnf fuel st3 G (body.subst 0 val) targets
      | .proj _ _ s => exprMentionsAnyWhnf fuel st1 G s targets
      | _ => .ok (false, st1)

def anyExprMentionsWhnf (st : ArenaKernelState) (G : KCtx) (targets : List KName) :
    List KExpr -> Except ErrorKind (Prod Bool ArenaKernelState)
  | [] => .ok (false, st)
  | e :: es =>
    match exprMentionsAnyWhnf 256 st G e targets with
    | .error err => .error err
    | .ok (true, st1) => .ok (true, st1)
    | .ok (false, st1) => anyExprMentionsWhnf st1 G targets es

def peelParamsLoop (kIdx : Nat) :
    Nat -> Nat -> ArenaKernelState -> KCtx -> KExpr -> List KBinder -> List KBinder ->
    Except ErrorKind (Prod KExpr (Prod (List KBinder) (Prod KCtx ArenaKernelState)))
  | 0, _, st, G, cur, _, acc => .ok (cur, (acc.reverse, (G, st)))
  | rem + 1, pIdx, st, G, cur, expected, acc =>
    match whnf defaultKernelFuel true st G cur with
    | .error err => .error err
    | .ok (.forallE nm bi dom body, st1) =>
      if kIdx == 0 then
        peelParamsLoop kIdx rem (pIdx + 1) st1 (dom :: G) body expected ({ name := nm, bi := bi, ty := dom } :: acc)
      else match expected[pIdx]? with
      | none => .error .invalidInduct
      | some eb =>
        match isDefEq defaultKernelFuel st1 G dom eb.ty with
        | .error err => .error err
        | .ok (false, _) => .error .invalidInduct
        | .ok (true, st2) =>
          peelParamsLoop kIdx rem (pIdx + 1) st2 (eb.ty :: G) body expected (eb :: acc)
    | .ok (_, _) => .error .invalidInduct

def peelIndicesLoop :
    Nat -> ArenaKernelState -> KCtx -> KExpr -> List KBinder ->
    Except ErrorKind (Prod KLevel (Prod (List KBinder) ArenaKernelState))
  | 0, _, _, _, _ => .error .invalidInduct
  | fuel + 1, st, G, cur, acc =>
    match whnf defaultKernelFuel true st G cur with
    | .error err => .error err
    | .ok (.forallE nm bi dom body, st1) =>
      peelIndicesLoop fuel st1 (dom :: G) body ({ name := nm, bi := bi, ty := dom } :: acc)
    | .ok (.sort l, st1) => .ok (levelNormalize l, (acc.reverse, st1))
    | .ok (_, _) => .error .invalidInduct

def checkUniformParams (st : ArenaKernelState) (G : KCtx) (numParams shiftBase : Nat) :
    Nat -> List KExpr -> Except ErrorKind (Prod Bool ArenaKernelState)
  | _, [] => .ok (true, st)
  | pIdx, a :: rest =>
    let expected := KExpr.bvar (shiftBase + (numParams - 1 - pIdx))
    match isDefEq defaultKernelFuel st G a expected with
    | .error err => .error err
    | .ok (false, st1) => .ok (false, st1)
    | .ok (true, st1) => checkUniformParams st1 G numParams shiftBase (pIdx + 1) rest

def findIndIdxAux (target : KName) : Nat -> List KName -> Option Nat
  | _, [] => none
  | idx, n :: ns => if n == target then some idx else findIndIdxAux target (idx + 1) ns

/-- Move a parameter out of the preceding constructor fields and local
Pi binders. Round-tripping detects a reference to a removed slot, while
preserving locally bound variables inside the parameter itself. -/
def lowerNestedParam (depth : Nat) (e : KExpr) : Option KExpr :=
  let p := KExpr.substList (List.replicate depth (.bvar 0)) e
  if p.lift depth 0 == e then some p else none

theorem lowerNestedParam_sound {depth : Nat} {e p : KExpr}
    (h : lowerNestedParam depth e = some p) : p.lift depth 0 = e := by
  simp only [lowerNestedParam] at h
  split at h
  · rename_i he
    injection h with hp
    subst hp; exact beq_iff_eq.mp he
  · cases h

def peelPosBinders :
    Nat -> ArenaKernelState -> KCtx -> KExpr -> List KName -> List KBinder ->
    Except ErrorKind (Prod KExpr (Prod (List KBinder) (Prod KCtx ArenaKernelState)))
  | 0, _, _, _, _, _ => .error .invalidInduct
  | fuel + 1, st, G, cur, inds, acc =>
    match whnf defaultKernelFuel true st G cur with
    | .error err => .error err
    | .ok (.forallE nm bi dom body, st1) =>
      match exprMentionsAnyWhnf 256 st1 G dom inds with
      | .error err => .error err
      | .ok (true, _) => .error .invalidInduct
      | .ok (false, st2) =>
        peelPosBinders fuel st2 (dom :: G) body inds ({ name := nm, bi := bi, ty := dom } :: acc)
    | .ok (w, st1) => .ok (w, (acc.reverse, (G, st1)))

/-- Search by head, universe instance and conversion of uniform parameters.
Indices are arguments to a motive and do not distinguish motives. -/
def findNestedKey (G : KCtx) (key : NestedKey) :
    Nat → ArenaKernelState → List NestedKey → Except ErrorKind (Option Nat × ArenaKernelState)
  | _, st, [] => .ok (none, st)
  | i, st, k :: ks => do
    if k.name != key.name || !levelListEquiv k.levels key.levels ||
        k.params.length != key.params.length then
      return ← findNestedKey G key (i + 1) st ks
    let (same, st1) ← checkDefEqPairs (kernelOps defaultKernelFuel) st G (k.params.zip key.params)
    if same then return (some i, st1)
    findNestedKey G key (i + 1) st1 ks

/-- Bound the number of auxiliary motives, as in the flat-arena checker. -/
def maxNestedTargets : Nat := 64

def internNestedKey (st : ArenaKernelState) (G : KCtx) (key : NestedKey)
    (keys : List NestedKey) : Except ErrorKind (Nat × List NestedKey × ArenaKernelState) := do
  let (slot, st1) ← findNestedKey G key 0 st keys
  if let some i := slot then return (i, keys, st1)
  if keys.length >= maxNestedTargets then throw .invalidInduct
  return (keys.length, keys ++ [key], st1)

/-- The outer family must already be registered as a single inductive.
Its universe and full index telescope are checked when its key is expanded. -/
def checkNestedOuter (st : ArenaKernelState) (G : KCtx) (inds : List KName)
    (outerName : KName) (ls : List KLevel) (args : List KExpr) (fieldIdx : Nat)
    (binders : List KBinder) (keys : List NestedKey) :
    Except ErrorKind (Option RecFieldInfo × List NestedKey × ArenaKernelState) := do
  let some om := st.indMetas.find? (fun m => m.name == outerName) | throw .invalidInduct
  if ls.length != om.lparams.length || args.length != om.numParams + om.numIndices then
    throw .invalidInduct
  let depth := fieldIdx + binders.length
  let some params := (args.take om.numParams).mapM (lowerNestedParam depth) | throw .invalidInduct
  let indices := args.drop om.numParams
  let (bad, st1) ← anyExprMentionsWhnf st G inds indices
  if bad then throw .invalidInduct
  let key : NestedKey := { name := outerName, levels := ls, params := params }
  let (i, keys', st2) ← internNestedKey st1 (G.drop depth) key keys
  return (some { fieldIdx, binders, targetIdx := inds.length + i, targetIndices := indices },
    keys', st2)

def checkDirectRecOcc (st : ArenaKernelState) (G : KCtx) (fieldIdx numParams : Nat)
    (binders : List KBinder) (inds : List KName) (indNumIdxs : List Nat)
    (indLvls ls : List KLevel) (args : List KExpr) (tIdx : Nat) (keys : List NestedKey) :
    Except ErrorKind (Option RecFieldInfo × List NestedKey × ArenaKernelState) :=
  let expIdxs := indNumIdxs.getD tIdx 0
  if !(levelListEquiv ls indLvls) || args.length != numParams + expIdxs then
    .error .invalidInduct
  else match checkUniformParams st G numParams (binders.length + fieldIdx) 0 (args.take numParams) with
  | .error err => .error err
  | .ok (false, _) => .error .invalidInduct
  | .ok (true, st3) =>
    let tidxs := args.drop numParams
    match anyExprMentionsWhnf st3 G inds tidxs with
    | .error err => .error err
    | .ok (true, _) => .error .invalidInduct
    | .ok (false, st4) =>
      .ok (some { fieldIdx := fieldIdx, binders := binders,
                  targetIdx := tIdx, targetIndices := tidxs }, (keys, st4))

def checkFieldPositivity (st : ArenaKernelState) (G : KCtx) (fieldTy : KExpr)
    (fieldIdx numParams : Nat) (inds : List KName) (indNumIdxs : List Nat)
    (indLvls : List KLevel) (keys : List NestedKey) :
    Except ErrorKind (Option RecFieldInfo × List NestedKey × ArenaKernelState) :=
  match peelPosBinders 256 st G fieldTy inds [] with
  | .error err => .error err
  | .ok (tail, (binders, (G1, st1))) =>
    match exprMentionsAnyWhnf 256 st1 G1 tail inds with
    | .error err => .error err
    | .ok (false, st2) => .ok (none, (keys, st2))
    | .ok (true, st2) =>
      let (hd, args) := splitAppSpine tail
      match hd with
      | .const nm ls =>
        match findIndIdxAux nm 0 inds with
        | some tIdx =>
          checkDirectRecOcc st2 G1 fieldIdx numParams binders inds indNumIdxs indLvls ls args tIdx keys
        | none => checkNestedOuter st2 G1 inds nm ls args fieldIdx binders keys
      | _ => .error .invalidInduct

def checkFieldUnivAndProp (st : ArenaKernelState) (G : KCtx) (dom : KExpr)
    (indIsProp : Bool) (indU : KLevel) : Except ErrorKind (Prod Bool ArenaKernelState) :=
  match ensureSortTop st G dom with
  | .error err => .error err
  | .ok (fSort, st1) =>
    if !indIsProp && !(levelLeq fSort indU) then .error .invalidInduct
    else .ok (levelEquiv fSort .zero, st1)

def peelCtorFieldsLoop (numParams : Nat) (inds : List KName) (indNumIdxs : List Nat)
    (indLvls : List KLevel) (indIsProp : Bool) (indU : KLevel) :
    Nat -> Nat -> ArenaKernelState -> KCtx -> KExpr ->
    List KBinder -> List RecFieldInfo -> List Bool -> List NestedKey ->
    Except ErrorKind (Prod KExpr (Prod (List KBinder) (Prod (List RecFieldInfo)
      (Prod (List Bool) (Prod (List NestedKey) (Prod KCtx ArenaKernelState))))))
  | 0, _, _, _, _, _, _, _, _ => .error .invalidInduct
  | fuel + 1, fIdx, st, G, cur, fAcc, rAcc, pAcc, nested =>
    match whnf defaultKernelFuel true st G cur with
    | .error err => .error err
    | .ok (.forallE nm bi dom body, st1) =>
      match checkFieldUnivAndProp st1 G dom indIsProp indU with
      | .error err => .error err
      | .ok (fIsProp, st2) =>
        match checkFieldPositivity st2 G dom fIdx numParams inds indNumIdxs indLvls nested with
        | .error err => .error err
        | .ok (mRec, (keys', st3)) =>
          let rAcc' := match mRec with | some rf => rf :: rAcc | none => rAcc
          peelCtorFieldsLoop numParams inds indNumIdxs indLvls indIsProp indU
            fuel (fIdx + 1) st3 (dom :: G) body
            ({ name := nm, bi := bi, ty := dom } :: fAcc) rAcc' (fIsProp :: pAcc) keys'
    | .ok (w, st1) =>
      .ok (w, (fAcc.reverse, (rAcc.reverse, (pAcc.reverse, (nested, (G, st1))))))

def checkPropLargeElimFields (numFields : Nat) (retIndices : List KExpr) :
    Nat -> List Bool -> Bool
  | _, [] => false
  | fIdx, isP :: rest =>
    (!isP && !(retIndices.contains (.bvar (numFields - 1 - fIdx)))) ||
    checkPropLargeElimFields numFields retIndices (fIdx + 1) rest

def checkCtorReturn (st : ArenaKernelState) (G : KCtx) (numParams : Nat)
    (inds : List KName) (indLvls : List KLevel) (indIsProp : Bool)
    (indIdx : Nat) (expectedInd : KName) (expectedIdxs : Nat)
    (cname : KName) (cty retTy : KExpr)
    (fields : List KBinder) (recs : List RecFieldInfo) (fProps : List Bool) (nested : List NestedKey) :
    Except ErrorKind (ParsedCtorInfo × List NestedKey × ArenaKernelState) :=
  let (rh, rargs) := splitAppSpine retTy
  match rh with
  | .const rnm rls =>
    if rnm != expectedInd || !(levelListEquiv rls indLvls) || rargs.length != numParams + expectedIdxs then
      .error .invalidInduct
    else match checkUniformParams st G numParams fields.length 0 (rargs.take numParams) with
    | .error err => .error err
    | .ok (false, _) => .error .invalidInduct
    | .ok (true, st4) =>
      let retIndices := rargs.drop numParams
      match anyExprMentionsWhnf st4 G inds retIndices with
      | .error err => .error err
      | .ok (true, _) => .error .invalidInduct
      | .ok (false, st5) =>
        let npni := if indIsProp then checkPropLargeElimFields fields.length retIndices 0 fProps else false
        .ok ({ indIdx := indIdx, name := cname, ty := cty, fields := fields,
               recFields := recs, retIndices := retIndices,
               nonPropNonIdx := npni, fieldIsProp := fProps }, (nested, st5))
  | _ => .error .invalidInduct

def checkSingleCtor (tmpSt : ArenaKernelState) (paramBinders : List KBinder)
    (inds : List KName) (indNumIdxs : List Nat) (indLvls : List KLevel)
    (indIsProp : Bool) (indU : KLevel) (indIdx : Nat) (expectedInd : KName)
    (expectedIdxs : Nat) (cname : KName) (cty : KExpr) (keys : List NestedKey) :
    Except ErrorKind (ParsedCtorInfo × List NestedKey × ArenaKernelState) :=
  match ensureSortTop tmpSt [] cty with
  | .error err => .error err
  | .ok (_, st1) =>
    match peelParamsLoop 1 paramBinders.length 0 st1 [] cty paramBinders [] with
    | .error err => .error err
    | .ok (afterP, (_, (Gp, st2))) =>
      match peelCtorFieldsLoop paramBinders.length inds indNumIdxs indLvls indIsProp indU
          512 0 st2 Gp afterP [] [] [] keys with
      | .error err => .error err
      | .ok (retTy, (fields, (recs, (fProps, (nested, (Gf, st3)))))) =>
        checkCtorReturn st3 Gf paramBinders.length inds indLvls indIsProp
          indIdx expectedInd expectedIdxs cname cty retTy fields recs fProps nested

def checkAllCtorsLoop (paramBinders : List KBinder) (inds : List KName) (indNumIdxs : List Nat)
    (indLvls : List KLevel) (indIsProp : Bool) (indU : KLevel) :
    Nat -> ArenaKernelState -> List ParsedIndInfo -> List ParsedCtorInfo -> List NestedKey ->
    Except ErrorKind (List ParsedCtorInfo × List NestedKey × ArenaKernelState)
  | _, st, [], acc, nested => .ok (acc.reverse, (nested, st))
  | iIdx, st, info :: rest, acc, nested =>
    let res : Except ErrorKind (List ParsedCtorInfo × List NestedKey × ArenaKernelState) :=
      info.rawCtors.foldlM (fun (a, (n, s)) (cn, cty) =>
        match checkSingleCtor s paramBinders inds indNumIdxs indLvls indIsProp indU
            iIdx info.name info.indices.length cn cty n with
        | .error err => .error err
        | .ok (pc, (n1, s1)) => .ok (pc :: a, (n1, s1))) (acc, (nested, st))
    match res with
    | .error err => .error err
    | .ok (acc1, (n1, st1)) =>
      checkAllCtorsLoop paramBinders inds indNumIdxs indLvls indIsProp indU
        (iIdx + 1) st1 rest acc1 n1

/-! ### Specialization of nested families -/

/-- Instantiate the outer family's uniform parameter telescope. Each
argument is already in the context of the new block's parameters. -/
def applyNestedParams (G : KCtx) :
    List KExpr → ArenaKernelState → KExpr → Except ErrorKind (KExpr × ArenaKernelState)
  | [], st, t => .ok (t, st)
  | a :: rest, st, t => do
    let (.forallE _ _ _ body, st1) ← whnf defaultKernelFuel true st G t | throw .invalidInduct
    applyNestedParams G rest st1 (body.subst 0 a)

/-- Check the specialized constructor's result. Its parameters must be the
same instance, lifted under its fields. Its indices can depend on fields. -/
def nestedReturnIndices (st : ArenaKernelState) (G : KCtx) (inds : List KName)
    (key : NestedKey) (numIndices numFields : Nat) (retTy : KExpr) :
    Except ErrorKind (List KExpr × ArenaKernelState) := do
  let (.const n ls, args) := splitAppSpine retTy | throw .invalidInduct
  if n != key.name || !levelListEquiv ls key.levels ||
      args.length != key.params.length + numIndices then throw .invalidInduct
  let expected := key.params.map (fun p => p.lift numFields 0)
  let (ok, st1) ← checkDefEqPairs (kernelOps defaultKernelFuel) st G (args.zip expected)
  if !ok then throw .invalidInduct
  let indices := args.drop key.params.length
  let (bad, st2) ← anyExprMentionsWhnf st1 G inds indices
  if bad then throw .invalidInduct
  return (indices, st2)

/-- Re-run the ordinary positivity check after specialization. In
particular, a parameter used negatively by the outer type is now visible. -/
def specializeNestedCtor (G : KCtx) (inds : List KName) (indNumIdxs : List Nat)
    (indLvls : List KLevel) (indIsProp : Bool) (indU : KLevel) (i : Nat)
    (key : NestedKey) (om : IndMeta) (st : ArenaKernelState) (keys : List NestedKey)
    (name : KName) (cty : KExpr) :
    Except ErrorKind (ParsedCtorInfo × List NestedKey × ArenaKernelState) := do
  let (t, st1) ← applyNestedParams G key.params st (cty.substLevels om.lparams key.levels)
  let (retTy, fields, recs, fProps, keys', Gf, st2) ←
    peelCtorFieldsLoop G.length inds indNumIdxs indLvls indIsProp indU 512 0 st1 G t [] [] [] keys
  let (retIndices, st3) ← nestedReturnIndices st2 Gf inds key om.numIndices fields.length retTy
  let c : ParsedCtorInfo :=
    { indIdx := inds.length + i, name, ty := cty, fields, recFields := recs
      retIndices, nonPropNonIdx := true, fieldIsProp := fProps }
  return (c, keys', st3)

def specializeNestedInd (G : KCtx) (inds : List KName) (indNumIdxs : List Nat)
    (indLvls : List KLevel) (indIsProp : Bool) (indU : KLevel) (i : Nat)
    (st : ArenaKernelState) (keys : List NestedKey) (key : NestedKey) :
    Except ErrorKind (NestedIndInfo × List NestedKey × ArenaKernelState) := do
  let some om := st.indMetas.find? (fun m => m.name == key.name) | throw .invalidInduct
  let some (.indDecl _ lp ty) := stLookup st key.name | throw .invalidInduct
  if om.lparams != lp || lp.length != key.levels.length then throw .invalidInduct
  let (t, st1) ← applyNestedParams G key.params st (ty.substLevels lp key.levels)
  let (u, indices, st2) ← peelIndicesLoop 256 st1 G t []
  if !levelEquiv u indU || indices.length != om.numIndices ||
      indices.any (fun b => b.ty.mentionsAny inds) then throw .invalidInduct
  let (ctors, keys', st3) ← om.ctors.foldlM (fun (acc, ks, s) (cn, cty, _) => do
    let (c, ks', s') ← specializeNestedCtor G inds indNumIdxs indLvls indIsProp indU i key om s ks cn cty
    return (c :: acc, ks', s')) ([], keys, st2)
  return ({ key, ty, indices, ctors := ctors.reverse, sortLevel := u }, keys', st3)

/-- Process the growing list in breadth-first order, so that all motives
found in the source constructors precede those found by specialization.
The queue is bounded on insertion. A depleted budget never drops a target. -/
def expandNestedLoop (G : KCtx) (inds : List KName) (indNumIdxs : List Nat)
    (indLvls : List KLevel) (indIsProp : Bool) (indU : KLevel) :
    Nat → Nat → ArenaKernelState → List NestedKey → List NestedIndInfo →
    Except ErrorKind (List NestedIndInfo)
  | 0, i, _, keys, acc => if i == keys.length then .ok acc.reverse else .error .invalidInduct
  | fuel + 1, i, st, keys, acc => do
    let some key := keys[i]? | return acc.reverse
    let (info, keys', st1) ← specializeNestedInd G inds indNumIdxs indLvls indIsProp indU i st keys key
    expandNestedLoop G inds indNumIdxs indLvls indIsProp indU fuel (i + 1) st1 keys' (info :: acc)

def nestedRecName (parsedInds : List ParsedIndInfo) (i : Nat) : KName :=
  .str ((parsedInds.head?.map ParsedIndInfo.name).getD .anon) ("rec_" ++ toString (i + 1))

/-- Keep temporary declarations and their caches local to parsing. -/
def parseConstructors (st : ArenaKernelState) (lp : List KName) (pbs : List KBinder)
    (indU : KLevel) (parsedInds : List ParsedIndInfo) :
    Except ErrorKind (List ParsedCtorInfo × List NestedIndInfo) := do
  let inds := parsedInds.map ParsedIndInfo.name
  let counts := parsedInds.map (fun pi => pi.indices.length)
  let levels := lp.map KLevel.param
  let isProp := levelEquiv indU .zero
  let tmpSt := parsedInds.foldl (fun s pi =>
    stAddSingleDecl s (.indDecl pi.name lp pi.ty) none) st
  let (ctors, keys, st1) ← checkAllCtorsLoop pbs inds counts levels isProp indU 0 tmpSt parsedInds [] []
  if keys.isEmpty then return (ctors, [])
  let G := (pbs.map KBinder.ty).reverse
  let aux ← expandNestedLoop G inds counts levels isProp indU maxNestedTargets 0 st1 keys []
  let generated := (List.range aux.length).map (nestedRecName parsedInds)
  let source := parsedInds.flatMap (fun pi =>
    pi.name :: .str pi.name "rec" :: pi.rawCtors.map Prod.fst)
  if !generated.all (checkNotDeclared st) || !listNodupBool (source ++ generated) then
    throw .alreadyDeclared
  return (ctors, aux)

end LambKernel.Kernel
