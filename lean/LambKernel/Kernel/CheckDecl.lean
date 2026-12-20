import LambKernel.Kernel.CheckInduct
import LambKernel.Kernel.Prelude
import LambKernel.Kernel.Resources

/-!
Top-level declaration checkers (`axiom`, `def`, `thm`, `opaque`, `quot`,
`mutual_def`), dispatcher `checkOneDecl`/`checkDeclsLoop`, arena entry point
`checkLkirInArena`, and end-to-end soundness theorem `checkLkirInArena_sound`.
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.IR
open LambKernel.Calculus

/-! ### Helper: `axiomsTracked` for Single Declarations -/

private theorem axiomsTracked_cons_nonAxiom {st : ArenaKernelState} {d : KDecl}
    (hInv : KernelStateInv st)
    (hNotAx : forall n lp ty, Ne d (.axiomDecl n lp ty)) :
    forall ax, IsAxiomIn { st.env with decls := d :: st.env.decls } ax ->
      Membership.mem st.usedAxioms ax := by
  intro ax (.intro lp (.intro ty hL))
  unfold KEnv.lookup at hL; dsimp only at hL
  rw [List.find?_cons] at hL
  cases he : (d.name == ax) with
  | true =>
    rw [he] at hL; dsimp only at hL; injection hL with hEq
    exact absurd hEq (hNotAx ax lp ty)
  | false =>
    rw [he] at hL; dsimp only at hL
    exact hInv.axiomsTracked ax (.intro lp (.intro ty hL))

private theorem axiomsTracked_cons_axiom {st : ArenaKernelState} {n : KName}
    {lp : List KName} {ty : KExpr} (hInv : KernelStateInv st) :
    forall ax, IsAxiomIn { st.env with decls := .axiomDecl n lp ty :: st.env.decls } ax ->
      Membership.mem (n :: st.usedAxioms) ax := by
  intro ax (.intro lp' (.intro ty' hL))
  unfold KEnv.lookup at hL; dsimp only at hL
  rw [List.find?_cons] at hL; dsimp only [KDecl.name] at hL
  cases he : (n == ax) with
  | true => have hEq := beq_iff_eq.mp he; subst hEq; exact List.Mem.head _
  | false =>
    rw [he] at hL; dsimp only at hL
    exact List.Mem.tail _ (hInv.axiomsTracked ax (.intro lp' (.intro ty' hL)))

/-! ### Axiom / Def / Thm / Opaque / Quot / MutualDef Checkers -/

def checkAxiomSafe (r : CheckRunner) (kn : KName) (lp : List KName) (kty : KExpr) :
    Except ErrorKind CheckRunner :=
  match checkExprSafety r.safe true [] kty with
  | .error err => .error err
  | .ok () =>
    match ensureSortTop r.safe [] kty with
    | .error err => .error err
    | .ok (_, st1) =>
      if !(checkNotDeclared st1 kn) then .error .alreadyDeclared
      else if !(checkStdAxiomType st1 kn lp kty) then .error .other
      else
        let d := KDecl.axiomDecl kn lp kty
        let st2 := stAddSingleDecl st1 d (some kn)
        let st3 := { st2 with hasSorryAx := st2.hasSorryAx || isSorryAxName kn }
        let r' := r.syncSafe st3 [d] false none
        .ok { r' with rawAxiomsCount := r'.rawAxiomsCount + 1 }

def checkAxiomUnsafe (r : CheckRunner) (kn : KName) (lp : List KName) (kty : KExpr) :
    Except ErrorKind CheckRunner :=
  match ensureSortTop r.getShadow [] kty with
  | .error err => .error err
  | .ok (_, sh1) =>
    let d := KDecl.axiomDecl kn lp kty
    .ok (r.commitUnsafe (stAddSingleDecl sh1 d (some kn)) [(kn, .unsafeDecl)] (isSorryAxName kn) 1)

def checkAxiomDecl (t : ResolvedTables) (r : CheckRunner)
    (n ls ll ty : UInt32) (isUnsafe : Bool) : Except ErrorKind CheckRunner :=
  let kn := t.getName n; let lp := t.getNameList ls ll; let kty := t.getExpr ty
  if !(checkNotDeclared r.safe kn) then .error .alreadyDeclared
  else if !(listNodupBool lp) then .error .duplicateLevelParam
  else if !(kty.isClosed) then .error .malformedIr
  else if !(checkExprLevelParams lp kty) then .error .unknownLevelParam
  else if isUnsafe then checkAxiomUnsafe r kn lp kty
  else checkAxiomSafe r kn lp kty

def checkDefSafe (r : CheckRunner) (kn : KName) (lp : List KName)
    (kty kval : KExpr) (kh : KHint) : Except ErrorKind CheckRunner :=
  match checkExprSafety r.safe true [] kty with
  | .error err => .error err
  | .ok () => match checkExprSafety r.safe true [] kval with
    | .error err => .error err
    | .ok () => match ensureSortTop r.safe [] kty with
      | .error err => .error err
      | .ok (_, st1) => match checkValHasType st1 kval kty with
        | .error err => .error err
        | .ok st2 =>
          if !(checkNotDeclared st2 kn) then .error .alreadyDeclared
          else
            let d := KDecl.defDecl kn lp kty kval kh
            .ok (r.syncSafe (stAddSingleDecl st2 d none) [d] false none)

def checkDefNonSafe (r : CheckRunner) (kn : KName) (lp : List KName)
    (kty kval : KExpr) (kh : KHint) (safety : IrDeclSafety) : Except ErrorKind CheckRunner :=
  let safOk : Except ErrorKind Unit :=
    if safety == IrDeclSafety.unsafeDecl then .ok ()
    else match checkExprSafety r.safe true [] kty with
      | .error err => .error err
      | .ok () => checkExprSafety r.safe true [] kval
  match safOk with
  | .error err => .error err
  | .ok () => match ensureSortTop r.getShadow [] kty with
    | .error err => .error err
    | .ok (_, sh1) =>
      let shChk :=
        if safety == IrDeclSafety.unsafeDecl then stAddSingleDecl sh1 (.axiomDecl kn lp kty) none else sh1
      match checkValHasType shChk kval kty with
      | .error err => .error err
      | .ok _ =>
        let d := KDecl.defDecl kn lp kty kval kh
        let ks := if safety == IrDeclSafety.unsafeDecl then KSafety.unsafeDecl else KSafety.partialDecl
        .ok (r.commitUnsafe (stAddSingleDecl sh1 d none) [(kn, ks)] false 0)

def checkDefDecl (t : ResolvedTables) (r : CheckRunner)
    (n ls ll ty val : UInt32) (hints : IrRedHints) (safety : IrDeclSafety) :
    Except ErrorKind CheckRunner :=
  let kn := t.getName n; let lp := t.getNameList ls ll
  let kty := t.getExpr ty; let kval := t.getExpr val
  if !(checkNotDeclared r.safe kn) then .error .alreadyDeclared
  else if !(listNodupBool lp) then .error .duplicateLevelParam
  else if !(kty.isClosed && kval.isClosed) then .error .malformedIr
  else if !(checkExprLevelParams lp kty && checkExprLevelParams lp kval) then .error .unknownLevelParam
  else if safety == .safe then checkDefSafe r kn lp kty kval (convRedHints hints)
  else checkDefNonSafe r kn lp kty kval (convRedHints hints) safety

def checkThmBody (r : CheckRunner) (kn : KName) (lp : List KName) (kty kval : KExpr) :
    Except ErrorKind CheckRunner :=
  match ensureSortTop r.safe [] kty with
  | .error err => .error err
  | .ok (u, st1) =>
    if !(levelEquiv u .zero) then .error .thmTypeIsNotProp
    else match checkValHasType st1 kval kty with
    | .error err => .error err
    | .ok st2 =>
      if !(checkNotDeclared st2 kn) then .error .alreadyDeclared
      else
        let d := KDecl.thmDecl kn lp kty kval
        .ok (r.syncSafe (stAddSingleDecl st2 d none) [d] false none)

def checkThmDecl (t : ResolvedTables) (r : CheckRunner)
    (n ls ll ty val : UInt32) : Except ErrorKind CheckRunner :=
  let kn := t.getName n; let lp := t.getNameList ls ll
  let kty := t.getExpr ty; let kval := t.getExpr val
  if !(checkNotDeclared r.safe kn) then .error .alreadyDeclared
  else if !(listNodupBool lp) then .error .duplicateLevelParam
  else if !(kty.isClosed && kval.isClosed) then .error .malformedIr
  else if !(checkExprLevelParams lp kty && checkExprLevelParams lp kval) then .error .unknownLevelParam
  else match checkExprSafety r.safe true [] kty with
  | .error err => .error err
  | .ok () => match checkExprSafety r.safe true [] kval with
    | .error err => .error err
    | .ok () => checkThmBody r kn lp kty kval

def checkOpaqueSafe (r : CheckRunner) (kn : KName) (lp : List KName)
    (kty kval : KExpr) : Except ErrorKind CheckRunner :=
  match checkExprSafety r.safe true [] kty with
  | .error err => .error err
  | .ok () => match checkExprSafety r.safe true [] kval with
    | .error err => .error err
    | .ok () => match ensureSortTop r.safe [] kty with
      | .error err => .error err
      | .ok (_, st1) => match checkValHasType st1 kval kty with
        | .error err => .error err
        | .ok st2 =>
          if !(checkNotDeclared st2 kn) then .error .alreadyDeclared
          else
            let d := KDecl.opaqueDecl kn lp kty kval
            .ok (r.syncSafe (stAddSingleDecl st2 d none) [d] false none)

def checkOpaqueUnsafe (r : CheckRunner) (kn : KName) (lp : List KName)
    (kty kval : KExpr) : Except ErrorKind CheckRunner :=
  match ensureSortTop r.getShadow [] kty with
  | .error err => .error err
  | .ok (_, sh1) => match checkValHasType sh1 kval kty with
    | .error err => .error err
    | .ok sh2 =>
      let d := KDecl.opaqueDecl kn lp kty kval
      .ok (r.commitUnsafe (stAddSingleDecl sh2 d none) [(kn, .unsafeDecl)] false 0)

def checkOpaqueDecl (t : ResolvedTables) (r : CheckRunner)
    (n ls ll ty val : UInt32) (isUnsafe : Bool) : Except ErrorKind CheckRunner :=
  let kn := t.getName n; let lp := t.getNameList ls ll
  let kty := t.getExpr ty; let kval := t.getExpr val
  if !(checkNotDeclared r.safe kn) then .error .alreadyDeclared
  else if !(listNodupBool lp) then .error .duplicateLevelParam
  else if !(kty.isClosed && kval.isClosed) then .error .malformedIr
  else if !(checkExprLevelParams lp kty && checkExprLevelParams lp kval) then .error .unknownLevelParam
  else if !isUnsafe then checkOpaqueSafe r kn lp kty kval
  else checkOpaqueUnsafe r kn lp kty kval

def expectedEqTypeExpr (u : KName) : KExpr :=
  .forallE .anon .implicit (.sort (.param u))
    (.forallE .anon .default (.bvar 0)
      (.forallE .anon .default (.bvar 1) (.sort .zero)))

def checkQuotFresh (st : ArenaKernelState) : Bool :=
  checkNotDeclared st quotName && checkNotDeclared st quotMkName &&
  checkNotDeclared st quotLiftName && checkNotDeclared st quotIndName

def checkQuotDecl (r : CheckRunner) : Except ErrorKind CheckRunner :=
  if r.safe.env.hasQuot then .ok { r with declsChecked := r.declsChecked + 1 }
  else match stLookup r.safe eqName with
  | none => .error .unknownConstant
  | some (.indDecl en [u] ety) =>
    if en != eqName then .error .invalidQuot
    else match isDefEq defaultKernelFuel r.safe [] ety (expectedEqTypeExpr u) with
    | .error err => .error err
    | .ok (false, _) => .error .invalidQuot
    | .ok (true, st1) =>
      if !(checkQuotFresh st1) then .error .alreadyDeclared
      else if st1.env.hasQuot then .ok { r with safe := st1, declsChecked := r.declsChecked + 1 }
      else
        let qs : KQuotSpec := {}
        let st2 :=
          { st1 with env := st1.env.addQuot qs
                     declTable := declTableInsertMany st1.declTable qs.toDecls }
        .ok (r.syncSafe st2 [] true none)
  | some _ => .error .invalidQuot

/-! ### MutualDef Checker (Unsafe/Partial -> Shadow Only) -/

structure ParsedMutItem where
  name : KName
  lparams : List KName
  ty : KExpr
  val : KExpr
  hints : KHint
  safety : IrDeclSafety

def parseMutItems (t : ResolvedTables) (r : CheckRunner) (s : Nat) :
    Nat -> Option IrDeclSafety -> List KName -> List ParsedMutItem ->
    Except ErrorKind (Prod IrDeclSafety (List ParsedMutItem))
  | 0, some bs, _, acc => .ok (bs, acc.reverse)
  | 0, none, _, _ => .error .other
  | rem + 1, bs, seen, acc =>
    let md := t.raw.mutDefs.getD s (.mk 0 0 0 0 0 .opaqueHint .safe)
    let kn := t.getName md.name; let lp := t.getNameList md.lparamsStart md.lparamsLen
    let kty := t.getExpr md.ty; let kval := t.getExpr md.val
    if md.safety == .safe then .error .other
    else if (match bs with | some b => b != md.safety | none => false) then .error .other
    else if seen.contains kn || !(checkNotDeclared r.safe kn) then .error .alreadyDeclared
    else if !(listNodupBool lp) then .error .duplicateLevelParam
    else if !(kty.isClosed && kval.isClosed) then .error .malformedIr
    else if !(checkExprLevelParams lp kty && checkExprLevelParams lp kval) then .error .unknownLevelParam
    else
      let item : ParsedMutItem :=
        { name := kn, lparams := lp, ty := kty, val := kval
          hints := convRedHints md.hints, safety := md.safety }
      parseMutItems t r (s + 1) rem (some md.safety) (kn :: seen) (item :: acc)

def checkMutItemTypes (r : CheckRunner) (isPartial : Bool) (names : List KName) :
    ArenaKernelState -> List ParsedMutItem -> Except ErrorKind ArenaKernelState
  | sh, [] => .ok sh
  | sh, it :: rest =>
    let safOk : Except ErrorKind Unit :=
      if !isPartial then .ok ()
      else match checkExprSafety r.safe false names it.ty with
        | .error err => .error err
        | .ok () => checkExprSafety r.safe false names it.val
    match safOk with
    | .error err => .error err
    | .ok () => match ensureSortTop sh [] it.ty with
      | .error err => .error err
      | .ok (_, sh1) => checkMutItemTypes r isPartial names sh1 rest

def checkMutItemVals : ArenaKernelState -> List ParsedMutItem -> Except ErrorKind ArenaKernelState
  | sh, [] => .ok sh
  | sh, it :: rest =>
    match checkValHasType sh it.val it.ty with
    | .error err => .error err
    | .ok sh1 => checkMutItemVals sh1 rest

def checkMutualDefDecl (t : ResolvedTables) (r : CheckRunner)
    (s len : UInt32) : Except ErrorKind CheckRunner :=
  match parseMutItems t r s.toNat len.toNat none [] [] with
  | .error err => .error err
  | .ok (bs, items) =>
    let names := items.map ParsedMutItem.name
    match checkMutItemTypes r (bs == .partialDecl) names r.getShadow items with
    | .error err => .error err
    | .ok sh1 =>
      let shPh := items.foldl (fun st it =>
        stAddSingleDecl st (.axiomDecl it.name it.lparams it.ty) none) sh1
      match checkMutItemVals shPh items with
      | .error err => .error err
      | .ok _ =>
        let shFinal := items.foldl (fun st it =>
          stAddSingleDecl st (.defDecl it.name it.lparams it.ty it.val it.hints) none) sh1
        let ks := if bs == .unsafeDecl then KSafety.unsafeDecl else KSafety.partialDecl
        .ok (r.commitUnsafe shFinal (names.map (fun n => (n, ks))) false 0)

/-! ### Top-Level Dispatcher & Arena Entry Point -/

def checkOneDecl (t : ResolvedTables) (r : CheckRunner) : RawDecl -> Except ErrorKind CheckRunner
  | .axiomDecl n ls ll ty isU => checkAxiomDecl t r n ls ll ty isU
  | .defDecl n ls ll ty val h s => checkDefDecl t r n ls ll ty val h s
  | .thmDecl n ls ll ty val => checkThmDecl t r n ls ll ty val
  | .opaqueDecl n ls ll ty val isU => checkOpaqueDecl t r n ls ll ty val isU
  | .quotDecl => checkQuotDecl r
  | .inductDecl ls ll np is il isU => checkInductDecl t r ls ll np is il isU
  | .mutualDefDecl s len => checkMutualDefDecl t r s len

def checkDeclsLoop (t : ResolvedTables) :
    Nat -> Nat -> CheckRunner -> Except (ErrorKind × CheckRunner) CheckRunner
  | 0, _, r => .ok r
  | rem + 1, idx, r =>
    match checkOneDecl t r (t.raw.decls.getD idx .quotDecl) with
    | .ok r' => checkDeclsLoop t rem (idx + 1) r'
    | .error err => .error (err, r)

/-- A CLI wire error takes precedence over scratch exhaustion. The native
frontend validates the bytes before borrowing the checking arena. -/
private def earlyFailure (bytes : ByteArray) (cap : Nat) (cfg : CheckConfig) :
    Option ErrorKind :=
  if cfg.memoPow2.toNat > maxMemoPow2 then some .invalidMemoPow2
  else match parseHeader bytes with
    | .ok hdr =>
      if cap < hdr.nExprs.toNat then
        match validateLkir bytes with
        | .ok _ => some .arenaOom
        | .error _ => none
      else none
    | .error _ => none

/-- Preserve any earlier semantic rejection and its checked prefix. An
allocation failure cannot license acceptance of a shortened input. -/
private def runBudgeted (t : ResolvedTables) (r : CheckRunner) (limit : Option Nat) :
    Except (ErrorKind × CheckRunner) CheckRunner :=
  match limit with
  | none => checkDeclsLoop t t.raw.decls.size 0 r
  | some n =>
    match checkDeclsLoop t n 0 r with
    | .ok r' => .error (.arenaOom, r')
    | .error err => .error err

private theorem runBudgeted_ok {t : ResolvedTables} {r r' : CheckRunner} {limit : Option Nat}
    (h : runBudgeted t r limit = .ok r') :
    checkDeclsLoop t t.raw.decls.size 0 r = .ok r' := by
  cases limit with
  | none => exact h
  | some n =>
    unfold runBudgeted at h
    dsimp only at h
    cases hs : checkDeclsLoop t n 0 r <;> rw [hs] at h <;> cases h

/-- The environment in the consistency hypothesis is the one computed by
this execution. On rejection we retain no partially checked environment. -/
def checkLkirWithEnv (lkir : ByteArray) (arena : Array UInt32) (cfg : CheckConfig) :
    CheckOutcome × KEnv :=
  if let some err := earlyFailure lkir arena.size cfg then
    (CheckOutcome.fail err, KEnv.empty)
  else
    match validateLkirWithLbrs lkir with
    | .error irErr => (CheckOutcome.fail .malformedIr (some irErr) 0, KEnv.empty)
    | .ok (hdr, lbrs) =>
      let raw := materializeEnv lkir hdr lbrs
      if validPrelude raw then
        match initArenaKernelState arena cfg with
        | .error err => (CheckOutcome.fail err none 0, KEnv.empty)
        | .ok st0 =>
          let limit := arenaExhaustion raw arena.size cfg.memoPow2.toNat
          match runBudgeted (mkResolvedTables raw) (initCheckRunner st0) limit with
          | .error (err, r) =>
            ({ CheckOutcome.fail err none r.declsChecked with
               hasSorryAx := r.safe.hasSorryAx, usedAxioms := r.safe.usedAxioms
               usedAxiomsCount := r.rawAxiomsCount }, KEnv.empty)
          | .ok rFinal =>
            ({ accepted := true, declsChecked := rFinal.declsChecked, errorKind := none
               irError := none, hasSorryAx := rFinal.safe.hasSorryAx
               usedAxioms := rFinal.safe.usedAxioms, usedAxiomsCount := rFinal.rawAxiomsCount },
             rFinal.safe.env)
      else (CheckOutcome.fail .invalidInduct, KEnv.empty)

/-- Check a binary LKIR in the supplied arena. -/
def checkLkirInArena (lkir : ByteArray) (arena : Array UInt32) (cfg : CheckConfig) :
    CheckOutcome :=
  (checkLkirWithEnv lkir arena cfg).1

/-! ### Soundness Proofs -/

private theorem of_not_neg_true {b : Bool} (h : Not ((!b) = true)) : b = true := by
  cases b <;> simp_all

private theorem realizesSafeDecl_mono {raw : RawEnv} {E1 E2 : KEnv}
    (hExt : EnvExtends E1 E2) {d : RawDecl} (h : RealizesSafeDecl raw E1 d) :
    RealizesSafeDecl raw E2 d := by
  cases d with
  | axiomDecl _ _ _ _ isU => cases isU with | true => trivial | false => exact hExt.1 _ _ h
  | defDecl _ _ _ _ _ _ safety =>
    cases safety with | safe => exact hExt.1 _ _ h | unsafeDecl => trivial | partialDecl => trivial
  | thmDecl _ _ _ _ _ => exact hExt.1 _ _ h
  | opaqueDecl _ _ _ _ _ isU => cases isU with | true => trivial | false => exact hExt.1 _ _ h
  | quotDecl => exact hExt.2.2.2.2 h
  | inductDecl _ _ _ _ _ isU =>
    cases isU with
    | true => trivial
    | false => intro k hk; have (.intro lp (.intro ty hl)) := h k hk; exact .intro lp (.intro ty (hExt.1 _ _ hl))
  | mutualDefDecl _ _ => trivial

theorem checkAxiomDecl_sound {raw : RawEnv} (hWF : RawEnvWF raw) {r r' : CheckRunner}
    {n ls ll ty : UInt32} {isU : Bool}
    (hDWF : RawDeclEntryWF raw (.axiomDecl n ls ll ty isU))
    (hInv : KernelStateInv r.safe)
    (hOk : checkAxiomDecl (mkResolvedTables raw) r n ls ll ty isU = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
    RealizesSafeDecl raw r'.safe.env (.axiomDecl n ls ll ty isU) := by
  unfold checkAxiomDecl at hOk; dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNd0 hCl0 _
  have hNd := of_not_neg_true hNd0; have hCl := of_not_neg_true hCl0
  have hNodup := listNodupBool_sound hNd
  cases isU with
  | true =>
    simp only [reduceIte] at hOk; unfold checkAxiomUnsafe at hOk
    cases hs : ensureSortTop r.getShadow [] _ with
    | error _ => rw [hs] at hOk; cases hOk
    | ok p =>
      rw [hs] at hOk; cases p with | mk u sh1 =>
      injection hOk with hr; subst hr
      exact .intro (commitUnsafe_inv hInv).1 (.intro (commitUnsafe_inv hInv).2 trivial)
  | false =>
    simp only [Bool.false_eq_true, reduceIte] at hOk; unfold checkAxiomSafe at hOk
    cases hsf : checkExprSafety r.safe true [] _ with
    | error _ => rw [hsf] at hOk; cases hOk
    | ok u0 =>
      rw [hsf] at hOk; cases u0
      cases hs : ensureSortTop r.safe [] _ with
      | error _ => rw [hs] at hOk; cases hOk
      | ok p1 =>
        rw [hs] at hOk; cases p1 with | mk u st1 =>
        dsimp only at hOk
        have (.intro hI1 (.intro hE1 hWT1)) := ensureSortTop_sound hInv hs
        split at hOk; · cases hOk
        split at hOk; · cases hOk
        rename_i hNotD0 hStdB0
        have hNotD := of_not_neg_true hNotD0; have hStdB := of_not_neg_true hStdB0
        have hFresh := (checkNotDeclared_sound hI1 hNotD).1
        have hStd := checkStdAxiomType_sound hI1 hStdB
        injection hOk with hr; subst hr
        let dAx := KDecl.axiomDecl ((mkResolvedTables raw).getName n)
          ((mkResolvedTables raw).getNameList ls ll) ((mkResolvedTables raw).getExpr ty)
        have hWF' := env_wf_cons_axiom hI1.envWF hFresh hNodup hCl hWT1 hStd
        have (.intro hI2 hE2) := stAddSingleDecl_inv (d := dAx)
          (axName := some ((mkResolvedTables raw).getName n)) hI1 hFresh hWF'
          (axiomsTracked_cons_axiom hI1)
        have hI3 : KernelStateInv { stAddSingleDecl st1 dAx (some ((mkResolvedTables raw).getName n)) with
            hasSorryAx := (stAddSingleDecl st1 dAx (some ((mkResolvedTables raw).getName n))).hasSorryAx ||
              isSorryAxName ((mkResolvedTables raw).getName n) } := {
          bumpInv := hI2.bumpInv, stackInv := hI2.stackInv, internInv := hI2.internInv
          levelInv := hI2.levelInv, exprInv := hI2.exprInv, envTblInv := hI2.envTblInv
          whnfMemoInv := hI2.whnfMemoInv, whnfMemoSnd := hI2.whnfMemoSnd
          defEqMemoInv := hI2.defEqMemoInv, defEqMemoSnd := hI2.defEqMemoSnd
          inferMemoInv := hI2.inferMemoInv, inferMemoSnd := hI2.inferMemoSnd
          envWF := hI2.envWF, declTableSnd := hI2.declTableSnd
          whnfCacheSnd := hI2.whnfCacheSnd, defEqCacheSnd := hI2.defEqCacheSnd
          inferCacheSnd := hI2.inferCacheSnd
          natPrimOk := hI2.natPrimOk, axiomsTracked := hI2.axiomsTracked }
        refine .intro hI3 (.intro (env_extends_trans hE1 hE2) ?_)
        unfold RealizesSafeDecl resolveNamedParams
        have hN := resolved_getName_eq hWF hDWF.2.1
        have hLP := resolved_getNameList_eq hWF hDWF.2.2.1
        have hE := resolved_getExpr_eq hWF hDWF.2.2.2.1
        simp only [CheckRunner.syncSafe, stAddSingleDecl, KEnv.lookup, List.find?_cons, KDecl.name]
        rw [<- hN, <- hLP, <- hE]; simp

theorem checkDefDecl_sound {raw : RawEnv} (hWF : RawEnvWF raw) {r r' : CheckRunner}
    {n ls ll ty val : UInt32} {hints : IrRedHints} {safety : IrDeclSafety}
    (hDWF : RawDeclEntryWF raw (.defDecl n ls ll ty val hints safety))
    (hInv : KernelStateInv r.safe)
    (hOk : checkDefDecl (mkResolvedTables raw) r n ls ll ty val hints safety = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
    RealizesSafeDecl raw r'.safe.env (.defDecl n ls ll ty val hints safety) := by
  unfold checkDefDecl at hOk; dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNd0 hCl0 hLv0
  have hNd := of_not_neg_true hNd0
  have hCl := (Bool.and_eq_true _ _).mp (of_not_neg_true hCl0)
  have hLv := (Bool.and_eq_true _ _).mp (of_not_neg_true hLv0)
  have hNodup := listNodupBool_sound hNd
  cases safety with
  | safe =>
    simp only [beq_self_eq_true, reduceIte] at hOk; unfold checkDefSafe at hOk
    cases hsf1 : checkExprSafety r.safe true [] _ with
    | error _ => rw [hsf1] at hOk; cases hOk
    | ok u0 =>
      rw [hsf1] at hOk; cases u0
      cases hsf2 : checkExprSafety r.safe true [] _ with
      | error _ => rw [hsf2] at hOk; cases hOk
      | ok u1 =>
        rw [hsf2] at hOk; cases u1
        cases hs : ensureSortTop r.safe [] _ with
        | error _ => rw [hs] at hOk; cases hOk
        | ok p1 =>
          rw [hs] at hOk; cases p1 with | mk u st1 =>
          dsimp only at hOk
          have (.intro hI1 (.intro hE1 hWT1)) := ensureSortTop_sound hInv hs
          cases hv : checkValHasType st1 _ _ with
          | error _ => rw [hv] at hOk; cases hOk
          | ok st2 =>
            rw [hv] at hOk; dsimp only at hOk
            have (.intro hI2 (.intro hE2 hWTv)) := checkValHasType_sound hI1 hWT1 hv
            split at hOk; · cases hOk
            rename_i hNotD0; have hNotD := of_not_neg_true hNotD0
            have hFresh := (checkNotDeclared_sound hI2 hNotD).1
            injection hOk with hr; subst hr
            have hWF' := env_wf_cons_def (hints := convRedHints hints) hI2.envWF hFresh hNodup hCl.1 hCl.2 hLv.2
              (wellTyped_mono hE2 hWT1) hWTv
            have (.intro hI3 hE3) := stAddSingleDecl_inv (d := .defDecl _ _ _ _ _) (axName := none) hI2 hFresh hWF'
              (axiomsTracked_cons_nonAxiom hI2 (fun _ _ _ h => by cases h))
            refine .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3) ?_)
            unfold RealizesSafeDecl resolveNamedParams
            have hN := resolved_getName_eq hWF hDWF.2.1
            have hLP := resolved_getNameList_eq hWF hDWF.2.2.1
            have hT := resolved_getExpr_eq hWF hDWF.2.2.2.1.1
            have hV := resolved_getExpr_eq hWF hDWF.2.2.2.2.1
            simp only [CheckRunner.syncSafe, stAddSingleDecl, KEnv.lookup, List.find?_cons, KDecl.name]
            rw [<- hN, <- hLP, <- hT, <- hV]; simp
  | unsafeDecl | partialDecl =>
    have hNe : (IrDeclSafety.unsafeDecl == .safe) = false /\ (IrDeclSafety.partialDecl == .safe) = false :=
      ⟨rfl, rfl⟩
    simp only [hNe.1, hNe.2, Bool.false_eq_true, reduceIte] at hOk
    unfold checkDefNonSafe at hOk; dsimp only at hOk
    split at hOk; · cases hOk
    cases hs : ensureSortTop r.getShadow [] _ with
    | error _ => rw [hs] at hOk; cases hOk
    | ok p1 =>
      rw [hs] at hOk; cases p1 with | mk u sh1 =>
      dsimp only at hOk
      cases hv : checkValHasType _ _ _ with
      | error _ => rw [hv] at hOk; cases hOk
      | ok sh2 =>
        rw [hv] at hOk; injection hOk with hr; subst hr
        exact .intro (commitUnsafe_inv hInv).1 (.intro (commitUnsafe_inv hInv).2 trivial)

theorem checkThmDecl_sound {raw : RawEnv} (hWF : RawEnvWF raw) {r r' : CheckRunner}
    {n ls ll ty val : UInt32}
    (hDWF : RawDeclEntryWF raw (.thmDecl n ls ll ty val))
    (hInv : KernelStateInv r.safe)
    (hOk : checkThmDecl (mkResolvedTables raw) r n ls ll ty val = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
    RealizesSafeDecl raw r'.safe.env (.thmDecl n ls ll ty val) := by
  unfold checkThmDecl at hOk; dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNd0 hCl0 hLv0
  have hNd := of_not_neg_true hNd0
  have hCl := (Bool.and_eq_true _ _).mp (of_not_neg_true hCl0)
  have hLv := (Bool.and_eq_true _ _).mp (of_not_neg_true hLv0)
  have hNodup := listNodupBool_sound hNd
  cases hsf1 : checkExprSafety r.safe true [] _ with
  | error _ => rw [hsf1] at hOk; cases hOk
  | ok u0 =>
    rw [hsf1] at hOk; cases u0
    cases hsf2 : checkExprSafety r.safe true [] _ with
    | error _ => rw [hsf2] at hOk; cases hOk
    | ok u1 =>
      rw [hsf2] at hOk; cases u1; unfold checkThmBody at hOk
      cases hs : ensureSortTop r.safe [] _ with
      | error _ => rw [hs] at hOk; cases hOk
      | ok p1 =>
        rw [hs] at hOk; cases p1 with | mk u st1 =>
        dsimp only at hOk
        have (.intro hI1 (.intro hE1 hWT1)) := ensureSortTop_sound hInv hs
        split at hOk; · cases hOk
        rename_i hPropB0; have hPropB := of_not_neg_true hPropB0
        have hWT0 : WellTyped st1.env [] _ (.sort .zero) :=
          WellTyped.conv hWT1 (DefEq.sortCongr (levelEquiv_sound hPropB)) WellTyped.sort
        cases hv : checkValHasType st1 _ _ with
        | error _ => rw [hv] at hOk; cases hOk
        | ok st2 =>
          rw [hv] at hOk; dsimp only at hOk
          have (.intro hI2 (.intro hE2 hWTv)) := checkValHasType_sound hI1 hWT0 hv
          split at hOk; · cases hOk
          rename_i hNotD0; have hNotD := of_not_neg_true hNotD0
          have hFresh := (checkNotDeclared_sound hI2 hNotD).1
          injection hOk with hr; subst hr
          have hWF' := env_wf_cons_thm hI2.envWF hFresh hNodup hCl.1 hCl.2 hLv.2
            (wellTyped_mono hE2 hWT0) hWTv
          have (.intro hI3 hE3) := stAddSingleDecl_inv (d := .thmDecl _ _ _ _) (axName := none) hI2 hFresh hWF'
            (axiomsTracked_cons_nonAxiom hI2 (fun _ _ _ h => by cases h))
          refine .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3) ?_)
          unfold RealizesSafeDecl resolveNamedParams
          have hN := resolved_getName_eq hWF hDWF.2.1
          have hLP := resolved_getNameList_eq hWF hDWF.2.2.1
          have hT := resolved_getExpr_eq hWF hDWF.2.2.2.1.1
          have hV := resolved_getExpr_eq hWF hDWF.2.2.2.2.1
          simp only [CheckRunner.syncSafe, stAddSingleDecl, KEnv.lookup, List.find?_cons, KDecl.name]
          rw [<- hN, <- hLP, <- hT, <- hV]; simp

theorem checkOpaqueDecl_sound {raw : RawEnv} (hWF : RawEnvWF raw) {r r' : CheckRunner}
    {n ls ll ty val : UInt32} {isU : Bool}
    (hDWF : RawDeclEntryWF raw (.opaqueDecl n ls ll ty val isU))
    (hInv : KernelStateInv r.safe)
    (hOk : checkOpaqueDecl (mkResolvedTables raw) r n ls ll ty val isU = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
    RealizesSafeDecl raw r'.safe.env (.opaqueDecl n ls ll ty val isU) := by
  unfold checkOpaqueDecl at hOk; dsimp only at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ hNd0 hCl0 hLv0
  have hNd := of_not_neg_true hNd0
  have hCl := (Bool.and_eq_true _ _).mp (of_not_neg_true hCl0)
  have hLv := (Bool.and_eq_true _ _).mp (of_not_neg_true hLv0)
  have hNodup := listNodupBool_sound hNd
  cases isU with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, reduceIte] at hOk
    unfold checkOpaqueUnsafe at hOk
    cases hs : ensureSortTop r.getShadow [] _ with
    | error _ => rw [hs] at hOk; cases hOk
    | ok p1 =>
      rw [hs] at hOk; cases p1 with | mk u sh1 =>
      dsimp only at hOk
      cases hv : checkValHasType sh1 _ _ with
      | error _ => rw [hv] at hOk; cases hOk
      | ok sh2 =>
        rw [hv] at hOk; injection hOk with hr; subst hr
        exact .intro (commitUnsafe_inv hInv).1 (.intro (commitUnsafe_inv hInv).2 trivial)
  | false =>
    simp only [Bool.not_false, reduceIte] at hOk; unfold checkOpaqueSafe at hOk
    cases hsf1 : checkExprSafety r.safe true [] _ with
    | error _ => rw [hsf1] at hOk; cases hOk
    | ok u0 =>
      rw [hsf1] at hOk; cases u0
      cases hsf2 : checkExprSafety r.safe true [] _ with
      | error _ => rw [hsf2] at hOk; cases hOk
      | ok u1 =>
        rw [hsf2] at hOk; cases u1
        cases hs : ensureSortTop r.safe [] _ with
        | error _ => rw [hs] at hOk; cases hOk
        | ok p1 =>
          rw [hs] at hOk; cases p1 with | mk u st1 =>
          dsimp only at hOk
          have (.intro hI1 (.intro hE1 hWT1)) := ensureSortTop_sound hInv hs
          cases hv : checkValHasType st1 _ _ with
          | error _ => rw [hv] at hOk; cases hOk
          | ok st2 =>
            rw [hv] at hOk; dsimp only at hOk
            have (.intro hI2 (.intro hE2 hWTv)) := checkValHasType_sound hI1 hWT1 hv
            split at hOk; · cases hOk
            rename_i hNotD0; have hNotD := of_not_neg_true hNotD0
            have hFresh := (checkNotDeclared_sound hI2 hNotD).1
            injection hOk with hr; subst hr
            have hWF' := env_wf_cons_opaque hI2.envWF hFresh hNodup hCl.1 hCl.2 hLv.2
              (wellTyped_mono hE2 hWT1) hWTv
            have (.intro hI3 hE3) := stAddSingleDecl_inv (d := .opaqueDecl _ _ _ _) (axName := none) hI2 hFresh hWF'
              (axiomsTracked_cons_nonAxiom hI2 (fun _ _ _ h => by cases h))
            refine .intro hI3 (.intro (env_extends_trans (env_extends_trans hE1 hE2) hE3) ?_)
            unfold RealizesSafeDecl resolveNamedParams
            have hN := resolved_getName_eq hWF hDWF.2.1
            have hLP := resolved_getNameList_eq hWF hDWF.2.2.1
            have hT := resolved_getExpr_eq hWF hDWF.2.2.2.1.1
            have hV := resolved_getExpr_eq hWF hDWF.2.2.2.2.1
            simp only [CheckRunner.syncSafe, stAddSingleDecl, KEnv.lookup, List.find?_cons, KDecl.name]
            rw [<- hN, <- hLP, <- hT, <- hV]; simp

theorem checkQuotDecl_sound {raw : RawEnv} {r r' : CheckRunner}
    (hInv : KernelStateInv r.safe) (hOk : checkQuotDecl r = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
    RealizesSafeDecl raw r'.safe.env .quotDecl := by
  unfold checkQuotDecl at hOk
  by_cases hQ : r.safe.env.hasQuot = true
  . simp only [hQ, reduceIte] at hOk; injection hOk with hr; subst hr
    exact .intro hInv (.intro (env_extends_refl _) hQ)
  . simp only [hQ, Bool.false_eq_true, reduceIte] at hOk
    rw [stLookup_eq hInv eqName] at hOk
    cases hEqL : r.safe.env.lookup eqName with
    | none => rw [hEqL] at hOk; cases hOk
    | some d =>
      rw [hEqL] at hOk; cases d <;> try cases hOk
      rename_i en elp ety
      cases elp with
      | nil => cases hOk
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hOk
        | nil =>
          dsimp only at hOk
          by_cases hEn : (en != eqName) = true
          . simp only [hEn, reduceIte] at hOk; cases hOk
          . simp only [hEn, Bool.false_eq_true, reduceIte] at hOk
            have hEnEq : en = eqName := by
              cases h0 : (en == eqName)
              . simp [bne, h0] at hEn
              . exact beq_iff_eq.mp h0
            subst hEnEq
            cases hd : isDefEq defaultKernelFuel r.safe [] ety (expectedEqTypeExpr u) with
            | error _ => rw [hd] at hOk; cases hOk
            | ok p1 =>
              rw [hd] at hOk; cases p1 with | mk ok1 st1 =>
              cases ok1 with
              | false => cases hOk
              | true =>
                have (.intro hI1 (.intro hE1 _)) := defeq_sound hInv hd
                dsimp only at hOk
                split at hOk; · cases hOk
                rename_i hFr0; have hFr := of_not_neg_true hFr0
                by_cases hQ1 : st1.env.hasQuot = true
                . simp only [hQ1, reduceIte] at hOk; injection hOk with hr; subst hr
                  exact .intro hI1 (.intro hE1 hQ1)
                . simp only [hQ1, Bool.false_eq_true, reduceIte] at hOk
                  have hQ1f : st1.env.hasQuot = false := by cases hq : st1.env.hasQuot <;> simp_all
                  injection hOk with hr; subst hr
                  unfold checkQuotFresh at hFr; simp only [Bool.and_eq_true] at hFr
                  have hIndEq : HasIndDecl st1.env eqName :=
                    hasIndDecl_mono hE1 (.intro [u] (.intro ety hEqL))
                  have hQWF : KQuotientWF st1.env {} := by
                    refine .intro (by decide) (.intro hQ1f (.intro hIndEq ?_))
                    intro d hdMem; unfold KQuotSpec.toDecls at hdMem
                    rcases hdMem with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩
                    · exact (checkNotDeclared_sound hI1 hFr.1.1.1).1
                    · exact (checkNotDeclared_sound hI1 hFr.1.1.2).1
                    · exact (checkNotDeclared_sound hI1 hFr.1.2).1
                    · exact (checkNotDeclared_sound hI1 hFr.2).1
                    · cases h
                  have hWF' := env_wf_cons_quot hI1.envWF hQWF
                  have hExtQ := quot_env_extends hQWF
                  have hTbl' : DeclTableSound (st1.env.addQuot {})
                      (declTableInsertMany st1.declTable (KQuotSpec.toDecls {})) :=
                    declTable_insertMany_sound hI1.declTableSnd _
                  have hNoAx : forall d, Membership.mem (KQuotSpec.toDecls {}) d ->
                      forall n lp ty, Ne d (.axiomDecl n lp ty) := by
                    intro d hd _ _ _ hEq; unfold KQuotSpec.toDecls at hd
                    rcases hd with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩ <;> try cases hEq
                    cases h
                  refine .intro {
                    bumpInv := hI1.bumpInv, stackInv := hI1.stackInv, internInv := hI1.internInv
                    levelInv := hI1.levelInv, exprInv := hI1.exprInv, envTblInv := hI1.envTblInv
                    whnfMemoInv := hI1.whnfMemoInv, whnfMemoSnd := hI1.whnfMemoSnd
                    defEqMemoInv := hI1.defEqMemoInv, defEqMemoSnd := hI1.defEqMemoSnd
                    inferMemoInv := hI1.inferMemoInv, inferMemoSnd := hI1.inferMemoSnd
                    envWF := hWF', declTableSnd := hTbl'
                    whnfCacheSnd := whnfCache_mono hExtQ hI1.whnfCacheSnd
                    defEqCacheSnd := defEqCache_mono hExtQ hI1.defEqCacheSnd
                    inferCacheSnd := inferCache_mono hExtQ hI1.inferCacheSnd
                    natPrimOk := fun h => isAxiomIn_mono hExtQ (hI1.natPrimOk h)
                    axiomsTracked := fun ax hAx =>
                      axiomsTracked_prepend_nonAxioms hI1 hNoAx ax hAx
                  } (.intro (env_extends_trans hE1 hExtQ) rfl)

theorem checkMutualDefDecl_sound {raw : RawEnv} {r r' : CheckRunner} {s len : UInt32}
    (hInv : KernelStateInv r.safe)
    (hOk : checkMutualDefDecl (mkResolvedTables raw) r s len = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
    RealizesSafeDecl raw r'.safe.env (.mutualDefDecl s len) := by
  unfold checkMutualDefDecl at hOk
  cases hp : parseMutItems (mkResolvedTables raw) r s.toNat len.toNat none [] [] with
  | error _ => rw [hp] at hOk; cases hOk
  | ok p1 =>
    rw [hp] at hOk; cases p1 with | mk bs items =>
    dsimp only at hOk
    cases ht : checkMutItemTypes r (bs == .partialDecl) (items.map ParsedMutItem.name) r.getShadow items with
    | error _ => rw [ht] at hOk; cases hOk
    | ok sh1 =>
      rw [ht] at hOk; dsimp only at hOk
      cases hv : checkMutItemVals _ items with
      | error _ => rw [hv] at hOk; cases hOk
      | ok sh2 =>
        rw [hv] at hOk; injection hOk with hr; subst hr
        exact .intro (commitUnsafe_inv hInv).1 (.intro (commitUnsafe_inv hInv).2 trivial)

theorem checkOneDecl_sound {raw : RawEnv} (hWF : RawEnvWF raw) {r r' : CheckRunner} {d : RawDecl}
    (hDWF : RawDeclEntryWF raw d) (hInv : KernelStateInv r.safe)
    (hOk : checkOneDecl (mkResolvedTables raw) r d = .ok r') :
    KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\ RealizesSafeDecl raw r'.safe.env d := by
  cases d with
  | axiomDecl n ls ll ty isU => exact checkAxiomDecl_sound hWF hDWF hInv hOk
  | defDecl n ls ll ty val h s => exact checkDefDecl_sound hWF hDWF hInv hOk
  | thmDecl n ls ll ty val => exact checkThmDecl_sound hWF hDWF hInv hOk
  | opaqueDecl n ls ll ty val isU => exact checkOpaqueDecl_sound hWF hDWF hInv hOk
  | quotDecl => exact checkQuotDecl_sound hInv hOk
  | inductDecl ls ll np is il isU => exact checkInductDecl_sound hWF hDWF hInv hOk
  | mutualDefDecl s len => exact checkMutualDefDecl_sound hInv hOk

theorem checkDeclsLoop_sound {raw : RawEnv} (hWF : RawEnvWF raw) :
    forall {rem idx : Nat} {r r' : CheckRunner},
      idx + rem <= raw.decls.size ->
      KernelStateInv r.safe ->
      checkDeclsLoop (mkResolvedTables raw) rem idx r = .ok r' ->
      KernelStateInv r'.safe /\ EnvExtends r.safe.env r'.safe.env /\
      (forall k, k < rem -> RealizesSafeDecl raw r'.safe.env (raw.decls.getD (idx + k) .quotDecl))
  | 0, _, _, _, _, hInv, hOk => by
    unfold checkDeclsLoop at hOk; injection hOk with hr; subst hr
    exact .intro hInv (.intro (env_extends_refl _) (fun _ hk => by omega))
  | rem + 1, idx, r, r', hBnd, hInv, hOk => by
    unfold checkDeclsLoop at hOk; dsimp only [mkResolvedTables] at hOk
    have hDWF := hWF.declsWF.2.2.2 idx (by omega)
    cases h1 : checkOneDecl (mkResolvedTables raw) r (raw.decls.getD idx .quotDecl) with
    | error err => unfold mkResolvedTables at h1; rw [h1] at hOk; cases hOk
    | ok r1 =>
      have h1' := h1; unfold mkResolvedTables at h1'; rw [h1'] at hOk
      have (.intro hI1 (.intro hE1 hR1)) := checkOneDecl_sound hWF hDWF hInv h1
      have (.intro hI2 (.intro hE2 hR2)) := checkDeclsLoop_sound hWF (by omega) hI1 hOk
      refine .intro hI2 (.intro (env_extends_trans hE1 hE2) (fun k hk => ?_))
      cases k with
      | zero => simpa using realizesSafeDecl_mono hE2 hR1
      | succ k' =>
        have hEq : idx + (k' + 1) = idx + 1 + k' := by omega
        rw [hEq]; exact hR2 k' (by omega)

private theorem safeAxioms_in_env {raw : RawEnv} {E : KEnv}
    (hReal : RealizesSafeDecls raw E) {ax : KName} (hMem : Membership.mem (safeAxioms raw) ax) :
    IsAxiomIn E ax := by
  have hFold : forall (ds : List RawDecl),
      (forall d, Membership.mem ds d -> RealizesSafeDecl raw E d) ->
      Membership.mem (ds.foldr (fun d acc =>
        match d with
        | .axiomDecl n _ _ _ false => resolveName raw raw.names.size n :: acc
        | _ => acc) []) ax ->
      IsAxiomIn E ax := by
    intro ds; induction ds with
    | nil => intro _ hm; cases hm
    | cons d rest ih =>
      intro hAll hm
      have hRest := ih (fun x hx => hAll x (List.Mem.tail _ hx))
      cases d with
      | axiomDecl n ls ll ty isU =>
        cases isU with
        | true => exact hRest hm
        | false =>
          simp only [List.foldr_cons, List.mem_cons] at hm
          cases hm with
          | inl hEq =>
            have hR := hAll (.axiomDecl n ls ll ty false) (List.Mem.head _)
            unfold RealizesSafeDecl resolveNamedParams at hR; dsimp only at hR
            rw [hEq]; exact .intro _ (.intro _ hR)
          | inr hTail => exact hRest hTail
      | _ => exact hRest hm
  exact hFold raw.decls.toList hReal hMem

/-- Main arena-kernel soundness theorem: any accepted `.lkir` decodes to a well-formed
`KEnv` realizing every safe declaration with all axioms tracked in `out.usedAxioms`. -/
theorem checkLkirInArena_sound
    {lkir : ByteArray} {arena : Array UInt32} {cfg : CheckConfig} {out : CheckOutcome}
    (hCheck : checkLkirInArena lkir arena cfg = out)
    (hAcc : out.accepted = true) :
    exists (rawEnv : RawEnv) (E : KEnv),
      decodeLkir lkir = some rawEnv /\
      RealizesSafeDecls rawEnv E /\
      EnvWF E /\
      (forall ax, Membership.mem (safeAxioms rawEnv) ax -> Membership.mem out.usedAxioms ax) /\
      (forall ax, IsAxiomIn E ax -> Membership.mem out.usedAxioms ax) ∧
      E = (checkLkirWithEnv lkir arena cfg).2 ∧ validPrelude rawEnv = true := by
  unfold checkLkirInArena at hCheck
  unfold checkLkirWithEnv at hCheck ⊢
  cases he : earlyFailure lkir arena.size cfg
  case some => rw [he] at hCheck; subst hCheck; cases hAcc
  rw [he] at hCheck; dsimp only at hCheck ⊢
  cases hv : validateLkirWithLbrs lkir with
  | error _ => rw [hv] at hCheck; subst hCheck; cases hAcc
  | ok p =>
    rw [hv] at hCheck; cases p with | mk hdr lbrs =>
    dsimp only at hCheck ⊢
    by_cases hp : validPrelude (materializeEnv lkir hdr lbrs) = true
    case neg => rw [ite_eq_right hp] at hCheck; subst hCheck; cases hAcc
    rw [ite_eq_left hp] at hCheck ⊢
    cases hi : initArenaKernelState arena cfg with
    | error _ => rw [hi] at hCheck; subst hCheck; cases hAcc
    | ok st0 =>
      rw [hi] at hCheck; dsimp only at hCheck ⊢
      have hInv0 := (initArenaKernelState_inv hi).1
      have hValLkir : validateLkir lkir = .ok hdr := by unfold validateLkir; rw [hv]
      have (.intro raw0 (.intro hDec0 hWF0)) := validate_implies_decode_some hValLkir
      have hRawEq : raw0 = materializeEnv lkir hdr lbrs := by
        unfold decodeLkir at hDec0; rw [hv] at hDec0; injection hDec0 with h; exact h.symm
      subst hRawEq
      cases hl : runBudgeted (mkResolvedTables (materializeEnv lkir hdr lbrs)) (initCheckRunner st0)
          (arenaExhaustion (materializeEnv lkir hdr lbrs) arena.size cfg.memoPow2.toNat) with
      | error failure => cases failure; rw [hl] at hCheck; subst hCheck; cases hAcc
      | ok rFinal =>
        rw [hl] at hCheck; subst hCheck
        have (.intro hIF (.intro _ hRF)) := checkDeclsLoop_sound hWF0 (by simp [mkResolvedTables]) hInv0 (runBudgeted_ok hl)
        have hReal : RealizesSafeDecls (materializeEnv lkir hdr lbrs) rFinal.safe.env := by
          intro d hd
          have (.intro k (.intro hk hEq)) := List.mem_iff_getElem.mp hd
          have hGet : (materializeEnv lkir hdr lbrs).decls.getD (0 + k) .quotDecl = d := by
            simp only [Nat.zero_add, Array.getD]
            have hLt : k < (materializeEnv lkir hdr lbrs).decls.size := by simpa using hk
            simp only [hLt]
            simpa [Array.getElem_toList] using hEq
          rw [<- hGet]; exact hRF k (by simpa [mkResolvedTables] using hk)
        refine .intro (materializeEnv lkir hdr lbrs) (.intro rFinal.safe.env
          (.intro hDec0 (.intro hReal (.intro hIF.envWF (.intro ?_ ⟨hIF.axiomsTracked, rfl, hp⟩)))))
        intro ax hSafe
        exact hIF.axiomsTracked ax (safeAxioms_in_env hReal hSafe)

end LambKernel.Kernel
