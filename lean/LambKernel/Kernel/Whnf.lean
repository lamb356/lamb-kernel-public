import LambKernel.Kernel.WhnfBase

/-!
Typed recursor reduction and the weak-head reduction dispatcher. Kernel
operations are parameters so these proofs apply at every level of fuel.
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.Calculus

/-- Extract the major-premise argument index and constructor arity from a `KRecRule` LHS. -/
def recRuleMajorIdx (r : KRecRule) : Nat :=
  (splitAppSpine r.lhs).2.length - 1

private theorem split_args_at_major (args : List KExpr) (m : Nat) (hm : m < args.length) :
    args = (args.take m ++ [args.getD m (.bvar 0)]) ++ args.drop (m + 1) := by
  have h1 : args.take m ++ args.drop m = args := List.take_append_drop m args
  have hDrop : args.drop m = args.getD m (.bvar 0) :: args.drop (m + 1) := by
    rw [List.drop_eq_getElem_cons hm]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rw [List.append_assoc, List.singleton_append, <- hDrop, h1]

/-- Helper: expand `Nat` literal to `Nat.zero` or `Nat.succ` for `Nat.rec` iota matching. -/
def natLitToCtor (st : ArenaKernelState) (ctorName : KName) (e : KExpr) : KExpr :=
  match e with
  | .litNat 0 => if ctorName == natZeroName && hasNatIndBool st then .const natZeroName [] else e
  | .litNat (k + 1) =>
    if ctorName == natSuccName && hasNatIndBool st then .app (.const natSuccName []) (.litNat k) else e
  | _ => e

theorem natLitToCtor_sound {st : ArenaKernelState} (hInv : KernelStateInv st)
    (ctorName : KName) (e : KExpr) (G : KCtx) :
    DefEq st.env G e (natLitToCtor st ctorName e) := by
  unfold natLitToCtor
  cases e with
  | litNat k =>
    cases k with
    | zero =>
      by_cases hc : (ctorName == natZeroName && hasNatIndBool st) = true
      . simp only [hc, reduceIte]; simp only [Bool.and_eq_true] at hc
        exact DefEq.symm (DefEq.natZero (hasNatIndBool_sound hInv hc.2))
      . simp only [hc, Bool.false_eq_true, reduceIte]; exact DefEq.refl
    | succ k' =>
      by_cases hc : (ctorName == natSuccName && hasNatIndBool st) = true
      . simp only [hc, reduceIte]; simp only [Bool.and_eq_true] at hc
        exact DefEq.symm (DefEq.natSucc (hasNatIndBool_sound hInv hc.2))
      . simp only [hc, Bool.false_eq_true, reduceIte]; exact DefEq.refl
  | _ => exact DefEq.refl

/-- Match the arguments of a recursor without reducing the very redex we
are trying to match. In particular constructor parameters need only be
definitionally equal, e.g. `Prop` and `(fun t => t) Prop`. -/
def matchRecArgs (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (n : KName) (us : List KLevel) (args : List KExpr) (lhs : KExpr) :
    Except ErrorKind (Bool × ArenaKernelState) :=
  let (head, other) := splitAppSpine lhs
  if head != .const n us || other.length != args.length then .ok (false, st)
  else checkDefEqPairs ops st G (args.zip other)

/-- Compare only the application arguments, then check the substitutions
for the instantiated equation. Indices occur in the pattern and get checked
by conversion against the return indices of the constructor. -/
def applyRecRule (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (n : KName) (us : List KLevel) (args subArgs extra : List KExpr) (r : KRecRule) :
    Except ErrorKind (Option KExpr × ArenaKernelState) :=
  let lhs := KExpr.substList subArgs (r.lhs.substLevels r.lparams us)
  match matchRecArgs ops st G n us args lhs with
  | .error err => .error err
  | .ok (false, st1) => .ok (none, st1)
  | .ok (true, st1) =>
    let rhs := KExpr.substList subArgs (r.rhs.substLevels r.lparams us)
    guardRuleResult ops st1 G r.lparams us subArgs r.argTys (KExpr.mkApps rhs extra)

def tryOneRecRuleKLike (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (n : KName) (us : List KLevel) (preArgs : List KExpr) (major : KExpr)
    (extra : List KExpr) (r : KRecRule) :
    Except ErrorKind (Option KExpr × ArenaKernelState) :=
  let subArgs := preArgs.take (r.argTys.length - 1) ++ [major]
  applyRecRule ops st G n us (preArgs ++ [major]) subArgs extra r

private def recCtorFields (r : KRecRule) (m : KExpr) : Option (List KExpr) := do
  let (.const n _, args) := splitAppSpine m | none
  if n != r.ctorName || args.length < r.numFields then none
  else some (args.drop (args.length - r.numFields))

/-- A different constructor cannot be the abstract major of a structure.
This also avoids scanning the eta table on ordinary constructor misses. -/
private def recMajorMayEta (st : ArenaKernelState) (m : KExpr) : Bool :=
  match (splitAppSpine m).1 with
  | .const n _ => match stLookup st n with
    | some (.ctorDecl ..) => false
    | _ => true
  | .sort _ | .forallE .. | .lam .. | .litNat _ | .litStr _ => false
  | _ => true

/-- Read the actual constructor parameters in the generated pattern.
An auxiliary recursor can target a specialized outer structure. -/
private def recEtaParams (r : KRecRule) (er : KStructEtaRule) (us : List KLevel)
    (pre : List KExpr) : Option (List KLevel × List KExpr) := do
  let .app _ pat := r.lhs | none
  let (.const n ls, args) := splitAppSpine pat | none
  if n != er.ctorName || er.numFields != r.numFields ||
      args.length != er.numParams + er.numFields then none
  else some (ls.map (KLevel.subst r.lparams us), (args.take er.numParams).map
    (fun a => KExpr.substList pre (a.substLevels r.lparams us)))

/-- If the major is an abstract structure, its eta rule can expose its
fields. Check its type first, including the specialized uniform parameters.
The candidate still passes ordinary argument conversion and typed iota. -/
def recMajorView (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (r : KRecRule) (us : List KLevel) (pre : List KExpr) (m : KExpr) :
    Except ErrorKind (Option (KExpr × List KExpr) × ArenaKernelState) :=
  let c := natLitToCtor st r.ctorName m
  match recCtorFields r c with
  | some fs => .ok (some (c, fs), st)
  | none =>
    if !recMajorMayEta st m then .ok (none, st)
    else match st.env.etaRules.find? (fun e => e.ctorName == r.ctorName) with
    | none => .ok (none, st)
    | some er =>
      match recEtaParams r er us pre with
      | none => .ok (none, st)
      | some (ls, ps) =>
        if ls.length == er.lparams.length && ps.length == er.numParams then
          match checkHasTypeOps ops st G m (KExpr.mkApps (.const er.typeName ls) ps) with
          | .error err => .error err
          | .ok (false, s) => .ok (none, s)
          | .ok (true, s) =>
            let fs := (List.range er.numFields).map (fun i => KExpr.proj er.typeName i m)
            .ok (some (KExpr.mkApps (.const er.ctorName ls) (ps ++ fs), fs), s)
        else .ok (none, st)

theorem recMajorView_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {r : KRecRule} {us : List KLevel}
    {pre : List KExpr} {m : KExpr} {view : Option (KExpr × List KExpr)}
    (hInv : KernelStateInv st) (hOk : recMajorView ops st G r us pre m = .ok (view, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧
      (∀ c fs, view = some (c, fs) → DefEq st'.env G m c) := by
  simp only [recMajorView] at hOk
  split at hOk
  · cases hOk
    refine ⟨hInv, env_extends_refl _, ?_⟩
    rintro c fs h; cases h; exact natLitToCtor_sound hInv _ _ _
  split at hOk
  · cases hOk; exact ⟨hInv, env_extends_refl _, fun _ _ h => by cases h⟩
  split at hOk
  · cases hOk; exact ⟨hInv, env_extends_refl _, fun _ _ h => by cases h⟩
  rename_i er he
  split at hOk
  · cases hOk; exact ⟨hInv, env_extends_refl _, fun _ _ h => by cases h⟩
  split at hOk
  · rename_i hLen
    simp only [Bool.and_eq_true, beq_iff_eq] at hLen
    split at hOk
    · cases hOk
    · rename_i _ hc
      obtain ⟨hI, hE, _⟩ := checkHasTypeOps_sound hOps hInv hc
      cases hOk; exact ⟨hI, hE, fun _ _ h => by cases h⟩
    · rename_i _ hc
      obtain ⟨hI, hE, hT⟩ := checkHasTypeOps_sound hOps hInv hc
      cases hOk
      refine ⟨hI, hE, ?_⟩
      rintro c fs h; cases h
      exact .symm (.structEta (hE.2.2.2.1 er (List.mem_of_find?_eq_some he)) hLen.1 hLen.2 (hT rfl))
  · cases hOk; exact ⟨hInv, env_extends_refl _, fun _ _ h => by cases h⟩

/-- Regular (constructor-driven) iota reduction. The telescope contains
parameters, motives, minors and the constructor fields, in that order. -/
def tryOneRecRuleReg (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (n : KName) (us : List KLevel) (preArgs : List KExpr) (major : KExpr)
    (extra : List KExpr) (r : KRecRule) :
    Except ErrorKind (Option KExpr × ArenaKernelState) :=
  match ops.whnf true st G major with
  | .error err => .error err
  | .ok (majorW, st1) =>
    match recMajorView ops st1 G r us preArgs majorW with
    | .error err => .error err
    | .ok (none, st2) => .ok (none, st2)
    | .ok (some (ctor, fields), st2) =>
      let subArgs := preArgs.take (r.argTys.length - r.numFields) ++ fields
      applyRecRule ops st2 G n us (preArgs ++ [ctor]) subArgs extra r

/-- Clean dispatcher for matching a single `KRecRule` (`<= 12` lines). -/
def tryRecRule (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (n : KName) (us : List KLevel) (args : List KExpr) (r : KRecRule) :
    Except ErrorKind (Prod (Option KExpr) ArenaKernelState) :=
  let majorIdx := recRuleMajorIdx r
  if r.recName != n || us.length != r.lparams.length || args.length <= majorIdx then .ok (none, st)
  else
    let preArgs := args.take majorIdx
    let major := args.getD majorIdx (.bvar 0)
    let extra := args.drop (majorIdx + 1)
    if r.isKLike then tryOneRecRuleKLike ops st G n us preArgs major extra r
    else tryOneRecRuleReg ops st G n us preArgs major extra r

private theorem defEq_mkApps_zip {E : KEnv} {G : KCtx} :
    forall {xs ys : List KExpr} {h : KExpr},
      xs.length = ys.length ->
      (forall p, Membership.mem (xs.zip ys) p -> DefEq E G p.1 p.2) ->
      DefEq E G (KExpr.mkApps h xs) (KExpr.mkApps h ys)
  | [], [], _, _, _ => DefEq.refl
  | x :: xs, y :: ys, h, hLen, hAll => by
    have hxy := hAll (x, y) (List.Mem.head _)
    have hRest : forall p, Membership.mem (xs.zip ys) p -> DefEq E G p.1 p.2 :=
      fun p hp => hAll p (List.Mem.tail _ hp)
    have hSub : DefEq E G (KExpr.mkApps (.app h x) xs) (KExpr.mkApps (.app h y) ys) :=
      DefEq.trans (defEq_mkApps_head (DefEq.appCongr DefEq.refl hxy) xs)
        (defEq_mkApps_zip (by simp at hLen; exact hLen) hRest)
    exact hSub
  | [], _ :: _, _, hLen, _ | _ :: _, [], _, hLen, _ => by simp at hLen

theorem matchRecArgs_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {n : KName} {us : List KLevel}
    {args : List KExpr} {lhs : KExpr} {ok : Bool} (hInv : KernelStateInv st)
    (hOk : matchRecArgs ops st G n us args lhs = .ok (ok, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧
    (ok = true → DefEq st'.env G (KExpr.mkApps (.const n us) args) lhs) := by
  have hSp := mkApps_splitAppSpine lhs
  unfold matchRecArgs at hOk
  cases hs : splitAppSpine lhs with
  | mk head other =>
    rw [hs] at hOk hSp
    dsimp only at hOk hSp
    split at hOk
    · cases hOk
      exact ⟨hInv, env_extends_refl _, by simp⟩
    · rename_i h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h
      obtain ⟨hI, hE, hD⟩ := checkDefEqPairs_sound hOps G _ st ok st' hInv hOk
      refine ⟨hI, hE, fun he => ?_⟩
      rw [← hSp, h.1]
      exact defEq_mkApps_zip h.2.symm (hD he)

theorem applyRecRule_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {n : KName} {us : List KLevel}
    {args subArgs extra : List KExpr} {r : KRecRule} {res : Option KExpr}
    (hInv : KernelStateInv st) (hMem : r ∈ st.env.recRules)
    (hLenU : us.length = r.lparams.length)
    (hOk : applyRecRule ops st G n us args subArgs extra r = .ok (res, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧
    (∀ w, res = some w → DefEq st'.env G (KExpr.mkApps (.const n us) (args ++ extra)) w) := by
  unfold applyRecRule at hOk
  dsimp only at hOk
  cases hd : matchRecArgs ops st G n us args (KExpr.substList subArgs (r.lhs.substLevels r.lparams us)) with
  | error _ => rw [hd] at hOk; cases hOk
  | ok pair =>
    obtain ⟨ok, st1⟩ := pair
    rw [hd] at hOk
    obtain ⟨hI1, hE1, hD⟩ := matchRecArgs_sound hOps hInv hd
    cases ok with
    | false =>
      cases hOk
      exact ⟨hI1, hE1, fun _ h => by cases h⟩
    | true =>
      obtain ⟨hI2, hE2, hGuard⟩ := guardRuleResult_sound hOps hI1 hOk
      have hE := env_extends_trans hE1 hE2
      refine ⟨hI2, hE, fun w hw => ?_⟩
      obtain ⟨he, hLen, ht⟩ := hGuard w hw
      rw [he, defEq_mkApps_append]
      exact defEq_mkApps_head (.trans (defEq_mono hE2 (hD rfl))
        (.iota (hE.2.1 r hMem) hLenU hLen ht)) extra

theorem tryOneRecRuleKLike_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {n : KName} {us : List KLevel}
    {preArgs extra : List KExpr} {major : KExpr} {r : KRecRule} {res : Option KExpr}
    (hInv : KernelStateInv st) (hMem : Membership.mem st.env.recRules r)
    (hLenU : us.length = r.lparams.length)
    (hOk : tryOneRecRuleKLike ops st G n us preArgs major extra r = .ok (res, st')) :
    KernelStateInv st' ∧ EnvExtends st.env st'.env ∧
    (∀ w, res = some w →
      DefEq st'.env G (KExpr.mkApps (.const n us) ((preArgs ++ [major]) ++ extra)) w) :=
  applyRecRule_sound hOps hInv hMem hLenU hOk

theorem tryOneRecRuleReg_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {n : KName} {us : List KLevel}
    {preArgs extra : List KExpr} {major : KExpr} {r : KRecRule} {res : Option KExpr}
    (hInv : KernelStateInv st) (hMem : Membership.mem st.env.recRules r)
    (hLenU : us.length = r.lparams.length)
    (hOk : tryOneRecRuleReg ops st G n us preArgs major extra r = .ok (res, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\
    (forall w, res = some w ->
      DefEq st'.env G (KExpr.mkApps (.const n us) ((preArgs ++ [major]) ++ extra)) w) := by
  unfold tryOneRecRuleReg at hOk
  cases hw : ops.whnf true st G major with
  | error _ => rw [hw] at hOk; cases hOk
  | ok pair =>
    obtain ⟨majorW, st1⟩ := pair
    rw [hw] at hOk; dsimp only at hOk
    obtain ⟨hI1, hE1, hDE⟩ := hOps.whnfOk true st G major majorW st1 hInv hw
    cases hv : recMajorView ops st1 G r us preArgs majorW with
    | error _ => rw [hv] at hOk; cases hOk
    | ok v =>
      obtain ⟨view, st2⟩ := v
      rw [hv] at hOk
      obtain ⟨hI2, hE2, hView⟩ := recMajorView_sound hOps hI1 hv
      have hExt := env_extends_trans hE1 hE2
      cases view with
      | none => cases hOk; exact ⟨hI2, hExt, fun _ h => by cases h⟩
      | some item =>
        obtain ⟨ctor, fields⟩ := item
        dsimp only at hOk
        obtain ⟨hI3, hE3, hD⟩ := applyRecRule_sound hOps hI2 (hExt.2.1 r hMem) hLenU hOk
        refine ⟨hI3, env_extends_trans hExt hE3, fun w hw' => ?_⟩
        have hMC := DefEq.trans (defEq_mono hE2 hDE) (hView ctor fields rfl)
        have hd := hD w hw'
        rw [defEq_mkApps_append, defEq_mkApps_append] at hd ⊢
        exact .trans (defEq_mkApps_head (.appCongr .refl (defEq_mono hE3 hMC)) extra) hd

theorem tryRecRule_sound {ops : KernelOps} (hOps : OpsSound ops)
    {st st' : ArenaKernelState} {G : KCtx} {n : KName} {us : List KLevel}
    {args : List KExpr} {r : KRecRule} {res : Option KExpr}
    (hInv : KernelStateInv st) (hMem : Membership.mem st.env.recRules r)
    (hOk : tryRecRule ops st G n us args r = .ok (res, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\
    (forall w, res = some w -> DefEq st'.env G (KExpr.mkApps (.const n us) args) w) := by
  unfold tryRecRule at hOk; dsimp only at hOk
  by_cases hc : (r.recName != n || us.length != r.lparams.length || args.length <= recRuleMajorIdx r) = true
  . simp only [hc, reduceIte] at hOk
    injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun _ h => by cases h))
  . simp only [hc, Bool.false_eq_true, reduceIte] at hOk
    have hLenU : us.length = r.lparams.length := by
      cases h1 : (us.length != r.lparams.length)
      . simp only [bne_eq_false_iff_eq] at h1; exact h1
      . simp [h1] at hc
    have hLtM : recRuleMajorIdx r < args.length := by
      cases h2 : decide (args.length <= recRuleMajorIdx r)
      . simp only [decide_eq_false_iff_not] at h2; omega
      . simp [h2] at hc
    have hSplit := split_args_at_major args (recRuleMajorIdx r) hLtM
    cases hK : r.isKLike with
    | true =>
      simp only [hK, reduceIte] at hOk
      have (.intro hI1 (.intro hE1 hDE)) := tryOneRecRuleKLike_sound hOps hInv hMem hLenU hOk
      exact .intro hI1 (.intro hE1 (fun w hw => by rw [hSplit]; exact hDE w hw))
    | false =>
      simp only [hK, Bool.false_eq_true, reduceIte] at hOk
      have (.intro hI1 (.intro hE1 hDE)) := tryOneRecRuleReg_sound hOps hInv hMem hLenU hOk
      exact .intro hI1 (.intro hE1 (fun w hw => by rw [hSplit]; exact hDE w hw))

/-- Search `rules` for an applicable recursor reduction rule. -/
def tryReduceRecList (ops : KernelOps) (st : ArenaKernelState) (G : KCtx)
    (n : KName) (us : List KLevel) (args : List KExpr) :
    List KRecRule -> Except ErrorKind (Prod (Option KExpr) ArenaKernelState)
  | [] => .ok (none, st)
  | r :: rs =>
    if r.recName != n then tryReduceRecList ops st G n us args rs
    else match tryRecRule ops st G n us args r with
    | .error err => .error err
    | .ok (some w, st1) => .ok (some w, st1)
    | .ok (none, st1) => tryReduceRecList ops st1 G n us args rs

theorem tryReduceRecList_sound {ops : KernelOps} (hOps : OpsSound ops)
    (G : KCtx) (n : KName) (us : List KLevel) (args : List KExpr) :
    forall rules st res st', KernelStateInv st ->
      (forall r, Membership.mem rules r -> Membership.mem st.env.recRules r) ->
      tryReduceRecList ops st G n us args rules = .ok (res, st') ->
      KernelStateInv st' /\ EnvExtends st.env st'.env /\
      (forall w, res = some w -> DefEq st'.env G (KExpr.mkApps (.const n us) args) w)
  | [], st, res, st', hInv, _, hOk => by
    unfold tryReduceRecList at hOk; injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (fun _ h => by cases h))
  | r :: rs, st, res, st', hInv, hSub, hOk => by
    unfold tryReduceRecList at hOk
    split at hOk
    . exact tryReduceRecList_sound hOps G n us args rs st res st' hInv
        (fun x hx => hSub x (List.Mem.tail _ hx)) hOk
    . cases h1 : tryRecRule ops st G n us args r with
      | error err => rw [h1] at hOk; cases hOk
      | ok p1 =>
        rw [h1] at hOk; cases p1 with | mk o1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := tryRecRule_sound hOps hInv (hSub r (List.Mem.head _)) h1
        cases o1 with
        | some w1 =>
          injection hOk with h0; injection h0 with hr hs; subst hr; subst hs
          exact .intro hI1 (.intro hE1 hDE1)
        | none =>
          have (.intro hI2 (.intro hE2 hDE2)) := tryReduceRecList_sound hOps G n us args rs st1 res st' hI1
            (fun x hx => hE1.2.1 x (hSub x (List.Mem.tail _ hx))) hOk
          exact .intro hI2 (.intro (env_extends_trans hE1 hE2) hDE2)

/-! ### Top-Level `whnfStep` Dispatcher & Soundness -/

/-- Handle `.const n us` applied to non-empty `args` (Quot.lift, Nat.succ, Nat binop, iota, delta). -/
def whnfAppConst (ops : KernelOps) (unfoldDelta : Bool) (st : ArenaKernelState) (G : KCtx)
    (e : KExpr) (n : KName) (us : List KLevel) (args : List KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  if st.env.hasQuot && n == quotLiftName && us.length == 2 && args.length >= 6 then
    match tryReduceQuotLift ops st G us args with
    | .error err => .error err
    | .ok (some w, st1) => ops.whnf unfoldDelta st1 G w
    | .ok (none, st1) => .ok (e, st1)
  else if n == natSuccName && us.isEmpty && args.length == 1 && hasNatIndBool st then
    match whnfToNatLit ops st G (args.getD 0 (.bvar 0)) with
    | .error err => .error err
    | .ok (some k, st1) => .ok (.litNat (k + 1), st1)
    | .ok (none, st1) => .ok (e, st1)
  else if args.length == 2 && us.isEmpty && isNatBinOpName n && hasNatIndBool st then
    match tryReduceNatBinOp ops st G n (args.getD 0 (.bvar 0)) (args.getD 1 (.bvar 0)) with
    | .error err => .error err
    | .ok (some w, st1) => .ok (w, st1)
    | .ok (none, st1) =>
      if unfoldDelta then
        match stLookupUnfoldable st1 n with
        | some (lp, val, _) =>
          if us.length == lp.length && val.isClosed then
            ops.whnf true st1 G (KExpr.mkApps (val.substLevels lp us) args)
          else .ok (e, st1)
        | none => .ok (e, st1)
      else .ok (e, st1)
  else
    match tryReduceRecList ops st G n us args st.env.recRules with
    | .error err => .error err
    | .ok (some w, st1) => ops.whnf unfoldDelta st1 G w
    | .ok (none, st1) =>
      if unfoldDelta then
        match stLookupUnfoldable st1 n with
        | some (lp, val, _) =>
          if us.length == lp.length && val.isClosed then
            ops.whnf true st1 G (KExpr.mkApps (val.substLevels lp us) args)
          else .ok (e, st1)
        | none => .ok (e, st1)
      else .ok (e, st1)

/-- Try delta unfolding of `.const n us` applied to `args`. -/
def whnfDeltaApp (ops : KernelOps) (unfoldDelta : Bool) (st : ArenaKernelState) (G : KCtx)
    (e : KExpr) (n : KName) (us : List KLevel) (args : List KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  if !unfoldDelta then .ok (e, st)
  else match stLookupUnfoldable st n with
  | some (lp, val, _) =>
    if us.length == lp.length && val.isClosed then
      ops.whnf true st G (KExpr.mkApps (val.substLevels lp us) args)
    else .ok (e, st)
  | none => .ok (e, st)

/-- Compact helper for `whnf` on `.app` (`<= 18` lines). -/
def whnfAppHead (ops : KernelOps) (unfoldDelta : Bool) (st : ArenaKernelState) (G : KCtx)
    (e : KExpr) (head : KExpr) (args : List KExpr) :
    Except ErrorKind (Prod KExpr ArenaKernelState) :=
  match head, args with
  | .lam _ _ A body, a0 :: rest =>
    match checkHasTypeOps ops st G a0 A with
    | .error err => .error err
    | .ok (true, st1) => ops.whnf unfoldDelta st1 G (KExpr.mkApps (body.subst 0 a0) rest)
    | .ok (false, st1) => .ok (e, st1)
  | .const n us, args => whnfAppConst ops unfoldDelta st G e n us args
  | head, args =>
    -- Keep the arguments available to a projected primitive operator.
    -- Unfolding its bare constant first can expand an entire recursor tree.
    match ops.whnf false st G head with
    | .error err => .error err
    | .ok (headW, st1) =>
      if headW == head then .ok (e, st1)
      else ops.whnf unfoldDelta st1 G (KExpr.mkApps headW args)

/-- Single WHNF step with memo cache lookup/update (`<= 18` lines). -/
def whnfStep (ops : KernelOps) (unfoldDelta : Bool) (st : ArenaKernelState) (G : KCtx)
    (e : KExpr) : Except ErrorKind (Prod KExpr ArenaKernelState) :=
  match whnfCacheLookup st.whnfCache unfoldDelta G e with
  | some w => .ok (w, st)
  | none =>
    let res :=
      match e with
      | .letE _ _ _ val body => ops.whnf unfoldDelta st G (body.subst 0 val)
      | .app _ _ =>
        let (h, args) := splitAppSpine e
        whnfAppHead ops unfoldDelta st G e h args
      | .const n us =>
        if n == natZeroName && us.isEmpty && hasNatIndBool st then .ok (.litNat 0, st)
        else whnfDeltaApp ops unfoldDelta st G e n us []
      | .proj tn idx s =>
        match tryReduceProj ops st G tn idx s with
        | .error err => .error err
        | .ok (some w, st1) => ops.whnf unfoldDelta st1 G w
        | .ok (none, st1) => .ok (e, st1)
      | _ => .ok (e, st)
    match res with
    | .error err => .error err
    | .ok (w, st1) =>
      .ok (w, { st1 with whnfCache := whnfCacheInsert st1.whnfCache unfoldDelta G e w })

theorem whnfDeltaApp_sound {ops : KernelOps} (hOps : OpsSound ops)
    {unfoldDelta : Bool} {st st' : ArenaKernelState} {G : KCtx} {e w : KExpr}
    {n : KName} {us : List KLevel} {args : List KExpr}
    (hInv : KernelStateInv st) (hEq : e = KExpr.mkApps (.const n us) args)
    (hOk : whnfDeltaApp ops unfoldDelta st G e n us args = .ok (w, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ DefEq st'.env G e w := by
  unfold whnfDeltaApp at hOk
  split at hOk
  . injection hOk with hp; injection hp with hw hs; subst hw; subst hs
    exact .intro hInv (.intro (env_extends_refl _) DefEq.refl)
  . cases hu : stLookupUnfoldable st n with
    | none =>
      rw [hu] at hOk; injection hOk with hp; injection hp with hw hs; subst hw; subst hs
      exact .intro hInv (.intro (env_extends_refl _) DefEq.refl)
    | some p =>
      rw [hu] at hOk; cases p with | mk lp r => cases r with | mk val hint =>
      dsimp only at hOk
      by_cases hc : (us.length == lp.length && val.isClosed) = true
      . simp only [hc, reduceIte] at hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have (.intro hI1 (.intro hE1 hDE1)) := hOps.whnfOk true st G _ w st' hInv hOk
        have hD : DefEq st'.env G (.const n us) (val.substLevels lp us) :=
          DefEq.delta (lookupUnfoldable_mono hE1 (stLookupUnfoldable_sound hInv hu)) hc.1 hc.2
        exact .intro hI1 (.intro hE1 (by rw [hEq]; exact DefEq.trans (defEq_mkApps_head hD args) hDE1))
      . simp only [hc, Bool.false_eq_true, reduceIte] at hOk
        injection hOk with hp; injection hp with hw hs; subst hw; subst hs
        exact .intro hInv (.intro (env_extends_refl _) DefEq.refl)

private theorem whnfAppConst_delta_tail {ops : KernelOps} (hOps : OpsSound ops)
    {unfoldDelta : Bool} {st1 st' : ArenaKernelState} {G : KCtx} {e w : KExpr}
    {n : KName} {us : List KLevel} {args : List KExpr}
    (hI1 : KernelStateInv st1) (hEq : e = KExpr.mkApps (.const n us) args)
    (hOk : (if unfoldDelta then
        match stLookupUnfoldable st1 n with
        | some (lp, val, _) =>
          if us.length == lp.length && val.isClosed then
            ops.whnf true st1 G (KExpr.mkApps (val.substLevels lp us) args)
          else .ok (e, st1)
        | none => .ok (e, st1)
      else .ok (e, st1)) = .ok (w, st')) :
    KernelStateInv st' /\ EnvExtends st1.env st'.env /\ DefEq st'.env G e w := by
  have hSame : whnfDeltaApp ops unfoldDelta st1 G e n us args = .ok (w, st') := by
    unfold whnfDeltaApp; cases unfoldDelta <;> simp_all
  exact whnfDeltaApp_sound hOps hI1 hEq hSame

theorem whnfAppConst_sound {ops : KernelOps} (hOps : OpsSound ops)
    {unfoldDelta : Bool} {st st' : ArenaKernelState} {G : KCtx} {e w : KExpr}
    {n : KName} {us : List KLevel} {args : List KExpr}
    (hInv : KernelStateInv st) (hEq : e = KExpr.mkApps (.const n us) args)
    (hOk : whnfAppConst ops unfoldDelta st G e n us args = .ok (w, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ DefEq st'.env G e w := by
  unfold whnfAppConst at hOk
  split at hOk
  . rename_i hQ
    simp only [Bool.and_eq_true, beq_iff_eq] at hQ
    cases hq : tryReduceQuotLift ops st G us args with
    | error err => rw [hq] at hOk; cases hOk
    | ok p1 =>
      rw [hq] at hOk; cases p1 with | mk o1 st1 =>
      have (.intro hI1 (.intro hE1 hDE1)) := tryReduceQuotLift_sound hOps hInv hq
      cases o1 with
      | none =>
        injection hOk with hp; injection hp with hw hs; subst hw; subst hs
        exact .intro hI1 (.intro hE1 DefEq.refl)
      | some w1 =>
        have (.intro hI2 (.intro hE2 hDE2)) := hOps.whnfOk unfoldDelta st1 G w1 w st' hI1 hOk
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2)
          (by rw [hEq, hQ.1.1.2]; exact DefEq.trans (defEq_mono hE2 (hDE1 w1 rfl)) hDE2))
  . split at hOk
    . rename_i _ hS
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hS
      cases ha : whnfToNatLit ops st G (args.getD 0 (.bvar 0)) with
      | error err => rw [ha] at hOk; cases hOk
      | ok p1 =>
        rw [ha] at hOk; cases p1 with | mk o1 st1 =>
        have (.intro hI1 (.intro hE1 hDE1)) := whnfToNatLit_sound hOps hInv ha
        cases o1 with
        | none =>
          injection hOk with hp; injection hp with hw hs; subst hw; subst hs
          exact .intro hI1 (.intro hE1 DefEq.refl)
        | some k =>
          injection hOk with hp; injection hp with hw hs; subst hw; subst hs
          have hArgs1 : exists a0, args = [a0] := by
            cases args with | nil => simp at hS | cons x xs =>
              cases xs with | nil => exact .intro x rfl | cons _ _ => simp at hS
          have (.intro a0 hA0) := hArgs1
          have hDEa : DefEq st1.env G a0 (.litNat k) := by rw [hA0] at hDE1; exact hDE1 k rfl
          refine .intro hI1 (.intro hE1 ?_)
          rw [hEq, hA0, hS.1.1.1, hS.1.1.2]
          exact DefEq.trans (DefEq.appCongr DefEq.refl hDEa)
            (DefEq.natSucc (hasNatInd_mono hE1 (hasNatIndBool_sound hInv hS.2)))
    . split at hOk
      . rename_i _ _ hB
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hB
        cases hb : tryReduceNatBinOp ops st G n (args.getD 0 (.bvar 0)) (args.getD 1 (.bvar 0)) with
        | error err => rw [hb] at hOk; cases hOk
        | ok p1 =>
          rw [hb] at hOk; cases p1 with | mk o1 st1 =>
          have (.intro hI1 (.intro hE1 hDE1)) := tryReduceNatBinOp_sound hOps hInv hb
          cases o1 with
          | some w1 =>
            injection hOk with hp; injection hp with hw hs; subst hw; subst hs
            have hArgs2 : exists a0 a1, args = [a0, a1] := by
              cases args with | nil => simp at hB | cons x r =>
                cases r with | nil => simp at hB | cons y r2 =>
                  cases r2 with | nil => exact .intro x (.intro y rfl) | cons _ _ => simp at hB
            have (.intro a0 (.intro a1 hA2)) := hArgs2
            refine .intro hI1 (.intro hE1 ?_)
            rw [hEq, hA2, hB.1.1.2]; rw [hA2] at hDE1; exact hDE1 w1 rfl
          | none =>
            have (.intro hI2 (.intro hE2 hDE2)) := whnfAppConst_delta_tail hOps hI1 hEq hOk
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2) hDE2)
      . cases hr : tryReduceRecList ops st G n us args st.env.recRules with
        | error err => rw [hr] at hOk; cases hOk
        | ok p1 =>
          rw [hr] at hOk; cases p1 with | mk o1 st1 =>
          have (.intro hI1 (.intro hE1 hDE1)) :=
            tryReduceRecList_sound hOps G n us args st.env.recRules st o1 st1 hInv (fun _ h => h) hr
          cases o1 with
          | some w1 =>
            have (.intro hI2 (.intro hE2 hDE2)) := hOps.whnfOk unfoldDelta st1 G w1 w st' hI1 hOk
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2)
              (by rw [hEq]; exact DefEq.trans (defEq_mono hE2 (hDE1 w1 rfl)) hDE2))
          | none =>
            have (.intro hI2 (.intro hE2 hDE2)) := whnfAppConst_delta_tail hOps hI1 hEq hOk
            exact .intro hI2 (.intro (env_extends_trans hE1 hE2) hDE2)

theorem whnfAppHead_sound {ops : KernelOps} (hOps : OpsSound ops)
    {unfoldDelta : Bool} {st st' : ArenaKernelState} {G : KCtx} {e w head : KExpr} {args : List KExpr}
    (hInv : KernelStateInv st) (hEq : e = KExpr.mkApps head args)
    (hOk : whnfAppHead ops unfoldDelta st G e head args = .ok (w, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ DefEq st'.env G e w := by
  unfold whnfAppHead at hOk
  match head, args with
  | .lam n bi A body, a0 :: rest =>
    dsimp only at hOk
    cases ht : checkHasTypeOps ops st G a0 A with
    | error err => rw [ht] at hOk; cases hOk
    | ok p1 =>
      rw [ht] at hOk; cases p1 with | mk ok1 st1 =>
      have (.intro hI1 (.intro hE1 hWT1)) := checkHasTypeOps_sound hOps hInv ht
      cases ok1 with
      | false =>
        injection hOk with hp; injection hp with hw hs; subst hw; subst hs
        exact .intro hI1 (.intro hE1 DefEq.refl)
      | true =>
        have (.intro hI2 (.intro hE2 hDE2)) := hOps.whnfOk unfoldDelta st1 G _ w st' hI1 hOk
        have hBeta : DefEq st'.env G (.app (.lam n bi A body) a0) (body.subst 0 a0) :=
          DefEq.beta (wellTyped_mono hE2 (hWT1 rfl))
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2)
          (by rw [hEq]; exact DefEq.trans (defEq_mkApps_head hBeta rest) hDE2))
  | .const n us, args => exact whnfAppConst_sound hOps hInv hEq hOk
  | .bvar _, args | .sort _, args | .app _ _, args | .lam _ _ _ _, []
  | .forallE _ _ _ _, args | .letE _ _ _ _ _, args | .litNat _, args
  | .litStr _, args | .proj _ _ _, args =>
    dsimp only at hOk
    cases hw : ops.whnf false st G _ with
    | error err => rw [hw] at hOk; cases hOk
    | ok p1 =>
      rw [hw] at hOk; cases p1 with | mk headW st1 =>
      dsimp only at hOk
      have (.intro hI1 (.intro hE1 hDE1)) := hOps.whnfOk false st G _ headW st1 hInv hw
      split at hOk
      . injection hOk with hp; injection hp with hw' hs; subst hw'; subst hs
        exact .intro hI1 (.intro hE1 DefEq.refl)
      . have (.intro hI2 (.intro hE2 hDE2)) := hOps.whnfOk unfoldDelta st1 G _ w st' hI1 hOk
        exact .intro hI2 (.intro (env_extends_trans hE1 hE2)
          (by rw [hEq]; exact DefEq.trans (defEq_mkApps_head (defEq_mono hE2 hDE1) _) hDE2))

private theorem whnfCache_update_inv {st1 : ArenaKernelState} {u : Bool} {G : KCtx} {e w : KExpr}
    (hI1 : KernelStateInv st1) (hDE : DefEq st1.env G e w) :
    KernelStateInv { st1 with whnfCache := whnfCacheInsert st1.whnfCache u G e w } :=
  { bumpInv := hI1.bumpInv, stackInv := hI1.stackInv, internInv := hI1.internInv
    levelInv := hI1.levelInv, exprInv := hI1.exprInv, envTblInv := hI1.envTblInv
    whnfMemoInv := hI1.whnfMemoInv, whnfMemoSnd := hI1.whnfMemoSnd
    defEqMemoInv := hI1.defEqMemoInv, defEqMemoSnd := hI1.defEqMemoSnd
    inferMemoInv := hI1.inferMemoInv, inferMemoSnd := hI1.inferMemoSnd
    envWF := hI1.envWF, declTableSnd := hI1.declTableSnd
    whnfCacheSnd := whnfCache_insert_sound hI1.whnfCacheSnd hDE
    defEqCacheSnd := hI1.defEqCacheSnd, inferCacheSnd := hI1.inferCacheSnd
    natPrimOk := hI1.natPrimOk, axiomsTracked := hI1.axiomsTracked }

/-- Main soundness theorem for `whnfStep`. -/
theorem whnfStep_sound {ops : KernelOps} (hOps : OpsSound ops)
    {unfoldDelta : Bool} {st st' : ArenaKernelState} {G : KCtx} {e w : KExpr}
    (hInv : KernelStateInv st) (hOk : whnfStep ops unfoldDelta st G e = .ok (w, st')) :
    KernelStateInv st' /\ EnvExtends st.env st'.env /\ DefEq st'.env G e w := by
  unfold whnfStep at hOk
  cases hc : whnfCacheLookup st.whnfCache unfoldDelta G e with
  | some w0 =>
    rw [hc] at hOk; injection hOk with hp; injection hp with hw hs; subst hw; subst hs
    exact .intro hInv (.intro (env_extends_refl _) (whnfCache_lookup_sound hInv.whnfCacheSnd hc))
  | none =>
    rw [hc] at hOk; dsimp only at hOk
    suffices hCore : forall st1 w1,
        (match e with
         | .letE _ _ _ val body => ops.whnf unfoldDelta st G (body.subst 0 val)
         | .app _ _ => let (h, args) := splitAppSpine e; whnfAppHead ops unfoldDelta st G e h args
         | .const n us =>
           if n == natZeroName && us.isEmpty && hasNatIndBool st then .ok (.litNat 0, st)
           else whnfDeltaApp ops unfoldDelta st G e n us []
         | .proj tn idx s =>
           match tryReduceProj ops st G tn idx s with
           | .error err => .error err
           | .ok (some w, st1) => ops.whnf unfoldDelta st1 G w
           | .ok (none, st1) => .ok (e, st1)
         | _ => .ok (e, st)) = .ok (w1, st1) ->
        KernelStateInv st1 /\ EnvExtends st.env st1.env /\ DefEq st1.env G e w1 by
      cases hR : (match e with
         | .letE _ _ _ val body => ops.whnf unfoldDelta st G (body.subst 0 val)
         | .app _ _ => let (h, args) := splitAppSpine e; whnfAppHead ops unfoldDelta st G e h args
         | .const n us =>
           if n == natZeroName && us.isEmpty && hasNatIndBool st then .ok (.litNat 0, st)
           else whnfDeltaApp ops unfoldDelta st G e n us []
         | .proj tn idx s =>
           match tryReduceProj ops st G tn idx s with
           | .error err => .error err
           | .ok (some w, st1) => ops.whnf unfoldDelta st1 G w
           | .ok (none, st1) => .ok (e, st1)
         | _ => .ok (e, st)) with
      | error err => rw [hR] at hOk; cases hOk
      | ok p1 =>
        rw [hR] at hOk; cases p1 with | mk w1 st1 =>
        injection hOk with hp; injection hp with hw hs; subst hw; subst hs
        have (.intro hI1 (.intro hE1 hDE1)) := hCore st1 w1 hR
        exact .intro (whnfCache_update_inv hI1 hDE1) (.intro hE1 hDE1)
    intro st1 w1 hR
    cases e with
    | letE n nd A val body =>
      have (.intro hI1 (.intro hE1 hDE1)) := hOps.whnfOk unfoldDelta st G (body.subst 0 val) w1 st1 hInv hR
      exact .intro hI1 (.intro hE1 (DefEq.trans DefEq.zeta hDE1))
    | app f a =>
      have hSp := mkApps_splitAppSpine (.app f a)
      exact whnfAppHead_sound hOps hInv hSp.symm hR
    | const n us =>
      by_cases hz : (n == natZeroName && us.isEmpty && hasNatIndBool st) = true
      . simp only [hz, reduceIte] at hR
        injection hR with hp; injection hp with hw hs; subst hw; subst hs
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hz
        rw [hz.1.1, hz.1.2]
        exact .intro hInv (.intro (env_extends_refl _) (DefEq.natZero (hasNatIndBool_sound hInv hz.2)))
      . simp only [hz, Bool.false_eq_true, reduceIte] at hR
        exact whnfDeltaApp_sound hOps hInv rfl hR
    | proj tn idx s =>
      dsimp only at hR
      cases hp : tryReduceProj ops st G tn idx s with
      | error err => rw [hp] at hR; cases hR
      | ok p1 =>
        rw [hp] at hR; cases p1 with | mk o1 st0 =>
        have (.intro hI0 (.intro hE0 hDE0)) := tryReduceProj_sound hOps hInv hp
        cases o1 with
        | none =>
          injection hR with h0; injection h0 with hw hs; subst hw; subst hs
          exact .intro hI0 (.intro hE0 DefEq.refl)
        | some w0 =>
          have (.intro hI1 (.intro hE1 hDE1)) := hOps.whnfOk unfoldDelta st0 G w0 w1 st1 hI0 hR
          exact .intro hI1 (.intro (env_extends_trans hE0 hE1)
            (DefEq.trans (defEq_mono hE1 (hDE0 w0 rfl)) hDE1))
    | bvar _ | sort _ | lam _ _ _ _ | forallE _ _ _ _ | litNat _ | litStr _ =>
      injection hR with hp; injection hp with hw hs; subst hw; subst hs
      exact .intro hInv (.intro (env_extends_refl _) DefEq.refl)

end LambKernel.Kernel
