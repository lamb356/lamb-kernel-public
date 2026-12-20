/-!
# Verified `lamb_cert_v1` Proof Checker Kernel (`CertKernel.lean`, `< 400` LOC TCB)

Standalone pure Lean `v4.34.0` checker TCB for `lamb_cert_v1`.
Soundness proofs live in `LambKernelV2.CertProofs`.
Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.Cert

inductive CLevel where
  | zero | succ (a : CLevel) | max (a b : CLevel) | imax (a b : CLevel) | param (p : Nat)
  deriving DecidableEq, Repr, Inhabited

def CLevel.eval (ρ : Nat → Nat) : CLevel → Nat
  | .zero => 0
  | .succ a => a.eval ρ + 1
  | .max a b => Nat.max (a.eval ρ) (b.eval ρ)
  | .imax a b => if b.eval ρ = 0 then 0 else Nat.max (a.eval ρ) (b.eval ρ)
  | .param p => ρ p

def CLevel.size : CLevel → Nat
  | .zero | .param _ => 1
  | .succ a => a.size + 1
  | .max a b | .imax a b => a.size + b.size + 1

def CLevel.allParamsIn (lps : List Nat) : CLevel → Bool
  | .zero => true
  | .param p => lps.contains p
  | .succ a => a.allParamsIn lps
  | .max a b | .imax a b => a.allParamsIn lps && b.allParamsIn lps

def CLevel.inst (lps : List Nat) (ls : List CLevel) : CLevel → CLevel
  | .zero => .zero
  | .succ a => .succ (a.inst lps ls)
  | .max a b => .max (a.inst lps ls) (b.inst lps ls)
  | .imax a b => .imax (a.inst lps ls) (b.inst lps ls)
  | .param p => match lps.idxOf? p with
    | some i => ls.getD i (.param p)
    | none => .param p

def CLevel.substZero (p : Nat) : CLevel → CLevel
  | .zero => .zero
  | .succ a => .succ (a.substZero p)
  | .max a b => .max (a.substZero p) (b.substZero p)
  | .imax a b => .imax (a.substZero p) (b.substZero p)
  | .param q => if q = p then .zero else .param q

def isZeroP (pos : List Nat) : CLevel → Bool
  | .zero => true
  | .max a b => isZeroP pos a && isZeroP pos b
  | .imax _ b => isZeroP pos b
  | _ => false

def isPosP (pos : List Nat) : CLevel → Bool
  | .succ _ => true
  | .max a b => isPosP pos a || isPosP pos b
  | .imax _ b => isPosP pos b
  | .param p => pos.contains p
  | .zero => false

def firstParam (pos : List Nat) : CLevel → Option Nat
  | .param p => if pos.contains p then none else some p
  | .succ a => firstParam pos a
  | .max a b | .imax a b => firstParam pos a <|> firstParam pos b
  | .zero => none

def findSplit (pos : List Nat) : CLevel → Option Nat
  | .imax a b => firstParam pos b <|> findSplit pos a <|> findSplit pos b
  | .max a b => findSplit pos a <|> findSplit pos b
  | .succ a => findSplit pos a
  | _ => none

def splitRun (go : List Nat → CLevel → CLevel → Bool)
    (pos : List Nat) (a b : CLevel) (src : Option Nat) : Bool :=
  match src with
  | some p => go pos (a.substZero p) (b.substZero p) && go (p :: pos) a b
  | none => false

def levLeqRhs (go : List Nat → CLevel → CLevel → Bool)
    (pos : List Nat) (a b : CLevel) : Bool :=
  match b with
  | .max x y => go pos a x || go pos a y
  | .imax x y =>
    if isZeroP pos y then isZeroP pos a
    else if isPosP pos y then go pos a x || go pos a y
    else splitRun go pos a b (findSplit pos b)
  | .succ y =>
    match a with
    | .succ x => go pos x y
    | _ => go pos a y
  | _ => splitRun go pos a b (findSplit pos a <|> findSplit pos b)

def levLeqStep (go : List Nat → CLevel → CLevel → Bool)
    (pos : List Nat) (a b : CLevel) : Bool :=
  if a == b then true else
  match a with
  | .zero => true
  | .max x y => go pos x b && go pos y b
  | .imax x y => isZeroP pos y || (go pos x b && go pos y b)
  | .succ (.max x y) => go pos (.succ x) b && go pos (.succ y) b
  | .succ (.imax x y) =>
    if isZeroP pos y then go pos (.succ .zero) b
    else if isPosP pos y then go pos (.succ x) b && go pos (.succ y) b
    else splitRun go pos a b (findSplit pos a)
  | _ => levLeqRhs go pos a b

def levLeq : Nat → List Nat → CLevel → CLevel → Bool
  | 0, _, a, b => a == b
  | fuel + 1, pos, a, b => levLeqStep (levLeq fuel) pos a b

def levEq (a b : CLevel) : Bool :=
  let fuel := a.size + b.size + 12
  levLeq fuel [] a b && levLeq fuel [] b a

inductive CExpr where
  | bvar (i : Nat) | sort (l : CLevel) | const (nm : Nat) (ls : List CLevel)
  | app (f a : CExpr) | lam (ty body : CExpr) | pi (ty body : CExpr)
  | letE (ty val body : CExpr) | proj (ind fld : Nat) (s : CExpr)
  | litNat (n : Nat) | litStr (hex : String)
  deriving DecidableEq, Repr, Inhabited

def CExpr.isPure : CExpr → Bool
  | .proj .. | .litNat _ | .litStr _ => false
  | .app f a => f.isPure && a.isPure
  | .lam t b | .pi t b => t.isPure && b.isPure
  | .letE t v b => t.isPure && v.isPure && b.isPure
  | _ => true

def CExpr.liftAt (e : CExpr) (d k : Nat) : CExpr :=
  match e with
  | .bvar i => if i < k then .bvar i else .bvar (i + d)
  | .app f a => .app (f.liftAt d k) (a.liftAt d k)
  | .lam t b => .lam (t.liftAt d k) (b.liftAt d (k + 1))
  | .pi t b => .pi (t.liftAt d k) (b.liftAt d (k + 1))
  | .letE t v b => .letE (t.liftAt d k) (v.liftAt d k) (b.liftAt d (k + 1))
  | .proj i f s => .proj i f (s.liftAt d k)
  | e => e

def CExpr.substAt (e : CExpr) (k : Nat) (arg : CExpr) : CExpr :=
  match e with
  | .bvar i => if i = k then arg.liftAt k 0 else if i > k then .bvar (i - 1) else .bvar i
  | .app f a => .app (f.substAt k arg) (a.substAt k arg)
  | .lam t b => .lam (t.substAt k arg) (b.substAt (k + 1) arg)
  | .pi t b => .pi (t.substAt k arg) (b.substAt (k + 1) arg)
  | .letE t v b => .letE (t.substAt k arg) (v.substAt k arg) (b.substAt (k + 1) arg)
  | .proj i f s => .proj i f (s.substAt k arg)
  | e => e

def CExpr.loose : CExpr → Nat
  | .bvar i => i + 1
  | .app f a => Nat.max f.loose a.loose
  | .lam t b | .pi t b => Nat.max t.loose (b.loose - 1)
  | .letE t v b => Nat.max (Nat.max t.loose v.loose) (b.loose - 1)
  | .proj _ _ s => s.loose
  | _ => 0

def CExpr.allParamsIn (lps : List Nat) : CExpr → Bool
  | .sort l => l.allParamsIn lps
  | .const _ ls => ls.all (·.allParamsIn lps)
  | .app f a => f.allParamsIn lps && a.allParamsIn lps
  | .lam t b | .pi t b => t.allParamsIn lps && b.allParamsIn lps
  | .letE t v b => t.allParamsIn lps && v.allParamsIn lps && b.allParamsIn lps
  | .proj _ _ s => s.allParamsIn lps
  | _ => true

def CExpr.instLevels (e : CExpr) (lps : List Nat) (ls : List CLevel) : CExpr :=
  match e with
  | .sort l => .sort (l.inst lps ls)
  | .const nm cs => .const nm (cs.map (·.inst lps ls))
  | .app f a => .app (f.instLevels lps ls) (a.instLevels lps ls)
  | .lam t b => .lam (t.instLevels lps ls) (b.instLevels lps ls)
  | .pi t b => .pi (t.instLevels lps ls) (b.instLevels lps ls)
  | .letE t v b => .letE (t.instLevels lps ls) (v.instLevels lps ls) (b.instLevels lps ls)
  | .proj i f s => .proj i f (s.instLevels lps ls)
  | e => e

structure EnvDecl where
  lps : List Nat
  ty : CExpr
  val : Option CExpr
  safe : Bool
  isPrim : Bool
  deriving DecidableEq, Repr

abbrev CCtx := List (CExpr × Option CExpr)
abbrev CEnv := Nat → Option EnvDecl

inductive LevEqAll : List CLevel → List CLevel → Prop where
  | nil : LevEqAll [] []
  | cons {a b as bs} : (∀ ρ, a.eval ρ = b.eval ρ) → LevEqAll as bs → LevEqAll (a :: as) (b :: bs)

mutual
  inductive HasTypeC (env : CEnv) : CCtx → CExpr → CExpr → Prop where
    | var {Γ i ty ov} : Γ[i]? = some (ty, ov) → HasTypeC env Γ (.bvar i) (ty.liftAt (i + 1) 0)
    | sort {Γ l} : HasTypeC env Γ (.sort l) (.sort (.succ l))
    | const {Γ nm d ls} :
        env nm = some d → d.lps.length = ls.length →
        HasTypeC env Γ (.const nm ls) (d.ty.instLevels d.lps ls)
    | app {Γ f a A A' B} :
        HasTypeC env Γ f (.pi A B) → HasTypeC env Γ a A' → DefEqC env Γ A' A →
        HasTypeC env Γ (.app f a) (B.substAt 0 a)
    | lam {Γ A l b B} :
        HasTypeC env Γ A (.sort l) → HasTypeC env ((A, none) :: Γ) b B →
        HasTypeC env Γ (.lam A b) (.pi A B)
    | pi {Γ A B l1 l2} :
        HasTypeC env Γ A (.sort l1) → HasTypeC env ((A, none) :: Γ) B (.sort l2) →
        HasTypeC env Γ (.pi A B) (.sort (.imax l1 l2))
    | letE {Γ A l v T' b B} :
        HasTypeC env Γ A (.sort l) → HasTypeC env Γ v T' → DefEqC env Γ T' A →
        HasTypeC env ((A, some v) :: Γ) b B →
        HasTypeC env Γ (.letE A v b) (B.substAt 0 v)
    | conv {Γ e T T'} : HasTypeC env Γ e T → DefEqC env Γ T T' → HasTypeC env Γ e T'

  inductive DefEqC (env : CEnv) : CCtx → CExpr → CExpr → Prop where
    | refl {Γ e} : DefEqC env Γ e e
    | symm {Γ a b} : DefEqC env Γ a b → DefEqC env Γ b a
    | trans {Γ a b c} : DefEqC env Γ a b → DefEqC env Γ b c → DefEqC env Γ a c
    | sortEq {Γ l1 l2} : (∀ ρ, l1.eval ρ = l2.eval ρ) → DefEqC env Γ (.sort l1) (.sort l2)
    | constEq {Γ nm d ls1 ls2} :
        env nm = some d → d.lps.length = ls1.length → LevEqAll ls1 ls2 →
        DefEqC env Γ (.const nm ls1) (.const nm ls2)
    | beta {Γ d b a} : DefEqC env Γ (.app (.lam d b) a) (b.substAt 0 a)
    | zeta {Γ t v b} : DefEqC env Γ (.letE t v b) (b.substAt 0 v)
    | deltaLocal {Γ i ty v} :
        Γ[i]? = some (ty, some v) → DefEqC env Γ (.bvar i) (v.liftAt (i + 1) 0)
    | deltaConst {Γ nm d v ls} :
        env nm = some d → d.safe = true → d.isPrim = false → d.val = some v →
        d.lps.length = ls.length → DefEqC env Γ (.const nm ls) (v.instLevels d.lps ls)
    | etaLeft {Γ fn dom b} :
        DefEqC env ((dom, none) :: Γ) (.app (fn.liftAt 1 0) (.bvar 0)) b →
        DefEqC env Γ fn (.lam dom b)
    | etaRight {Γ dom b fn} :
        DefEqC env ((dom, none) :: Γ) b (.app (fn.liftAt 1 0) (.bvar 0)) →
        DefEqC env Γ (.lam dom b) fn
    | congApp {Γ f1 f2 a1 a2} :
        DefEqC env Γ f1 f2 → DefEqC env Γ a1 a2 → DefEqC env Γ (.app f1 a1) (.app f2 a2)
    | congLam {Γ d1 d2 b1 b2} :
        DefEqC env Γ d1 d2 → DefEqC env ((d1, none) :: Γ) b1 b2 →
        DefEqC env Γ (.lam d1 b1) (.lam d2 b2)
    | congPi {Γ d1 d2 c1 c2} :
        DefEqC env Γ d1 d2 → DefEqC env ((d1, none) :: Γ) c1 c2 →
        DefEqC env Γ (.pi d1 c1) (.pi d2 c2)
    | congLet {Γ t1 t2 v1 v2 b1 b2} :
        DefEqC env Γ t1 t2 → DefEqC env Γ v1 v2 →
        DefEqC env ((t1, some v1) :: Γ) b1 b2 →
        DefEqC env Γ (.letE t1 v1 b1) (.letE t2 v2 b2)
    | proofIrrel {Γ t1 t2 P1 P2 l} :
        HasTypeC env Γ t1 P1 → HasTypeC env Γ t2 P2 → DefEqC env Γ P1 P2 →
        HasTypeC env Γ P1 (.sort l) → (∀ ρ, l.eval ρ = 0) → DefEqC env Γ t1 t2
end

def ValidPureDecl (env : CEnv) (d : EnvDecl) : Prop :=
  d.isPrim = false ∧ d.lps.Nodup ∧ d.ty.isPure = true ∧ d.ty.loose = 0 ∧
  d.ty.allParamsIn d.lps = true ∧ (∃ l, HasTypeC env [] d.ty (.sort l)) ∧
  (∀ v, d.val = some v → v.isPure = true ∧ v.loose = 0 ∧
    v.allParamsIn d.lps = true ∧ HasTypeC env [] v d.ty)

def extendEnv (env : CEnv) (nm : Nat) (d : EnvDecl) : CEnv :=
  fun k => if k = nm then some d else env k

inductive ValidPureEnv : CEnv → List (Nat × EnvDecl) → Prop where
  | nil {env} : ValidPureEnv env []
  | cons {env nm d rest} :
      env nm = none → ValidPureDecl env d →
      ValidPureEnv (extendEnv env nm d) rest →
      ValidPureEnv env ((nm, d) :: rest)

inductive StepRec where
  | bv (i ty : Nat) | so (l : Nat) | cn (nm : Nat) (ls : List Nat)
  | ap (fs as ae : Nat) | lm (de ds bs : Nat) | pi (de ds cs : Nat)
  | lt (te ve ts vs veq bs : Nat) | cv (inS eqId : Nat) | pr (k e ty : Nat)
  deriving Repr

inductive EqRec where
  | rf (e : Nat) | sy (eq : Nat) | tr (e1 e2 : Nat) | sl (l1 l2 : Nat)
  | cl (nm : Nat) (ls1 ls2 : List Nat) | bt (d b a : Nat) | zt (t v b : Nat)
  | dl (i : Nat) | dc (nm : Nat) (ls : List Nat) | el (fn dom beq : Nat)
  | er (d b fn beq : Nat) | ca (fe ae : Nat) | clm (de be : Nat)
  | cpi (de ce : Nat) | clt (te ve be : Nat) | pf (d1 d2 teq s0 : Nat)
  | pr (k lhs rhs : Nat)
  deriving Repr

inductive DeclRec where
  | ax (nm ty tys : Nat) (lps : List Nat)
  | df (nm ty val tys vals veq : Nat) (safe : Bool) (lps : List Nat)
  | th (nm ty val tys vals veq : Nat) (lps : List Nat)
  | op (nm ty val tys vals veq : Nat) (lps : List Nat)
  | pr (k nm ty : Nat) (lps : List Nat)
  deriving Repr

structure CertHeader where
  irSha : String
  compatLean4 : Bool
  nNames : Nat
  nLevels : Nat
  nExprs : Nat
  nDecls : Nat
  nSteps : Nat
  nEqs : Nat
  nPrim : Nat
  deriving Repr

structure Cert where
  header : CertHeader
  nmCount : Nat
  lv : Array CLevel
  ex : Array CExpr
  hasPrimExpr : Bool
  steps : Array StepRec
  eqs : Array EqRec
  decls : Array DeclRec
  endLines : Nat
  totalLines : Nat
  deriving Repr

structure CertStats where
  pureDecls : Nat := 0
  primDecls : Nat := 0
  primSteps : Nat := 0
  primEqs : Nat := 0
  usedAxioms : List Nat := []
  deriving Repr

def getEx (ap : Bool) (c : Cert) (lps : List Nat) (i : Nat) : Option CExpr :=
  c.ex[i]?.bind fun e => if (ap || e.isPure) && e.allParamsIn lps then some e else none

def getLv (c : Cert) (lps : List Nat) (i : Nat) : Option CLevel :=
  c.lv[i]?.bind fun l => if l.allParamsIn lps then some l else none

def getLvs (c : Cert) (lps : List Nat) : List Nat → Option (List CLevel)
  | [] => some []
  | i :: is => match getLv c lps i, getLvs c lps is with
    | some l, some rest => some (l :: rest)
    | _, _ => none

def levEqList : List CLevel → List CLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => levEq a b && levEqList as bs
  | _, _ => false

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupNat xs

def checkStepRec (ap : Bool) (c : Cert) (env : CEnv) (lps : List Nat)
    (stGo : CCtx → Nat → Option (CExpr × CExpr))
    (eqGo : CCtx → Nat → Option (CExpr × CExpr))
    (Γ : CCtx) (sid : Nat) (r : StepRec) : Option (CExpr × CExpr) :=
  match r with
  | .bv i ti => match getEx ap c lps ti, Γ[i]? with
    | some ty, some (u, _) => if u.liftAt (i + 1) 0 = ty then some (.bvar i, ty) else none
    | _, _ => none
  | .so li => (getLv c lps li).map fun l => (.sort l, .sort (.succ l))
  | .cn nm lsi => match env nm, getLvs c lps lsi with
    | some d, some ls =>
      if d.lps.length = ls.length then some (.const nm ls, d.ty.instLevels d.lps ls) else none
    | _, _ => none
  | .ap fs as ae =>
    if fs < sid && as < sid then
      match stGo Γ fs, stGo Γ as, eqGo Γ ae with
      | some (fn, .pi A B), some (a, A'), some (q1, q2) =>
        if A' = q1 && q2 = A then some (.app fn a, B.substAt 0 a) else none
      | _, _, _ => none
    else none
  | .lm di ds bs =>
    if ds < sid && bs < sid then
      match getEx ap c lps di, stGo Γ ds with
      | some de, some (d1, .sort _) =>
        if de = d1 then (stGo ((de, none) :: Γ) bs).map fun (b, B) => (.lam de b, .pi de B) else none
      | _, _ => none
    else none
  | .pi di ds cs =>
    if ds < sid && cs < sid then
      match getEx ap c lps di, stGo Γ ds with
      | some de, some (d1, .sort l1) =>
        if de = d1 then match stGo ((de, none) :: Γ) cs with
          | some (ce, .sort l2) => some (.pi de ce, .sort (.imax l1 l2))
          | _ => none
        else none
      | _, _ => none
    else none
  | .lt ti vi ts vs veq bs =>
    if ts < sid && vs < sid && bs < sid then
      match getEx ap c lps ti, getEx ap c lps vi, stGo Γ ts, stGo Γ vs, eqGo Γ veq with
      | some te, some ve, some (t1, .sort _), some (v1, T'), some (q1, q2) =>
        if te = t1 && ve = v1 && T' = q1 && q2 = te then
          (stGo ((te, some ve) :: Γ) bs).map fun (b, B) => (.letE te ve b, B.substAt 0 ve)
        else none
      | _, _, _, _, _ => none
    else none
  | .cv inS eqId =>
    if inS < sid then
      match stGo Γ inS, eqGo Γ eqId with
      | some (e, T), some (q1, q2) => if T = q1 then some (e, q2) else none
      | _, _ => none
    else none
  | .pr _ ei ti =>
    if ap then match getEx true c lps ei, getEx true c lps ti with
      | some e, some t => some (e, t) | _, _ => none
    else none

def checkEqRecA (ap : Bool) (c : Cert) (env : CEnv) (lps : List Nat)
    (eqGo : CCtx → Nat → Option (CExpr × CExpr))
    (Γ : CCtx) (eid : Nat) (r : EqRec) : Option (CExpr × CExpr) :=
  match r with
  | .rf ei => (getEx ap c lps ei).map fun e => (e, e)
  | .sy q => if q < eid then (eqGo Γ q).map fun (a, b) => (b, a) else none
  | .tr q1 q2 => if q1 < eid && q2 < eid then
      match eqGo Γ q1, eqGo Γ q2 with
      | some (a, b1), some (b2, d) => if b1 = b2 then some (a, d) else none
      | _, _ => none else none
  | .sl i1 i2 => match getLv c lps i1, getLv c lps i2 with
    | some l1, some l2 => if levEq l1 l2 then some (.sort l1, .sort l2) else none
    | _, _ => none
  | .cl nm is1 is2 => match env nm, getLvs c lps is1, getLvs c lps is2 with
    | some d, some l1, some l2 =>
      if d.lps.length = l1.length && levEqList l1 l2 then some (.const nm l1, .const nm l2) else none
    | _, _, _ => none
  | .bt di bi ai => match getEx ap c lps di, getEx ap c lps bi, getEx ap c lps ai with
    | some d, some b, some a => some (.app (.lam d b) a, b.substAt 0 a) | _, _, _ => none
  | .zt ti vi bi => match getEx ap c lps ti, getEx ap c lps vi, getEx ap c lps bi with
    | some t, some v, some b => some (.letE t v b, b.substAt 0 v) | _, _, _ => none
  | .dl i => match Γ[i]? with | some (_, some v) => some (.bvar i, v.liftAt (i + 1) 0) | _ => none
  | .dc nm lsi => match env nm, getLvs c lps lsi with
    | some d, some ls => match d.val with
      | some v => if d.safe && !d.isPrim && d.lps.length = ls.length
          then some (.const nm ls, v.instLevels d.lps ls) else none
      | none => none
    | _, _ => none
  | _ => none

def checkEqRecB (ap : Bool) (c : Cert) (lps : List Nat)
    (stGo : CCtx → Nat → Option (CExpr × CExpr))
    (eqGo : CCtx → Nat → Option (CExpr × CExpr))
    (Γ : CCtx) (eid : Nat) (r : EqRec) : Option (CExpr × CExpr) :=
  match r with
  | .el fi di beq => if beq < eid then
      match getEx ap c lps fi, getEx ap c lps di with
      | some fn, some dom => match eqGo ((dom, none) :: Γ) beq with
        | some (l, r) => if l = .app (fn.liftAt 1 0) (.bvar 0) then some (fn, .lam dom r) else none
        | none => none
      | _, _ => none else none
  | .er di bi fi beq => if beq < eid then
      match getEx ap c lps di, getEx ap c lps bi, getEx ap c lps fi with
      | some dom, some b, some fn => match eqGo ((dom, none) :: Γ) beq with
        | some (l, r) => if l = b && r = .app (fn.liftAt 1 0) (.bvar 0) then some (.lam dom b, fn) else none
        | none => none
      | _, _, _ => none else none
  | .ca fe ae => if fe < eid && ae < eid then
      match eqGo Γ fe, eqGo Γ ae with
      | some (f1, f2), some (a1, a2) => some (.app f1 a1, .app f2 a2) | _, _ => none else none
  | .clm de be => if de < eid && be < eid then
      match eqGo Γ de with
      | some (d1, d2) => (eqGo ((d1, none) :: Γ) be).map fun (b1, b2) => (.lam d1 b1, .lam d2 b2)
      | none => none else none
  | .cpi de ce => if de < eid && ce < eid then
      match eqGo Γ de with
      | some (d1, d2) => (eqGo ((d1, none) :: Γ) ce).map fun (c1, c2) => (.pi d1 c1, .pi d2 c2)
      | none => none else none
  | .clt te ve be => if te < eid && ve < eid && be < eid then
      match eqGo Γ te, eqGo Γ ve with
      | some (t1, t2), some (v1, v2) =>
        (eqGo ((t1, some v1) :: Γ) be).map fun (b1, b2) => (.letE t1 v1 b1, .letE t2 v2 b2)
      | _, _ => none else none
  | .pf d1 d2 teq s0 => if teq < eid then
      match stGo Γ d1, stGo Γ d2, eqGo Γ teq, stGo Γ s0 with
      | some (t1, P1), some (t2, P2), some (q1, q2), some (p0, .sort l) =>
        if P1 = q1 && P2 = q2 && P1 = p0 && levEq l .zero then some (t1, t2) else none
      | _, _, _, _ => none else none
  | .pr _ li ri => if ap then match getEx true c lps li, getEx true c lps ri with
      | some l, some r => some (l, r) | _, _ => none else none
  | _ => none

mutual
  def checkStep (ap : Bool) (c : Cert) (env : CEnv) (lps : List Nat) :
      Nat → CCtx → Nat → Option (CExpr × CExpr)
    | 0, _, _ => none
    | f + 1, Γ, sid => c.steps[sid]?.bind
        (checkStepRec ap c env lps (checkStep ap c env lps f) (checkEq ap c env lps f) Γ sid)

  def checkEq (ap : Bool) (c : Cert) (env : CEnv) (lps : List Nat) :
      Nat → CCtx → Nat → Option (CExpr × CExpr)
    | 0, _, _ => none
    | f + 1, Γ, eid => c.eqs[eid]?.bind fun r =>
        match r with
        | .rf _ | .sy _ | .tr .. | .sl .. | .cl .. | .bt .. | .zt .. | .dl _ | .dc .. =>
          checkEqRecA ap c env lps (checkEq ap c env lps f) Γ eid r
        | _ => checkEqRecB ap c lps (checkStep ap c env lps f) (checkEq ap c env lps f) Γ eid r
end

def checkTypeRec (ap : Bool) (c : Cert) (env : CEnv) (fuel : Nat) (lps : List Nat)
    (tyi tys : Nat) (reqProp : Bool) : Option CExpr :=
  match getEx ap c lps tyi, checkStep ap c env lps fuel [] tys with
  | some ty, some (t1, .sort l) =>
    if ty.loose = 0 && ty = t1 && (!reqProp || levEq l .zero) then some ty else none
  | _, _ => none

def checkValRec (ap : Bool) (c : Cert) (env : CEnv) (fuel : Nat) (lps : List Nat)
    (ty : CExpr) (vali vals veq : Nat) : Option CExpr :=
  match getEx ap c lps vali, checkStep ap c env lps fuel [] vals, checkEq ap c env lps fuel [] veq with
  | some v, some (v1, T'), some (q1, q2) =>
    if v.loose = 0 && v = v1 && T' = q1 && q2 = ty then some v else none
  | _, _, _ => none

def checkDecl (ap : Bool) (c : Cert) (env : CEnv) (fuel : Nat) (st : CertStats)
    (r : DeclRec) : Option (Nat × EnvDecl × CertStats) :=
  let okHead nm lps := nm < c.nmCount && noDupNat lps && (env nm).isNone
  match r with
  | .ax nm tyi tys lps =>
    if okHead nm lps then (checkTypeRec ap c env fuel lps tyi tys false).map fun ty =>
      (nm, ⟨lps, ty, none, false, false⟩,
        { st with pureDecls := st.pureDecls + 1, usedAxioms := nm :: st.usedAxioms })
    else none
  | .df nm tyi vali tys vals veq safe lps =>
    if okHead nm lps then match checkTypeRec ap c env fuel lps tyi tys false with
      | some ty => (checkValRec ap c env fuel lps ty vali vals veq).map fun v =>
        (nm, ⟨lps, ty, if safe then some v else none, safe, false⟩,
          { st with pureDecls := st.pureDecls + 1 })
      | none => none
    else none
  | .th nm tyi vali tys vals veq lps =>
    if okHead nm lps then match checkTypeRec ap c env fuel lps tyi tys true with
      | some ty => (checkValRec ap c env fuel lps ty vali vals veq).map fun _ =>
        (nm, ⟨lps, ty, none, false, false⟩, { st with pureDecls := st.pureDecls + 1 })
      | none => none
    else none
  | .op nm tyi vali tys vals veq lps =>
    if okHead nm lps then match checkTypeRec ap c env fuel lps tyi tys false with
      | some ty => (checkValRec ap c env fuel lps ty vali vals veq).map fun _ =>
        (nm, ⟨lps, ty, none, false, false⟩, { st with pureDecls := st.pureDecls + 1 })
      | none => none
    else none
  | .pr _ nm tyi lps =>
    if ap && okHead nm lps then (getEx true c lps tyi).map fun ty =>
      (nm, ⟨lps, ty, none, false, true⟩, { st with primDecls := st.primDecls + 1 })
    else none

def checkDecls (ap : Bool) (c : Cert) (fuel : Nat) (env : CEnv) (st : CertStats) :
    List DeclRec → Option (List (Nat × EnvDecl) × CertStats)
  | [] => some ([], st)
  | r :: rs => match checkDecl ap c env fuel st r with
    | some (nm, d, st1) =>
      (checkDecls ap c fuel (extendEnv env nm d) st1 rs).map fun (rest, st2) =>
        ((nm, d) :: rest, st2)
    | none => none

def isPrimStep : StepRec → Bool | .pr .. => true | _ => false
def isPrimEq : EqRec → Bool | .pr .. => true | _ => false
def isPrimDecl : DeclRec → Bool | .pr .. => true | _ => false

def checkCertStats (ap : Bool) (c : Cert) : Option CertStats :=
  let h := c.header
  let countsOk := h.nNames == c.nmCount && h.nLevels == c.lv.size &&
    h.nExprs == c.ex.size && h.nDecls == c.decls.size &&
    h.nSteps == c.steps.size && h.nEqs == c.eqs.size && c.endLines == c.totalLines
  let ps := c.steps.foldl (fun n s => if isPrimStep s then n + 1 else n) 0
  let pe := c.eqs.foldl (fun n q => if isPrimEq q then n + 1 else n) 0
  let pd := c.decls.foldl (fun n d => if isPrimDecl d then n + 1 else n) 0
  let anyPrim := c.hasPrimExpr || ps > 0 || pe > 0 || pd > 0
  let primOk := if !ap then h.nPrim == 0 && !anyPrim
    else (h.nPrim > 0 || !anyPrim) && (h.nPrim == 0 || anyPrim)
  if !(countsOk && primOk) then none
  else (checkDecls ap c (c.steps.size + c.eqs.size + 1) (fun _ => none)
    { primSteps := ps, primEqs := pe } c.decls.toList).map Prod.snd

def checkCert (ap : Bool) (c : Cert) : Bool := (checkCertStats ap c).isSome

end LambKernelV2.Cert
