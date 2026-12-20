import LambKernel.Arena.WordMem

/-!
Primitive 5: `HashConsExpr` over flat `Array UInt32`.
Alpha-canonical 6-word expression DAG (`[tag_flags, a, b, c, lbr, cached_ty]`)
matching S1.5 with exact `loose_bvar_range`, `has_fvar`, `has_level_param`,
22-bit saturating `fvar_range`, DAG acyclicity, and hash-cons canonicality.
-/

namespace LambKernel.Arena

/-- Abstract alpha-canonical Lean kernel expression (binder names/info erased). -/
inductive AExpr where
  | bvar (idx : Nat)
  | fvar (fvid : Nat)
  | sort (lvl : Nat)
  | const (nameId lvlOff lvlLen : Nat)
  | app (fn arg : AExpr)
  | lam (ty body : AExpr)
  | forallE (ty body : AExpr)
  | letE (ty val body : AExpr)
  | litNat (valOff : Nat)
  | litStr (strOff : Nat)
  | proj (typeName idx : Nat) (struct : AExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Alpha-equivalence on alpha-canonical expressions. -/
def AlphaEq (e1 e2 : AExpr) : Prop :=
  e1 = e2

/-- Exact `loose_bvar_range` of an abstract expression. -/
def exactLooseBVarRange : AExpr -> Nat
  | .bvar idx => idx + 1
  | .fvar _ | .sort _ | .const _ _ _ | .litNat _ | .litStr _ => 0
  | .app fn arg => Nat.max (exactLooseBVarRange fn) (exactLooseBVarRange arg)
  | .lam ty body => Nat.max (exactLooseBVarRange ty) (exactLooseBVarRange body - 1)
  | .forallE ty body => Nat.max (exactLooseBVarRange ty) (exactLooseBVarRange body - 1)
  | .letE ty val body =>
    Nat.max (Nat.max (exactLooseBVarRange ty) (exactLooseBVarRange val))
      (exactLooseBVarRange body - 1)
  | .proj _ _ s => exactLooseBVarRange s

/-- Structural predicate: all loose de Bruijn indices are strictly below `depth`. -/
def ClosedAt (depth : Nat) : AExpr -> Prop
  | .bvar idx => idx < depth
  | .fvar _ | .sort _ | .const _ _ _ | .litNat _ | .litStr _ => True
  | .app fn arg => ClosedAt depth fn /\ ClosedAt depth arg
  | .lam ty body => ClosedAt depth ty /\ ClosedAt (depth + 1) body
  | .forallE ty body => ClosedAt depth ty /\ ClosedAt (depth + 1) body
  | .letE ty val body =>
    ClosedAt depth ty /\ ClosedAt depth val /\ ClosedAt (depth + 1) body
  | .proj _ _ s => ClosedAt depth s

/-- An expression is closed iff it has no loose bound variables (`ClosedAt 0`). -/
def IsClosed (e : AExpr) : Prop :=
  ClosedAt 0 e

/-- 22-bit saturation ceiling for `fvar_range` (`(1 <<< 22) - 1`). -/
def fvarRangeSat : Nat := 4194303

/-- Exact saturating `fvar_range` (`min (max_fvar_id + 1) fvarRangeSat`). -/
def exactFVarRange : AExpr -> Nat
  | .fvar fvid => Nat.min (fvid + 1) fvarRangeSat
  | .bvar _ | .sort _ | .const _ _ _ | .litNat _ | .litStr _ => 0
  | .app fn arg => Nat.max (exactFVarRange fn) (exactFVarRange arg)
  | .lam ty body => Nat.max (exactFVarRange ty) (exactFVarRange body)
  | .forallE ty body => Nat.max (exactFVarRange ty) (exactFVarRange body)
  | .letE ty val body =>
    Nat.max (Nat.max (exactFVarRange ty) (exactFVarRange val)) (exactFVarRange body)
  | .proj _ _ s => exactFVarRange s

/-- Structural predicate: expression contains at least one `FVar`. -/
def HasFVar : AExpr -> Prop
  | .fvar _ => True
  | .bvar _ | .sort _ | .const _ _ _ | .litNat _ | .litStr _ => False
  | .app fn arg => HasFVar fn \/ HasFVar arg
  | .lam ty body => HasFVar ty \/ HasFVar body
  | .forallE ty body => HasFVar ty \/ HasFVar body
  | .letE ty val body => HasFVar ty \/ HasFVar val \/ HasFVar body
  | .proj _ _ s => HasFVar s

/-- Structural predicate: every `FVar id` occurring in `e` satisfies `id < bound`. -/
def FVarBounded (bound : Nat) : AExpr -> Prop
  | .fvar fvid => fvid < bound
  | .bvar _ | .sort _ | .const _ _ _ | .litNat _ | .litStr _ => True
  | .app fn arg => FVarBounded bound fn /\ FVarBounded bound arg
  | .lam ty body => FVarBounded bound ty /\ FVarBounded bound body
  | .forallE ty body => FVarBounded bound ty /\ FVarBounded bound body
  | .letE ty val body =>
    FVarBounded bound ty /\ FVarBounded bound val /\ FVarBounded bound body
  | .proj _ _ s => FVarBounded bound s

/-- Fixed 6-word node layout: `[tag_flags, a, b, c, lbr, cached_ty]`. -/
def exprNodeWords : Nat := 6
def exprU32Base : Nat := 4294967296

def exprTagBVar : Nat := 0
def exprTagFVar : Nat := 1
def exprTagSort : Nat := 2
def exprTagConst : Nat := 3
def exprTagApp : Nat := 4
def exprTagLam : Nat := 5
def exprTagForall : Nat := 6
def exprTagLet : Nat := 7
def exprTagLitNat : Nat := 8
def exprTagLitStr : Nat := 9
def exprTagProj : Nat := 10

/-- Pack `(tag, has_fvar, has_level_param, fvar_range)` into word 0 (`tag_flags`). -/
def packExprFlags (tag : Nat) (hasFVar hasLParam : Bool) (fvRange : Nat) : UInt32 :=
  let fv := Nat.min fvRange fvarRangeSat
  UInt32.ofNat (tag + (if hasFVar then 256 else 0) + (if hasLParam then 512 else 0) + 1024 * fv)

def unpackExprTag (w : UInt32) : Nat := w.toNat % 16
def unpackHasFVar (w : UInt32) : Bool := decide ((w.toNat / 256) % 2 = 1)
def unpackHasLParam (w : UInt32) : Bool := decide ((w.toNat / 512) % 2 = 1)
def unpackFVarRange (w : UInt32) : Nat := w.toNat / 1024

/-- Flat-arena state for `HashConsExpr`. -/
structure ExprPoolState where
  nodesBase : Nat
  nodesCap : Nat
  count : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Word offset of expression node `eid`. -/
def exprOff (ep : ExprPoolState) (eid : Nat) : Nat :=
  ep.nodesBase + exprNodeWords * eid

def readExprTag (m : Mem) (ep : ExprPoolState) (eid : Nat) : Nat :=
  unpackExprTag (readWord m (exprOff ep eid))

def readHasFVar (m : Mem) (ep : ExprPoolState) (eid : Nat) : Bool :=
  unpackHasFVar (readWord m (exprOff ep eid))

def readHasLParam (m : Mem) (ep : ExprPoolState) (eid : Nat) : Bool :=
  unpackHasLParam (readWord m (exprOff ep eid))

def readFVarRange (m : Mem) (ep : ExprPoolState) (eid : Nat) : Nat :=
  unpackFVarRange (readWord m (exprOff ep eid))

def readLbr (m : Mem) (ep : ExprPoolState) (eid : Nat) : Nat :=
  (readWord m (exprOff ep eid + 4)).toNat

/-- Alpha-canonical structural key `(tag, a, b, c)` of node `eid`. -/
def readExprKey (m : Mem) (ep : ExprPoolState) (eid : Nat) :
    Prod Nat (Prod Nat (Prod Nat Nat)) :=
  let off := exprOff ep eid
  (readExprTag m ep eid, (readWord m (off + 1)).toNat,
   (readWord m (off + 2)).toNat, (readWord m (off + 3)).toNat)

/-- Fuel-bounded denotation of an `ExprId` into `AExpr`. -/
def denoteExprFuel (m : Mem) (ep : ExprPoolState) : Nat -> Nat -> AExpr
  | 0, _ => .bvar 0
  | fuel + 1, eid =>
    match (readExprKey m ep eid).1 with
    | 0 => .bvar (readExprKey m ep eid).2.1
    | 1 => .fvar (readExprKey m ep eid).2.1
    | 2 => .sort (readExprKey m ep eid).2.1
    | 3 => .const (readExprKey m ep eid).2.1 (readExprKey m ep eid).2.2.1
             (readExprKey m ep eid).2.2.2
    | 4 => .app (denoteExprFuel m ep fuel (readExprKey m ep eid).2.1)
             (denoteExprFuel m ep fuel (readExprKey m ep eid).2.2.1)
    | 5 => .lam (denoteExprFuel m ep fuel (readExprKey m ep eid).2.1)
             (denoteExprFuel m ep fuel (readExprKey m ep eid).2.2.1)
    | 6 => .forallE (denoteExprFuel m ep fuel (readExprKey m ep eid).2.1)
             (denoteExprFuel m ep fuel (readExprKey m ep eid).2.2.1)
    | 7 => .letE (denoteExprFuel m ep fuel (readExprKey m ep eid).2.1)
             (denoteExprFuel m ep fuel (readExprKey m ep eid).2.2.1)
             (denoteExprFuel m ep fuel (readExprKey m ep eid).2.2.2)
    | 8 => .litNat (readExprKey m ep eid).2.1
    | 9 => .litStr (readExprKey m ep eid).2.1
    | 10 => .proj (readExprKey m ep eid).2.1 (readExprKey m ep eid).2.2.1
              (denoteExprFuel m ep fuel (readExprKey m ep eid).2.2.2)
    | _ => .bvar 0

/-- Total denotation of an `ExprId` into `AExpr`. -/
def denoteExpr (m : Mem) (ep : ExprPoolState) (eid : Nat) : AExpr :=
  denoteExprFuel m ep (eid + 1) eid

/-- Initialize an empty `ExprPoolState`. -/
def exprPoolInit (base cap : Nat) : ExprPoolState :=
  { nodesBase := base, nodesCap := cap, count := 0 }

/-- Search `0..k` for an existing expression node with identical `(tag, a, b, c)`. -/
def findExprAux (m : Mem) (ep : ExprPoolState) (tag a b c : Nat) : Nat -> Option Nat
  | 0 => none
  | k + 1 =>
    if readExprKey m ep k == (tag, a, b, c) then some k
    else findExprAux m ep tag a b c k

/-- Low-level hash-cons insertion of a 6-word expression node. -/
def internExprNode (m : Mem) (ep : ExprPoolState)
    (tag a b c lbr fvRange : Nat) (hasFVar hasLParam : Bool) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  match findExprAux m ep tag a b c ep.count with
  | some eid => .ok (eid, m, ep)
  | none =>
    if ep.count < ep.nodesCap /\ a < exprU32Base /\ b < exprU32Base /\
        c < exprU32Base /\ lbr < exprU32Base then
      .ok (ep.count,
        writeWords m (exprOff ep ep.count)
          [packExprFlags tag hasFVar hasLParam fvRange,
           UInt32.ofNat a, UInt32.ofNat b, UInt32.ofNat c, UInt32.ofNat lbr, sentinel],
        { ep with count := ep.count + 1 })
    else .error .arenaOom

def mkBVar (m : Mem) (ep : ExprPoolState) (idx : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  internExprNode m ep exprTagBVar idx 0 0 (idx + 1) 0 false false

def mkFVar (m : Mem) (ep : ExprPoolState) (fvid : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  internExprNode m ep exprTagFVar fvid 0 0 0 (Nat.min (fvid + 1) fvarRangeSat) true false

def mkSort (m : Mem) (ep : ExprPoolState) (lvl : Nat) (hasLParam : Bool) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  internExprNode m ep exprTagSort lvl 0 0 0 0 false hasLParam

def mkConst (m : Mem) (ep : ExprPoolState) (nameId lvlOff lvlLen : Nat) (hasLParam : Bool) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  internExprNode m ep exprTagConst nameId lvlOff lvlLen 0 0 false hasLParam

def mkApp (m : Mem) (ep : ExprPoolState) (fn arg : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  if fn < ep.count /\ arg < ep.count then
    let lbr := Nat.max (readLbr m ep fn) (readLbr m ep arg)
    let fvr := Nat.max (readFVarRange m ep fn) (readFVarRange m ep arg)
    let hfv := readHasFVar m ep fn || readHasFVar m ep arg
    let hlp := readHasLParam m ep fn || readHasLParam m ep arg
    internExprNode m ep exprTagApp fn arg 0 lbr fvr hfv hlp
  else .error .malformedIr

def mkLam (m : Mem) (ep : ExprPoolState) (ty body : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  if ty < ep.count /\ body < ep.count then
    let lbr := Nat.max (readLbr m ep ty) (readLbr m ep body - 1)
    let fvr := Nat.max (readFVarRange m ep ty) (readFVarRange m ep body)
    let hfv := readHasFVar m ep ty || readHasFVar m ep body
    let hlp := readHasLParam m ep ty || readHasLParam m ep body
    internExprNode m ep exprTagLam ty body 0 lbr fvr hfv hlp
  else .error .malformedIr

def mkForall (m : Mem) (ep : ExprPoolState) (ty body : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  if ty < ep.count /\ body < ep.count then
    let lbr := Nat.max (readLbr m ep ty) (readLbr m ep body - 1)
    let fvr := Nat.max (readFVarRange m ep ty) (readFVarRange m ep body)
    let hfv := readHasFVar m ep ty || readHasFVar m ep body
    let hlp := readHasLParam m ep ty || readHasLParam m ep body
    internExprNode m ep exprTagForall ty body 0 lbr fvr hfv hlp
  else .error .malformedIr

def mkLet (m : Mem) (ep : ExprPoolState) (ty val body : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  if ty < ep.count /\ val < ep.count /\ body < ep.count then
    let lbr := Nat.max (Nat.max (readLbr m ep ty) (readLbr m ep val)) (readLbr m ep body - 1)
    let fvr := Nat.max (Nat.max (readFVarRange m ep ty) (readFVarRange m ep val))
      (readFVarRange m ep body)
    let hfv := readHasFVar m ep ty || readHasFVar m ep val || readHasFVar m ep body
    let hlp := readHasLParam m ep ty || readHasLParam m ep val || readHasLParam m ep body
    internExprNode m ep exprTagLet ty val body lbr fvr hfv hlp
  else .error .malformedIr

def mkLitNat (m : Mem) (ep : ExprPoolState) (valOff : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  internExprNode m ep exprTagLitNat valOff 0 0 0 0 false false

def mkLitStr (m : Mem) (ep : ExprPoolState) (strOff : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  internExprNode m ep exprTagLitStr strOff 0 0 0 0 false false

def mkProj (m : Mem) (ep : ExprPoolState) (typeName idx structId : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem ExprPoolState)) :=
  if structId < ep.count then
    internExprNode m ep exprTagProj typeName idx structId
      (readLbr m ep structId) (readFVarRange m ep structId)
      (readHasFVar m ep structId) (readHasLParam m ep structId)
  else .error .malformedIr

/-- Leaf well-formedness helper (`bvar`, `fvar`, `sort`, `const`, `litNat`, `litStr`). -/
abbrev ExprLeafWF (m : Mem) (ep : ExprPoolState) (eid lbr fvr : Nat) (hfv : Bool) : Prop :=
  (readExprKey m ep eid).2.2.1 = 0 /\ (readExprKey m ep eid).2.2.2 = 0 /\
  readLbr m ep eid = lbr /\ readFVarRange m ep eid = fvr /\ readHasFVar m ep eid = hfv

/-- Binary-child well-formedness helper (`app`, `lam`, `forallE`). -/
abbrev ExprBinWF (m : Mem) (ep : ExprPoolState) (eid : Nat) (shiftBody : Nat) : Prop :=
  (readExprKey m ep eid).2.1 < eid /\ (readExprKey m ep eid).2.2.1 < eid /\
  (readExprKey m ep eid).2.2.2 = 0 /\
  readLbr m ep eid = Nat.max (readLbr m ep (readExprKey m ep eid).2.1)
    (readLbr m ep (readExprKey m ep eid).2.2.1 - shiftBody) /\
  readFVarRange m ep eid = Nat.max (readFVarRange m ep (readExprKey m ep eid).2.1)
    (readFVarRange m ep (readExprKey m ep eid).2.2.1) /\
  readHasFVar m ep eid = (readHasFVar m ep (readExprKey m ep eid).2.1 ||
    readHasFVar m ep (readExprKey m ep eid).2.2.1)

/-- Ternary `letE` well-formedness helper. -/
abbrev ExprLetWF (m : Mem) (ep : ExprPoolState) (eid : Nat) : Prop :=
  (readExprKey m ep eid).2.1 < eid /\ (readExprKey m ep eid).2.2.1 < eid /\
  (readExprKey m ep eid).2.2.2 < eid /\
  readLbr m ep eid = Nat.max (Nat.max (readLbr m ep (readExprKey m ep eid).2.1)
    (readLbr m ep (readExprKey m ep eid).2.2.1)) (readLbr m ep (readExprKey m ep eid).2.2.2 - 1) /\
  readFVarRange m ep eid = Nat.max (Nat.max (readFVarRange m ep (readExprKey m ep eid).2.1)
    (readFVarRange m ep (readExprKey m ep eid).2.2.1)) (readFVarRange m ep (readExprKey m ep eid).2.2.2) /\
  readHasFVar m ep eid = (readHasFVar m ep (readExprKey m ep eid).2.1 ||
    readHasFVar m ep (readExprKey m ep eid).2.2.1 || readHasFVar m ep (readExprKey m ep eid).2.2.2)

/-- Per-node well-formedness predicate: valid tag, acyclicity, exact metadata. -/
def ExprNodeWF (m : Mem) (ep : ExprPoolState) (eid : Nat) : Prop :=
  match (readExprKey m ep eid).1 with
  | 0 => ExprLeafWF m ep eid ((readExprKey m ep eid).2.1 + 1) 0 false
  | 1 => ExprLeafWF m ep eid 0 (Nat.min ((readExprKey m ep eid).2.1 + 1) fvarRangeSat) true
  | 2 | 8 | 9 => ExprLeafWF m ep eid 0 0 false
  | 3 => readLbr m ep eid = 0 /\ readFVarRange m ep eid = 0 /\ readHasFVar m ep eid = false
  | 4 => ExprBinWF m ep eid 0
  | 5 | 6 => ExprBinWF m ep eid 1
  | 7 => ExprLetWF m ep eid
  | 10 => (readExprKey m ep eid).2.2.2 < eid /\
      readLbr m ep eid = readLbr m ep (readExprKey m ep eid).2.2.2 /\
      readFVarRange m ep eid = readFVarRange m ep (readExprKey m ep eid).2.2.2 /\
      readHasFVar m ep eid = readHasFVar m ep (readExprKey m ep eid).2.2.2
  | _ => False

/-- Representation invariant for `HashConsExpr`. -/
structure ExprPoolInv (m : Mem) (ep : ExprPoolState) : Prop where
  countCap : ep.count <= ep.nodesCap
  inBounds : ep.nodesBase + exprNodeWords * ep.nodesCap <= m.size
  nodesWF : forall eid, eid < ep.count -> ExprNodeWF m ep eid
  unique : forall e1 e2, e1 < ep.count -> e2 < ep.count ->
    readExprKey m ep e1 = readExprKey m ep e2 -> e1 = e2

/-! ### Bit-packing round-trip lemmas -/

private theorem packExprFlags_toNat (tag : Nat) (hfv hlp : Bool) (fvr : Nat)
    (ht : tag < 16) :
    (packExprFlags tag hfv hlp fvr).toNat =
      tag + (if hfv then 256 else 0) + (if hlp then 512 else 0) +
      1024 * Nat.min fvr fvarRangeSat := by
  unfold packExprFlags
  apply u32_toNat_ofNat_lt
  have hmin : Nat.min fvr fvarRangeSat <= fvarRangeSat := Nat.min_le_right _ _
  unfold fvarRangeSat at hmin
  unfold fvarRangeSat
  cases hfv <;> cases hlp <;> simp <;> omega

theorem unpack_packExprFlags (tag : Nat) (hfv hlp : Bool) (fvr : Nat) (ht : tag < 16) :
    unpackExprTag (packExprFlags tag hfv hlp fvr) = tag /\
    unpackHasFVar (packExprFlags tag hfv hlp fvr) = hfv /\
    unpackHasLParam (packExprFlags tag hfv hlp fvr) = hlp /\
    unpackFVarRange (packExprFlags tag hfv hlp fvr) = Nat.min fvr fvarRangeSat := by
  have hnat := packExprFlags_toNat tag hfv hlp fvr ht
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . unfold unpackExprTag; rw [hnat]; cases hfv <;> cases hlp <;> simp <;> omega
  . unfold unpackHasFVar; rw [hnat]
    cases hfv <;> cases hlp
    . exact decide_eq_false (by simp; omega)
    . exact decide_eq_false (by simp; omega)
    . exact decide_eq_true (by simp; omega)
    . exact decide_eq_true (by simp; omega)
  . unfold unpackHasLParam; rw [hnat]
    cases hfv <;> cases hlp
    . exact decide_eq_false (by simp; omega)
    . exact decide_eq_true (by simp; omega)
    . exact decide_eq_false (by simp; omega)
    . exact decide_eq_true (by simp; omega)
  . unfold unpackFVarRange; rw [hnat]; cases hfv <;> cases hlp <;> simp <;> omega

/-! ### Structural `lbr` / `IsClosed` / `fvarRange` theorems on `AExpr` -/

theorem exactLooseBVarRange_le_iff_closedAt (e : AExpr) :
    forall d, exactLooseBVarRange e <= d <-> ClosedAt d e := by
  induction e with
  | bvar idx =>
    intro d; simp only [exactLooseBVarRange, ClosedAt]; omega
  | fvar _ | sort _ | const _ _ _ | litNat _ | litStr _ =>
    intro d; simp only [exactLooseBVarRange, ClosedAt]; exact Iff.intro (fun _ => trivial) (fun _ => Nat.zero_le d)
  | app fn arg ih1 ih2 =>
    intro d
    simp only [exactLooseBVarRange, ClosedAt, Nat.max_def]
    constructor
    . intro h; split at h <;> exact And.intro ((ih1 d).mp (by omega)) ((ih2 d).mp (by omega))
    . intro h; have h1 := (ih1 d).mpr h.1; have h2 := (ih2 d).mpr h.2; split <;> omega
  | lam ty body ih1 ih2 =>
    intro d
    simp only [exactLooseBVarRange, ClosedAt, Nat.max_def]
    constructor
    . intro h; split at h <;> exact And.intro ((ih1 d).mp (by omega)) ((ih2 (d + 1)).mp (by omega))
    . intro h; have h1 := (ih1 d).mpr h.1; have h2 := (ih2 (d + 1)).mpr h.2; split <;> omega
  | forallE ty body ih1 ih2 =>
    intro d
    simp only [exactLooseBVarRange, ClosedAt, Nat.max_def]
    constructor
    . intro h; split at h <;> exact And.intro ((ih1 d).mp (by omega)) ((ih2 (d + 1)).mp (by omega))
    . intro h; have h1 := (ih1 d).mpr h.1; have h2 := (ih2 (d + 1)).mpr h.2; split <;> omega
  | letE ty val body ih1 ih2 ih3 =>
    intro d
    simp only [exactLooseBVarRange, ClosedAt, Nat.max_def]
    constructor
    . intro h
      have h1 : exactLooseBVarRange ty <= d := by split at h <;> first | omega | (split at h <;> omega)
      have h2 : exactLooseBVarRange val <= d := by split at h <;> first | omega | (split at h <;> omega)
      have h3 : exactLooseBVarRange body <= d + 1 := by split at h <;> first | omega | (split at h <;> omega)
      exact And.intro ((ih1 d).mp h1) (And.intro ((ih2 d).mp h2) ((ih3 (d + 1)).mp h3))
    . intro h
      have h1 := (ih1 d).mpr h.1
      have h2 := (ih2 d).mpr h.2.1
      have h3 := (ih3 (d + 1)).mpr h.2.2
      split <;> first | omega | (split <;> omega)
  | proj _ _ s ih =>
    intro d; exact ih d

theorem exactFVarRange_lt_sat_implies_bounded (e : AExpr) :
    forall b, exactFVarRange e <= b -> b < fvarRangeSat -> FVarBounded b e := by
  induction e with
  | fvar fvid =>
    intro b hle hlt
    simp only [exactFVarRange, Nat.min_def] at hle
    simp only [FVarBounded]
    split at hle <;> omega
  | bvar _ | sort _ | const _ _ _ | litNat _ | litStr _ =>
    intro _ _ _; trivial
  | app fn arg ih1 ih2 =>
    intro b hle hlt
    simp only [exactFVarRange, Nat.max_def] at hle
    split at hle <;> exact And.intro (ih1 b (by omega) hlt) (ih2 b (by omega) hlt)
  | lam ty body ih1 ih2 =>
    intro b hle hlt
    simp only [exactFVarRange, Nat.max_def] at hle
    split at hle <;> exact And.intro (ih1 b (by omega) hlt) (ih2 b (by omega) hlt)
  | forallE ty body ih1 ih2 =>
    intro b hle hlt
    simp only [exactFVarRange, Nat.max_def] at hle
    split at hle <;> exact And.intro (ih1 b (by omega) hlt) (ih2 b (by omega) hlt)
  | letE ty val body ih1 ih2 ih3 =>
    intro b hle hlt
    simp only [exactFVarRange, Nat.max_def] at hle
    have h1 : exactFVarRange ty <= b := by split at hle <;> first | omega | (split at hle <;> omega)
    have h2 : exactFVarRange val <= b := by split at hle <;> first | omega | (split at hle <;> omega)
    have h3 : exactFVarRange body <= b := by split at hle <;> first | omega | (split at hle <;> omega)
    exact And.intro (ih1 b h1 hlt) (And.intro (ih2 b h2 hlt) (ih3 b h3 hlt))
  | proj _ _ s ih =>
    intro b hle hlt; exact ih b hle hlt

/-! ### DAG acyclicity, denotation, `lbr`, `fvarRange`, and alpha-canonicality -/

theorem expr_dag_acyclic (hInv : ExprPoolInv m ep) {eid : Nat} (he : eid < ep.count) :
    ((readExprKey m ep eid).1 = 4 \/ (readExprKey m ep eid).1 = 5 \/ (readExprKey m ep eid).1 = 6 ->
      (readExprKey m ep eid).2.1 < eid /\ (readExprKey m ep eid).2.2.1 < eid) /\
    ((readExprKey m ep eid).1 = 7 ->
      (readExprKey m ep eid).2.1 < eid /\ (readExprKey m ep eid).2.2.1 < eid /\
      (readExprKey m ep eid).2.2.2 < eid) /\
    ((readExprKey m ep eid).1 = 10 -> (readExprKey m ep eid).2.2.2 < eid) := by
  have hwf := hInv.nodesWF eid he
  unfold ExprNodeWF at hwf
  cases ht : (readExprKey m ep eid).1 with
  | zero =>
    refine And.intro (fun h => by rcases h with h | h | h <;> cases h)
      (And.intro (fun h => by cases h) (fun h => by cases h))
  | succ n =>
    match n with
    | 0 | 1 | 2 | 7 | 8 =>
      refine And.intro (fun h => by rcases h with h | h | h <;> cases h)
        (And.intro (fun h => by cases h) (fun h => by cases h))
    | 3 | 4 | 5 =>
      rw [ht] at hwf
      refine And.intro (fun _ => And.intro hwf.1 hwf.2.1)
        (And.intro (fun h => by cases h) (fun h => by cases h))
    | 6 =>
      rw [ht] at hwf
      refine And.intro (fun h => by rcases h with h | h | h <;> cases h)
        (And.intro (fun _ => And.intro hwf.1 (And.intro hwf.2.1 hwf.2.2.1))
          (fun h => by cases h))
    | 9 =>
      rw [ht] at hwf
      refine And.intro (fun h => by rcases h with h | h | h <;> cases h)
        (And.intro (fun h => by cases h) (fun _ => hwf.1))
    | _ + 10 =>
      rw [ht] at hwf; exact False.elim hwf

theorem denoteExprFuel_indep (hInv : ExprPoolInv m ep) :
    forall f1 f2 eid, eid < ep.count -> eid < f1 -> eid < f2 ->
      denoteExprFuel m ep f1 eid = denoteExprFuel m ep f2 eid := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; omega
  | succ k1 ih =>
    intro f2 eid he h1 h2
    cases f2 with
    | zero => omega
    | succ k2 =>
      unfold denoteExprFuel
      have hwf := hInv.nodesWF eid he
      unfold ExprNodeWF at hwf
      cases ht : (readExprKey m ep eid).1 with
      | zero => rfl
      | succ n =>
        match n with
        | 0 | 1 | 2 | 7 | 8 => rfl
        | 3 | 4 | 5 =>
          rw [ht] at hwf
          have ha := hwf.1; have hb := hwf.2.1
          rw [ih k2 _ (Nat.lt_trans ha he) (by omega) (by omega),
              ih k2 _ (Nat.lt_trans hb he) (by omega) (by omega)]
          rfl
        | 6 =>
          rw [ht] at hwf
          have ha := hwf.1; have hb := hwf.2.1; have hc := hwf.2.2.1
          rw [ih k2 _ (Nat.lt_trans ha he) (by omega) (by omega),
              ih k2 _ (Nat.lt_trans hb he) (by omega) (by omega),
              ih k2 _ (Nat.lt_trans hc he) (by omega) (by omega)]
        | 9 =>
          rw [ht] at hwf
          have hc := hwf.1
          rw [ih k2 _ (Nat.lt_trans hc he) (by omega) (by omega)]
          rfl
        | _ + 10 =>
          rw [ht] at hwf; exact False.elim hwf

private theorem denoteExpr_step (hInv : ExprPoolInv m ep) {eid : Nat} (he : eid < ep.count) :
    denoteExpr m ep eid =
      match (readExprKey m ep eid).1 with
      | 0 => .bvar (readExprKey m ep eid).2.1
      | 1 => .fvar (readExprKey m ep eid).2.1
      | 2 => .sort (readExprKey m ep eid).2.1
      | 3 => .const (readExprKey m ep eid).2.1 (readExprKey m ep eid).2.2.1
               (readExprKey m ep eid).2.2.2
      | 4 => .app (denoteExpr m ep (readExprKey m ep eid).2.1)
               (denoteExpr m ep (readExprKey m ep eid).2.2.1)
      | 5 => .lam (denoteExpr m ep (readExprKey m ep eid).2.1)
               (denoteExpr m ep (readExprKey m ep eid).2.2.1)
      | 6 => .forallE (denoteExpr m ep (readExprKey m ep eid).2.1)
               (denoteExpr m ep (readExprKey m ep eid).2.2.1)
      | 7 => .letE (denoteExpr m ep (readExprKey m ep eid).2.1)
               (denoteExpr m ep (readExprKey m ep eid).2.2.1)
               (denoteExpr m ep (readExprKey m ep eid).2.2.2)
      | 8 => .litNat (readExprKey m ep eid).2.1
      | 9 => .litStr (readExprKey m ep eid).2.1
      | 10 => .proj (readExprKey m ep eid).2.1 (readExprKey m ep eid).2.2.1
                (denoteExpr m ep (readExprKey m ep eid).2.2.2)
      | _ => .bvar 0 := by
  change denoteExprFuel m ep (eid + 1) eid = _
  unfold denoteExprFuel
  have hwf := hInv.nodesWF eid he
  unfold ExprNodeWF at hwf
  cases ht : (readExprKey m ep eid).1 with
  | zero => rfl
  | succ n =>
    match n with
    | 0 | 1 | 2 | 7 | 8 => rfl
    | 3 | 4 | 5 =>
      rw [ht] at hwf
      rw [denoteExprFuel_indep hInv eid (_ + 1) _ (Nat.lt_trans hwf.1 he) hwf.1 (Nat.lt_succ_self _),
          denoteExprFuel_indep hInv eid (_ + 1) _ (Nat.lt_trans hwf.2.1 he) hwf.2.1 (Nat.lt_succ_self _)]
      rfl
    | 6 =>
      rw [ht] at hwf
      rw [denoteExprFuel_indep hInv eid (_ + 1) _ (Nat.lt_trans hwf.1 he) hwf.1 (Nat.lt_succ_self _),
          denoteExprFuel_indep hInv eid (_ + 1) _ (Nat.lt_trans hwf.2.1 he) hwf.2.1 (Nat.lt_succ_self _),
          denoteExprFuel_indep hInv eid (_ + 1) _ (Nat.lt_trans hwf.2.2.1 he) hwf.2.2.1 (Nat.lt_succ_self _)]
      rfl
    | 9 =>
      rw [ht] at hwf
      rw [denoteExprFuel_indep hInv eid (_ + 1) _ (Nat.lt_trans hwf.1 he) hwf.1 (Nat.lt_succ_self _)]
      rfl
    | _ + 10 =>
      rw [ht] at hwf; exact False.elim hwf

private theorem expr_meta_exact_aux (hInv : ExprPoolInv m ep) :
    forall bound eid, eid < bound -> eid < ep.count ->
      readLbr m ep eid = exactLooseBVarRange (denoteExpr m ep eid) /\
      readFVarRange m ep eid = exactFVarRange (denoteExpr m ep eid) /\
      (readHasFVar m ep eid = false -> Not (HasFVar (denoteExpr m ep eid))) := by
  intro bound
  induction bound with
  | zero => intro _ h; omega
  | succ b ih =>
    intro eid hb he
    rw [denoteExpr_step hInv he]
    have hwf := hInv.nodesWF eid he
    unfold ExprNodeWF at hwf
    cases ht : (readExprKey m ep eid).1 with
    | zero =>
      rw [ht] at hwf
      refine And.intro hwf.2.2.1 (And.intro hwf.2.2.2.1 (fun _ hf => hf))
    | succ n =>
      match n with
      | 0 =>
        rw [ht] at hwf
        refine And.intro hwf.2.2.1 (And.intro hwf.2.2.2.1 ?_)
        intro hf; rw [hwf.2.2.2.2] at hf; cases hf
      | 1 =>
        rw [ht] at hwf
        refine And.intro hwf.2.2.1 (And.intro hwf.2.2.2.1 (fun _ hf => hf))
      | 2 =>
        rw [ht] at hwf
        refine And.intro hwf.1 (And.intro hwf.2.1 (fun _ hf => hf))
      | 3 =>
        rw [ht] at hwf
        have iha := ih _ (by have := hwf.1; omega) (Nat.lt_trans hwf.1 he)
        have ihb := ih _ (by have := hwf.2.1; omega) (Nat.lt_trans hwf.2.1 he)
        refine And.intro (by simp only [exactLooseBVarRange, hwf.2.2.2.1, iha.1, ihb.1, Nat.sub_zero])
          (And.intro (by simp only [exactFVarRange, hwf.2.2.2.2.1, iha.2.1, ihb.2.1]) ?_)
        intro hf
        rw [hwf.2.2.2.2.2, Bool.or_eq_false_iff] at hf
        intro hor
        cases hor with
        | inl h => exact iha.2.2 hf.1 h
        | inr h => exact ihb.2.2 hf.2 h
      | 4 | 5 =>
        rw [ht] at hwf
        have iha := ih _ (by have := hwf.1; omega) (Nat.lt_trans hwf.1 he)
        have ihb := ih _ (by have := hwf.2.1; omega) (Nat.lt_trans hwf.2.1 he)
        refine And.intro (by simp only [exactLooseBVarRange, hwf.2.2.2.1, iha.1, ihb.1])
          (And.intro (by simp only [exactFVarRange, hwf.2.2.2.2.1, iha.2.1, ihb.2.1]) ?_)
        intro hf
        rw [hwf.2.2.2.2.2, Bool.or_eq_false_iff] at hf
        intro hor
        cases hor with
        | inl h => exact iha.2.2 hf.1 h
        | inr h => exact ihb.2.2 hf.2 h
      | 6 =>
        rw [ht] at hwf
        have iha := ih _ (by have := hwf.1; omega) (Nat.lt_trans hwf.1 he)
        have ihb := ih _ (by have := hwf.2.1; omega) (Nat.lt_trans hwf.2.1 he)
        have ihc := ih _ (by have := hwf.2.2.1; omega) (Nat.lt_trans hwf.2.2.1 he)
        refine And.intro (by simp only [exactLooseBVarRange, hwf.2.2.2.1, iha.1, ihb.1, ihc.1])
          (And.intro (by simp only [exactFVarRange, hwf.2.2.2.2.1, iha.2.1, ihb.2.1, ihc.2.1]) ?_)
        intro hf
        rw [hwf.2.2.2.2.2, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hf
        intro hor
        rcases hor with h | h | h
        . exact iha.2.2 hf.1.1 h
        . exact ihb.2.2 hf.1.2 h
        . exact ihc.2.2 hf.2 h
      | 7 | 8 =>
        rw [ht] at hwf
        refine And.intro hwf.2.2.1 (And.intro hwf.2.2.2.1 (fun _ hf => hf))
      | 9 =>
        rw [ht] at hwf
        have ihc := ih _ (by have := hwf.1; omega) (Nat.lt_trans hwf.1 he)
        refine And.intro (by simp only [exactLooseBVarRange, hwf.2.1, ihc.1])
          (And.intro (by simp only [exactFVarRange, hwf.2.2.1, ihc.2.1]) ?_)
        intro hf; rw [hwf.2.2.2] at hf; exact ihc.2.2 hf
      | _ + 10 =>
        rw [ht] at hwf; exact False.elim hwf

theorem expr_lbr_exact (hInv : ExprPoolInv m ep) {eid : Nat} (he : eid < ep.count) :
    readLbr m ep eid = exactLooseBVarRange (denoteExpr m ep eid) :=
  (expr_meta_exact_aux hInv ep.count eid he he).1

theorem expr_closed_iff_lbr_zero (hInv : ExprPoolInv m ep) {eid : Nat} (he : eid < ep.count) :
    readLbr m ep eid = 0 <-> IsClosed (denoteExpr m ep eid) := by
  rw [expr_lbr_exact hInv he]
  unfold IsClosed
  rw [<- exactLooseBVarRange_le_iff_closedAt]
  omega

theorem expr_fvar_range_sound (hInv : ExprPoolInv m ep) {eid : Nat} (he : eid < ep.count) :
    readFVarRange m ep eid = exactFVarRange (denoteExpr m ep eid) /\
    (readHasFVar m ep eid = false -> Not (HasFVar (denoteExpr m ep eid))) /\
    (readFVarRange m ep eid < fvarRangeSat ->
      FVarBounded (readFVarRange m ep eid) (denoteExpr m ep eid)) := by
  have hm := expr_meta_exact_aux hInv ep.count eid he he
  refine And.intro hm.2.1 (And.intro hm.2.2 ?_)
  intro hlt
  exact exactFVarRange_lt_sat_implies_bounded _ _ (by rw [hm.2.1]; exact Nat.le_refl _) hlt

private theorem expr_injective_aux (hInv : ExprPoolInv m ep) :
    forall bound e1 e2, e1 < bound -> e1 < ep.count -> e2 < ep.count ->
      denoteExpr m ep e1 = denoteExpr m ep e2 -> e1 = e2 := by
  intro bound
  induction bound with
  | zero => intro _ _ h; omega
  | succ b ih =>
    intro e1 e2 hb h1 h2 heq
    rw [denoteExpr_step hInv h1, denoteExpr_step hInv h2] at heq
    have hw1 := hInv.nodesWF e1 h1
    have hw2 := hInv.nodesWF e2 h2
    unfold ExprNodeWF ExprLeafWF ExprBinWF ExprLetWF at hw1 hw2
    cases hk1 : readExprKey m ep e1 with
    | mk t1 rest1 =>
      cases rest1 with
      | mk a1 rest1' =>
        cases rest1' with
        | mk b1 c1 =>
          cases hk2 : readExprKey m ep e2 with
          | mk t2 rest2 =>
            cases rest2 with
            | mk a2 rest2' =>
              cases rest2' with
              | mk b2 c2 =>
                rw [hk1] at hw1 heq
                rw [hk2] at hw2 heq
                dsimp only at hw1 hw2 heq
                match t1, t2 with
                | 0, 0 =>
                  injection heq with ha
                  have hb1 := hw1.1; have hc1 := hw1.2.1
                  have hb2 := hw2.1; have hc2 := hw2.2.1
                  subst ha; subst hb1; subst hc1; subst hb2; subst hc2
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | 1, 1 =>
                  injection heq with ha
                  have hb1 := hw1.1; have hc1 := hw1.2.1
                  have hb2 := hw2.1; have hc2 := hw2.2.1
                  subst ha; subst hb1; subst hc1; subst hb2; subst hc2
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | 2, 2 =>
                  injection heq with ha
                  have hb1 := hw1.1; have hc1 := hw1.2.1
                  have hb2 := hw2.1; have hc2 := hw2.2.1
                  subst ha; subst hb1; subst hc1; subst hb2; subst hc2
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | 3, 3 =>
                  injection heq with ha hb' hc'
                  subst ha; subst hb'; subst hc'
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | 4, 4 | 5, 5 | 6, 6 =>
                  injection heq with ha hb'
                  have haEq := ih a1 a2 (by have := hw1.1; omega) (Nat.lt_trans hw1.1 h1) (Nat.lt_trans hw2.1 h2) ha
                  have hbEq := ih b1 b2 (by have := hw1.2.1; omega) (Nat.lt_trans hw1.2.1 h1) (Nat.lt_trans hw2.2.1 h2) hb'
                  have hc1 := hw1.2.2.1; have hc2 := hw2.2.2.1
                  subst haEq; subst hbEq; subst hc1; subst hc2
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | 7, 7 =>
                  injection heq with ha hb' hc'
                  have haEq := ih a1 a2 (by have := hw1.1; omega) (Nat.lt_trans hw1.1 h1) (Nat.lt_trans hw2.1 h2) ha
                  have hbEq := ih b1 b2 (by have := hw1.2.1; omega) (Nat.lt_trans hw1.2.1 h1) (Nat.lt_trans hw2.2.1 h2) hb'
                  have hcEq := ih c1 c2 (by have := hw1.2.2.1; omega) (Nat.lt_trans hw1.2.2.1 h1) (Nat.lt_trans hw2.2.2.1 h2) hc'
                  subst haEq; subst hbEq; subst hcEq
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | 8, 8 | 9, 9 =>
                  injection heq with ha
                  have hb1 := hw1.1; have hc1 := hw1.2.1
                  have hb2 := hw2.1; have hc2 := hw2.2.1
                  subst ha; subst hb1; subst hc1; subst hb2; subst hc2
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | 10, 10 =>
                  injection heq with ha hb' hc'
                  have hcEq := ih c1 c2 (by have := hw1.1; omega) (Nat.lt_trans hw1.1 h1) (Nat.lt_trans hw2.1 h2) hc'
                  subst ha; subst hb'; subst hcEq
                  exact hInv.unique e1 e2 h1 h2 (by rw [hk1, hk2])
                | _ + 11, _ => exact False.elim hw1
                | _, _ + 11 => exact False.elim hw2
                | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 => cases heq
                | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 => cases heq
                | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10 => cases heq
                | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10 => cases heq
                | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10 => cases heq
                | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10 => cases heq
                | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 | 6, 10 => cases heq
                | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 | 7, 10 => cases heq
                | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 | 8, 10 => cases heq
                | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 10 => cases heq
                | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 => cases heq

theorem expr_intern_alpha_canonical
    (hInv : ExprPoolInv m ep)
    (h1 : e1 < ep.count) (h2 : e2 < ep.count) :
    e1 = e2 <-> AlphaEq (denoteExpr m ep e1) (denoteExpr m ep e2) := by
  constructor
  . intro h; subst h; rfl
  . intro h; exact expr_injective_aux hInv ep.count e1 e2 h1 h1 h2 h

/-! ### Interning & constructor preservation -/

private theorem findExprAux_some (m : Mem) (ep : ExprPoolState) (tag a b c : Nat) :
    forall k eid, findExprAux m ep tag a b c k = some eid ->
      eid < k /\ readExprKey m ep eid = (tag, a, b, c) := by
  intro k
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro eid h
    unfold findExprAux at h
    split at h
    . rename_i hc
      injection h with he; subst he
      exact And.intro (Nat.lt_succ_self k) (beq_iff_eq.mp hc)
    . have r := ih eid h; exact And.intro (by omega) r.2

private theorem findExprAux_none (m : Mem) (ep : ExprPoolState) (tag a b c : Nat) :
    forall k, findExprAux m ep tag a b c k = none ->
      forall eid, eid < k -> Not (readExprKey m ep eid = (tag, a, b, c)) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro h eid he
    unfold findExprAux at h
    split at h
    . cases h
    . rename_i hnc
      by_cases heq : eid = k
      . subst heq; intro hk; exact hnc (beq_iff_eq.mpr hk)
      . exact ih h eid (by omega)

theorem expr_pool_init_inv (m : Mem) (base cap : Nat)
    (hb : base + exprNodeWords * cap <= m.size) :
    ExprPoolInv m (exprPoolInit base cap) :=
  { countCap := Nat.zero_le cap
    inBounds := hb
    nodesWF := fun _ h => False.elim (Nat.not_lt_zero _ h)
    unique := fun _ _ h => False.elim (Nat.not_lt_zero _ h) }

private theorem denoteExprFuel_congr_existing
    (hInv : ExprPoolInv m ep)
    (hKey : forall i, i < ep.count -> readExprKey m' ep' i = readExprKey m ep i) :
    forall fuel eid, eid < ep.count -> eid < fuel ->
      denoteExprFuel m' ep' fuel eid = denoteExprFuel m ep fuel eid := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ f ih =>
    intro eid he hf
    unfold denoteExprFuel
    rw [hKey eid he]
    have hwf := hInv.nodesWF eid he
    unfold ExprNodeWF at hwf
    cases ht : (readExprKey m ep eid).1 with
    | zero => rfl
    | succ n =>
      match n with
      | 0 | 1 | 2 | 7 | 8 => rfl
      | 3 | 4 | 5 =>
        rw [ht] at hwf
        have ha := hwf.1; have hb := hwf.2.1
        rw [ih _ (Nat.lt_trans ha he) (by omega), ih _ (Nat.lt_trans hb he) (by omega)]
        rfl
      | 6 =>
        rw [ht] at hwf
        have ha := hwf.1; have hb := hwf.2.1; have hc := hwf.2.2.1
        rw [ih _ (Nat.lt_trans ha he) (by omega),
            ih _ (Nat.lt_trans hb he) (by omega),
            ih _ (Nat.lt_trans hc he) (by omega)]
      | 9 =>
        rw [ht] at hwf
        have hc := hwf.1
        rw [ih _ (Nat.lt_trans hc he) (by omega)]
        rfl
      | _ + 10 =>
        rw [ht] at hwf; exact False.elim hwf

private theorem exprNodeWF_congr_existing
    (hInv : ExprPoolInv m ep)
    (hOldAll : forall i, i < ep.count ->
      readExprKey m1 ep1 i = readExprKey m ep i /\
      readLbr m1 ep1 i = readLbr m ep i /\
      readFVarRange m1 ep1 i = readFVarRange m ep i /\
      readHasFVar m1 ep1 i = readHasFVar m ep i)
    (eid : Nat) (heOld : eid < ep.count) :
    ExprNodeWF m1 ep1 eid := by
  have hwfOld := hInv.nodesWF eid heOld
  have ho := hOldAll eid heOld
  unfold ExprNodeWF ExprLeafWF ExprBinWF ExprLetWF at hwfOld
  unfold ExprNodeWF ExprLeafWF ExprBinWF ExprLetWF
  rw [ho.1]
  cases ht : (readExprKey m ep eid).1 with
  | zero =>
    rw [ht] at hwfOld
    rw [ho.2.1, ho.2.2.1, ho.2.2.2]
    exact hwfOld
  | succ n =>
    match n with
    | 0 | 1 | 2 | 7 | 8 =>
      rw [ht] at hwfOld
      rw [ho.2.1, ho.2.2.1, ho.2.2.2]
      exact hwfOld
    | 3 | 4 | 5 =>
      rw [ht] at hwfOld
      have oa := hOldAll _ (Nat.lt_trans hwfOld.1 heOld)
      have ob := hOldAll _ (Nat.lt_trans hwfOld.2.1 heOld)
      rw [ho.2.1, ho.2.2.1, ho.2.2.2,
          oa.2.1, ob.2.1, oa.2.2.1, ob.2.2.1, oa.2.2.2, ob.2.2.2]
      exact hwfOld
    | 6 =>
      rw [ht] at hwfOld
      have oa := hOldAll _ (Nat.lt_trans hwfOld.1 heOld)
      have ob := hOldAll _ (Nat.lt_trans hwfOld.2.1 heOld)
      have oc := hOldAll _ (Nat.lt_trans hwfOld.2.2.1 heOld)
      rw [ho.2.1, ho.2.2.1, ho.2.2.2,
          oa.2.1, ob.2.1, oc.2.1, oa.2.2.1, ob.2.2.1, oc.2.2.1,
          oa.2.2.2, ob.2.2.2, oc.2.2.2]
      exact hwfOld
    | 9 =>
      rw [ht] at hwfOld
      have oc := hOldAll _ (Nat.lt_trans hwfOld.1 heOld)
      rw [ho.2.1, ho.2.2.1, ho.2.2.2, oc.2.1, oc.2.2.1, oc.2.2.2]
      exact hwfOld
    | _ + 10 => rw [ht] at hwfOld; exact False.elim hwfOld

theorem internExprNode_preserves_inv
    (hInv : ExprPoolInv m ep)
    (hTag : tag < 11)
    (hFvr : fvRange <= fvarRangeSat)
    (hNewWF : forall m1 ep1,
      ep1.count = ep.count + 1 ->
      (forall i, i < ep.count ->
        readExprKey m1 ep1 i = readExprKey m ep i /\
        readLbr m1 ep1 i = readLbr m ep i /\
        readFVarRange m1 ep1 i = readFVarRange m ep i /\
        readHasFVar m1 ep1 i = readHasFVar m ep i) ->
      readExprKey m1 ep1 ep.count = (tag, a, b, c) ->
      readLbr m1 ep1 ep.count = lbr ->
      readFVarRange m1 ep1 ep.count = fvRange ->
      readHasFVar m1 ep1 ep.count = hasFVar ->
      ExprNodeWF m1 ep1 ep.count)
    (hOk : internExprNode m ep tag a b c lbr fvRange hasFVar hasLParam = .ok (r, m', ep')) :
    ExprPoolInv m' ep' /\
    r < ep'.count /\
    readExprKey m' ep' r = (tag, a, b, c) /\
    (forall i, i < ep.count -> denoteExpr m' ep' i = denoteExpr m ep i) := by
  unfold internExprNode at hOk
  cases hFind : findExprAux m ep tag a b c ep.count with
  | some eid =>
    rw [hFind] at hOk
    injection hOk with hP; injection hP with hr hR; injection hR with hm hep
    subst hr; subst hm; subst hep
    have hf := findExprAux_some m ep tag a b c ep.count eid hFind
    exact And.intro hInv (And.intro hf.1 (And.intro hf.2 (fun _ _ => rfl)))
  | none =>
    rw [hFind] at hOk
    dsimp only at hOk
    split at hOk
    . rename_i hFit
      have hPair := Except.ok.inj hOk
      have hr : r = ep.count := (Prod.mk.inj hPair).1.symm
      have hmEq : m' = writeWords m (exprOff ep ep.count)
          [packExprFlags tag hasFVar hasLParam fvRange,
           UInt32.ofNat a, UInt32.ofNat b, UInt32.ofNat c, UInt32.ofNat lbr, sentinel] :=
        (Prod.mk.inj (Prod.mk.inj hPair).2).1.symm
      have hepEq : ep' = { ep with count := ep.count + 1 } :=
        (Prod.mk.inj (Prod.mk.inj hPair).2).2.symm
      subst hr
      let ws := [packExprFlags tag hasFVar hasLParam fvRange,
        UInt32.ofNat a, UInt32.ofNat b, UInt32.ofNat c, UInt32.ofNat lbr, sentinel]
      have hSize : m'.size = m.size := by rw [hmEq]; exact writeWords_size m _ ws
      have hCntEq : ep'.count = ep.count + 1 := by rw [hepEq]
      have hOffEq : forall i, exprOff ep' i = exprOff ep i := fun i => by
        unfold exprOff; rw [hepEq]
      have hReadOld : forall i j, i < ep.count -> j < 6 ->
          readWord m' (exprOff ep i + j) = readWord m (exprOff ep i + j) := by
        intro i j hi hj
        rw [hmEq]
        exact readWord_writeWords_outside m (exprOff ep ep.count) (exprOff ep i + j) ws
          (Or.inl (by unfold exprOff exprNodeWords; omega))
      have hOldAll : forall i, i < ep.count ->
          readExprKey m' ep' i = readExprKey m ep i /\
          readLbr m' ep' i = readLbr m ep i /\
          readFVarRange m' ep' i = readFVarRange m ep i /\
          readHasFVar m' ep' i = readHasFVar m ep i := by
        intro i hi
        have w0 := hReadOld i 0 hi (by omega); simp only [Nat.add_zero] at w0
        have w1 := hReadOld i 1 hi (by omega)
        have w2 := hReadOld i 2 hi (by omega)
        have w3 := hReadOld i 3 hi (by omega)
        have w4 := hReadOld i 4 hi (by omega)
        have hoff := hOffEq i
        refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
        . unfold readExprKey readExprTag; dsimp only; rw [hoff, w0, w1, w2, w3]
        . unfold readLbr; rw [hoff, w4]
        . unfold readFVarRange; rw [hoff, w0]
        . unfold readHasFVar; rw [hoff, w0]
      have hBoundNew : exprOff ep ep.count + ws.length <= m.size := by
        have hIn := hInv.inBounds
        unfold exprNodeWords at hIn
        unfold exprOff exprNodeWords; simp [ws]; omega
      have hNewW : forall j (hj : j < 6), readWord m' (exprOff ep ep.count + j) = ws[j] := by
        intro j hj
        rw [hmEq]
        exact readWord_writeWords_in m (exprOff ep ep.count) j ws (by simp [ws]; omega) hBoundNew
      have hUnp := unpack_packExprFlags tag hasFVar hasLParam fvRange (by omega)
      have hMin : Nat.min fvRange fvarRangeSat = fvRange := Nat.min_eq_left hFvr
      have hNewKey : readExprKey m' ep' ep.count = (tag, a, b, c) := by
        unfold readExprKey readExprTag
        dsimp only
        rw [hOffEq ep.count]
        have w0 := hNewW 0 (by omega); simp only [Nat.add_zero] at w0
        rw [w0, hNewW 1 (by omega), hNewW 2 (by omega), hNewW 3 (by omega)]
        simp only [ws, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [hUnp.1, u32_toNat_ofNat_lt a hFit.2.1,
            u32_toNat_ofNat_lt b hFit.2.2.1, u32_toNat_ofNat_lt c hFit.2.2.2.1]
      have hNewLbr : readLbr m' ep' ep.count = lbr := by
        unfold readLbr
        rw [hOffEq ep.count, hNewW 4 (by omega)]
        simp only [ws, List.getElem_cons_zero, List.getElem_cons_succ]
        exact u32_toNat_ofNat_lt lbr hFit.2.2.2.2
      have hNewFvr : readFVarRange m' ep' ep.count = fvRange := by
        unfold readFVarRange
        rw [hOffEq ep.count]
        have w0 := hNewW 0 (by omega); simp only [Nat.add_zero] at w0
        rw [w0]; simp only [ws, List.getElem_cons_zero]; rw [hUnp.2.2.2, hMin]
      have hNewHfv : readHasFVar m' ep' ep.count = hasFVar := by
        unfold readHasFVar
        rw [hOffEq ep.count]
        have w0 := hNewW 0 (by omega); simp only [Nat.add_zero] at w0
        rw [w0]; simp only [ws, List.getElem_cons_zero]; exact hUnp.2.1
      have hInv' : ExprPoolInv m' ep' := by
        refine {
          countCap := by rw [hepEq]; dsimp only; omega
          inBounds := by rw [hSize, hepEq]; exact hInv.inBounds
          nodesWF := ?_
          unique := ?_
        }
        . intro eid heid
          by_cases heq : eid = ep.count
          . rw [heq]
            exact hNewWF m' ep' hCntEq hOldAll hNewKey hNewLbr hNewFvr hNewHfv
          . have heOld : eid < ep.count := by omega
            exact exprNodeWF_congr_existing hInv hOldAll eid heOld
        . intro e1 e2 h1 h2 hEq
          have hNone := findExprAux_none m ep tag a b c ep.count hFind
          by_cases c1 : e1 = ep.count
          . by_cases c2 : e2 = ep.count
            . rw [c1, c2]
            . rw [c1] at hEq
              have h2o : e2 < ep.count := by omega
              rw [hNewKey, (hOldAll e2 h2o).1] at hEq
              exact False.elim (hNone e2 h2o hEq.symm)
          . by_cases c2 : e2 = ep.count
            . rw [c2] at hEq
              have h1o : e1 < ep.count := by omega
              rw [(hOldAll e1 h1o).1, hNewKey] at hEq
              exact False.elim (hNone e1 h1o hEq)
            . have h1o : e1 < ep.count := by omega
              have h2o : e2 < ep.count := by omega
              rw [(hOldAll e1 h1o).1, (hOldAll e2 h2o).1] at hEq
              exact hInv.unique e1 e2 h1o h2o hEq
      have hPres : forall i, i < ep.count -> denoteExpr m' ep' i = denoteExpr m ep i := by
        intro i hi
        exact denoteExprFuel_congr_existing hInv (fun j hj => (hOldAll j hj).1)
          (i + 1) i hi (Nat.lt_succ_self i)
      exact And.intro hInv' (And.intro (by omega) (And.intro hNewKey hPres))
    . cases hOk

theorem mkApp_sound (hInv : ExprPoolInv m ep)
    (hOk : mkApp m ep fn arg = .ok (r, m', ep')) :
    ExprPoolInv m' ep' /\ r < ep'.count /\
    denoteExpr m' ep' r = .app (denoteExpr m ep fn) (denoteExpr m ep arg) := by
  unfold mkApp at hOk
  split at hOk
  . rename_i hfa
    have hfvr : Nat.max (readFVarRange m ep fn) (readFVarRange m ep arg) <= fvarRangeSat := by
      have h1 : readFVarRange m ep fn <= fvarRangeSat := by
        unfold readFVarRange unpackFVarRange fvarRangeSat
        have hlt : (readWord m (exprOff ep fn)).toNat < 4294967296 :=
          (readWord m (exprOff ep fn)).toFin.isLt
        omega
      have h2 : readFVarRange m ep arg <= fvarRangeSat := by
        unfold readFVarRange unpackFVarRange fvarRangeSat
        have hlt : (readWord m (exprOff ep arg)).toNat < 4294967296 :=
          (readWord m (exprOff ep arg)).toFin.isLt
        omega
      simp only [Nat.max_def]; split <;> omega
    have res := internExprNode_preserves_inv hInv (by unfold exprTagApp; omega) hfvr
      (fun m1 ep1 _ hOld hK hL hF hH => by
        unfold ExprNodeWF
        rw [hK]
        unfold exprTagApp ExprBinWF
        dsimp only
        rw [hK, hL, hF, hH]
        dsimp only
        have ofn := hOld fn hfa.1; have oarg := hOld arg hfa.2
        exact And.intro hfa.1 (And.intro hfa.2 (And.intro rfl
          (And.intro (by rw [ofn.2.1, oarg.2.1, Nat.sub_zero])
            (And.intro (by rw [ofn.2.2.1, oarg.2.2.1]) (by rw [ofn.2.2.2, oarg.2.2.2])))))) hOk
    refine And.intro res.1 (And.intro res.2.1 ?_)
    rw [denoteExpr_step res.1 res.2.1, res.2.2.1]
    unfold exprTagApp
    dsimp only
    rw [res.2.2.2 fn hfa.1, res.2.2.2 arg hfa.2]
    rfl
  . cases hOk

end LambKernel.Arena
