import LambKernelV2.CertCIQ

/-!
# `LAMBCERT3` Literal, UTF-8, `Nat` Op, and Name-Hint Operations (`CertCIQ2Ops.lean`)

Zero `sorryAx`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace LambKernelV2.CertCIQ2

open LambKernelV2.Cert LambKernelV2.CertCIQ

-- Level normalization (closes `imax 0 x = x`, `imax x 0 = 0`, `imax x (succ y) = max x (succ y)`, etc.)
def normLev3 : CLevel → CLevel
  | .zero => .zero
  | .param p => .param p
  | .succ l => .succ (normLev3 l)
  | .max a b =>
    let a' := normLev3 a
    let b' := normLev3 b
    if a' == .zero then b'
    else if b' == .zero then a'
    else if a' == b' then a'
    else .max a' b'
  | .imax a b =>
    let a' := normLev3 a
    let b' := normLev3 b
    match b' with
    | .zero => .zero
    | .succ _ =>
      if a' == .zero || a' == .succ .zero then b'
      else if a' == b' then a'
      else .max a' b'
    | _ =>
      if a' == .zero || a' == .succ .zero then b'
      else if a' == b' then a'
      else .imax a' b'

def levEq3 (a b : CLevel) : Bool := levEq (normLev3 a) (normLev3 b)

def levEqList3 : List CLevel → List CLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => levEq3 a b && levEqList3 as bs
  | _, _ => false

inductive CIQ3Mode where
  | standardOnly
  | standardCiq
  | standardCiq3
  | allowPrim
  deriving DecidableEq, Repr, Inhabited

def CIQ3Mode.allowPrimBool : CIQ3Mode → Bool
  | .allowPrim => true
  | _ => false

def CIQ3Mode.allowLitBool : CIQ3Mode → Bool
  | .standardCiq3 | .allowPrim => true
  | _ => false

def CIQ3Mode.allowCiqBool : CIQ3Mode → Bool
  | .standardOnly => false
  | _ => true

inductive NatLitOp where
  | add | sub | mul | div | mod | pow | beq | ble
  deriving DecidableEq, Repr, Inhabited

def natOpFromStr : String → Option NatLitOp
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | "mod" => some .mod
  | "pow" => some .pow
  | "beq" => some .beq
  | "ble" => some .ble
  | _ => none

def natOpToStr : NatLitOp → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .mod => "mod"
  | .pow => "pow"
  | .beq => "beq"
  | .ble => "ble"

def NatLitOp.isBoolOut : NatLitOp → Bool
  | .beq | .ble => true
  | _ => false

structure NameHints where
  natNm : Option Nat := none
  natPredNm : Option Nat := none
  natBrecOnNm : Option Nat := none
  natAddNm : Option Nat := none
  natSubNm : Option Nat := none
  natMulNm : Option Nat := none
  natDivNm : Option Nat := none
  natModNm : Option Nat := none
  natPowNm : Option Nat := none
  natBeqNm : Option Nat := none
  natBleNm : Option Nat := none
  natAddFNm : Option Nat := none
  natSubFNm : Option Nat := none
  natMulFNm : Option Nat := none
  natPowFNm : Option Nat := none
  natBeqFNm : Option Nat := none
  natBleFNm : Option Nat := none
  natDivGoNm : Option Nat := none
  natModCoreNm : Option Nat := none
  natDecLtNm : Option Nat := none
  natDecLeNm : Option Nat := none
  boolNm : Option Nat := none
  listNm : Option Nat := none
  charNm : Option Nat := none
  charOfNatNm : Option Nat := none
  strNm : Option Nat := none
  strOfListNm : Option Nat := none
  ofNatNm : Option Nat := none
  instOfNatNatNm : Option Nat := none
  diteNm : Option Nat := none
  iteNm : Option Nat := none
  ltLtNm : Option Nat := none
  leLeNm : Option Nat := none
  instLTNatNm : Option Nat := none
  instLENatNm : Option Nat := none
  sorryAxNm : Option Nat := none
  unsafeRecNms : List Nat := []
  auxRecMap : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

def lookupAuxRecNm (h : NameHints) (baseIndNm k : Nat) : Option Nat :=
  (h.auxRecMap.find? (fun e => e.1 == baseIndNm && e.2.1 == k)).map (·.2.2)

def NameHints.natOpNm (h : NameHints) : NatLitOp → Option Nat
  | .add => h.natAddNm
  | .sub => h.natSubNm
  | .mul => h.natMulNm
  | .div => h.natDivNm
  | .mod => h.natModNm
  | .pow => h.natPowNm
  | .beq => h.natBeqNm
  | .ble => h.natBleNm

def NameHints.natOpFNm (h : NameHints) : NatLitOp → Option Nat
  | .add => h.natAddFNm
  | .sub => h.natSubFNm
  | .mul => h.natMulFNm
  | .pow => h.natPowFNm
  | .beq => h.natBeqFNm
  | .ble => h.natBleFNm
  | _ => none

-- Strict hex & UTF-8 codec (rejects odd hex, non-hex, overlongs, surrogates, >0x10FFFF)

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexCharsToBytes : List Char → Option (List Nat)
  | [] => some []
  | c1 :: c2 :: rest =>
    match hexVal c1, hexVal c2, hexCharsToBytes rest with
    | some h, some l, some bs => some ((h * 16 + l) :: bs)
    | _, _, _ => none
  | [_] => none

def isContByte (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF

def isValidUnicodeScalar (cp : Nat) : Bool :=
  cp < 0xD800 || (0xDFFF < cp && cp ≤ 0x10FFFF)

def decodeUtf8BytesAux : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b0 :: rest =>
    if b0 ≤ 0x7F then
      (decodeUtf8BytesAux fuel rest).map (b0 :: ·)
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
      match rest with
      | b1 :: r1 =>
        if isContByte b1 then
          let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
          if 0x80 ≤ cp then (decodeUtf8BytesAux fuel r1).map (cp :: ·) else none
        else none
      | _ => none
    else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: r2 =>
        if isContByte b1 && isContByte b2 then
          let cp := (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
          if 0x800 ≤ cp && isValidUnicodeScalar cp then
            (decodeUtf8BytesAux fuel r2).map (cp :: ·)
          else none
        else none
      | _ => none
    else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if isContByte b1 && isContByte b2 && isContByte b3 then
          let cp := (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
          if 0x10000 ≤ cp && cp ≤ 0x10FFFF then
            (decodeUtf8BytesAux fuel r3).map (cp :: ·)
          else none
        else none
      | _ => none
    else none

def decodeUtf8Bytes (bs : List Nat) : Option (List Nat) :=
  decodeUtf8BytesAux bs.length bs

def decodeUtf8Hex (hex : String) : Option (List Nat) :=
  (hexCharsToBytes hex.toList).bind decodeUtf8Bytes

def encodeUtf8Cp (cp : Nat) : List Nat :=
  if cp ≤ 0x7F then
    [cp]
  else if cp ≤ 0x7FF then
    [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp ≤ 0xFFFF then
    [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else
    [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]

def encodeUtf8 : List Nat → List Nat
  | [] => []
  | cp :: cps => encodeUtf8Cp cp ++ encodeUtf8 cps

-- `Nat` binary arithmetic with total, DoS-guarded `pow`

def natBitLen (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + natBitLen (n / 2)
termination_by n
decreasing_by omega

def maxPowExp : Nat := 4096
def maxPowBits : Nat := 4096

def natPowGuarded (a b : Nat) : Option Nat :=
  if a ≤ 1 || b == 0 then some (Nat.pow a b)
  else if b ≤ maxPowExp && natBitLen a * b ≤ maxPowBits then some (Nat.pow a b)
  else none

def evalNatOp : NatLitOp → Nat → Nat → Option (Sum Nat Bool)
  | .add, a, b => some (.inl (Nat.add a b))
  | .sub, a, b => some (.inl (Nat.sub a b))
  | .mul, a, b => some (.inl (Nat.mul a b))
  | .div, a, b => some (.inl (Nat.div a b))
  | .mod, a, b => some (.inl (Nat.mod a b))
  | .pow, a, b => (natPowGuarded a b).map .inl
  | .beq, a, b => some (.inr (Nat.beq a b))
  | .ble, a, b => some (.inr (Nat.ble a b))

-- Concrete `Nat`/`Bool` expression codecs

def evalNatExpr (zeroNm succNm : Nat) : CExpr → Option Nat
  | .litNat n => some n
  | .const c [] => if c == zeroNm then some 0 else none
  | .app (.const s []) arg =>
    if s == succNm then (evalNatExpr zeroNm succNm arg).map (· + 1) else none
  | _ => none

def natDesugarStep (zeroNm succNm : Nat) : Nat → CExpr
  | 0 => .const zeroNm []
  | k + 1 => .app (.const succNm []) (.litNat k)

def natDesugar (zeroNm succNm : Nat) : Nat → CExpr
  | 0 => .const zeroNm []
  | k + 1 => .app (.const succNm []) (natDesugar zeroNm succNm k)

def evalBoolExpr (falseNm trueNm : Nat) : CExpr → Option Bool
  | .const c [] =>
    if c == falseNm then some false else if c == trueNm then some true else none
  | _ => none

def boolExpr (falseNm trueNm : Nat) (b : Bool) : CExpr :=
  .const (if b then trueNm else falseNm) []

def mkCharListExpr (nilNm consNm charNm charOfNatNm : Nat) : List Nat → CExpr
  | [] => .app (.const nilNm [.zero]) (.const charNm [])
  | cp :: cps =>
    mkApps (.const consNm [.zero])
      [.const charNm [], .app (.const charOfNatNm []) (.litNat cp),
        mkCharListExpr nilNm consNm charNm charOfNatNm cps]

def strDesugar (ofListNm nilNm consNm charNm charOfNatNm : Nat) (cps : List Nat) : CExpr :=
  .app (.const ofListNm []) (mkCharListExpr nilNm consNm charNm charOfNatNm cps)

-- De Bruijn & constant helpers

def unshiftAt (d k : Nat) : CExpr → Option CExpr
  | .bvar i => if i < k then some (.bvar i) else if i ≥ k + d then some (.bvar (i - d)) else none
  | .sort l => some (.sort l)
  | .const nm ls => some (.const nm ls)
  | .litNat n => some (.litNat n)
  | .litStr s => some (.litStr s)
  | .app f a =>
    match unshiftAt d k f, unshiftAt d k a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | .lam t b =>
    match unshiftAt d k t, unshiftAt d (k + 1) b with
    | some t', some b' => some (.lam t' b')
    | _, _ => none
  | .pi t b =>
    match unshiftAt d k t, unshiftAt d (k + 1) b with
    | some t', some b' => some (.pi t' b')
    | _, _ => none
  | .letE t v b =>
    match unshiftAt d k t, unshiftAt d k v, unshiftAt d (k + 1) b with
    | some t', some v', some b' => some (.letE t' v' b')
    | _, _, _ => none
  | .proj i f s => (unshiftAt d k s).map (.proj i f)

def unshiftList (d k : Nat) : List CExpr → Option (List CExpr)
  | [] => some []
  | e :: es =>
    match unshiftAt d k e, unshiftList d k es with
    | some e', some es' => some (e' :: es')
    | _, _ => none

def exprHasAnyConst (nms : List Nat) : CExpr → Bool
  | .const c _ => nms.contains c
  | .app f a => exprHasAnyConst nms f || exprHasAnyConst nms a
  | .lam t b | .pi t b => exprHasAnyConst nms t || exprHasAnyConst nms b
  | .letE t v b => exprHasAnyConst nms t || exprHasAnyConst nms v || exprHasAnyConst nms b
  | .proj _ _ s => exprHasAnyConst nms s
  | _ => false

def isClosedNoSelf (nms : List Nat) (e : CExpr) : Bool := !exprHasAnyConst nms e

-- Canonical standard inductive validators (purely structural on `CIQEnv`)

def getNatInd (env : CIQEnv) (natNm : Nat) : Option (IndMeta × CtorMeta × CtorMeta) :=
  match env.decls natNm with
  | some (.ind im) =>
    match im.lps, im.ctors with
    | [], [z, s] =>
      if im.numParams == 0 && im.numIndices == 0 &&
          im.ty == .sort (.succ .zero) &&
          z.numFields == 0 && z.ty == .const natNm [] &&
          s.numFields == 1 && s.ty == .pi (.const natNm []) (.const natNm [])
      then some (im, z, s)
      else none
    | _, _ => none
  | _ => none

def isValidNatInd (env : CIQEnv) (natNm : Nat) : Bool := (getNatInd env natNm).isSome

def getBoolInd (env : CIQEnv) (boolNm : Nat) : Option (IndMeta × CtorMeta × CtorMeta) :=
  match env.decls boolNm with
  | some (.ind im) =>
    match im.lps, im.ctors with
    | [], [f, t] =>
      if im.numParams == 0 && im.numIndices == 0 &&
          im.ty == .sort (.succ .zero) &&
          f.numFields == 0 && f.ty == .const boolNm [] &&
          t.numFields == 0 && t.ty == .const boolNm []
      then some (im, f, t)
      else none
    | _, _ => none
  | _ => none

def isValidBoolInd (env : CIQEnv) (boolNm : Nat) : Bool := (getBoolInd env boolNm).isSome

def getListInd (env : CIQEnv) (listNm : Nat) : Option (IndMeta × CtorMeta × CtorMeta) :=
  match env.decls listNm with
  | some (.ind im) =>
    match im.lps, im.ctors with
    | [p], [nilC, consC] =>
      let u := CLevel.param p
      let listApp := CExpr.app (.const listNm [u])
      if im.numParams == 1 && im.numIndices == 0 &&
          im.ty == .pi (.sort (.succ u)) (.sort (.succ u)) &&
          nilC.numFields == 0 &&
          nilC.ty == .pi (.sort (.succ u)) (listApp (.bvar 0)) &&
          consC.numFields == 2 &&
          consC.ty == .pi (.sort (.succ u)) (.pi (.bvar 0) (.pi (listApp (.bvar 1)) (listApp (.bvar 2))))
      then some (im, nilC, consC)
      else none
    | _, _ => none
  | _ => none

def isValidListInd (env : CIQEnv) (listNm : Nat) : Bool := (getListInd env listNm).isSome

def isValidCharInd (env : CIQEnv) (charNm : Nat) : Bool :=
  match env.decls charNm with
  | some (.ind im) =>
    im.lps.isEmpty && im.numParams == 0 && im.numIndices == 0 &&
      !im.isRec && im.ty == .sort (.succ .zero) && im.ctors.length == 1
  | _ => false

def isValidStringInd (env : CIQEnv) (strNm : Nat) : Bool :=
  match env.decls strNm with
  | some (.ind im) =>
    im.lps.isEmpty && im.numParams == 0 && im.numIndices == 0 &&
      !im.isRec && im.ty == .sort (.succ .zero) &&
      match im.ctors with
      | [c] => c.numFields == 1 || c.numFields == 2
      | _ => false
  | _ => false

def isValidCharOfNat (env : CIQEnv) (charOfNatNm charNm natNm : Nat) : Bool :=
  match env.envDecl charOfNatNm with
  | some d =>
    d.lps.isEmpty && !d.isPrim && d.safe && d.val.isSome &&
      d.ty == .pi (.const natNm []) (.const charNm [])
  | none => false

def isValidStringOfList (env : CIQEnv) (ofListNm strNm listNm charNm : Nat) : Bool :=
  match env.envDecl ofListNm with
  | some d =>
    d.lps.isEmpty && !d.isPrim && d.safe && d.val.isSome &&
      d.ty == .pi (.app (.const listNm [.zero]) (.const charNm [])) (.const strNm [])
  | none => false

-- Exact `Nat` op definition validation (prevents alias spoofing!)

def isZeroLitOrCtor (hints : NameHints) (natNm zeroNm : Nat) : CExpr → Bool
  | .litNat 0 => true
  | .const c [] => c == zeroNm
  | e =>
    match hints.ofNatNm, hints.instOfNatNatNm with
    | some ofN, some instN =>
      e == mkApps (.const ofN [.zero]) [.const natNm [], .litNat 0, .app (.const instN []) (.litNat 0)]
    | _, _ => false

def isProjFst (e : CExpr) : Option CExpr :=
  match e with
  | .proj _ 0 s => some s
  | _ => none

def isNatRecVal (natIm : IndMeta) (v : CExpr) : Option (CExpr × CExpr × CExpr × CExpr) :=
  match getAppFnArgs v with
  | (.const rNm [.succ .zero], [mot, zc, sc, maj]) =>
    if rNm == natIm.recNm then some (mot, zc, sc, maj) else none
  | _ => none

def isNatPredRecVal (natNm : Nat) (natIm : IndMeta) (zeroNm : Nat) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  match v with
  | .lam d1 body =>
    d1 == natC &&
    match isNatRecVal natIm body with
    | some (.lam dm natRet, zc, .lam ds1 (.lam ds2 (.bvar 1)), .bvar 0) =>
      dm == natC && natRet == natC && zc == .const zeroNm [] &&
        ds1 == natC && ds2 == natC
    | _ => false
  | _ => false

def isValidNatCasesOn (env : CIQEnv) (natNm : Nat) (natIm : IndMeta) (cNm : Nat) : Bool :=
  let natC := CExpr.const natNm []
  match env.envDecl cNm with
  | some d =>
    d.safe && !d.isPrim &&
    match d.lps, d.val with
    | [u], some (.lam _ (.lam d1 (.lam _ (.lam _ body)))) =>
      d1 == natC &&
      match getAppFnArgs body with
      | (.const rNm [.param ru], [.bvar 3, .bvar 1, .lam ds1 (.lam _ (.app (.bvar 2) (.bvar 1))), .bvar 2]) =>
        rNm == natIm.recNm && ru == u && ds1 == natC
      | _ => false
    | _, _ => false
  | none => false

def isValidNatBrecOnDef (env : CIQEnv) (brecNm : Nat) : Bool :=
  match env.envDecl brecNm with
  | some d =>
    d.safe && !d.isPrim &&
    match d.lps, d.val with
    | [u], some (.lam _ (.lam _ (.lam _ (.proj _ 0 goApp)))) =>
      match getAppFnArgs goApp with
      | (.const goNm [.param gu], [.bvar 2, .bvar 1, .bvar 0]) =>
        gu == u &&
        match env.envDecl goNm with
        | some gd => gd.lps.length == 1 && gd.safe && !gd.isPrim && gd.val.isSome
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def isValidNatUnaryMatch1 (env : CIQEnv) (natNm : Nat) (natIm : IndMeta) (mNm : Nat) : Bool :=
  let natC := CExpr.const natNm []
  match env.envDecl mNm with
  | some d =>
    d.safe && !d.isPrim &&
    match d.lps, d.val with
    | [u], some (.lam _ (.lam d1 (.lam _ (.lam _ body)))) =>
      d1 == natC &&
      match getAppFnArgs body with
      | (.const cNm [.param cu], [.bvar 3, .bvar 2, .app (.bvar 1) _, .bvar 0]) =>
        cu == u && isValidNatCasesOn env natNm natIm cNm
      | (.const cNm [.param cu],
          [.lam dm (.app (.bvar 4) (.bvar 0)), .bvar 2, .app (.bvar 1) _,
           .lam ds (.app (.bvar 1) (.bvar 0))]) =>
        cu == u && dm == natC && ds == natC && isValidNatCasesOn env natNm natIm cNm
      | _ => false
    | _, _ => false
  | none => false

def isValidNatBinMatch1 (env : CIQEnv) (natNm : Nat) (natIm : IndMeta) (mNm : Nat) : Bool :=
  let natC := CExpr.const natNm []
  match env.envDecl mNm with
  | some d =>
    d.safe && !d.isPrim &&
    match d.lps, d.val with
    | [u], some (.lam _ (.lam d1 (.lam d2 (.lam _ (.lam _ body))))) =>
      d1 == natC && d2 == natC &&
      match getAppFnArgs body with
      | (.const cNm [.param cu],
          [.lam dm (.app (.app (.bvar 5) (.bvar 4)) (.bvar 0)),
           .bvar 2,
           .app (.bvar 1) (.bvar 3),
           .lam ds (.app (.app (.bvar 1) (.bvar 4)) (.bvar 0))]) =>
        cu == u && dm == natC && ds == natC && isValidNatCasesOn env natNm natIm cNm
      | _ => false
    | _, _ => false
  | none => false

def isValidNatBeqMatch1 (env : CIQEnv) (natNm : Nat) (natIm : IndMeta) (zeroNm succNm mNm : Nat) : Bool :=
  let natC := CExpr.const natNm []
  let zC := CExpr.const zeroNm []
  let sC := CExpr.const succNm []
  match env.envDecl mNm with
  | some d =>
    d.safe && !d.isPrim &&
    match d.lps, d.val with
    | [u], some (.lam _ (.lam d1 (.lam d2 (.lam _ (.lam _ (.lam _ (.lam _ body))))))) =>
      d1 == natC && d2 == natC &&
      match getAppFnArgs body with
      | (.const cNm [.param cu],
          [.lam dm0 (.app (.app (.bvar 7) (.bvar 0)) (.bvar 5)),
           .bvar 5, zBr, .lam ds0 sBr]) =>
        cu == u && dm0 == natC && ds0 == natC && isValidNatCasesOn env natNm natIm cNm &&
        (match getAppFnArgs zBr with
          | (.const c1 [.param cu1],
              [.lam dm1 (.app (.app (.bvar 7) z0) (.bvar 0)),
               .bvar 4,
               .app (.bvar 3) _,
               .lam ds1 (.app (.bvar 3) (.bvar 0))]) =>
            cu1 == u && c1 == cNm && dm1 == natC && z0 == zC && ds1 == natC
          | _ => false) &&
        (match getAppFnArgs sBr with
          | (.const c2 [.param cu2],
              [.lam dm2 (.app (.app (.bvar 8) (.app s0 (.bvar 1))) (.bvar 0)),
               .bvar 5,
               .app (.bvar 2) (.bvar 0),
               .lam ds2 (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))]) =>
            cu2 == u && c2 == cNm && dm2 == natC && s0 == sC && ds2 == natC
          | _ => false)
      | _ => false
    | _, _ => false
  | none => false

def isValidNatBleMatch1 (env : CIQEnv) (natNm : Nat) (natIm : IndMeta) (succNm mNm : Nat) : Bool :=
  let natC := CExpr.const natNm []
  let sC := CExpr.const succNm []
  match env.envDecl mNm with
  | some d =>
    d.safe && !d.isPrim &&
    match d.lps, d.val with
    | [u], some (.lam _ (.lam d1 (.lam d2 (.lam _ (.lam _ (.lam _ body)))))) =>
      d1 == natC && d2 == natC &&
      match getAppFnArgs body with
      | (.const cNm [.param cu],
          [.lam dm0 (.app (.app (.bvar 6) (.bvar 0)) (.bvar 4)),
           .bvar 4,
           .app (.bvar 2) (.bvar 3),
           .lam ds0 sBr]) =>
        cu == u && dm0 == natC && ds0 == natC && isValidNatCasesOn env natNm natIm cNm &&
        (match getAppFnArgs sBr with
          | (.const c2 [.param cu2],
              [.lam dm2 (.app (.app (.bvar 7) (.app s0 (.bvar 1))) (.bvar 0)),
               .bvar 4,
               .app (.bvar 2) (.bvar 0),
               .lam ds2 (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))]) =>
            cu2 == u && c2 == cNm && dm2 == natC && s0 == sC && ds2 == natC
          | _ => false)
      | _ => false
    | _, _ => false
  | none => false

def isValidNatPred (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (zeroNm predNm : Nat) : Bool :=
  hints.natPredNm == some predNm &&
  match env.envDecl predNm with
  | some d =>
    d.lps.isEmpty && d.safe && !d.isPrim &&
      d.ty == .pi (.const natNm []) (.const natNm []) &&
      match d.val with
      | some v =>
        isNatPredRecVal natNm natIm zeroNm v ||
        match v with
        | .lam d1 body =>
          d1 == .const natNm [] &&
          match getAppFnArgs body with
          | (.const mNm [.succ .zero], [_, .bvar 0, .lam _ zc, .lam d2 (.bvar 0)]) =>
            d2 == .const natNm [] && isZeroLitOrCtor hints natNm zeroNm zc &&
              isValidNatUnaryMatch1 env natNm natIm mNm
          | _ => false
        | _ => false
      | none => false
  | none => false

def isNatPredApp (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (zeroNm : Nat) (arg : CExpr) (e : CExpr) : Bool :=
  match e with
  | .app (.const pNm []) a => a == arg && isValidNatPred env hints natNm natIm zeroNm pNm
  | _ =>
    match isNatRecVal natIm e with
    | some (.lam dm natRet, zc, .lam ds1 (.lam ds2 (.bvar 1)), maj) =>
      let natC := CExpr.const natNm []
      dm == natC && natRet == natC && zc == .const zeroNm [] &&
        ds1 == natC && ds2 == natC && maj == arg
    | _ => false

def isNatBrecOnVal (env : CIQEnv) (hints : NameHints) (natNm : Nat) (retTy : CExpr)
    (fNm : Nat) (recFirst : Bool) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  match hints.natBrecOnNm with
  | some brec =>
    isValidNatBrecOnDef env brec &&
    match v with
    | .lam d1 (.lam d2 body) =>
      let maj := if recFirst then CExpr.bvar 1 else CExpr.bvar 0
      let arg := if recFirst then CExpr.bvar 0 else CExpr.bvar 1
      d1 == natC && d2 == natC &&
      body == mkApps (.const brec [.succ .zero])
        [.lam natC (.pi natC retTy), maj, .const fNm [], arg]
    | _ => false
  | none => false

def isNatBrecOnPowVal (hints : NameHints) (natNm : Nat) (fNm : Nat) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  match hints.natBrecOnNm with
  | some brec =>
    match v with
    | .lam d1 (.lam d2 body) =>
      d1 == natC && d2 == natC &&
      body == mkApps (.const brec [.succ .zero])
        [.lam natC natC, .bvar 0, .app (.const fNm []) (.bvar 1)]
    | _ => false
  | none => false

def isNatRecBinVal (natNm : Nat) (natIm : IndMeta) (zCheck : CExpr → Bool)
    (sCheck : CExpr → Bool) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  match v with
  | .lam d1 (.lam d2 body) =>
    d1 == natC && d2 == natC &&
    match isNatRecVal natIm body with
    | some (.lam dm natRet, zc, .lam ds1 (.lam ds2 sbody), .bvar 0) =>
      dm == natC && natRet == natC && ds1 == natC && ds2 == natC &&
        zCheck zc && sCheck sbody
    | _ => false
  | _ => false

def isNatRecCmpVal (natNm boolNm : Nat) (natIm : IndMeta) (falseNm trueNm : Nat)
    (isBeq : Bool) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  let boolC := CExpr.const boolNm []
  let tC := CExpr.const trueNm []
  let fC := CExpr.const falseNm []
  let checkCases (zc sc : CExpr) : Bool :=
    (match zc with
      | .lam dz zb =>
        dz == natC &&
        (if isBeq then
          match isNatRecVal natIm zb with
          | some (.lam dm1 br1, z2, .lam ds1 (.lam ds2 zf), .bvar 0) =>
            dm1 == natC && br1 == boolC && z2 == tC && ds1 == natC && ds2 == boolC && zf == fC
          | _ => false
        else zb == tC)
      | _ => false) &&
    (match sc with
      | .lam dp1 (.lam dp2 (.lam dm sb)) =>
        dp1 == natC && dp2 == .pi natC boolC && dm == natC &&
        match isNatRecVal natIm sb with
        | some (.lam dm2 br2, z3, .lam ds3 (.lam ds4 (.app (.bvar 3) (.bvar 1))), .bvar 0) =>
          dm2 == natC && br2 == boolC && z3 == fC && ds3 == natC && ds4 == boolC
        | _ => false
      | _ => false)
  match v with
  | .lam d1 (.lam d2 body) =>
    d1 == natC && d2 == natC &&
    match body with
    | .app rApp (.bvar 0) =>
      match isNatRecVal natIm rApp with
      | some (.lam dm1 nb1, zc1, sc1, .bvar 1) =>
        dm1 == natC && nb1 == .pi natC boolC && checkCases zc1 sc1
      | _ => false
    | _ =>
      match isNatRecVal natIm body with
      | some (.lam dm0 nb0, zc0, sc0, .bvar 1) =>
        dm0 == natC && nb0 == .pi natC boolC && checkCases zc0 sc0
      | _ => false
  | _ => false

def isNatCmpVal (env : CIQEnv) (hints : NameHints) (natNm boolNm : Nat) (natIm : IndMeta)
    (zeroNm succNm falseNm trueNm : Nat) (isBeq : Bool) (v : CExpr) : Bool :=
  isNatRecCmpVal natNm boolNm natIm falseNm trueNm isBeq v ||
  let boolC := CExpr.const boolNm []
  let fNmOpt := if isBeq then hints.natBeqFNm else hints.natBleFNm
  match fNmOpt with
  | some fNm =>
    isNatBrecOnVal env hints natNm boolC fNm true v &&
    match env.envDecl fNm with
    | some fd =>
      fd.lps.isEmpty && fd.safe && !fd.isPrim &&
      match fd.val with
      | some (.lam _ (.lam _ (.lam _ body))) =>
        match getAppFnArgs body with
        | (.const mNm [.succ .zero], [_, .bvar 2, .bvar 0, z0z, z0s, s0z, s0s, .bvar 1]) =>
          if isBeq then
            isValidNatBeqMatch1 env natNm natIm zeroNm succNm mNm &&
            match z0z, z0s, s0z, s0s with
            | .lam _ (.lam _ (.const c1 [])),
              .lam _ (.lam _ (.const c2 [])),
              .lam _ (.lam _ (.const c3 [])),
              .lam _ (.lam _ (.lam _ (.app ihf (.bvar 1)))) =>
              c1 == trueNm && c2 == falseNm && c3 == falseNm && isProjFst ihf == some (.bvar 0)
            | _, _, _, _ => false
          else false
        | (.const mNm [.succ .zero], [_, .bvar 2, .bvar 0, z0, s0z, s0s, .bvar 1]) =>
          if !isBeq then
            isValidNatBleMatch1 env natNm natIm succNm mNm &&
            match z0, s0z, s0s with
            | .lam _ (.lam _ (.const c1 [])),
              .lam _ (.lam _ (.const c2 [])),
              .lam _ (.lam _ (.lam _ (.app ihf (.bvar 1)))) =>
              c1 == trueNm && c2 == falseNm && isProjFst ihf == some (.bvar 0)
            | _, _, _ => false
          else false
        | _ => false
      | _ => false
    | none => false
  | none => false

def isNatAddVal (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (_zeroNm succNm : Nat) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  isNatRecBinVal natNm natIm (· == .bvar 1) (· == .app (.const succNm []) (.bvar 0)) v ||
  match hints.natAddFNm with
  | some fNm =>
    isNatBrecOnVal env hints natNm natC fNm false v &&
    match env.envDecl fNm with
    | some fd =>
      fd.lps.isEmpty && fd.safe && !fd.isPrim &&
      match fd.val with
      | some (.lam _ (.lam _ (.lam _ body))) =>
        match getAppFnArgs body with
        | (.const mNm [.succ .zero],
            [_, .bvar 0, .bvar 2,
              .lam _ (.lam _ (.bvar 1)),
              .lam _ (.lam _ (.lam _ (.app (.const s2 []) (.app ihf (.bvar 2))))),
              .bvar 1]) =>
          s2 == succNm && isProjFst ihf == some (.bvar 0) &&
            isValidNatBinMatch1 env natNm natIm mNm
        | _ => false
      | _ => false
    | none => false
  | none => false

def isNatSubVal (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (zeroNm : Nat) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  isNatRecBinVal natNm natIm (· == .bvar 1)
    (isNatPredApp env hints natNm natIm zeroNm (.bvar 0)) v ||
  match hints.natSubFNm with
  | some fNm =>
    isNatBrecOnVal env hints natNm natC fNm false v &&
    match env.envDecl fNm with
    | some fd =>
      fd.lps.isEmpty && fd.safe && !fd.isPrim &&
      match fd.val with
      | some (.lam _ (.lam _ (.lam _ body))) =>
        match getAppFnArgs body with
        | (.const mNm [.succ .zero],
            [_, .bvar 0, .bvar 2,
              .lam _ (.lam _ (.bvar 1)),
              .lam _ (.lam _ (.lam _ prd)),
              .bvar 1]) =>
          isValidNatBinMatch1 env natNm natIm mNm &&
          match prd with
          | .app (.const pNm []) (.app ihf (.bvar 2)) =>
            isProjFst ihf == some (.bvar 0) && isValidNatPred env hints natNm natIm zeroNm pNm
          | _ => false
        | _ => false
      | _ => false
    | none => false
  | none => false

def isNatMulVal (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (zeroNm succNm : Nat) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  match hints.natAddNm with
  | some addNm =>
    let addOk := match env.envDecl addNm with
      | some ad => ad.lps.isEmpty && ad.safe && !ad.isPrim &&
          ad.ty == .pi natC (.pi natC natC) &&
          (match ad.val with
            | some av => isNatAddVal env hints natNm natIm zeroNm succNm av
            | none => false)
      | none => false
    addOk &&
    (isNatRecBinVal natNm natIm (isZeroLitOrCtor hints natNm zeroNm)
      (· == mkApps (.const addNm []) [.bvar 0, .bvar 3]) v ||
    match hints.natMulFNm with
    | some fNm =>
      isNatBrecOnVal env hints natNm natC fNm false v &&
      match env.envDecl fNm with
      | some fd =>
        fd.lps.isEmpty && fd.safe && !fd.isPrim &&
        match fd.val with
        | some (.lam _ (.lam _ (.lam _ body))) =>
          match getAppFnArgs body with
          | (.const mNm [.succ .zero],
              [_, .bvar 0, .bvar 2,
                .lam _ (.lam _ zc),
                .lam _ (.lam _ (.lam _ (.app (.app (.const a2 []) (.app ihf (.bvar 2))) (.bvar 2)))),
                .bvar 1]) =>
            a2 == addNm && isZeroLitOrCtor hints natNm zeroNm zc && isProjFst ihf == some (.bvar 0) &&
              isValidNatBinMatch1 env natNm natIm mNm
          | _ => false
        | _ => false
      | none => false
    | none => false)
  | none => false

def isNatPowVal (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (zeroNm succNm : Nat) (v : CExpr) : Bool :=
  let natC := CExpr.const natNm []
  let oneOk (e : CExpr) := e == .litNat 1 || e == .app (.const succNm []) (.const zeroNm []) ||
    (match hints.ofNatNm, hints.instOfNatNatNm with
      | some ofN, some instN =>
        e == mkApps (.const ofN [.zero]) [natC, .litNat 1, .app (.const instN []) (.litNat 1)]
      | _, _ => false)
  match hints.natMulNm with
  | some mulNm =>
    let mulOk := match env.envDecl mulNm with
      | some md => md.lps.isEmpty && md.safe && !md.isPrim &&
          md.ty == .pi natC (.pi natC natC) &&
          (match md.val with
            | some mv => isNatMulVal env hints natNm natIm zeroNm succNm mv
            | none => false)
      | none => false
    mulOk &&
    (isNatRecBinVal natNm natIm oneOk
      (· == mkApps (.const mulNm []) [.bvar 0, .bvar 3]) v ||
    match hints.natPowFNm with
    | some fNm =>
      isNatBrecOnPowVal hints natNm fNm v &&
      match env.envDecl fNm with
      | some fd =>
        fd.lps.isEmpty && fd.safe && !fd.isPrim &&
        match fd.val with
        | some (.lam _ (.lam _ (.lam _ body))) =>
          match getAppFnArgs body with
          | (.const _ [.succ .zero],
              [_, .bvar 1,
                .lam _ zc,
                .lam _ (.lam _ (.app (.app (.const m2 []) ihf) (.bvar 4))),
                .bvar 0]) =>
            m2 == mulNm && oneOk zc && isProjFst ihf == some (.bvar 0)
          | _ => false
        | _ => false
      | none => false
    | none => false)
  | none => false

def isNatDivSynVal (env : CIQEnv) (hints : NameHints) (natNm boolNm : Nat)
    (natIm boolIm : IndMeta) (zeroNm succNm : Nat) (v : CExpr) : Bool :=
  -- Synthetic `Nat.rec` + `Bool.rec` fuel-countdown Euclidean division (div x 0 = 0)
  let natC := CExpr.const natNm []
  let boolC := CExpr.const boolNm []
  match hints.natSubNm, hints.natBleNm with
  | some subNm, some bleNm =>
    match env.envDecl subNm, env.envDecl bleNm, getBoolInd env boolNm with
    | some sd, some bd, some (_, fC, tC) =>
      sd.lps.isEmpty && sd.safe && !sd.isPrim && sd.ty == .pi natC (.pi natC natC) &&
      (match sd.val with | some sv => isNatSubVal env hints natNm natIm zeroNm sv | none => false) &&
      bd.lps.isEmpty && bd.safe && !bd.isPrim && bd.ty == .pi natC (.pi natC boolC) &&
      (match bd.val with
        | some bv => isNatCmpVal env hints natNm boolNm natIm zeroNm succNm fC.nm tC.nm false bv
        | none => false) &&
      match v with
      | .lam d1 (.lam d2 outer) =>
        d1 == natC && d2 == natC &&
        match getAppFnArgs outer with
        | (.const brNm [.succ .zero], [bmot, z0, loopApp, blePos]) =>
          brNm == boolIm.recNm && bmot == .lam boolC natC && z0 == .const zeroNm [] &&
          blePos == mkApps (.const bleNm []) [.app (.const succNm []) (.const zeroNm []), .bvar 0] &&
          match loopApp with
          | .app rApp (.bvar 1) =>
            match isNatRecVal natIm rApp with
            | some (.lam dm motRet, .lam _ base0,
                .lam _ (.lam _ (.lam _ stepBody)), .app (.const sn []) (.bvar 1)) =>
              dm == natC && motRet == .pi natC natC && base0 == .const zeroNm [] && sn == succNm &&
              match getAppFnArgs stepBody with
              | (.const br2 [.succ .zero],
                  [bmot2, z2, .app (.const sn2 []) (.app (.bvar 1) subApp), bleCmp]) =>
                br2 == boolIm.recNm && bmot2 == .lam boolC natC && z2 == .const zeroNm [] &&
                sn2 == succNm &&
                subApp == mkApps (.const subNm []) [.bvar 0, .bvar 3] &&
                bleCmp == mkApps (.const bleNm []) [.bvar 3, .bvar 0]
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

def isNatModSynVal (env : CIQEnv) (hints : NameHints) (natNm boolNm : Nat)
    (natIm boolIm : IndMeta) (zeroNm succNm : Nat) (v : CExpr) : Bool :=
  -- Synthetic `Nat.rec` + `Bool.rec` fuel-countdown Euclidean remainder (mod x 0 = x)
  let natC := CExpr.const natNm []
  let boolC := CExpr.const boolNm []
  match hints.natSubNm, hints.natBleNm with
  | some subNm, some bleNm =>
    match env.envDecl subNm, env.envDecl bleNm, getBoolInd env boolNm with
    | some sd, some bd, some (_, fC, tC) =>
      sd.lps.isEmpty && sd.safe && !sd.isPrim && sd.ty == .pi natC (.pi natC natC) &&
      (match sd.val with | some sv => isNatSubVal env hints natNm natIm zeroNm sv | none => false) &&
      bd.lps.isEmpty && bd.safe && !bd.isPrim && bd.ty == .pi natC (.pi natC boolC) &&
      (match bd.val with
        | some bv => isNatCmpVal env hints natNm boolNm natIm zeroNm succNm fC.nm tC.nm false bv
        | none => false) &&
      match v with
      | .lam d1 (.lam d2 outer) =>
        d1 == natC && d2 == natC &&
        match getAppFnArgs outer with
        | (.const brNm [.succ .zero], [bmot, .bvar 1, loopApp, blePos]) =>
          brNm == boolIm.recNm && bmot == .lam boolC natC &&
          blePos == mkApps (.const bleNm []) [.app (.const succNm []) (.const zeroNm []), .bvar 0] &&
          match loopApp with
          | .app rApp (.bvar 1) =>
            match isNatRecVal natIm rApp with
            | some (.lam dm motRet, .lam _ (.bvar 0),
                .lam _ (.lam _ (.lam _ stepBody)), .app (.const sn []) (.bvar 1)) =>
              dm == natC && motRet == .pi natC natC && sn == succNm &&
              match getAppFnArgs stepBody with
              | (.const br2 [.succ .zero],
                  [bmot2, .bvar 0, .app (.bvar 1) subApp, bleCmp]) =>
                br2 == boolIm.recNm && bmot2 == .lam boolC natC &&
                subApp == mkApps (.const subNm []) [.bvar 0, .bvar 3] &&
                bleCmp == mkApps (.const bleNm []) [.bvar 3, .bvar 0]
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

def isNatDivRecVal (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (zeroNm succNm : Nat) (v : CExpr) : Bool :=
  let synOk := match hints.boolNm with
    | some boolNm =>
      match getBoolInd env boolNm with
      | some (boolIm, _, _) => isNatDivSynVal env hints natNm boolNm natIm boolIm zeroNm succNm v
      | none => false
    | none => false
  synOk ||
  match hints.diteNm, hints.ltLtNm, hints.instLTNatNm, hints.natDecLtNm, hints.natDivGoNm with
  | some diteN, some ltN, some instLT, some decLt, some goN =>
    let natC := CExpr.const natNm []
    let z0 := isZeroLitOrCtor hints natNm zeroNm
    let goOk := match env.envDecl goN with
      | some gd => gd.lps.isEmpty && gd.safe && !gd.isPrim && gd.val.isSome
      | none => false
    goOk &&
    match v with
    | .lam d1 (.lam d2 (.app (.app (.app (.app (.app (.const dn [.succ .zero]) rTy) cond) dec) tBr) fBr)) =>
      d1 == natC && d2 == natC && dn == diteN && rTy == natC &&
      (match getAppFnArgs cond with
        | (.const ln [.zero], [lnTy, lnInst, zArg, .bvar 0]) =>
          ln == ltN && lnTy == natC && lnInst == .const instLT [] && z0 zArg
        | _ => false) &&
      (match dec with
        | .app (.app (.const dl []) zArg2) (.bvar 0) => dl == decLt && z0 zArg2
        | _ => false) &&
      (match tBr with
        | .lam _ tb =>
          match getAppFnArgs tb with
          | (.const gn [], [.bvar 1, .bvar 0, .app (.const sn []) (.bvar 2), .bvar 2, _]) =>
            gn == goN && sn == succNm
          | _ => false
        | _ => false) &&
      (match fBr with
        | .lam _ fb => z0 fb
        | _ => false)
    | _ => false
  | _, _, _, _, _ => false

def isNatModRecVal (env : CIQEnv) (hints : NameHints) (natNm : Nat) (natIm : IndMeta)
    (zeroNm succNm : Nat) (v : CExpr) : Bool :=
  let synOk := match hints.boolNm with
    | some boolNm =>
      match getBoolInd env boolNm with
      | some (boolIm, _, _) => isNatModSynVal env hints natNm boolNm natIm boolIm zeroNm succNm v
      | none => false
    | none => false
  synOk ||
  match hints.iteNm, hints.leLeNm, hints.instLENatNm, hints.natDecLeNm, hints.natModCoreNm with
  | some iteN, some leN, some instLE, some decLe, some modCoreN =>
    let natC := CExpr.const natNm []
    let z0 := isZeroLitOrCtor hints natNm zeroNm
    let coreOk := match env.envDecl modCoreN with
      | some md => md.lps.isEmpty && md.safe && !md.isPrim && md.val.isSome
      | none => false
    coreOk &&
    match v with
    | .lam d1 (.lam d2 body) =>
      d1 == natC && d2 == natC &&
      match getAppFnArgs body with
      | (.const _ [.succ .zero], [_, .bvar 1, .bvar 0, .lam _ zBr, .lam _ (.lam _ (.lam _ (.lam _ sBr)))]) =>
        z0 zBr &&
        match sBr with
        | .app (.app (.app (.app (.app (.const inN [.succ .zero]) rTy) cond) dec) tBr) (.bvar 3) =>
          inN == iteN && rTy == natC &&
          (match getAppFnArgs cond with
            | (.const ln [.zero], [lnTy, lnInst, .bvar 0, .bvar 3]) =>
              ln == leN && lnTy == natC && lnInst == .const instLE []
            | _ => false) &&
          (match dec with
            | .app (.app (.const dl []) (.bvar 0)) (.bvar 3) => dl == decLe
            | _ => false) &&
          tBr == mkApps (.const modCoreN []) [.bvar 3, .bvar 0]
        | _ => false
      | _ => false
    | _ => false
  | _, _, _, _, _ => false

def expectedNatOpTy (op : NatLitOp) (natNm boolNm : Nat) : CExpr :=
  .pi (.const natNm []) (.pi (.const natNm [])
    (.const (if op.isBoolOut then boolNm else natNm) []))

def isValidNatOp (env : CIQEnv) (hints : NameHints) (op : NatLitOp) (opNm : Nat) : Bool :=
  hints.natOpNm op == some opNm &&
  match hints.natNm with
  | none => false
  | some natNm =>
    match getNatInd env natNm, env.envDecl opNm with
    | some (natIm, zC, sC), some d =>
      d.lps.isEmpty && d.safe && !d.isPrim &&
      match d.val with
      | none => false
      | some v =>
        match op with
        | .add => d.ty == expectedNatOpTy .add natNm 0 &&
            isNatAddVal env hints natNm natIm zC.nm sC.nm v
        | .sub => d.ty == expectedNatOpTy .sub natNm 0 &&
            isNatSubVal env hints natNm natIm zC.nm v
        | .mul => d.ty == expectedNatOpTy .mul natNm 0 &&
            isNatMulVal env hints natNm natIm zC.nm sC.nm v
        | .pow => d.ty == expectedNatOpTy .pow natNm 0 &&
            isNatPowVal env hints natNm natIm zC.nm sC.nm v
        | .div => d.ty == expectedNatOpTy .div natNm 0 &&
            isNatDivRecVal env hints natNm natIm zC.nm sC.nm v
        | .mod => d.ty == expectedNatOpTy .mod natNm 0 &&
            isNatModRecVal env hints natNm natIm zC.nm sC.nm v
        | .beq =>
          match hints.boolNm with
          | none => false
          | some boolNm =>
            match getBoolInd env boolNm with
            | some (_, fC, tC) =>
              d.ty == expectedNatOpTy .beq natNm boolNm &&
                isNatCmpVal env hints natNm boolNm natIm zC.nm sC.nm fC.nm tC.nm true v
            | none => false
        | .ble =>
          match hints.boolNm with
          | none => false
          | some boolNm =>
            match getBoolInd env boolNm with
            | some (_, fC, tC) =>
              d.ty == expectedNatOpTy .ble natNm boolNm &&
                isNatCmpVal env hints natNm boolNm natIm zC.nm sC.nm fC.nm tC.nm false v
            | none => false
    | _, _ => false

def isValidStrEqEnv (env : CIQEnv) (hints : NameHints) (ofListNm : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat) :=
  match hints.strNm, hints.listNm, hints.charNm, hints.charOfNatNm, hints.natNm with
  | some strNm, some listNm, some charNm, some charOfNatNm, some natNm =>
    if hints.strOfListNm == some ofListNm &&
        isValidNatInd env natNm && isValidStringInd env strNm &&
        isValidCharInd env charNm && isValidCharOfNat env charOfNatNm charNm natNm &&
        isValidStringOfList env ofListNm strNm listNm charNm then
      match getListInd env listNm with
      | some (_, nilC, consC) => some (strNm, nilC.nm, consC.nm, charNm, charOfNatNm)
      | none => none
    else none
  | _, _, _, _, _ => none

-- Mutual / nested inductive metadata

structure MutFieldRecInfo where
  targetIdx : Nat
  tele : List CExpr
  idxArgs : List CExpr
  deriving DecidableEq, Repr, Inhabited

structure NestedTarget where
  indNm : Nat
  ls : List CLevel
  params : List CExpr
  numParams : Nat
  numIndices : Nat
  indexTys : List CExpr
  ctors : List CtorMeta
  mutRecInfo : List (List (Option MutFieldRecInfo))
  isAux : Bool
  deriving DecidableEq, Repr, Inhabited

structure MutualBlock where
  numParams : Nat
  lps : List Nat
  indLevel : CLevel
  nPrimary : Nat
  elimLvCount : Nat
  elimLvNm : Nat
  recNms : List Nat
  targets : List NestedTarget
  auxRecNms : List (Option Nat) := []
  deriving DecidableEq, Repr, Inhabited

def MutualBlock.recLps (mb : MutualBlock) : List Nat :=
  if mb.elimLvCount = 1 then mb.elimLvNm :: mb.lps else mb.lps

def MutualBlock.elimLevel (mb : MutualBlock) : CLevel :=
  if mb.elimLvCount = 1 then .param mb.elimLvNm else .zero

def MutualBlock.totalCtors (mb : MutualBlock) : Nat :=
  mb.targets.foldl (fun a t => a + t.ctors.length) 0

def findAuxRecIdx (nm : Nat) : Nat → List (Option Nat) → Option Nat
  | _, [] => none
  | k, some r :: rest => if r == nm then some k else findAuxRecIdx nm (k + 1) rest
  | k, none :: rest => findAuxRecIdx nm (k + 1) rest

def MutualBlock.recNmAt (mb : MutualBlock) (tid : Nat) : Option Nat :=
  if tid < mb.nPrimary then mb.recNms[tid]?
  else (mb.auxRecNms[tid - mb.nPrimary]?).join

def MutualBlock.targetIdxOfRecNm (mb : MutualBlock) (recNm : Nat) : Option Nat :=
  match mb.recNms.idxOf? recNm with
  | some ti => some ti
  | none => (findAuxRecIdx recNm 0 mb.auxRecNms).map (mb.nPrimary + ·)

structure CIQ3Env where
  base : CIQEnv
  mutBlocks : Nat → Option MutualBlock
  hints : NameHints

def CIQ3Env.extendBase (env : CIQ3Env) (nm : Nat) (e : DeclEntry) : CIQ3Env :=
  { env with base := env.base.extend nm e }

def CIQ3Env.extendMut (env : CIQ3Env) (nm : Nat) (mb : MutualBlock) : CIQ3Env :=
  { env with mutBlocks := fun k => if k = nm then some mb else env.mutBlocks k }

end LambKernelV2.CertCIQ2
