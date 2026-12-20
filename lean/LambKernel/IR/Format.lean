/-!
Formal specification of the frozen `lamb_lean_ir_v1` binary `.lkir` format.
Matches `crates/lamb-kernel-core/src/ir/mod.rs` byte-for-byte.
-/

namespace LambKernel.IR

/-- Exact 8-byte ASCII magic header `"LKLIR001"`. -/
def irMagicBytes : List UInt8 :=
  [76, 75, 76, 73, 82, 48, 48, 49]

/-- Frozen binary format version. -/
def irVersion : UInt32 := 1

/-- Fixed 64-byte header size. -/
def headerSize : Nat := 64

/-- Maximum decimal digits allowed in `LitNat`. -/
def maxNatLitDigits : Nat := 128

/-- Maximum `u32` value (`2^32 - 1`). -/
def u32MaxNat : Nat := 4294967295

/-- Exclusive `u32` bound (`2^32`). -/
def u32BoundNat : Nat := 4294967296

/-- 64-bit `usize` maximum (`2^64 - 1`). -/
def usizeMaxNat : Nat := 18446744073709551615

def nameStride : Nat := 16
def levelStride : Nat := 12
def u32Stride : Nat := 4
def exprStride : Nat := 24
def indCtorStride : Nat := 8
def indTypeStride : Nat := 16
def mutDefStride : Nat := 32
def declStride : Nat := 32

/-- Index the packed buffer directly. Projecting `bytes.data` in the
executable would allocate a boxed array for every single byte read. -/
def readByte (bytes : ByteArray) (off : Nat) : UInt8 :=
  if h : off < bytes.size then bytes[off] else 0

theorem readByte_eq_getD (bytes : ByteArray) (off : Nat) :
    readByte bytes off = bytes.data.getD off 0 := by
  cases bytes
  rfl

/-- Read an optional byte at `off`. -/
def readByteOpt (bytes : ByteArray) (off : Nat) : Option UInt8 :=
  if off < bytes.size then some (readByte bytes off) else none

/-- Read a little-endian `UInt32` at `off`. -/
def readU32LEUnchecked (bytes : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (readByte bytes off).toNat
  let b1 := (readByte bytes (off + 1)).toNat
  let b2 := (readByte bytes (off + 2)).toNat
  let b3 := (readByte bytes (off + 3)).toNat
  UInt32.ofNat (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)

/-- Bounds-checked little-endian `UInt32` reader. -/
def readU32LE (bytes : ByteArray) (off : Nat) : Option UInt32 :=
  if off + 4 <= bytes.size then
    some (readU32LEUnchecked bytes off)
  else
    none

/-- Assemble a `UInt64` from little-endian `(lo, hi)` `UInt32` words. -/
def u64FromLoHi (lo hi : UInt32) : UInt64 :=
  UInt64.ofNat (lo.toNat + u32BoundNat * hi.toNat)

/-- Bounds-checked little-endian `UInt64` reader. -/
def readU64LE (bytes : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 <= bytes.size then
    let lo := readU32LEUnchecked bytes off
    let hi := readU32LEUnchecked bytes (off + 4)
    some (u64FromLoHi lo hi)
  else
    none

/-- Read the `k`-th little-endian `UInt32` word starting at `base`. -/
@[irreducible]
def readWord (bytes : ByteArray) (base k : Nat) : UInt32 :=
  readU32LEUnchecked bytes (base + k * 4)

/-- Check that `bytes[0..8]` equals `"LKLIR001"`. -/
def hasMagic (bytes : ByteArray) : Bool :=
  bytes.size >= 8 &&
  readByte bytes 0 == 76 && readByte bytes 1 == 75 &&
  readByte bytes 2 == 76 && readByte bytes 3 == 73 &&
  readByte bytes 4 == 82 && readByte bytes 5 == 48 &&
  readByte bytes 6 == 48 && readByte bytes 7 == 49

/-- Parsed 64-byte header of a `lamb_lean_ir_v1` binary file. -/
structure IrHeader where
  version : UInt32
  flags : UInt32
  nStringsBytes : UInt32
  nNames : UInt32
  nLevels : UInt32
  nLevelLists : UInt32
  nNameLists : UInt32
  nExprs : UInt32
  nDecls : UInt32
  nIndTypes : UInt32
  nIndCtors : UInt32
  nMutDefs : UInt32
  deriving Repr, DecidableEq

namespace IrHeader

def stringsOff (_h : IrHeader) : Nat := headerSize

def namesOff (h : IrHeader) : Nat :=
  h.stringsOff + h.nStringsBytes.toNat

def levelsOff (h : IrHeader) : Nat :=
  h.namesOff + h.nNames.toNat * nameStride

def levelListsOff (h : IrHeader) : Nat :=
  h.levelsOff + h.nLevels.toNat * levelStride

def nameListsOff (h : IrHeader) : Nat :=
  h.levelListsOff + h.nLevelLists.toNat * u32Stride

def exprsOff (h : IrHeader) : Nat :=
  h.nameListsOff + h.nNameLists.toNat * u32Stride

def indCtorsOff (h : IrHeader) : Nat :=
  h.exprsOff + h.nExprs.toNat * exprStride

def indTypesOff (h : IrHeader) : Nat :=
  h.indCtorsOff + h.nIndCtors.toNat * indCtorStride

def mutDefsOff (h : IrHeader) : Nat :=
  h.indTypesOff + h.nIndTypes.toNat * indTypeStride

def declsOff (h : IrHeader) : Nat :=
  h.mutDefsOff + h.nMutDefs.toNat * mutDefStride

/-- Exact expected total byte length of the `.lkir` file. -/
def totalBytes (h : IrHeader) : Nat :=
  h.declsOff + h.nDecls.toNat * declStride

end IrHeader

/-- Structural validation errors mirroring `IrError` in `ir/mod.rs`. -/
inductive IrError where
  | truncated (expected actual : Nat)
  | trailingBytes (expected actual : Nat)
  | badMagic
  | unsupportedVersion (v : UInt32)
  | nonZeroHeaderField (field : String) (value : UInt32)
  | emptyTable (tbl : String)
  | sizeOverflow
  | invalidTag (sectionName : String) (idx tag : UInt32)
  | nonZeroPadding (sectionName : String) (idx : UInt32)
  | invalidAnon (idx : UInt32)
  | invalidZeroLevel (idx : UInt32)
  | nonBackwardEdge (sectionName : String) (idx child : UInt32)
  | indexOutOfRange (sectionName : String) (idx : UInt32)
      (target : String) (value limit : UInt32)
  | anonymousNameForbidden (sectionName : String) (idx : UInt32)
  | sliceOutOfRange (sectionName : String) (idx : UInt32)
      (target : String) (start len limit : UInt32)
  | emptyRangeForbidden (sectionName : String) (idx : UInt32)
  | invalidUtf8 (sectionName : String) (idx : UInt32)
  | emptyNameSegment (idx : UInt32)
  | natLitOverflow (idx len : UInt32)
  | invalidNatLit (idx : UInt32)
  | bvarOverflow (idx : UInt32)
  | invalidEnumValue (sectionName : String) (idx : UInt32)
      (field : String) (value : UInt32)
  | danglingBvar (sectionName : String) (idx exprIdx lbr : UInt32)
  | duplicateDeclName (idx : UInt32)
  deriving Repr, DecidableEq

/-- Lean 4 binder info enum matching `BinderInfo` in `ir/mod.rs`. -/
inductive IrBinderInfo where
  | default
  | implicit
  | strictImplicit
  | instImplicit
  deriving Repr, DecidableEq

def IrBinderInfo.fromU32 (v : UInt32) : Option IrBinderInfo :=
  match v.toNat with
  | 0 => some .default
  | 1 => some .implicit
  | 2 => some .strictImplicit
  | 3 => some .instImplicit
  | _ => none

def IrBinderInfo.toU32 : IrBinderInfo -> UInt32
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

/-- Lean 4 reducibility hints matching `RedHints` in `ir/mod.rs`. -/
inductive IrRedHints where
  | opaqueHint
  | abbrevHint
  | regular (height : UInt32)
  deriving Repr, DecidableEq

def IrRedHints.fromParts (kind height : UInt32) : Option IrRedHints :=
  match kind.toNat with
  | 0 => if height == 0 then some .opaqueHint else none
  | 1 => if height == 0 then some .abbrevHint else none
  | 2 => some (.regular height)
  | _ => none

/-- Lean 4 declaration safety matching `DeclSafety` in `ir/mod.rs`. -/
inductive IrDeclSafety where
  | safe
  | unsafeDecl
  | partialDecl
  deriving Repr, DecidableEq

def IrDeclSafety.fromU32 (v : UInt32) : Option IrDeclSafety :=
  match v.toNat with
  | 0 => some .safe
  | 1 => some .unsafeDecl
  | 2 => some .partialDecl
  | _ => none

/-- Pure RFC 3629 UTF-8 continuation byte check (`0x80..=0xBF`). -/
def isUtf8Cont (b : Nat) : Bool :=
  128 <= b && b <= 191

/-- Decode a 2-byte UTF-8 sequence starting at `pos`. -/
def utf8Step2 (bytes : ByteArray) (pos endPos b0 : Nat) :
    Option (Prod Char Nat) :=
  if pos + 2 <= endPos then
    let b1 := (readByte bytes (pos + 1)).toNat
    if isUtf8Cont b1 then
      let cp := 64 * (b0 - 192) + (b1 - 128)
      some (Char.ofNat cp, pos + 2)
    else none
  else none

/-- Check valid second byte for a 3-byte UTF-8 lead `b0`. -/
def validUtf8Lead3 (b0 b1 : Nat) : Bool :=
  if b0 == 224 then 160 <= b1 && b1 <= 191
  else if b0 == 237 then 128 <= b1 && b1 <= 159
  else isUtf8Cont b1

/-- Decode a 3-byte UTF-8 sequence starting at `pos`. -/
def utf8Step3 (bytes : ByteArray) (pos endPos b0 : Nat) :
    Option (Prod Char Nat) :=
  if pos + 3 <= endPos then
    let b1 := (readByte bytes (pos + 1)).toNat
    let b2 := (readByte bytes (pos + 2)).toNat
    if validUtf8Lead3 b0 b1 && isUtf8Cont b2 then
      let cp := 4096 * (b0 - 224) + 64 * (b1 - 128) + (b2 - 128)
      some (Char.ofNat cp, pos + 3)
    else none
  else none

/-- Check valid second byte for a 4-byte UTF-8 lead `b0`. -/
def validUtf8Lead4 (b0 b1 : Nat) : Bool :=
  if b0 == 240 then 144 <= b1 && b1 <= 191
  else if b0 == 244 then 128 <= b1 && b1 <= 143
  else isUtf8Cont b1

/-- Decode a 4-byte UTF-8 sequence starting at `pos`. -/
def utf8Step4 (bytes : ByteArray) (pos endPos b0 : Nat) :
    Option (Prod Char Nat) :=
  if pos + 4 <= endPos then
    let b1 := (readByte bytes (pos + 1)).toNat
    let b2 := (readByte bytes (pos + 2)).toNat
    let b3 := (readByte bytes (pos + 3)).toNat
    if validUtf8Lead4 b0 b1 && isUtf8Cont b2 && isUtf8Cont b3 then
      let cp :=
        262144 * (b0 - 240) + 4096 * (b1 - 128) +
        64 * (b2 - 128) + (b3 - 128)
      some (Char.ofNat cp, pos + 4)
    else none
  else none

/-- Single RFC 3629 UTF-8 step advancing `pos < endPos`. -/
def utf8Step (bytes : ByteArray) (pos endPos : Nat) :
    Option (Prod Char Nat) :=
  let b0 := (readByte bytes pos).toNat
  if b0 <= 127 then some (Char.ofNat b0, pos + 1)
  else if 194 <= b0 && b0 <= 223 then utf8Step2 bytes pos endPos b0
  else if 224 <= b0 && b0 <= 239 then utf8Step3 bytes pos endPos b0
  else if 240 <= b0 && b0 <= 244 then utf8Step4 bytes pos endPos b0
  else none

/-- Structural UTF-8 decoder loop over `bytes[pos..endPos]`. -/
def decodeUtf8Loop (bytes : ByteArray) (endPos : Nat) :
    Nat -> Nat -> List Char -> Option (List Char)
  | 0, pos, acc => if pos == endPos then some acc.reverse else none
  | fuel + 1, pos, acc =>
    if pos >= endPos then
      if pos == endPos then some acc.reverse else none
    else
      match utf8Step bytes pos endPos with
      | none => none
      | some (ch, nextPos) =>
        decodeUtf8Loop bytes endPos fuel nextPos (ch :: acc)

/-- Decode `bytes[start..start+len]` as RFC 3629 UTF-8. -/
def decodeUtf8Slice (bytes : ByteArray) (start len : Nat) :
    Option String :=
  if start + len <= bytes.size then
    match decodeUtf8Loop bytes (start + len) len start [] with
    | some chars => some (String.ofList chars)
    | none => none
  else
    none

/-- Boolean UTF-8 validity check on `bytes[start..start+len]`. -/
def isValidUtf8Slice (bytes : ByteArray) (start len : Nat) : Bool :=
  (decodeUtf8Slice bytes start len).isSome

/-- Check whether byte `b` is an ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigit (b : UInt8) : Bool :=
  48 <= b.toNat && b.toNat <= 57

/-- Check that all `rem` bytes starting at `pos` are ASCII digits. -/
def allAsciiDigits (bytes : ByteArray) : Nat -> Nat -> Bool
  | 0, _ => true
  | rem + 1, pos =>
    isAsciiDigit (readByte bytes pos) &&
    allAsciiDigits bytes rem (pos + 1)

/-- Validate canonical base-10 nat literal bytes (`"0"` or `[1-9][0-9]*`). -/
def validateNatLitSlice (bytes : ByteArray) (start len : Nat)
    (exprIdx : UInt32) : Except IrError Unit :=
  if len == 0 then
    .error (.invalidNatLit exprIdx)
  else if len > maxNatLitDigits then
    .error (.natLitOverflow exprIdx (UInt32.ofNat len))
  else if len > 1 && readByte bytes start == 48 then
    .error (.invalidNatLit exprIdx)
  else if !allAsciiDigits bytes len start then
    .error (.invalidNatLit exprIdx)
  else
    .ok ()

/-- Decoded `Name` table entry. -/
inductive RawName where
  | anon
  | str (parent : UInt32) (seg : String)
  | num (parent : UInt32) (val : UInt64)
  deriving Repr, DecidableEq

/-- Decoded `Level` table entry. -/
inductive RawLevel where
  | zero
  | succ (a : UInt32)
  | max (a b : UInt32)
  | imax (a b : UInt32)
  | param (nameIdx : UInt32)
  deriving Repr, DecidableEq

/-- Decoded `Expr` table entry. -/
inductive RawExpr where
  | bvar (idx : UInt32)
  | sort (lvl : UInt32)
  | const (name levelsStart levelsLen : UInt32)
  | app (fnExpr argExpr : UInt32)
  | lam (name : UInt32) (bi : IrBinderInfo) (ty body : UInt32)
  | forallE (name : UInt32) (bi : IrBinderInfo) (ty body : UInt32)
  | letE (name : UInt32) (nonDep : Bool) (ty val body : UInt32)
  | litNat (digits : String)
  | litStr (val : String)
  | proj (typeName fieldIdx structExpr : UInt32)
  deriving Repr, DecidableEq

/-- Decoded inductive constructor record. -/
structure RawIndCtor where
  name : UInt32
  ty : UInt32
  deriving Repr, DecidableEq

/-- Decoded inductive type record. -/
structure RawIndType where
  name : UInt32
  ty : UInt32
  ctorStart : UInt32
  ctorLen : UInt32
  deriving Repr, DecidableEq

/-- Decoded mutual definition item record. -/
structure RawMutDefItem where
  name : UInt32
  lparamsStart : UInt32
  lparamsLen : UInt32
  ty : UInt32
  val : UInt32
  hints : IrRedHints
  safety : IrDeclSafety
  deriving Repr, DecidableEq

/-- Decoded top-level declaration record. -/
inductive RawDecl where
  | axiomDecl (name lparamsStart lparamsLen ty : UInt32) (isUnsafe : Bool)
  | defDecl (name lparamsStart lparamsLen ty val : UInt32)
      (hints : IrRedHints) (safety : IrDeclSafety)
  | thmDecl (name lparamsStart lparamsLen ty val : UInt32)
  | opaqueDecl (name lparamsStart lparamsLen ty val : UInt32) (isUnsafe : Bool)
  | quotDecl
  | inductDecl (lparamsStart lparamsLen numParams indTypeStart indTypeLen : UInt32)
      (isUnsafe : Bool)
  | mutualDefDecl (mutDefStart mutDefLen : UInt32)
  deriving Repr, DecidableEq

/-- Complete decoded `lamb_lean_ir_v1` environment tables. -/
structure RawEnv where
  header : IrHeader
  names : Array RawName
  levels : Array RawLevel
  levelLists : Array UInt32
  nameLists : Array UInt32
  exprs : Array RawExpr
  lbrs : Array UInt32
  indCtors : Array RawIndCtor
  indTypes : Array RawIndType
  mutDefs : Array RawMutDefItem
  decls : Array RawDecl
  deriving Repr, DecidableEq

/-- Theorem: `decodeUtf8Slice` succeeds iff `isValidUtf8Slice` is true. -/
theorem decodeUtf8Slice_isSome_iff (bytes : ByteArray) (start len : Nat) :
    (decodeUtf8Slice bytes start len).isSome = true <->
    isValidUtf8Slice bytes start len = true := by
  rfl

/-- Theorem: `IrHeader.totalBytes` is always at least `headerSize`. -/
theorem totalBytes_ge_headerSize (h : IrHeader) :
    headerSize <= h.totalBytes := by
  unfold IrHeader.totalBytes IrHeader.declsOff IrHeader.mutDefsOff
    IrHeader.indTypesOff IrHeader.indCtorsOff IrHeader.exprsOff
    IrHeader.nameListsOff IrHeader.levelListsOff IrHeader.levelsOff
    IrHeader.namesOff IrHeader.stringsOff
  omega

end LambKernel.IR
