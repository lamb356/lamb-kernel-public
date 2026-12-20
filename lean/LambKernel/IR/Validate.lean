import LambKernel.IR.Format

/-!
Exact computable mirror of `IrView::validate` (`crates/lamb-kernel-core/src/ir/mod.rs`)
plus structural soundness theorems (`validate_header_ok`, `validate_names_acyclic`,
`validate_levels_acyclic`, `validate_exprs_acyclic`, `validate_decls_closed`,
`validate_unique_names`).
-/

namespace LambKernel.IR

/-- Generic structural index-range checker. -/
def checkRange (f : Nat -> Except IrError Unit) :
    Nat -> Nat -> Except IrError Unit
  | 0, _ => .ok ()
  | rem + 1, idx =>
    match f idx with
    | .error e => .error e
    | .ok () => checkRange f rem (idx + 1)

/-- Build `IrHeader` from bytes assuming `bytes.size >= headerSize`. -/
def readHeaderRaw (bytes : ByteArray) : IrHeader :=
  { version := readWord bytes 0 2
    flags := readWord bytes 0 3
    nStringsBytes := readWord bytes 0 4
    nNames := readWord bytes 0 5
    nLevels := readWord bytes 0 6
    nLevelLists := readWord bytes 0 7
    nNameLists := readWord bytes 0 8
    nExprs := readWord bytes 0 9
    nDecls := readWord bytes 0 10
    nIndTypes := readWord bytes 0 11
    nIndCtors := readWord bytes 0 12
    nMutDefs := readWord bytes 0 13 }

/-- Validate header fields after magic/version/flags checks. -/
def checkHeaderFields (bytes : ByteArray) (hdr : IrHeader) :
    Except IrError IrHeader :=
  let r0 := readWord bytes 0 14
  let r1 := readWord bytes 0 15
  if r0 != 0 then .error (.nonZeroHeaderField "reserved0" r0)
  else if r1 != 0 then .error (.nonZeroHeaderField "reserved1" r1)
  else if hdr.nNames == 0 then .error (.emptyTable "names")
  else if hdr.nLevels == 0 then .error (.emptyTable "levels")
  else if hdr.totalBytes > usizeMaxNat then .error .sizeOverflow
  else .ok hdr

/-- Parse and validate only the 64-byte `.lkir` header. -/
def parseHeader (bytes : ByteArray) : Except IrError IrHeader :=
  if bytes.size < headerSize then
    .error (.truncated headerSize bytes.size)
  else if !hasMagic bytes then
    .error .badMagic
  else
    let hdr := readHeaderRaw bytes
    if hdr.version != irVersion then
      .error (.unsupportedVersion hdr.version)
    else if hdr.flags != 0 then
      .error (.nonZeroHeaderField "flags" hdr.flags)
    else
      checkHeaderFields bytes hdr

/-- Verify exact file byte length matches `hdr.totalBytes`. -/
def checkExactFileSize (bytes : ByteArray) (hdr : IrHeader) :
    Except IrError Unit :=
  let expected := hdr.totalBytes
  if bytes.size < expected then
    .error (.truncated expected bytes.size)
  else if bytes.size > expected then
    .error (.trailingBytes expected bytes.size)
  else
    .ok ()

/-- Verify `val < nNames` and `val != 0`. -/
def checkNonZeroName (val nNames : UInt32) (sec : String) (idx : UInt32) :
    Except IrError Unit :=
  if val.toNat >= nNames.toNat then
    .error (.indexOutOfRange sec idx "names" val nNames)
  else if val == 0 then
    .error (.anonymousNameForbidden sec idx)
  else
    .ok ()

/-- Verify `start + len <= limit` without `u32` overflow. -/
def checkSliceRange (start len limit : UInt32) (sec : String)
    (idx : UInt32) (target : String) : Except IrError Unit :=
  let sum := start.toNat + len.toNat
  if sum < u32BoundNat && sum <= limit.toNat then
    .ok ()
  else
    .error (.sliceOutOfRange sec idx target start len limit)

/-- Verify `exprIdx < nExprs` and `lbrs[exprIdx] == 0`. -/
def checkClosedExpr (exprIdx nExprs : UInt32) (lbrs : Array UInt32)
    (sec : String) (idx : UInt32) : Except IrError Unit :=
  if exprIdx.toNat >= nExprs.toNat then
    .error (.indexOutOfRange sec idx "exprs" exprIdx nExprs)
  else
    let lbr := lbrs.getD exprIdx.toNat 0
    if lbr != 0 then
      .error (.danglingBvar sec idx exprIdx lbr)
    else
      .ok ()

/-- Validate string slice in `strings` table for UTF-8. -/
def checkUtf8StrSlice (bytes : ByteArray) (hdr : IrHeader)
    (start len : UInt32) (sec : String) (idx : UInt32) :
    Except IrError Unit :=
  match checkSliceRange start len hdr.nStringsBytes sec idx "strings" with
  | .error e => .error e
  | .ok () =>
    if isValidUtf8Slice bytes (hdr.stringsOff + start.toNat) len.toNat then
      .ok ()
    else
      .error (.invalidUtf8 sec idx)

/-- Validate a non-zero `Name` entry (`idx > 0`). -/
def validateNameNonZero (bytes : ByteArray) (hdr : IrHeader) (idx : Nat)
    (tag a b c : UInt32) : Except IrError Unit :=
  let id32 := UInt32.ofNat idx
  match tag.toNat with
  | 0 => .error (.invalidAnon id32)
  | 1 =>
    if a.toNat >= idx then .error (.nonBackwardEdge "names" id32 a)
    else if c == 0 then .error (.emptyNameSegment id32)
    else checkUtf8StrSlice bytes hdr b c "names" id32
  | 2 =>
    if a.toNat >= idx then .error (.nonBackwardEdge "names" id32 a)
    else .ok ()
  | _ => .error (.invalidTag "names" id32 tag)

/-- Validate `names[idx]`. -/
def validateNameEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) :
    Except IrError Unit :=
  let base := hdr.namesOff + idx * nameStride
  let tag := readWord bytes base 0
  let a := readWord bytes base 1
  let b := readWord bytes base 2
  let c := readWord bytes base 3
  if idx == 0 then
    if tag != 0 then .error (.invalidAnon 0)
    else if a != 0 || b != 0 || c != 0 then
      .error (.nonZeroPadding "names" 0)
    else .ok ()
  else
    validateNameNonZero bytes hdr idx tag a b c

/-- Validate a non-zero `Level` entry (`idx > 0`). -/
def validateLevelNonZero (hdr : IrHeader) (idx : Nat)
    (tag a b : UInt32) : Except IrError Unit :=
  let id32 := UInt32.ofNat idx
  match tag.toNat with
  | 0 => .error (.invalidZeroLevel id32)
  | 1 =>
    if a.toNat >= idx then .error (.nonBackwardEdge "levels" id32 a)
    else if b != 0 then .error (.nonZeroPadding "levels" id32)
    else .ok ()
  | 2 | 3 =>
    if a.toNat >= idx then .error (.nonBackwardEdge "levels" id32 a)
    else if b.toNat >= idx then .error (.nonBackwardEdge "levels" id32 b)
    else .ok ()
  | 4 =>
    match checkNonZeroName a hdr.nNames "levels" id32 with
    | .error e => .error e
    | .ok () =>
      if b != 0 then .error (.nonZeroPadding "levels" id32) else .ok ()
  | _ => .error (.invalidTag "levels" id32 tag)

/-- Validate `levels[idx]`. -/
def validateLevelEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) :
    Except IrError Unit :=
  let base := hdr.levelsOff + idx * levelStride
  let tag := readWord bytes base 0
  let a := readWord bytes base 1
  let b := readWord bytes base 2
  if idx == 0 then
    if tag != 0 then .error (.invalidZeroLevel 0)
    else if a != 0 || b != 0 then .error (.nonZeroPadding "levels" 0)
    else .ok ()
  else
    validateLevelNonZero hdr idx tag a b

/-- Validate `level_lists[idx]`. -/
def validateLevelListEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) :
    Except IrError Unit :=
  let v := readWord bytes (hdr.levelListsOff + idx * u32Stride) 0
  if v.toNat >= hdr.nLevels.toNat then
    .error (.indexOutOfRange "level_lists" (UInt32.ofNat idx) "levels" v hdr.nLevels)
  else .ok ()

/-- Validate `name_lists[idx]`. -/
def validateNameListEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) :
    Except IrError Unit :=
  let v := readWord bytes (hdr.nameListsOff + idx * u32Stride) 0
  checkNonZeroName v hdr.nNames "name_lists" (UInt32.ofNat idx)

def maxU32 (a b : UInt32) : UInt32 :=
  if a.toNat >= b.toNat then a else b

def satSub1U32 (a : UInt32) : UInt32 :=
  if a == 0 then 0 else UInt32.ofNat (a.toNat - 1)

/-- Validate `Expr` tags `0` (bvar) and `1` (sort). -/
def validateExprBVarSort (hdr : IrHeader) (id32 tag flags a b c d : UInt32) :
    Except IrError UInt32 :=
  if flags != 0 || b != 0 || c != 0 || d != 0 then
    .error (.nonZeroPadding "exprs" id32)
  else if tag == 0 then
    if a.toNat == u32MaxNat then .error (.bvarOverflow id32)
    else .ok (UInt32.ofNat (a.toNat + 1))
  else
    if a.toNat >= hdr.nLevels.toNat then
      .error (.indexOutOfRange "exprs" id32 "levels" a hdr.nLevels)
    else .ok 0

/-- Validate `Expr` tags `2` (const) and `3` (app). -/
def validateExprConstApp (hdr : IrHeader) (lbrs : Array UInt32) (idx : Nat)
    (tag flags a b c d : UInt32) : Except IrError UInt32 :=
  let id32 := UInt32.ofNat idx
  if tag == 2 then
    if flags != 0 || d != 0 then .error (.nonZeroPadding "exprs" id32)
    else match checkNonZeroName a hdr.nNames "exprs" id32 with
    | .error e => .error e
    | .ok () =>
      match checkSliceRange b c hdr.nLevelLists "exprs" id32 "level_lists" with
      | .error e => .error e
      | .ok () => .ok 0
  else
    if flags != 0 || c != 0 || d != 0 then .error (.nonZeroPadding "exprs" id32)
    else if a.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 a)
    else if b.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 b)
    else .ok (maxU32 (lbrs.getD a.toNat 0) (lbrs.getD b.toNat 0))

/-- Validate `Expr` tags `4` (lam) and `5` (forall). -/
def validateExprLamForall (hdr : IrHeader) (lbrs : Array UInt32) (idx : Nat)
    (flags a b c d : UInt32) : Except IrError UInt32 :=
  let id32 := UInt32.ofNat idx
  if flags.toNat > 3 then
    .error (.invalidEnumValue "exprs" id32 "binder_info" flags)
  else if d != 0 then .error (.nonZeroPadding "exprs" id32)
  else if a.toNat >= hdr.nNames.toNat then
    .error (.indexOutOfRange "exprs" id32 "names" a hdr.nNames)
  else if b.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 b)
  else if c.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 c)
  else
    let lb := lbrs.getD b.toNat 0
    let lc := lbrs.getD c.toNat 0
    .ok (maxU32 lb (satSub1U32 lc))

/-- Validate `Expr` tag `6` (let). -/
def validateExprLet (hdr : IrHeader) (lbrs : Array UInt32) (idx : Nat)
    (flags a b c d : UInt32) : Except IrError UInt32 :=
  let id32 := UInt32.ofNat idx
  if flags.toNat > 1 then
    .error (.invalidEnumValue "exprs" id32 "non_dep" flags)
  else if a.toNat >= hdr.nNames.toNat then
    .error (.indexOutOfRange "exprs" id32 "names" a hdr.nNames)
  else if b.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 b)
  else if c.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 c)
  else if d.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 d)
  else
    let lb := lbrs.getD b.toNat 0
    let lc := lbrs.getD c.toNat 0
    let ld := lbrs.getD d.toNat 0
    .ok (maxU32 (maxU32 lb lc) (satSub1U32 ld))

/-- Validate `Expr` tag `7` (lit_nat). -/
def validateExprNatLit (bytes : ByteArray) (hdr : IrHeader) (id32 flags a b c d : UInt32) :
    Except IrError UInt32 :=
  if flags != 0 || c != 0 || d != 0 then .error (.nonZeroPadding "exprs" id32)
  else match checkSliceRange a b hdr.nStringsBytes "exprs" id32 "strings" with
  | .error e => .error e
  | .ok () => match validateNatLitSlice bytes (hdr.stringsOff + a.toNat) b.toNat id32 with
    | .error e => .error e
    | .ok () => .ok 0

/-- Validate `Expr` tag `8` (lit_str). -/
def validateExprStrLit (bytes : ByteArray) (hdr : IrHeader) (id32 flags a b c d : UInt32) :
    Except IrError UInt32 :=
  if flags != 0 || c != 0 || d != 0 then .error (.nonZeroPadding "exprs" id32)
  else match checkUtf8StrSlice bytes hdr a b "exprs" id32 with
  | .error e => .error e
  | .ok () => .ok 0

/-- Validate `Expr` tags `7` (lit_nat), `8` (lit_str), `9` (proj). -/
def validateExprLitProj (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) (idx : Nat) (tag flags a b c d : UInt32) :
    Except IrError UInt32 :=
  let id32 := UInt32.ofNat idx
  if tag == 7 then validateExprNatLit bytes hdr id32 flags a b c d
  else if tag == 8 then validateExprStrLit bytes hdr id32 flags a b c d
  else
    if flags != 0 || d != 0 then .error (.nonZeroPadding "exprs" id32)
    else match checkNonZeroName a hdr.nNames "exprs" id32 with
    | .error e => .error e
    | .ok () =>
      if c.toNat >= idx then .error (.nonBackwardEdge "exprs" id32 c)
      else .ok (lbrs.getD c.toNat 0)

/-- Validate `exprs[idx]` and return its exact `loose_bvar_range`. -/
def validateExprEntry (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) (idx : Nat) : Except IrError UInt32 :=
  let base := hdr.exprsOff + idx * exprStride
  let tag := readWord bytes base 0
  let flags := readWord bytes base 1
  let a := readWord bytes base 2
  let b := readWord bytes base 3
  let c := readWord bytes base 4
  let d := readWord bytes base 5
  match tag.toNat with
  | 0 | 1 => validateExprBVarSort hdr (UInt32.ofNat idx) tag flags a b c d
  | 2 | 3 => validateExprConstApp hdr lbrs idx tag flags a b c d
  | 4 | 5 => validateExprLamForall hdr lbrs idx flags a b c d
  | 6 => validateExprLet hdr lbrs idx flags a b c d
  | 7 | 8 | 9 => validateExprLitProj bytes hdr lbrs idx tag flags a b c d
  | _ => .error (.invalidTag "exprs" (UInt32.ofNat idx) tag)

/-- Generic bottom-up accumulation loop. -/
def foldPushLoop (step : Array UInt32 -> Nat -> Except IrError UInt32) :
    Nat -> Nat -> Array UInt32 -> Except IrError (Array UInt32)
  | 0, _, lbrs => .ok lbrs
  | rem + 1, idx, lbrs =>
    match step lbrs idx with
    | .error e => .error e
    | .ok lbr => foldPushLoop step rem (idx + 1) (lbrs.push lbr)

/-- Bottom-up validation of `exprs`, accumulating `lbrs`. -/
def validateExprsLoop (bytes : ByteArray) (hdr : IrHeader)
    (rem idx : Nat) (lbrs : Array UInt32) : Except IrError (Array UInt32) :=
  foldPushLoop (validateExprEntry bytes hdr) rem idx lbrs

/-- Validate `ind_ctors[idx]`. -/
def validateIndCtorEntry (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) (idx : Nat) : Except IrError Unit :=
  let base := hdr.indCtorsOff + idx * indCtorStride
  let name := readWord bytes base 0
  let ty := readWord bytes base 1
  let id32 := UInt32.ofNat idx
  match checkNonZeroName name hdr.nNames "ind_ctors" id32 with
  | .error e => .error e
  | .ok () => checkClosedExpr ty hdr.nExprs lbrs "ind_ctors" id32

/-- Validate `ind_types[idx]`. -/
def validateIndTypeEntry (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) (idx : Nat) : Except IrError Unit :=
  let base := hdr.indTypesOff + idx * indTypeStride
  let name := readWord bytes base 0
  let ty := readWord bytes base 1
  let ctorStart := readWord bytes base 2
  let ctorLen := readWord bytes base 3
  let id32 := UInt32.ofNat idx
  match checkNonZeroName name hdr.nNames "ind_types" id32 with
  | .error e => .error e
  | .ok () =>
    match checkClosedExpr ty hdr.nExprs lbrs "ind_types" id32 with
    | .error e => .error e
    | .ok () =>
      checkSliceRange ctorStart ctorLen hdr.nIndCtors "ind_types" id32 "ind_ctors"

/-- Validate hint and safety enum words in `mut_defs[idx]`. -/
def validateMutDefEnums (id32 hintKind hintHeight safety : UInt32) :
    Except IrError Unit :=
  if hintKind.toNat > 2 then
    .error (.invalidEnumValue "mut_defs" id32 "hint_kind" hintKind)
  else if hintKind != 2 && hintHeight != 0 then
    .error (.nonZeroPadding "mut_defs" id32)
  else if safety.toNat > 2 then
    .error (.invalidEnumValue "mut_defs" id32 "safety" safety)
  else .ok ()

/-- Validate `mut_defs[idx]`. -/
def validateMutDefEntry (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) (idx : Nat) : Except IrError Unit :=
  let base := hdr.mutDefsOff + idx * mutDefStride
  let id32 := UInt32.ofNat idx
  match checkNonZeroName (readWord bytes base 0) hdr.nNames "mut_defs" id32 with
  | .error e => .error e
  | .ok () =>
    match checkSliceRange (readWord bytes base 1) (readWord bytes base 2)
        hdr.nNameLists "mut_defs" id32 "name_lists" with
    | .error e => .error e
    | .ok () =>
      match checkClosedExpr (readWord bytes base 3) hdr.nExprs lbrs "mut_defs" id32 with
      | .error e => .error e
      | .ok () =>
        match checkClosedExpr (readWord bytes base 4) hdr.nExprs lbrs "mut_defs" id32 with
        | .error e => .error e
        | .ok () =>
          validateMutDefEnums id32 (readWord bytes base 5)
            (readWord bytes base 6) (readWord bytes base 7)

/-- Validate common `(name, lparams, ty, val)` fields of `def`/`thm`/`opaque`. -/
def validateNamedTyVal (hdr : IrHeader) (lbrs : Array UInt32)
    (id32 a b c d e : UInt32) : Except IrError Unit :=
  match checkNonZeroName a hdr.nNames "decls" id32 with
  | .error err => .error err
  | .ok () =>
    match checkSliceRange b c hdr.nNameLists "decls" id32 "name_lists" with
    | .error err => .error err
    | .ok () =>
      match checkClosedExpr d hdr.nExprs lbrs "decls" id32 with
      | .error err => .error err
      | .ok () => checkClosedExpr e hdr.nExprs lbrs "decls" id32

/-- Validate `Decl` tag `0` (axiom) and tag `1` (def). -/
def validateDeclAxiomDef (hdr : IrHeader) (lbrs : Array UInt32)
    (id32 tag flags a b c d e f : UInt32) : Except IrError Unit :=
  if tag == 0 then
    if flags.toNat > 1 then .error (.invalidEnumValue "decls" id32 "is_unsafe" flags)
    else if e != 0 || f != 0 then .error (.nonZeroPadding "decls" id32)
    else match checkNonZeroName a hdr.nNames "decls" id32 with
    | .error err => .error err
    | .ok () =>
      match checkSliceRange b c hdr.nNameLists "decls" id32 "name_lists" with
      | .error err => .error err
      | .ok () => checkClosedExpr d hdr.nExprs lbrs "decls" id32
  else
    let upper := flags.toNat / 65536
    let safety := flags.toNat % 256
    let hintKind := (flags.toNat / 256) % 256
    if upper != 0 then .error (.nonZeroPadding "decls" id32)
    else if safety > 2 then
      .error (.invalidEnumValue "decls" id32 "safety" (UInt32.ofNat safety))
    else if hintKind > 2 then
      .error (.invalidEnumValue "decls" id32 "hint_kind" (UInt32.ofNat hintKind))
    else if hintKind != 2 && f != 0 then .error (.nonZeroPadding "decls" id32)
    else validateNamedTyVal hdr lbrs id32 a b c d e

/-- Validate `Decl` tags `2` (thm), `3` (opaque), `4` (quot). -/
def validateDeclThmOpaqueQuot (hdr : IrHeader) (lbrs : Array UInt32)
    (id32 tag flags a b c d e f : UInt32) : Except IrError Unit :=
  if tag == 2 then
    if flags != 0 || f != 0 then .error (.nonZeroPadding "decls" id32)
    else validateNamedTyVal hdr lbrs id32 a b c d e
  else if tag == 3 then
    if flags.toNat > 1 then .error (.invalidEnumValue "decls" id32 "is_unsafe" flags)
    else if f != 0 then .error (.nonZeroPadding "decls" id32)
    else validateNamedTyVal hdr lbrs id32 a b c d e
  else
    if flags != 0 || a != 0 || b != 0 || c != 0 || d != 0 || e != 0 || f != 0 then
      .error (.nonZeroPadding "decls" id32)
    else .ok ()

/-- Validate `Decl` tags `5` (induct) and `6` (mutual_def). -/
def validateDeclIndMut (hdr : IrHeader)
    (id32 tag flags a b c d e f : UInt32) : Except IrError Unit :=
  if tag == 5 then
    if flags.toNat > 1 then .error (.invalidEnumValue "decls" id32 "is_unsafe" flags)
    else if f != 0 then .error (.nonZeroPadding "decls" id32)
    else match checkSliceRange a b hdr.nNameLists "decls" id32 "name_lists" with
    | .error err => .error err
    | .ok () =>
      if e == 0 then .error (.emptyRangeForbidden "decls" id32)
      else checkSliceRange d e hdr.nIndTypes "decls" id32 "ind_types"
  else
    if flags != 0 || c != 0 || d != 0 || e != 0 || f != 0 then
      .error (.nonZeroPadding "decls" id32)
    else if b == 0 then .error (.emptyRangeForbidden "decls" id32)
    else checkSliceRange a b hdr.nMutDefs "decls" id32 "mut_defs"

/-- Validate `decls[idx]`. -/
def validateDeclEntry (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) (idx : Nat) : Except IrError Unit :=
  let base := hdr.declsOff + idx * declStride
  let tag := readWord bytes base 0
  let flags := readWord bytes base 1
  let a := readWord bytes base 2
  let b := readWord bytes base 3
  let c := readWord bytes base 4
  let d := readWord bytes base 5
  let e := readWord bytes base 6
  let f := readWord bytes base 7
  let id32 := UInt32.ofNat idx
  match tag.toNat with
  | 0 | 1 => validateDeclAxiomDef hdr lbrs id32 tag flags a b c d e f
  | 2 | 3 | 4 => validateDeclThmOpaqueQuot hdr lbrs id32 tag flags a b c d e f
  | 5 | 6 => validateDeclIndMut hdr id32 tag flags a b c d e f
  | _ => .error (.invalidTag "decls" id32 tag)

/-- Validate sections 1..4 (names, levels, level_lists, name_lists). -/
def validateTables1to4 (bytes : ByteArray) (hdr : IrHeader) :
    Except IrError Unit :=
  match checkRange (validateNameEntry bytes hdr) hdr.nNames.toNat 0 with
  | .error e => .error e
  | .ok () =>
    match checkRange (validateLevelEntry bytes hdr) hdr.nLevels.toNat 0 with
    | .error e => .error e
    | .ok () =>
      match checkRange (validateLevelListEntry bytes hdr) hdr.nLevelLists.toNat 0 with
      | .error e => .error e
      | .ok () =>
        checkRange (validateNameListEntry bytes hdr) hdr.nNameLists.toNat 0

/-- Validate sections 6..9 (ind_ctors, ind_types, mut_defs, decls). -/
def validateTables6to9 (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) : Except IrError Unit :=
  match checkRange (validateIndCtorEntry bytes hdr lbrs) hdr.nIndCtors.toNat 0 with
  | .error e => .error e
  | .ok () =>
    match checkRange (validateIndTypeEntry bytes hdr lbrs) hdr.nIndTypes.toNat 0 with
    | .error e => .error e
    | .ok () =>
      match checkRange (validateMutDefEntry bytes hdr lbrs) hdr.nMutDefs.toNat 0 with
      | .error e => .error e
      | .ok () =>
        checkRange (validateDeclEntry bytes hdr lbrs) hdr.nDecls.toNat 0

/-- Full O(N) `.lkir` validation returning `(hdr, lbrs)`. -/
def validateLkirWithLbrs (bytes : ByteArray) :
    Except IrError (Prod IrHeader (Array UInt32)) :=
  match parseHeader bytes with
  | .error e => .error e
  | .ok hdr =>
    match checkExactFileSize bytes hdr with
    | .error e => .error e
    | .ok () =>
      match validateTables1to4 bytes hdr with
      | .error e => .error e
      | .ok () =>
        match validateExprsLoop bytes hdr hdr.nExprs.toNat 0 #[] with
        | .error e => .error e
        | .ok lbrs =>
          match validateTables6to9 bytes hdr lbrs with
          | .error e => .error e
          | .ok () => .ok (hdr, lbrs)

/-- Exact computable mirror of `IrView::validate` returning `IrHeader`. -/
def validateLkir (bytes : ByteArray) : Except IrError IrHeader :=
  match validateLkirWithLbrs bytes with
  | .error e => .error e
  | .ok (hdr, _) => .ok hdr

/-- Check whether `x` appears in a list using structural equality. -/
def listContains [BEq Alpha] (x : Alpha) : List Alpha -> Bool
  | [] => false
  | y :: ys => (x == y) || listContains x ys

/-- Check that a list has no duplicate elements. -/
def checkUniqueList [BEq Alpha] : List Alpha -> Bool
  | [] => true
  | x :: xs => !(listContains x xs) && checkUniqueList xs

/-- Compare the string payloads of two `Name.str` records at byte offsets `ba`, `bb`. -/
def irNameStrEq (bytes : ByteArray) (hdr : IrHeader) (ba bb : Nat) : Bool :=
  let sa := decodeUtf8Slice bytes (hdr.stringsOff + (readWord bytes ba 2).toNat)
    (readWord bytes ba 3).toNat
  let sb := decodeUtf8Slice bytes (hdr.stringsOff + (readWord bytes bb 2).toNat)
    (readWord bytes bb 3).toNat
  sa == sb

/-- Structural equality of two name indices in a validated `.lkir` buffer. -/
def irNameEq (bytes : ByteArray) (hdr : IrHeader) :
    Nat -> UInt32 -> UInt32 -> Bool
  | 0, a, b => a == b
  | fuel + 1, a, b =>
    if a == b then true
    else
      let ba := hdr.namesOff + a.toNat * nameStride
      let bb := hdr.namesOff + b.toNat * nameStride
      let ta := readWord bytes ba 0
      if ta != readWord bytes bb 0 then false
      else if ta == 0 then true
      else if ta == 1 then
        irNameStrEq bytes hdr ba bb &&
          irNameEq bytes hdr fuel (readWord bytes ba 1) (readWord bytes bb 1)
      else if ta == 2 then
        (readWord bytes ba 2 == readWord bytes bb 2) &&
        (readWord bytes ba 3 == readWord bytes bb 3) &&
        irNameEq bytes hdr fuel (readWord bytes ba 1) (readWord bytes bb 1)
      else false

/-! ### Structural Soundness Predicates and Theorems -/

/-- Validated header invariant. -/
def HeaderValid (bytes : ByteArray) (hdr : IrHeader) : Prop :=
  headerSize <= bytes.size /\
  hasMagic bytes = true /\
  hdr.version = irVersion /\
  hdr.flags = 0 /\
  readWord bytes 0 14 = 0 /\
  readWord bytes 0 15 = 0 /\
  0 < hdr.nNames.toNat /\
  0 < hdr.nLevels.toNat /\
  bytes.size = hdr.totalBytes

/-- Every `names[idx]` has valid tag and strict backward parent edge `< idx`. -/
def NamesAcyclic (bytes : ByteArray) (hdr : IrHeader) : Prop :=
  forall idx, idx < hdr.nNames.toNat ->
    let base := hdr.namesOff + idx * nameStride
    let tag := readWord bytes base 0
    let parent := readWord bytes base 1
    (idx = 0 -> tag = 0) /\
    (0 < idx -> (tag = 1 \/ tag = 2) /\ parent.toNat < idx)

/-- Every `levels[idx]` has valid tag and strict backward child edges `< idx`. -/
def LevelsAcyclic (bytes : ByteArray) (hdr : IrHeader) : Prop :=
  forall idx, idx < hdr.nLevels.toNat ->
    let base := hdr.levelsOff + idx * levelStride
    let tag := readWord bytes base 0
    let a := readWord bytes base 1
    let b := readWord bytes base 2
    (idx = 0 -> tag = 0) /\
    (0 < idx ->
      (tag = 1 /\ a.toNat < idx) \/
      ((tag = 2 \/ tag = 3) /\ a.toNat < idx /\ b.toNat < idx) \/
      (tag = 4 /\ 0 < a.toNat /\ a.toNat < hdr.nNames.toNat))

/-- Every `exprs[idx]` has strict backward expr child edges `< idx`. -/
def ExprsAcyclic (bytes : ByteArray) (hdr : IrHeader) : Prop :=
  forall idx, idx < hdr.nExprs.toNat ->
    let base := hdr.exprsOff + idx * exprStride
    let tag := readWord bytes base 0
    let a := readWord bytes base 2
    let b := readWord bytes base 3
    let c := readWord bytes base 4
    let d := readWord bytes base 5
    tag.toNat <= 9 /\
    (tag = 3 -> a.toNat < idx /\ b.toNat < idx) /\
    ((tag = 4 \/ tag = 5) -> b.toNat < idx /\ c.toNat < idx) /\
    (tag = 6 -> b.toNat < idx /\ c.toNat < idx /\ d.toNat < idx) /\
    (tag = 9 -> c.toNat < idx)

/-- Every top-level decl / ind_ctor / ind_type / mut_def expression is closed (`lbr = 0`). -/
def DeclsClosed (bytes : ByteArray) (hdr : IrHeader) (lbrs : Array UInt32) : Prop :=
  lbrs.size = hdr.nExprs.toNat /\
  (forall idx, idx < hdr.nIndCtors.toNat ->
    validateIndCtorEntry bytes hdr lbrs idx = .ok ()) /\
  (forall idx, idx < hdr.nIndTypes.toNat ->
    validateIndTypeEntry bytes hdr lbrs idx = .ok ()) /\
  (forall idx, idx < hdr.nMutDefs.toNat ->
    validateMutDefEntry bytes hdr lbrs idx = .ok ()) /\
  (forall idx, idx < hdr.nDecls.toNat ->
    validateDeclEntry bytes hdr lbrs idx = .ok ())

theorem checkRange_ok (f : Nat -> Except IrError Unit) :
    forall rem start, checkRange f rem start = .ok () ->
      forall i, start <= i -> i < start + rem -> f i = .ok ()
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, start, hOk, i, h1, h2 => by
    unfold checkRange at hOk
    cases hf : f start with
    | error e => rw [hf] at hOk; cases hOk
    | ok u =>
      rw [hf] at hOk
      by_cases hi : i = start
      . subst hi; exact hf
      . exact checkRange_ok f rem (start + 1) hOk i (by omega) (by omega)

theorem foldPushLoop_size (step : Array UInt32 -> Nat -> Except IrError UInt32) :
    forall rem idx acc lbrs,
      foldPushLoop step rem idx acc = .ok lbrs ->
      lbrs.size = acc.size + rem
  | 0, _, acc, lbrs, h => by
    unfold foldPushLoop at h; cases h; simp
  | rem + 1, idx, acc, lbrs, h => by
    unfold foldPushLoop at h
    cases he : step acc idx with
    | error e => rw [he] at h; cases h
    | ok lbr =>
      rw [he] at h
      have hs := foldPushLoop_size step rem (idx + 1) (acc.push lbr) lbrs h
      simp only [Array.size_push] at hs
      omega

theorem validateExprsLoop_size (bytes : ByteArray) (hdr : IrHeader)
    (rem idx : Nat) (acc lbrs : Array UInt32)
    (h : validateExprsLoop bytes hdr rem idx acc = .ok lbrs) :
    lbrs.size = acc.size + rem :=
  foldPushLoop_size (validateExprEntry bytes hdr) rem idx acc lbrs h

theorem array_getD_push_lt (arr : Array UInt32) (v : UInt32) (i : Nat)
    (hi : i < arr.size) : (arr.push v).getD i 0 = arr.getD i 0 := by
  simp only [Array.getD, Array.size_push]
  have h2 : i < arr.size + 1 := by omega
  simp [hi, h2, Array.getElem_push_lt]

theorem foldPushLoop_prefix_getD (step : Array UInt32 -> Nat -> Except IrError UInt32) :
    forall rem idx acc lbrs,
      foldPushLoop step rem idx acc = .ok lbrs ->
      forall j, j < acc.size -> lbrs.getD j 0 = acc.getD j 0
  | 0, _, acc, lbrs, h, _, _ => by
    unfold foldPushLoop at h; cases h; rfl
  | rem + 1, idx, acc, lbrs, h, j, hj => by
    unfold foldPushLoop at h
    cases he : step acc idx with
    | error e => rw [he] at h; cases h
    | ok lbr =>
      rw [he] at h
      have h1 := foldPushLoop_prefix_getD step rem (idx + 1)
        (acc.push lbr) lbrs h j (by simp only [Array.size_push]; omega)
      rw [h1]
      exact array_getD_push_lt acc lbr j hj

theorem foldPushLoop_entries (step : Array UInt32 -> Nat -> Except IrError UInt32) :
    forall rem idx acc lbrs,
      acc.size = idx ->
      foldPushLoop step rem idx acc = .ok lbrs ->
      forall i, idx <= i -> i < idx + rem ->
        exists acc', acc'.size = i /\
          (forall j, j < i -> lbrs.getD j 0 = acc'.getD j 0) /\
          step acc' i = .ok (lbrs.getD i 0)
  | 0, _, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, idx, acc, lbrs, hSz, hOk, i, h1, h2 => by
    unfold foldPushLoop at hOk
    cases he : step acc idx with
    | error e => rw [he] at hOk; cases hOk
    | ok lbr =>
      rw [he] at hOk
      by_cases hi : i = idx
      . subst hi
        have hGet := foldPushLoop_prefix_getD step rem (i + 1)
          (acc.push lbr) lbrs hOk i (by simp only [Array.size_push]; omega)
        have hAt : (acc.push lbr).getD i 0 = lbr := by
          simp only [Array.getD, Array.size_push, hSz]
          have hlt : i < i + 1 := by omega
          simp only [hlt, reduceDIte]
          subst hSz
          exact Array.getElem_push_eq
        refine (.intro acc (.intro hSz (.intro ?_ ?_)))
        . intro j hj
          have hp := foldPushLoop_prefix_getD step rem (i + 1)
            (acc.push lbr) lbrs hOk j (by simp only [Array.size_push]; omega)
          rw [hp]
          exact array_getD_push_lt acc lbr j (by omega)
        . rw [hGet, hAt]; exact he
      . exact foldPushLoop_entries step rem (idx + 1) (acc.push lbr) lbrs
          (by simp only [Array.size_push, hSz]) hOk i (by omega) (by omega)

theorem validateExprsLoop_entries (bytes : ByteArray) (hdr : IrHeader)
    (rem idx : Nat) (acc lbrs : Array UInt32) (hSz : acc.size = idx)
    (hOk : validateExprsLoop bytes hdr rem idx acc = .ok lbrs) :
    forall i, idx <= i -> i < idx + rem ->
      exists acc', acc'.size = i /\
        (forall j, j < i -> lbrs.getD j 0 = acc'.getD j 0) /\
        validateExprEntry bytes hdr acc' i = .ok (lbrs.getD i 0) :=
  foldPushLoop_entries (validateExprEntry bytes hdr) rem idx acc lbrs hSz hOk

theorem validateLkirWithLbrs_parts {bytes : ByteArray} {hdr : IrHeader}
    {lbrs : Array UInt32} (h : validateLkirWithLbrs bytes = .ok (hdr, lbrs)) :
    parseHeader bytes = .ok hdr /\
    checkExactFileSize bytes hdr = .ok () /\
    validateTables1to4 bytes hdr = .ok () /\
    validateExprsLoop bytes hdr hdr.nExprs.toNat 0 #[] = .ok lbrs /\
    validateTables6to9 bytes hdr lbrs = .ok () := by
  unfold validateLkirWithLbrs at h
  cases h1 : parseHeader bytes with
  | error e => rw [h1] at h; cases h
  | ok hdr' =>
    rw [h1] at h; dsimp only at h
    cases h2 : checkExactFileSize bytes hdr' with
    | error e => rw [h2] at h; cases h
    | ok u2 =>
      cases u2; rw [h2] at h; dsimp only at h
      cases h3 : validateTables1to4 bytes hdr' with
      | error e => rw [h3] at h; cases h
      | ok u3 =>
        cases u3; rw [h3] at h; dsimp only at h
        cases h4 : validateExprsLoop bytes hdr' hdr'.nExprs.toNat 0 #[] with
        | error e => rw [h4] at h; cases h
        | ok lbrs' =>
          rw [h4] at h; dsimp only at h
          cases h5 : validateTables6to9 bytes hdr' lbrs' with
          | error e => rw [h5] at h; cases h
          | ok u5 =>
            cases u5; rw [h5] at h; dsimp only at h; cases h
            exact (.intro rfl (.intro h2 (.intro h3 (.intro h4 h5))))

theorem validateLkir_iff_exists_lbrs {bytes : ByteArray} {hdr : IrHeader} :
    validateLkir bytes = .ok hdr <->
    exists lbrs, validateLkirWithLbrs bytes = .ok (hdr, lbrs) := by
  unfold validateLkir
  constructor
  . intro h
    cases hw : validateLkirWithLbrs bytes with
    | error e => rw [hw] at h; cases h
    | ok p =>
      rw [hw] at h; cases h
      exact (.intro p.2 rfl)
  . intro (.intro lbrs hw)
    rw [hw]

private theorem u32_of_toNat_eq {x : UInt32} {n : Nat} (h : x.toNat = n) :
    x = UInt32.ofNat n := by
  subst h
  exact (UInt32.ofNat_toNat).symm

private theorem parseHeader_sound_fields {bytes : ByteArray} {hdr : IrHeader}
    (hF : checkHeaderFields bytes hdr = .ok hdr) :
    readWord bytes 0 14 = 0 /\
    readWord bytes 0 15 = 0 /\
    0 < hdr.nNames.toNat /\
    0 < hdr.nLevels.toNat := by
  unfold checkHeaderFields at hF
  dsimp only at hF
  by_cases h1 : readWord bytes 0 14 != 0
  . simp [h1] at hF
  . simp only [h1, Bool.false_eq_true, reduceIte] at hF
    by_cases h2 : readWord bytes 0 15 != 0
    . simp [h2] at hF
    . simp only [h2, Bool.false_eq_true, reduceIte] at hF
      by_cases h3 : hdr.nNames == 0
      . simp [h3] at hF
      . simp only [h3, Bool.false_eq_true, reduceIte] at hF
        by_cases h4 : hdr.nLevels == 0
        . simp [h4] at hF
        . simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1 h2
          simp only [beq_iff_eq] at h3 h4
          have hn : 0 < hdr.nNames.toNat := by
            cases hv : hdr.nNames.toNat with
            | zero => exfalso; apply h3; exact u32_of_toNat_eq hv
            | succ _ => omega
          have hl : 0 < hdr.nLevels.toNat := by
            cases hv : hdr.nLevels.toNat with
            | zero => exfalso; apply h4; exact u32_of_toNat_eq hv
            | succ _ => omega
          exact (.intro h1 (.intro h2 (.intro hn hl)))

theorem parseHeader_sound {bytes : ByteArray} {hdr : IrHeader}
    (hP : parseHeader bytes = .ok hdr)
    (hS : checkExactFileSize bytes hdr = .ok ()) :
    HeaderValid bytes hdr := by
  unfold parseHeader at hP
  by_cases hSz : bytes.size < headerSize
  . simp [hSz] at hP
  . simp only [hSz, reduceIte] at hP
    by_cases hMag : !hasMagic bytes
    . simp [hMag] at hP
    . simp only [hMag, Bool.false_eq_true, reduceIte] at hP
      by_cases hVer : (readHeaderRaw bytes).version != irVersion
      . simp [hVer] at hP
      . simp only [hVer, Bool.false_eq_true, reduceIte] at hP
        by_cases hFlg : (readHeaderRaw bytes).flags != 0
        . simp [hFlg] at hP
        . simp only [hFlg, Bool.false_eq_true, reduceIte] at hP
          have hEqHdr : readHeaderRaw bytes = hdr := by
            unfold checkHeaderFields at hP
            dsimp only at hP
            repeat (first | (split at hP; cases hP) | (cases hP; rfl))
          rw [hEqHdr] at hVer hFlg hP
          have hF := parseHeader_sound_fields hP
          unfold checkExactFileSize at hS
          dsimp only at hS
          by_cases hLt : bytes.size < hdr.totalBytes
          . simp [hLt] at hS
          . simp only [hLt, reduceIte] at hS
            by_cases hGt : bytes.size > hdr.totalBytes
            . simp [hGt] at hS
            . simp only [Bool.not_eq_true'] at hMag
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hVer hFlg
              refine (.intro (by omega) (.intro ?_ (.intro hVer (.intro hFlg (.intro hF.1 (.intro hF.2.1 (.intro hF.2.2.1 (.intro hF.2.2.2 (by omega)))))))))
              cases hm : hasMagic bytes <;> simp [hm] at hMag |-

/-- Theorem 1: Validating `.lkir` guarantees header magic, version, flags, bounds, and exact size. -/
theorem validate_header_ok {bytes : ByteArray} {hdr : IrHeader}
    (h : validateLkir bytes = .ok hdr) : HeaderValid bytes hdr := by
  have (.intro lbrs hw) := validateLkir_iff_exists_lbrs.mp h
  have (.intro hP (.intro hS (.intro _ (.intro _ _)))) := validateLkirWithLbrs_parts hw
  exact parseHeader_sound hP hS

theorem validateTables1to4_parts {bytes : ByteArray} {hdr : IrHeader}
    (h : validateTables1to4 bytes hdr = .ok ()) :
    checkRange (validateNameEntry bytes hdr) hdr.nNames.toNat 0 = .ok () /\
    checkRange (validateLevelEntry bytes hdr) hdr.nLevels.toNat 0 = .ok () /\
    checkRange (validateLevelListEntry bytes hdr) hdr.nLevelLists.toNat 0 = .ok () /\
    checkRange (validateNameListEntry bytes hdr) hdr.nNameLists.toNat 0 = .ok () := by
  unfold validateTables1to4 at h
  cases h1 : checkRange (validateNameEntry bytes hdr) hdr.nNames.toNat 0 with
  | error e => rw [h1] at h; cases h
  | ok u1 =>
    cases u1; rw [h1] at h; dsimp only at h
    cases h2 : checkRange (validateLevelEntry bytes hdr) hdr.nLevels.toNat 0 with
    | error e => rw [h2] at h; cases h
    | ok u2 =>
      cases u2; rw [h2] at h; dsimp only at h
      cases h3 : checkRange (validateLevelListEntry bytes hdr) hdr.nLevelLists.toNat 0 with
      | error e => rw [h3] at h; cases h
      | ok u3 =>
        cases u3; rw [h3] at h; dsimp only at h
        exact (.intro rfl (.intro rfl (.intro rfl h)))

theorem validateTables6to9_parts {bytes : ByteArray} {hdr : IrHeader}
    {lbrs : Array UInt32} (h : validateTables6to9 bytes hdr lbrs = .ok ()) :
    checkRange (validateIndCtorEntry bytes hdr lbrs) hdr.nIndCtors.toNat 0 = .ok () /\
    checkRange (validateIndTypeEntry bytes hdr lbrs) hdr.nIndTypes.toNat 0 = .ok () /\
    checkRange (validateMutDefEntry bytes hdr lbrs) hdr.nMutDefs.toNat 0 = .ok () /\
    checkRange (validateDeclEntry bytes hdr lbrs) hdr.nDecls.toNat 0 = .ok () := by
  unfold validateTables6to9 at h
  cases h1 : checkRange (validateIndCtorEntry bytes hdr lbrs) hdr.nIndCtors.toNat 0 with
  | error e => rw [h1] at h; cases h
  | ok u1 =>
    cases u1; rw [h1] at h; dsimp only at h
    cases h2 : checkRange (validateIndTypeEntry bytes hdr lbrs) hdr.nIndTypes.toNat 0 with
    | error e => rw [h2] at h; cases h
    | ok u2 =>
      cases u2; rw [h2] at h; dsimp only at h
      cases h3 : checkRange (validateMutDefEntry bytes hdr lbrs) hdr.nMutDefs.toNat 0 with
      | error e => rw [h3] at h; cases h
      | ok u3 =>
        cases u3; rw [h3] at h; dsimp only at h
        exact (.intro rfl (.intro rfl (.intro rfl h)))

/-- Theorem 2: Validated `names` table is strictly acyclic with `names[0] = anon`. -/
theorem validate_names_acyclic {bytes : ByteArray} {hdr : IrHeader}
    (h : validateLkir bytes = .ok hdr) : NamesAcyclic bytes hdr := by
  have (.intro lbrs hw) := validateLkir_iff_exists_lbrs.mp h
  have (.intro _ (.intro _ (.intro h14 (.intro _ _)))) := validateLkirWithLbrs_parts hw
  have (.intro hNames (.intro _ (.intro _ _))) := validateTables1to4_parts h14
  intro idx hIdx
  have hEnt := checkRange_ok _ hdr.nNames.toNat 0 hNames idx (Nat.zero_le _) (by omega)
  simp only [validateNameEntry] at hEnt
  dsimp only
  constructor
  . intro h0
    subst h0
    simp only [beq_self_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . rename_i hTag; simp at hTag; exact hTag
  . intro hPos
    have hNe : (idx == 0) = false := beq_false_of_ne (by omega)
    simp only [hNe, Bool.false_eq_true, reduceIte, validateNameNonZero] at hEnt
    generalize ht : (readWord bytes (hdr.namesOff + idx * nameStride) 0) = tag at hEnt |-
    match htn : tag.toNat with
    | 0 => simp only [htn] at hEnt; cases hEnt
    | 1 =>
      simp only [htn] at hEnt
      split at hEnt
      . cases hEnt
      . exact (.intro (Or.inl (u32_of_toNat_eq htn)) (by omega))
    | 2 =>
      simp only [htn] at hEnt
      split at hEnt
      . cases hEnt
      . exact (.intro (Or.inr (u32_of_toNat_eq htn)) (by omega))
    | _ + 3 => simp only [htn] at hEnt; cases hEnt

/-- Theorem 3: Validated `levels` table is strictly acyclic with `levels[0] = zero`. -/
theorem validate_levels_acyclic {bytes : ByteArray} {hdr : IrHeader}
    (h : validateLkir bytes = .ok hdr) : LevelsAcyclic bytes hdr := by
  have (.intro lbrs hw) := validateLkir_iff_exists_lbrs.mp h
  have (.intro _ (.intro _ (.intro h14 (.intro _ _)))) := validateLkirWithLbrs_parts hw
  have (.intro _ (.intro hLvls (.intro _ _))) := validateTables1to4_parts h14
  intro idx hIdx
  have hEnt := checkRange_ok _ hdr.nLevels.toNat 0 hLvls idx (Nat.zero_le _) (by omega)
  simp only [validateLevelEntry] at hEnt
  dsimp only
  constructor
  . intro h0
    subst h0
    simp only [beq_self_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . rename_i hTag; simp at hTag; exact hTag
  . intro hPos
    have hNe : (idx == 0) = false := beq_false_of_ne (by omega)
    simp only [hNe, Bool.false_eq_true, reduceIte, validateLevelNonZero] at hEnt
    generalize ht : (readWord bytes (hdr.levelsOff + idx * levelStride) 0) = tag at hEnt |-
    match htn : tag.toNat with
    | 0 => simp only [htn] at hEnt; cases hEnt
    | 1 =>
      simp only [htn] at hEnt; split at hEnt
      . cases hEnt
      . exact Or.inl (.intro (u32_of_toNat_eq htn) (by omega))
    | 2 =>
      simp only [htn] at hEnt; split at hEnt
      . cases hEnt
      . split at hEnt
        . cases hEnt
        . exact Or.inr (Or.inl (.intro (Or.inl (u32_of_toNat_eq htn)) (.intro (by omega) (by omega))))
    | 3 =>
      simp only [htn] at hEnt; split at hEnt
      . cases hEnt
      . split at hEnt
        . cases hEnt
        . exact Or.inr (Or.inl (.intro (Or.inr (u32_of_toNat_eq htn)) (.intro (by omega) (by omega))))
    | 4 =>
      simp only [htn] at hEnt
      cases hnz : checkNonZeroName (readWord bytes (hdr.levelsOff + idx * levelStride) 1)
          hdr.nNames "levels" (UInt32.ofNat idx) with
      | error e => rw [hnz] at hEnt; cases hEnt
      | ok _ =>
        unfold checkNonZeroName at hnz
        split at hnz
        . cases hnz
        . split at hnz
          . cases hnz
          . rename_i hLt hZ
            have haPos : 0 < (readWord bytes (hdr.levelsOff + idx * levelStride) 1).toNat := by
              have hne : Ne (readWord bytes (hdr.levelsOff + idx * levelStride) 1) 0 := by
                intro hz; simp [hz] at hZ
              have : Ne (readWord bytes (hdr.levelsOff + idx * levelStride) 1).toNat 0 := by
                intro hz; apply hne; exact u32_of_toNat_eq hz
              omega
            exact Or.inr (Or.inr (.intro (u32_of_toNat_eq htn) (.intro haPos (by omega))))
    | _ + 5 => simp only [htn] at hEnt; cases hEnt

private theorem exprEntry_acyclic {bytes : ByteArray} {hdr : IrHeader}
    {acc : Array UInt32} {idx : Nat} {lbr : UInt32}
    (hEnt : validateExprEntry bytes hdr acc idx = .ok lbr) :
    let base := hdr.exprsOff + idx * exprStride
    let tag := readWord bytes base 0
    let a := readWord bytes base 2
    let b := readWord bytes base 3
    let c := readWord bytes base 4
    let d := readWord bytes base 5
    tag.toNat <= 9 /\
    (tag = 3 -> a.toNat < idx /\ b.toNat < idx) /\
    ((tag = 4 \/ tag = 5) -> b.toNat < idx /\ c.toNat < idx) /\
    (tag = 6 -> b.toNat < idx /\ c.toNat < idx /\ d.toNat < idx) /\
    (tag = 9 -> c.toNat < idx) := by
  simp only [validateExprEntry] at hEnt
  dsimp only
  generalize ht : readWord bytes (hdr.exprsOff + idx * exprStride) 0 = tag at hEnt |-
  match htn : tag.toNat with
  | 0 | 1 | 2 | 7 | 8 =>
    refine (.intro (by omega) (.intro ?_ (.intro ?_ (.intro ?_ ?_))))
    . intro hEq; subst hEq; simp at htn
    . rintro (hEq | hEq) <;> (subst hEq; simp at htn)
    . intro hEq; subst hEq; simp at htn
    . intro hEq; subst hEq; simp at htn
  | 3 =>
    have hNe2 : (tag == 2) = false := by
      apply beq_false_of_ne; intro h2; subst h2; simp at htn
    simp only [htn, validateExprConstApp, hNe2, Bool.false_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . split at hEnt
        . cases hEnt
        . refine (.intro (by omega) (.intro (fun _ => (.intro (by omega) (by omega))) (.intro ?_ (.intro ?_ ?_))))
          . rintro (hEq | hEq) <;> (subst hEq; simp at htn)
          . intro hEq; subst hEq; simp at htn
          . intro hEq; subst hEq; simp at htn
  | 4 | 5 =>
    simp only [htn, validateExprLamForall] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . split at hEnt
        . cases hEnt
        . split at hEnt
          . cases hEnt
          . split at hEnt
            . cases hEnt
            . refine (.intro (by omega) (.intro ?_ (.intro (fun _ => (.intro (by omega) (by omega))) (.intro ?_ ?_)))) <;>
                intro hEq <;> (subst hEq; simp at htn)
  | 6 =>
    simp only [htn, validateExprLet] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . split at hEnt
        . cases hEnt
        . split at hEnt
          . cases hEnt
          . split at hEnt
            . cases hEnt
            . refine (.intro (by omega) (.intro ?_ (.intro ?_ (.intro (fun _ => (.intro (by omega) (.intro (by omega) (by omega)))) ?_))))
              . intro hEq; subst hEq; simp at htn
              . rintro (hEq | hEq) <;> (subst hEq; simp at htn)
              . intro hEq; subst hEq; simp at htn
  | 9 =>
    have hNe7 : (tag == 7) = false := by
      apply beq_false_of_ne; intro h7; subst h7; simp at htn
    have hNe8 : (tag == 8) = false := by
      apply beq_false_of_ne; intro h8; subst h8; simp at htn
    simp only [htn, validateExprLitProj, hNe7, hNe8, Bool.false_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . cases hnz : checkNonZeroName (readWord bytes (hdr.exprsOff + idx * exprStride) 2)
          hdr.nNames "exprs" (UInt32.ofNat idx) with
      | error e => rw [hnz] at hEnt; cases hEnt
      | ok _ =>
        rw [hnz] at hEnt; dsimp only at hEnt
        split at hEnt
        . cases hEnt
        . refine (.intro (by omega) (.intro ?_ (.intro ?_ (.intro ?_ (fun _ => by omega)))))
          . intro hEq; subst hEq; simp at htn
          . rintro (hEq | hEq) <;> (subst hEq; simp at htn)
          . intro hEq; subst hEq; simp at htn
  | _ + 10 => simp only [htn] at hEnt; cases hEnt

/-- Theorem 4: Validated `exprs` table is strictly acyclic (all expr children `< idx`). -/
theorem validate_exprs_acyclic {bytes : ByteArray} {hdr : IrHeader}
    (h : validateLkir bytes = .ok hdr) : ExprsAcyclic bytes hdr := by
  have (.intro lbrs hw) := validateLkir_iff_exists_lbrs.mp h
  have (.intro _ (.intro _ (.intro _ (.intro hExprs _)))) := validateLkirWithLbrs_parts hw
  intro idx hIdx
  have (.intro (acc') (.intro _ (.intro _ hEnt))) := validateExprsLoop_entries bytes hdr hdr.nExprs.toNat 0 #[] lbrs rfl hExprs idx
    (Nat.zero_le _) (by omega)
  exact exprEntry_acyclic hEnt

/-- Theorem 5: All top-level decl / ind_ctor / ind_type / mut_def exprs are closed (`lbr = 0`). -/
theorem validate_decls_closed {bytes : ByteArray} {hdr : IrHeader}
    {lbrs : Array UInt32} (h : validateLkirWithLbrs bytes = .ok (hdr, lbrs)) :
    DeclsClosed bytes hdr lbrs := by
  have (.intro _ (.intro _ (.intro _ (.intro hExprs h69)))) := validateLkirWithLbrs_parts h
  have (.intro hC (.intro hT (.intro hM hD))) := validateTables6to9_parts h69
  have hSz := validateExprsLoop_size bytes hdr hdr.nExprs.toNat 0 #[] lbrs hExprs
  refine (.intro (by simp at hSz; exact hSz) (.intro ?_ (.intro ?_ (.intro ?_ ?_))))
  . intro i hi; exact checkRange_ok _ _ 0 hC i (Nat.zero_le _) (by omega)
  . intro i hi; exact checkRange_ok _ _ 0 hT i (Nat.zero_le _) (by omega)
  . intro i hi; exact checkRange_ok _ _ 0 hM i (Nat.zero_le _) (by omega)
  . intro i hi; exact checkRange_ok _ _ 0 hD i (Nat.zero_le _) (by omega)

theorem listContains_eq_false_iff [DecidableEq Alpha] (x : Alpha) :
    forall xs : List Alpha, listContains x xs = false <-> Not (Membership.mem xs x)
  | [] => by simp [listContains]
  | y :: ys => by
    simp only [listContains, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, not_or]
    rw [listContains_eq_false_iff x ys]

/-- Theorem 6: `checkUniqueList` guarantees `List.Nodup` (unique constant names). -/
theorem validate_unique_names [DecidableEq Alpha] :
    forall xs : List Alpha, checkUniqueList xs = true -> xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold checkUniqueList at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    exact (.intro ((listContains_eq_false_iff x xs).mp h.1) (validate_unique_names xs h.2))

end LambKernel.IR
