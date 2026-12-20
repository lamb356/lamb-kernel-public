import LambKernel.IR.Format
import LambKernel.IR.Validate

/-!
Total decoder `decodeLkir : ByteArray -> Option RawEnv` and
well-formedness theorem `validate_implies_decode_some`.
-/

namespace LambKernel.IR

/-- Build an array of length `rem` by evaluating `f` on `idx .. idx + rem - 1`. -/
def buildArray (f : Nat -> Alpha) : Nat -> Nat -> Array Alpha -> Array Alpha
  | 0, _, acc => acc
  | rem + 1, idx, acc => buildArray f rem (idx + 1) (acc.push (f idx))

/-- Decode a `Name` from its 4 raw `UInt32` words. -/
def decodeNameWords (bytes : ByteArray) (hdr : IrHeader)
    (tag a b c : UInt32) : RawName :=
  match tag.toNat with
  | 1 =>
    let seg := (decodeUtf8Slice bytes (hdr.stringsOff + b.toNat) c.toNat).getD ""
    .str a seg
  | 2 => .num a (u64FromLoHi b c)
  | _ => .anon

/-- Decode `names[idx]` into `RawName`. -/
def decodeNameEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) : RawName :=
  let base := hdr.namesOff + idx * nameStride
  decodeNameWords bytes hdr (readWord bytes base 0) (readWord bytes base 1)
    (readWord bytes base 2) (readWord bytes base 3)

/-- Decode a `Level` from its 3 raw `UInt32` words. -/
def decodeLevelWords (tag a b : UInt32) : RawLevel :=
  match tag.toNat with
  | 1 => .succ a
  | 2 => .max a b
  | 3 => .imax a b
  | 4 => .param a
  | _ => .zero

/-- Decode `levels[idx]` into `RawLevel`. -/
def decodeLevelEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) : RawLevel :=
  let base := hdr.levelsOff + idx * levelStride
  decodeLevelWords (readWord bytes base 0) (readWord bytes base 1)
    (readWord bytes base 2)

/-- Decode a single `UInt32` entry at `baseOff + idx * 4`. -/
def decodeU32Entry (bytes : ByteArray) (baseOff idx : Nat) : UInt32 :=
  readWord bytes (baseOff + idx * u32Stride) 0

/-- Decode `exprs[idx]` tags `0..4`. -/
def decodeExprLo (tag flags a b c : UInt32) : RawExpr :=
  match tag.toNat with
  | 0 => .bvar a
  | 1 => .sort a
  | 2 => .const a b c
  | 3 => .app a b
  | _ => .lam a ((IrBinderInfo.fromU32 flags).getD .default) b c

/-- Decode `exprs[idx]` tags `5..9`. -/
def decodeExprHi (bytes : ByteArray) (hdr : IrHeader)
    (tag flags a b c d : UInt32) : RawExpr :=
  match tag.toNat with
  | 5 => .forallE a ((IrBinderInfo.fromU32 flags).getD .default) b c
  | 6 => .letE a (flags != 0) b c d
  | 7 => .litNat ((decodeUtf8Slice bytes (hdr.stringsOff + a.toNat) b.toNat).getD "")
  | 8 => .litStr ((decodeUtf8Slice bytes (hdr.stringsOff + a.toNat) b.toNat).getD "")
  | _ => .proj a b c

/-- Decode `Expr` from its 6 raw `UInt32` words. -/
def decodeExprWords (bytes : ByteArray) (hdr : IrHeader)
    (tag flags a b c d : UInt32) : RawExpr :=
  if tag.toNat <= 4 then decodeExprLo tag flags a b c
  else decodeExprHi bytes hdr tag flags a b c d

/-- Decode `exprs[idx]` into `RawExpr`. -/
def decodeExprEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) : RawExpr :=
  let base := hdr.exprsOff + idx * exprStride
  decodeExprWords bytes hdr (readWord bytes base 0) (readWord bytes base 1)
    (readWord bytes base 2) (readWord bytes base 3)
    (readWord bytes base 4) (readWord bytes base 5)

/-- Decode `ind_ctors[idx]`. -/
def decodeIndCtorEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) :
    RawIndCtor :=
  let base := hdr.indCtorsOff + idx * indCtorStride
  { name := readWord bytes base 0, ty := readWord bytes base 1 }

/-- Decode `ind_types[idx]`. -/
def decodeIndTypeEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) :
    RawIndType :=
  let base := hdr.indTypesOff + idx * indTypeStride
  { name := readWord bytes base 0
    ty := readWord bytes base 1
    ctorStart := readWord bytes base 2
    ctorLen := readWord bytes base 3 }

/-- Decode `mut_defs[idx]`. -/
def decodeMutDefEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) :
    RawMutDefItem :=
  let base := hdr.mutDefsOff + idx * mutDefStride
  let hints := (IrRedHints.fromParts (readWord bytes base 5)
    (readWord bytes base 6)).getD .opaqueHint
  let safety := (IrDeclSafety.fromU32 (readWord bytes base 7)).getD .safe
  { name := readWord bytes base 0
    lparamsStart := readWord bytes base 1
    lparamsLen := readWord bytes base 2
    ty := readWord bytes base 3
    val := readWord bytes base 4
    hints := hints
    safety := safety }

/-- Decode `decls[idx]` tags `0..2`. -/
def decodeDeclLo (tag flags a b c d e f : UInt32) : RawDecl :=
  match tag.toNat with
  | 0 => .axiomDecl a b c d (flags != 0)
  | 1 =>
    let safety := (IrDeclSafety.fromU32 (UInt32.ofNat (flags.toNat % 256))).getD .safe
    let hk := UInt32.ofNat ((flags.toNat / 256) % 256)
    let hints := (IrRedHints.fromParts hk f).getD .opaqueHint
    .defDecl a b c d e hints safety
  | _ => .thmDecl a b c d e

/-- Decode `decls[idx]` tags `3..6`. -/
def decodeDeclHi (tag flags a b c d e : UInt32) : RawDecl :=
  match tag.toNat with
  | 3 => .opaqueDecl a b c d e (flags != 0)
  | 4 => .quotDecl
  | 5 => .inductDecl a b c d e (flags != 0)
  | _ => .mutualDefDecl a b

/-- Decode `Decl` from its 8 raw `UInt32` words. -/
def decodeDeclWords (tag flags a b c d e f : UInt32) : RawDecl :=
  if tag.toNat <= 2 then decodeDeclLo tag flags a b c d e f
  else decodeDeclHi tag flags a b c d e

/-- Decode `decls[idx]` into `RawDecl`. -/
def decodeDeclEntry (bytes : ByteArray) (hdr : IrHeader) (idx : Nat) : RawDecl :=
  let base := hdr.declsOff + idx * declStride
  decodeDeclWords (readWord bytes base 0) (readWord bytes base 1)
    (readWord bytes base 2) (readWord bytes base 3)
    (readWord bytes base 4) (readWord bytes base 5)
    (readWord bytes base 6) (readWord bytes base 7)

/-- Materialize all flat tables of a validated `.lkir` binary into `RawEnv`. -/
def materializeEnv (bytes : ByteArray) (hdr : IrHeader)
    (lbrs : Array UInt32) : RawEnv :=
  { header := hdr
    names := buildArray (decodeNameEntry bytes hdr) hdr.nNames.toNat 0 #[]
    levels := buildArray (decodeLevelEntry bytes hdr) hdr.nLevels.toNat 0 #[]
    levelLists := buildArray (decodeU32Entry bytes hdr.levelListsOff)
      hdr.nLevelLists.toNat 0 #[]
    nameLists := buildArray (decodeU32Entry bytes hdr.nameListsOff)
      hdr.nNameLists.toNat 0 #[]
    exprs := buildArray (decodeExprEntry bytes hdr) hdr.nExprs.toNat 0 #[]
    lbrs := lbrs
    indCtors := buildArray (decodeIndCtorEntry bytes hdr) hdr.nIndCtors.toNat 0 #[]
    indTypes := buildArray (decodeIndTypeEntry bytes hdr) hdr.nIndTypes.toNat 0 #[]
    mutDefs := buildArray (decodeMutDefEntry bytes hdr) hdr.nMutDefs.toNat 0 #[]
    decls := buildArray (decodeDeclEntry bytes hdr) hdr.nDecls.toNat 0 #[] }

/-- Total decoder `ByteArray -> Option RawEnv`. -/
def decodeLkir (bytes : ByteArray) : Option RawEnv :=
  match validateLkirWithLbrs bytes with
  | .error _ => none
  | .ok (hdr, lbrs) => some (materializeEnv bytes hdr lbrs)

/-- Extract declared top-level constant name IDs from a single `RawDecl`. -/
def RawEnv.declItemNames (raw : RawEnv) : RawDecl -> List UInt32
  | .axiomDecl n _ _ _ _ => [n]
  | .defDecl n _ _ _ _ _ _ => [n]
  | .thmDecl n _ _ _ _ => [n]
  | .opaqueDecl n _ _ _ _ _ => [n]
  | .quotDecl => []
  | .inductDecl _ _ _ s len _ =>
    (List.range len.toNat).map fun k =>
      (raw.indTypes.getD (s.toNat + k) (.mk 0 0 0 0)).name
  | .mutualDefDecl s len =>
    (List.range len.toNat).map fun k =>
      (raw.mutDefs.getD (s.toNat + k) (.mk 0 0 0 0 0 .opaqueHint .safe)).name

/-- Collect all top-level declared constant name IDs across `raw.decls`. -/
def RawEnv.declaredNameIds (raw : RawEnv) : List UInt32 :=
  raw.decls.toList.foldr (fun d acc => raw.declItemNames d ++ acc) []

/-- Slice of `levelLists[start..start+len]`. -/
def RawEnv.getLevelList (raw : RawEnv) (start len : UInt32) : List UInt32 :=
  (List.range len.toNat).map fun k => raw.levelLists.getD (start.toNat + k) 0

/-- Slice of `nameLists[start..start+len]`. -/
def RawEnv.getNameList (raw : RawEnv) (start len : UInt32) : List UInt32 :=
  (List.range len.toNat).map fun k => raw.nameLists.getD (start.toNat + k) 0

/-! ### Well-Formedness Invariants on `RawEnv` -/

/-- Acyclicity and canonical index-0 invariant on decoded `names`. -/
def RawNamesWF (names : Array RawName) : Prop :=
  0 < names.size /\
  names.getD 0 .anon = .anon /\
  forall i, 0 < i -> i < names.size ->
    match names.getD i .anon with
    | .anon => False
    | .str p _ => p.toNat < i
    | .num p _ => p.toNat < i

/-- Acyclicity and canonical index-0 invariant on decoded `levels`. -/
def RawLevelsWF (levels : Array RawLevel) (nNames : Nat) : Prop :=
  0 < levels.size /\
  levels.getD 0 .zero = .zero /\
  forall i, 0 < i -> i < levels.size ->
    match levels.getD i .zero with
    | .zero => False
    | .succ a => a.toNat < i
    | .max a b => a.toNat < i /\ b.toNat < i
    | .imax a b => a.toNat < i /\ b.toNat < i
    | .param n => 0 < n.toNat /\ n.toNat < nNames

/-- Acyclicity and valid references on decoded `exprs`. -/
def RawExprsWF (exprs : Array RawExpr) (nNames nLevels nLevelLists : Nat) : Prop :=
  forall i, i < exprs.size ->
    match exprs.getD i (.bvar 0) with
    | .bvar _ => True
    | .sort u => u.toNat < nLevels
    | .const n s l =>
      0 < n.toNat /\ n.toNat < nNames /\ s.toNat + l.toNat <= nLevelLists
    | .app f a => f.toNat < i /\ a.toNat < i
    | .lam n _ ty body => n.toNat < nNames /\ ty.toNat < i /\ body.toNat < i
    | .forallE n _ ty body => n.toNat < nNames /\ ty.toNat < i /\ body.toNat < i
    | .letE n _ ty val body =>
      n.toNat < nNames /\ ty.toNat < i /\ val.toNat < i /\ body.toNat < i
    | .litNat _ => True
    | .litStr _ => True
    | .proj tn _ s => 0 < tn.toNat /\ tn.toNat < nNames /\ s.toNat < i

/-- Predicate asserting expr index `e` is in-bounds and closed (`lbr = 0`). -/
def RawExprClosed (lbrs : Array UInt32) (nExprs : Nat) (e : UInt32) : Prop :=
  e.toNat < nExprs /\ lbrs.getD e.toNat 0 = 0

/-- Closedness & valid index bounds on a single `RawDecl` entry. -/
def RawDeclEntryWF (raw : RawEnv) : RawDecl -> Prop
  | .axiomDecl n ls ll ty _ =>
    0 < n.toNat /\ n.toNat < raw.names.size /\
    ls.toNat + ll.toNat <= raw.nameLists.size /\ RawExprClosed raw.lbrs raw.exprs.size ty
  | .defDecl n ls ll ty val _ _ | .thmDecl n ls ll ty val | .opaqueDecl n ls ll ty val _ =>
    0 < n.toNat /\ n.toNat < raw.names.size /\
    ls.toNat + ll.toNat <= raw.nameLists.size /\
    RawExprClosed raw.lbrs raw.exprs.size ty /\ RawExprClosed raw.lbrs raw.exprs.size val
  | .quotDecl => True
  | .inductDecl ls ll _ is il _ =>
    ls.toNat + ll.toNat <= raw.nameLists.size /\
    0 < il.toNat /\ is.toNat + il.toNat <= raw.indTypes.size
  | .mutualDefDecl ms ml =>
    0 < ml.toNat /\ ms.toNat + ml.toNat <= raw.mutDefs.size

/-- Closedness & valid index bounds on `indCtors`, `indTypes`, and `mutDefs`. -/
def RawIndCtorWF (raw : RawEnv) (c : RawIndCtor) : Prop :=
  0 < c.name.toNat /\ c.name.toNat < raw.names.size /\ RawExprClosed raw.lbrs raw.exprs.size c.ty

def RawIndTypeWF (raw : RawEnv) (t : RawIndType) : Prop :=
  0 < t.name.toNat /\ t.name.toNat < raw.names.size /\
  RawExprClosed raw.lbrs raw.exprs.size t.ty /\
  t.ctorStart.toNat + t.ctorLen.toNat <= raw.indCtors.size

def RawMutDefWF (raw : RawEnv) (m : RawMutDefItem) : Prop :=
  0 < m.name.toNat /\ m.name.toNat < raw.names.size /\
  m.lparamsStart.toNat + m.lparamsLen.toNat <= raw.nameLists.size /\
  RawExprClosed raw.lbrs raw.exprs.size m.ty /\ RawExprClosed raw.lbrs raw.exprs.size m.val

/-- Closedness & valid index bounds on all declaration tables. -/
def RawDeclsWF (raw : RawEnv) : Prop :=
  (forall i, i < raw.indCtors.size -> RawIndCtorWF raw (raw.indCtors.getD i (.mk 0 0))) /\
  (forall i, i < raw.indTypes.size -> RawIndTypeWF raw (raw.indTypes.getD i (.mk 0 0 0 0))) /\
  (forall i, i < raw.mutDefs.size ->
    RawMutDefWF raw (raw.mutDefs.getD i (.mk 0 0 0 0 0 .opaqueHint .safe))) /\
  (forall i, i < raw.decls.size -> RawDeclEntryWF raw (raw.decls.getD i .quotDecl))

/-- Complete structural well-formedness of a decoded `RawEnv`. -/
structure RawEnvWF (raw : RawEnv) : Prop where
  versionEq : raw.header.version = irVersion
  flagsZero : raw.header.flags = 0
  namesSize : raw.names.size = raw.header.nNames.toNat
  levelsSize : raw.levels.size = raw.header.nLevels.toNat
  levelListsSize : raw.levelLists.size = raw.header.nLevelLists.toNat
  nameListsSize : raw.nameLists.size = raw.header.nNameLists.toNat
  exprsSize : raw.exprs.size = raw.header.nExprs.toNat
  lbrsSize : raw.lbrs.size = raw.header.nExprs.toNat
  indCtorsSize : raw.indCtors.size = raw.header.nIndCtors.toNat
  indTypesSize : raw.indTypes.size = raw.header.nIndTypes.toNat
  mutDefsSize : raw.mutDefs.size = raw.header.nMutDefs.toNat
  declsSize : raw.decls.size = raw.header.nDecls.toNat
  namesWF : RawNamesWF raw.names
  levelsWF : RawLevelsWF raw.levels raw.names.size
  levelListsWF : forall i, i < raw.levelLists.size ->
    (raw.levelLists.getD i 0).toNat < raw.levels.size
  nameListsWF : forall i, i < raw.nameLists.size ->
    0 < (raw.nameLists.getD i 0).toNat /\
    (raw.nameLists.getD i 0).toNat < raw.names.size
  exprsWF : RawExprsWF raw.exprs raw.names.size raw.levels.size raw.levelLists.size
  declsWF : RawDeclsWF raw

/-- Pairwise distinctness of top-level declared constant name IDs. -/
def RawEnvUniqueNames (raw : RawEnv) : Prop :=
  raw.declaredNameIds.Nodup

/-! ### Proofs for `buildArray` and `validate_implies_decode_some` -/

theorem buildArray_size (f : Nat -> Alpha) :
    forall rem idx acc, (buildArray f rem idx acc).size = acc.size + rem
  | 0, _, acc => by simp [buildArray]
  | rem + 1, idx, acc => by
    unfold buildArray
    rw [buildArray_size f rem (idx + 1) (acc.push (f idx))]
    simp; omega

theorem buildArray_getD_lt (f : Nat -> Alpha) (d : Alpha) :
    forall rem idx acc j, j < acc.size ->
      (buildArray f rem idx acc).getD j d = acc.getD j d
  | 0, _, acc, _, _ => rfl
  | rem + 1, idx, acc, j, hj => by
    unfold buildArray
    rw [buildArray_getD_lt f d rem (idx + 1) (acc.push (f idx)) j (by simp; omega)]
    simp only [Array.getD, Array.size_push]
    have h2 : j < acc.size + 1 := by omega
    simp [hj, h2, Array.getElem_push_lt]

theorem buildArray_getD (f : Nat -> Alpha) (d : Alpha) :
    forall rem idx acc i, acc.size = idx -> idx <= i -> i < idx + rem ->
      (buildArray f rem idx acc).getD i d = f i
  | 0, _, _, _, _, h1, h2 => by omega
  | rem + 1, idx, acc, i, hSz, h1, h2 => by
    unfold buildArray
    by_cases hi : i = idx
    . subst hi
      rw [buildArray_getD_lt f d rem (i + 1) (acc.push (f i)) i (by simp [hSz])]
      simp only [Array.getD, Array.size_push, hSz]
      have hlt : i < i + 1 := by omega
      simp only [hlt, reduceDIte]
      subst hSz
      exact Array.getElem_push_eq
    . exact buildArray_getD f d rem (idx + 1) (acc.push (f idx)) i
        (by simp [hSz]) (by omega) (by omega)

private theorem u32_eq_of_toNat_d {x : UInt32} {n : Nat} (h : x.toNat = n) :
    x = UInt32.ofNat n := by
  subst h; exact (UInt32.ofNat_toNat).symm

private theorem checkNonZeroName_ok {v nNames idx : UInt32} {sec : String}
    (h : checkNonZeroName v nNames sec idx = .ok ()) :
    0 < v.toNat /\ v.toNat < nNames.toNat := by
  unfold checkNonZeroName at h
  split at h
  . cases h
  . split at h
    . cases h
    . rename_i hLt hNz
      have hPos : 0 < v.toNat := by
        cases hv : v.toNat with
        | zero =>
          exfalso; apply hNz
          have heq : v = 0 := u32_eq_of_toNat_d hv
          simp [heq]
        | succ _ => omega
      exact (.intro hPos (by omega))

private theorem checkSliceRange_ok {s l lim idx : UInt32} {sec tgt : String}
    (h : checkSliceRange s l lim sec idx tgt = .ok ()) :
    s.toNat + l.toNat <= lim.toNat := by
  simp only [checkSliceRange] at h
  split at h
  . rename_i hc; simp at hc; exact hc.2
  . cases h

private theorem checkClosedExpr_ok {e nExprs idx : UInt32} {lbrs : Array UInt32}
    {sec : String} (h : checkClosedExpr e nExprs lbrs sec idx = .ok ()) :
    RawExprClosed lbrs nExprs.toNat e := by
  simp only [checkClosedExpr] at h
  split at h
  . cases h
  . split at h
    . cases h
    . rename_i hLt hZ
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hZ
      exact (.intro (by omega) hZ)

private theorem decodeNameWords_0 {bytes : ByteArray} {hdr : IrHeader} {a b c : UInt32} :
    decodeNameWords bytes hdr 0 a b c = .anon := rfl

private theorem decodeNameWords_1 {bytes : ByteArray} {hdr : IrHeader} {a b c : UInt32} :
    decodeNameWords bytes hdr 1 a b c =
      .str a ((decodeUtf8Slice bytes (hdr.stringsOff + b.toNat) c.toNat).getD "") := rfl

private theorem decodeNameWords_2 {bytes : ByteArray} {hdr : IrHeader} {a b c : UInt32} :
    decodeNameWords bytes hdr 2 a b c = .num a (u64FromLoHi b c) := rfl

private theorem decodeLevelWords_0 {a b : UInt32} : decodeLevelWords 0 a b = .zero := rfl
private theorem decodeLevelWords_1 {a b : UInt32} : decodeLevelWords 1 a b = .succ a := rfl
private theorem decodeLevelWords_2 {a b : UInt32} : decodeLevelWords 2 a b = .max a b := rfl
private theorem decodeLevelWords_3 {a b : UInt32} : decodeLevelWords 3 a b = .imax a b := rfl
private theorem decodeLevelWords_4 {a b : UInt32} : decodeLevelWords 4 a b = .param a := rfl

private theorem materialize_names_wf {bytes : ByteArray} {hdr : IrHeader}
    (hHdr : HeaderValid bytes hdr) (hAcyc : NamesAcyclic bytes hdr) :
    RawNamesWF (buildArray (decodeNameEntry bytes hdr) hdr.nNames.toNat 0 #[]) := by
  have hSz : (buildArray (decodeNameEntry bytes hdr) hdr.nNames.toNat 0 #[]).size =
      hdr.nNames.toNat := by
    rw [buildArray_size]; simp
  unfold RawNamesWF
  refine (.intro (by rw [hSz]; exact hHdr.2.2.2.2.2.2.1) (.intro ?_ ?_))
  . have hPos0 : 0 < hdr.nNames.toNat := hHdr.2.2.2.2.2.2.1
    rw [buildArray_getD (decodeNameEntry bytes hdr) .anon hdr.nNames.toNat 0 #[] 0 rfl
      (Nat.zero_le _) (by omega)]
    have hTag : readWord bytes (hdr.namesOff + 0 * nameStride) 0 = 0 := (hAcyc 0 hPos0).1 rfl
    unfold decodeNameEntry; dsimp only; rw [hTag, decodeNameWords_0]
  . intro i hPos hi
    rw [hSz] at hi
    rw [buildArray_getD (decodeNameEntry bytes hdr) .anon hdr.nNames.toNat 0 #[] i rfl
      (Nat.zero_le _) (by omega)]
    have .intro hOr hLt := (hAcyc i hi).2 hPos
    rcases hOr with h1 | h2
    . unfold decodeNameEntry; dsimp only; rw [h1, decodeNameWords_1]; exact hLt
    . unfold decodeNameEntry; dsimp only; rw [h2, decodeNameWords_2]; exact hLt

private theorem materialize_levels_wf {bytes : ByteArray} {hdr : IrHeader}
    (hHdr : HeaderValid bytes hdr) (hAcyc : LevelsAcyclic bytes hdr) :
    RawLevelsWF (buildArray (decodeLevelEntry bytes hdr) hdr.nLevels.toNat 0 #[])
      hdr.nNames.toNat := by
  have hSz : (buildArray (decodeLevelEntry bytes hdr) hdr.nLevels.toNat 0 #[]).size =
      hdr.nLevels.toNat := by
    rw [buildArray_size]; simp
  unfold RawLevelsWF
  refine (.intro (by rw [hSz]; exact hHdr.2.2.2.2.2.2.2.1) (.intro ?_ ?_))
  . have hPos0 : 0 < hdr.nLevels.toNat := hHdr.2.2.2.2.2.2.2.1
    rw [buildArray_getD (decodeLevelEntry bytes hdr) .zero hdr.nLevels.toNat 0 #[] 0 rfl
      (Nat.zero_le _) (by omega)]
    have hTag : readWord bytes (hdr.levelsOff + 0 * levelStride) 0 = 0 := (hAcyc 0 hPos0).1 rfl
    unfold decodeLevelEntry; dsimp only; rw [hTag, decodeLevelWords_0]
  . intro i hPos hi
    rw [hSz] at hi
    rw [buildArray_getD (decodeLevelEntry bytes hdr) .zero hdr.nLevels.toNat 0 #[] i rfl
      (Nat.zero_le _) (by omega)]
    rcases (hAcyc i hi).2 hPos with hCase1 | hCase2 | hCase3
    . have .intro h1 hLt := hCase1; unfold decodeLevelEntry; dsimp only; rw [h1, decodeLevelWords_1]; exact hLt
    . have .intro hOr (.intro ha hb) := hCase2; rcases hOr with h2 | h3
      . unfold decodeLevelEntry; dsimp only; rw [h2, decodeLevelWords_2]; exact .intro ha hb
      . unfold decodeLevelEntry; dsimp only; rw [h3, decodeLevelWords_3]; exact .intro ha hb
    . have .intro h4 (.intro hPosA hLtA) := hCase3; unfold decodeLevelEntry; dsimp only; rw [h4, decodeLevelWords_4]; exact .intro hPosA hLtA

private theorem exprEntry_wf_of_words {bytes : ByteArray} {hdr : IrHeader}
    {acc : Array UInt32} {i : Nat} {lbr : UInt32}
    (tag flags a b c d : UInt32)
    (hEnt : (match tag.toNat with
      | 0 | 1 => validateExprBVarSort hdr (UInt32.ofNat i) tag flags a b c d
      | 2 | 3 => validateExprConstApp hdr acc i tag flags a b c d
      | 4 | 5 => validateExprLamForall hdr acc i flags a b c d
      | 6 => validateExprLet hdr acc i flags a b c d
      | 7 | 8 | 9 => validateExprLitProj bytes hdr acc i tag flags a b c d
      | _ => .error (.invalidTag "exprs" (UInt32.ofNat i) tag)) = .ok lbr) :
    match decodeExprWords bytes hdr tag flags a b c d with
    | .bvar _ => True
    | .sort u => u.toNat < hdr.nLevels.toNat
    | .const n s l =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      s.toNat + l.toNat <= hdr.nLevelLists.toNat
    | .app f x => f.toNat < i /\ x.toNat < i
    | .lam n _ ty body => n.toNat < hdr.nNames.toNat /\ ty.toNat < i /\ body.toNat < i
    | .forallE n _ ty body => n.toNat < hdr.nNames.toNat /\ ty.toNat < i /\ body.toNat < i
    | .letE n _ ty val body =>
      n.toNat < hdr.nNames.toNat /\ ty.toNat < i /\ val.toNat < i /\ body.toNat < i
    | .litNat _ => True
    | .litStr _ => True
    | .proj tn _ s => 0 < tn.toNat /\ tn.toNat < hdr.nNames.toNat /\ s.toNat < i := by
  simp only [decodeExprWords, decodeExprLo, decodeExprHi]
  match htn : tag.toNat with
  | 0 => simp
  | 1 =>
    have hNe0 : (tag == 0) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at htn
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateExprBVarSort] at hEnt
    split at hEnt
    . cases hEnt
    . simp only [hNe0, Bool.false_eq_true, reduceIte] at hEnt
      split at hEnt
      . cases hEnt
      . omega
  | 2 =>
    have hEq2 : (tag == 2) = true := beq_iff_eq.mpr (u32_eq_of_toNat_d htn)
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateExprConstApp, hEq2, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . cases hnz : checkNonZeroName a hdr.nNames "exprs" (UInt32.ofNat i) with
      | error e => rw [hnz] at hEnt; cases hEnt
      | ok _ =>
        rw [hnz] at hEnt; dsimp only at hEnt
        cases hsl : checkSliceRange b c hdr.nLevelLists "exprs" (UInt32.ofNat i) "level_lists" with
        | error e => rw [hsl] at hEnt; cases hEnt
        | ok _ =>
          have h1 := checkNonZeroName_ok hnz
          exact (.intro h1.1 (.intro h1.2 (checkSliceRange_ok hsl)))
  | 3 =>
    have hNe2 : (tag == 2) = false := by
      apply beq_false_of_ne; intro h2; subst h2; simp at htn
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateExprConstApp, hNe2, Bool.false_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . split at hEnt
        . cases hEnt
        . exact (.intro (by omega) (by omega))
  | 4 =>
    simp only [Nat.le_refl, reduceIte]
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
            . exact (.intro (by omega) (.intro (by omega) (by omega)))
  | 5 =>
    simp only [Nat.reduceLeDiff, reduceIte]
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
            . exact (.intro (by omega) (.intro (by omega) (by omega)))
  | 6 =>
    simp only [Nat.reduceLeDiff, reduceIte]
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
            . exact (.intro (by omega) (.intro (by omega) (.intro (by omega) (by omega))))
  | 7 => simp
  | 8 => simp
  | 9 =>
    have hNe7 : (tag == 7) = false := by
      apply beq_false_of_ne; intro h7; subst h7; simp at htn
    have hNe8 : (tag == 8) = false := by
      apply beq_false_of_ne; intro h8; subst h8; simp at htn
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateExprLitProj, hNe7, hNe8, Bool.false_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . cases hnz : checkNonZeroName a hdr.nNames "exprs" (UInt32.ofNat i) with
      | error e => rw [hnz] at hEnt; cases hEnt
      | ok _ =>
        rw [hnz] at hEnt; dsimp only at hEnt
        split at hEnt
        . cases hEnt
        . have h1 := checkNonZeroName_ok hnz
          exact (.intro h1.1 (.intro h1.2 (by omega)))
  | _ + 10 => simp only [htn] at hEnt; cases hEnt

private theorem decodeExprEntry_wf {bytes : ByteArray} {hdr : IrHeader}
    {acc : Array UInt32} {i : Nat} {lbr : UInt32}
    (hEnt : validateExprEntry bytes hdr acc i = .ok lbr) :
    match decodeExprEntry bytes hdr i with
    | .bvar _ => True
    | .sort u => u.toNat < hdr.nLevels.toNat
    | .const n s l =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      s.toNat + l.toNat <= hdr.nLevelLists.toNat
    | .app f a => f.toNat < i /\ a.toNat < i
    | .lam n _ ty body => n.toNat < hdr.nNames.toNat /\ ty.toNat < i /\ body.toNat < i
    | .forallE n _ ty body => n.toNat < hdr.nNames.toNat /\ ty.toNat < i /\ body.toNat < i
    | .letE n _ ty val body =>
      n.toNat < hdr.nNames.toNat /\ ty.toNat < i /\ val.toNat < i /\ body.toNat < i
    | .litNat _ => True
    | .litStr _ => True
    | .proj tn _ s => 0 < tn.toNat /\ tn.toNat < hdr.nNames.toNat /\ s.toNat < i := by
  simp only [validateExprEntry] at hEnt
  simp only [decodeExprEntry]
  exact exprEntry_wf_of_words _ _ _ _ _ _ hEnt

private theorem validateNamedTyVal_ok {hdr : IrHeader} {lbrs : Array UInt32}
    {id32 a b c d e : UInt32}
    (h : validateNamedTyVal hdr lbrs id32 a b c d e = .ok ()) :
    0 < a.toNat /\ a.toNat < hdr.nNames.toNat /\
    b.toNat + c.toNat <= hdr.nNameLists.toNat /\
    RawExprClosed lbrs hdr.nExprs.toNat d /\
    RawExprClosed lbrs hdr.nExprs.toNat e := by
  unfold validateNamedTyVal at h
  cases h1 : checkNonZeroName a hdr.nNames "decls" id32 with
  | error err => rw [h1] at h; cases h
  | ok u1 =>
    cases u1; rw [h1] at h; dsimp only at h
    cases h2 : checkSliceRange b c hdr.nNameLists "decls" id32 "name_lists" with
    | error err => rw [h2] at h; cases h
    | ok u2 =>
      cases u2; rw [h2] at h; dsimp only at h
      cases h3 : checkClosedExpr d hdr.nExprs lbrs "decls" id32 with
      | error err => rw [h3] at h; cases h
      | ok u3 =>
        cases u3; rw [h3] at h; dsimp only at h
        have hn := checkNonZeroName_ok h1
        exact (.intro hn.1 (.intro hn.2 (.intro (checkSliceRange_ok h2) (.intro (checkClosedExpr_ok h3) (checkClosedExpr_ok h)))))

private theorem declEntry_wf_of_words {hdr : IrHeader}
    {lbrs : Array UInt32} {i : Nat}
    (tag flags a b c d e f : UInt32)
    (hEnt : (match tag.toNat with
      | 0 | 1 => validateDeclAxiomDef hdr lbrs (UInt32.ofNat i) tag flags a b c d e f
      | 2 | 3 | 4 => validateDeclThmOpaqueQuot hdr lbrs (UInt32.ofNat i) tag flags a b c d e f
      | 5 | 6 => validateDeclIndMut hdr (UInt32.ofNat i) tag flags a b c d e f
      | _ => .error (.invalidTag "decls" (UInt32.ofNat i) tag)) = .ok ()) :
    match decodeDeclWords tag flags a b c d e f with
    | .axiomDecl n ls ll ty _ =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty
    | .defDecl n ls ll ty val _ _ =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty /\
      RawExprClosed lbrs hdr.nExprs.toNat val
    | .thmDecl n ls ll ty val =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty /\
      RawExprClosed lbrs hdr.nExprs.toNat val
    | .opaqueDecl n ls ll ty val _ =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty /\
      RawExprClosed lbrs hdr.nExprs.toNat val
    | .quotDecl => True
    | .inductDecl ls ll _ is il _ =>
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      0 < il.toNat /\ is.toNat + il.toNat <= hdr.nIndTypes.toNat
    | .mutualDefDecl ms ml =>
      0 < ml.toNat /\ ms.toNat + ml.toNat <= hdr.nMutDefs.toNat := by
  simp only [decodeDeclWords, decodeDeclLo, decodeDeclHi]
  match htn : tag.toNat with
  | 0 =>
    have hEq0 : (tag == 0) = true := beq_iff_eq.mpr (u32_eq_of_toNat_d htn)
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateDeclAxiomDef, hEq0, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . cases h1 : checkNonZeroName a hdr.nNames "decls" (UInt32.ofNat i) with
        | error err => rw [h1] at hEnt; cases hEnt
        | ok u1 =>
          cases u1; rw [h1] at hEnt; dsimp only at hEnt
          cases h2 : checkSliceRange b c hdr.nNameLists "decls" (UInt32.ofNat i) "name_lists" with
          | error err => rw [h2] at hEnt; cases hEnt
          | ok u2 =>
            cases u2; rw [h2] at hEnt; dsimp only at hEnt
            have hn := checkNonZeroName_ok h1
            exact (.intro hn.1 (.intro hn.2 (.intro (checkSliceRange_ok h2) (checkClosedExpr_ok hEnt))))
  | 1 =>
    have hNe0 : (tag == 0) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at htn
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateDeclAxiomDef, hNe0, Bool.false_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . split at hEnt
        . cases hEnt
        . split at hEnt
          . cases hEnt
          . exact validateNamedTyVal_ok hEnt
  | 2 =>
    have hEq2 : (tag == 2) = true := beq_iff_eq.mpr (u32_eq_of_toNat_d htn)
    simp only [Nat.le_refl, reduceIte]
    simp only [htn, validateDeclThmOpaqueQuot, hEq2, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . exact validateNamedTyVal_ok hEnt
  | 3 =>
    have hNe2 : (tag == 2) = false := by
      apply beq_false_of_ne; intro h2; subst h2; simp at htn
    have hEq3 : (tag == 3) = true := beq_iff_eq.mpr (u32_eq_of_toNat_d htn)
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateDeclThmOpaqueQuot, hNe2, hEq3, Bool.false_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . exact validateNamedTyVal_ok hEnt
  | 4 => simp
  | 5 =>
    have hEq5 : (tag == 5) = true := beq_iff_eq.mpr (u32_eq_of_toNat_d htn)
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateDeclIndMut, hEq5, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . cases h1 : checkSliceRange a b hdr.nNameLists "decls" (UInt32.ofNat i) "name_lists" with
        | error err => rw [h1] at hEnt; cases hEnt
        | ok u1 =>
          cases u1; rw [h1] at hEnt; dsimp only at hEnt
          split at hEnt
          . cases hEnt
          . rename_i hNe0
            have hPos : 0 < e.toNat := by
              cases hv : e.toNat with
              | zero =>
                exfalso; apply hNe0
                have heq := u32_eq_of_toNat_d hv
                simp [heq]
              | succ _ => omega
            exact (.intro (checkSliceRange_ok h1) (.intro hPos (checkSliceRange_ok hEnt)))
  | 6 =>
    have hNe5 : (tag == 5) = false := by
      apply beq_false_of_ne; intro h5; subst h5; simp at htn
    simp only [Nat.reduceLeDiff, reduceIte]
    simp only [htn, validateDeclIndMut, hNe5, Bool.false_eq_true, reduceIte] at hEnt
    split at hEnt
    . cases hEnt
    . split at hEnt
      . cases hEnt
      . rename_i hNe0
        have hPos : 0 < b.toNat := by
          cases hv : b.toNat with
          | zero =>
            exfalso; apply hNe0
            have heq := u32_eq_of_toNat_d hv
            simp [heq]
          | succ _ => omega
        exact (.intro hPos (checkSliceRange_ok hEnt))
  | _ + 7 => simp only [htn] at hEnt; cases hEnt

private theorem decodeDeclEntry_wf {bytes : ByteArray} {hdr : IrHeader}
    {lbrs : Array UInt32} {i : Nat}
    (hEnt : validateDeclEntry bytes hdr lbrs i = .ok ()) :
    match decodeDeclEntry bytes hdr i with
    | .axiomDecl n ls ll ty _ =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty
    | .defDecl n ls ll ty val _ _ =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty /\
      RawExprClosed lbrs hdr.nExprs.toNat val
    | .thmDecl n ls ll ty val =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty /\
      RawExprClosed lbrs hdr.nExprs.toNat val
    | .opaqueDecl n ls ll ty val _ =>
      0 < n.toNat /\ n.toNat < hdr.nNames.toNat /\
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      RawExprClosed lbrs hdr.nExprs.toNat ty /\
      RawExprClosed lbrs hdr.nExprs.toNat val
    | .quotDecl => True
    | .inductDecl ls ll _ is il _ =>
      ls.toNat + ll.toNat <= hdr.nNameLists.toNat /\
      0 < il.toNat /\ is.toNat + il.toNat <= hdr.nIndTypes.toNat
    | .mutualDefDecl ms ml =>
      0 < ml.toNat /\ ms.toNat + ml.toNat <= hdr.nMutDefs.toNat := by
  simp only [validateDeclEntry] at hEnt
  simp only [decodeDeclEntry]
  exact declEntry_wf_of_words _ _ _ _ _ _ _ _ hEnt

private theorem materialize_decls_wf {bytes : ByteArray} {hdr : IrHeader}
    {lbrs : Array UInt32} (hClosed : DeclsClosed bytes hdr lbrs) :
    RawDeclsWF (materializeEnv bytes hdr lbrs) := by
  have (.intro _ (.intro hC (.intro hT (.intro hM hD)))) := hClosed
  have hSzN : (materializeEnv bytes hdr lbrs).names.size = hdr.nNames.toNat := by
    simp [materializeEnv, buildArray_size]
  have hSzNL : (materializeEnv bytes hdr lbrs).nameLists.size = hdr.nNameLists.toNat := by
    simp [materializeEnv, buildArray_size]
  have hSzE : (materializeEnv bytes hdr lbrs).exprs.size = hdr.nExprs.toNat := by
    simp [materializeEnv, buildArray_size]
  have hSzC : (materializeEnv bytes hdr lbrs).indCtors.size = hdr.nIndCtors.toNat := by
    simp [materializeEnv, buildArray_size]
  have hSzT : (materializeEnv bytes hdr lbrs).indTypes.size = hdr.nIndTypes.toNat := by
    simp [materializeEnv, buildArray_size]
  have hSzM : (materializeEnv bytes hdr lbrs).mutDefs.size = hdr.nMutDefs.toNat := by
    simp [materializeEnv, buildArray_size]
  have hSzD : (materializeEnv bytes hdr lbrs).decls.size = hdr.nDecls.toNat := by
    simp [materializeEnv, buildArray_size]
  refine (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
  . intro i hi
    unfold RawIndCtorWF
    rw [hSzC] at hi
    rw [hSzN, hSzE]
    have hGet : (materializeEnv bytes hdr lbrs).indCtors.getD i (.mk 0 0) =
        decodeIndCtorEntry bytes hdr i :=
      buildArray_getD _ _ _ 0 #[] i rfl (Nat.zero_le _) (by omega)
    rw [hGet]
    have he := hC i hi
    simp only [validateIndCtorEntry] at he
    cases h1 : checkNonZeroName (readWord bytes (hdr.indCtorsOff + i * indCtorStride) 0)
        hdr.nNames "ind_ctors" (UInt32.ofNat i) with
    | error e => rw [h1] at he; cases he
    | ok u1 =>
      cases u1; rw [h1] at he; dsimp only at he
      have hn := checkNonZeroName_ok h1
      exact (.intro hn.1 (.intro hn.2 (checkClosedExpr_ok he)))
  . intro i hi
    unfold RawIndTypeWF
    rw [hSzT] at hi
    rw [hSzN, hSzE, hSzC]
    have hGet : (materializeEnv bytes hdr lbrs).indTypes.getD i (.mk 0 0 0 0) =
        decodeIndTypeEntry bytes hdr i :=
      buildArray_getD _ _ _ 0 #[] i rfl (Nat.zero_le _) (by omega)
    rw [hGet]
    have he := hT i hi
    simp only [validateIndTypeEntry] at he
    cases h1 : checkNonZeroName (readWord bytes (hdr.indTypesOff + i * indTypeStride) 0)
        hdr.nNames "ind_types" (UInt32.ofNat i) with
    | error e => rw [h1] at he; cases he
    | ok u1 =>
      cases u1; rw [h1] at he; dsimp only at he
      cases h2 : checkClosedExpr (readWord bytes (hdr.indTypesOff + i * indTypeStride) 1)
          hdr.nExprs lbrs "ind_types" (UInt32.ofNat i) with
      | error e => rw [h2] at he; cases he
      | ok u2 =>
        cases u2; rw [h2] at he; dsimp only at he
        have hn := checkNonZeroName_ok h1
        exact (.intro hn.1 (.intro hn.2 (.intro (checkClosedExpr_ok h2) (checkSliceRange_ok he))))
  . intro i hi
    unfold RawMutDefWF
    rw [hSzM] at hi
    rw [hSzN, hSzNL, hSzE]
    have hGet : (materializeEnv bytes hdr lbrs).mutDefs.getD i
        (.mk 0 0 0 0 0 .opaqueHint .safe) = decodeMutDefEntry bytes hdr i :=
      buildArray_getD _ _ _ 0 #[] i rfl (Nat.zero_le _) (by omega)
    rw [hGet]
    have he := hM i hi
    simp only [validateMutDefEntry] at he
    cases h1 : checkNonZeroName (readWord bytes (hdr.mutDefsOff + i * mutDefStride) 0)
        hdr.nNames "mut_defs" (UInt32.ofNat i) with
    | error e => rw [h1] at he; cases he
    | ok u1 =>
      cases u1; rw [h1] at he; dsimp only at he
      cases h2 : checkSliceRange (readWord bytes (hdr.mutDefsOff + i * mutDefStride) 1)
          (readWord bytes (hdr.mutDefsOff + i * mutDefStride) 2)
          hdr.nNameLists "mut_defs" (UInt32.ofNat i) "name_lists" with
      | error e => rw [h2] at he; cases he
      | ok u2 =>
        cases u2; rw [h2] at he; dsimp only at he
        cases h3 : checkClosedExpr (readWord bytes (hdr.mutDefsOff + i * mutDefStride) 3)
            hdr.nExprs lbrs "mut_defs" (UInt32.ofNat i) with
        | error e => rw [h3] at he; cases he
        | ok u3 =>
          cases u3; rw [h3] at he; dsimp only at he
          cases h4 : checkClosedExpr (readWord bytes (hdr.mutDefsOff + i * mutDefStride) 4)
              hdr.nExprs lbrs "mut_defs" (UInt32.ofNat i) with
          | error e => rw [h4] at he; cases he
          | ok _ =>
            have hn := checkNonZeroName_ok h1
            exact (.intro hn.1 (.intro hn.2 (.intro (checkSliceRange_ok h2) (.intro (checkClosedExpr_ok h3) (checkClosedExpr_ok h4)))))
  . intro i hi
    unfold RawDeclEntryWF
    rw [hSzD] at hi
    have hGet : (materializeEnv bytes hdr lbrs).decls.getD i .quotDecl =
        decodeDeclEntry bytes hdr i :=
      buildArray_getD _ _ _ 0 #[] i rfl (Nat.zero_le _) (by omega)
    rw [hGet, hSzN, hSzNL, hSzE, hSzT, hSzM]
    exact decodeDeclEntry_wf (hD i hi)

/-- Main decoder theorem: validation implies `decodeLkir` succeeds with a well-formed `RawEnv`. -/
theorem validate_implies_decode_some {bytes : ByteArray} {hdr : IrHeader}
    (hVal : validateLkir bytes = .ok hdr) :
    exists rawEnv, decodeLkir bytes = some rawEnv /\ RawEnvWF rawEnv := by
  have (.intro lbrs hw) := validateLkir_iff_exists_lbrs.mp hVal
  have hClosed := validate_decls_closed hw
  have (.intro hP (.intro hS (.intro h14 (.intro hExprs _)))) := validateLkirWithLbrs_parts hw
  have hHdr := parseHeader_sound hP hS
  have (.intro hNames (.intro hLvls (.intro hLL hNL))) := validateTables1to4_parts h14
  refine (.intro (materializeEnv bytes hdr lbrs) (.intro ?_ ?_))
  . unfold decodeLkir; rw [hw]
  . refine
      { versionEq := hHdr.2.2.1
        flagsZero := hHdr.2.2.2.1
        namesSize := by simp [materializeEnv, buildArray_size]
        levelsSize := by simp [materializeEnv, buildArray_size]
        levelListsSize := by simp [materializeEnv, buildArray_size]
        nameListsSize := by simp [materializeEnv, buildArray_size]
        exprsSize := by simp [materializeEnv, buildArray_size]
        lbrsSize := hClosed.1
        indCtorsSize := by simp [materializeEnv, buildArray_size]
        indTypesSize := by simp [materializeEnv, buildArray_size]
        mutDefsSize := by simp [materializeEnv, buildArray_size]
        declsSize := by simp [materializeEnv, buildArray_size]
        namesWF := materialize_names_wf hHdr (validate_names_acyclic hVal)
        levelsWF := by
          have h := materialize_levels_wf hHdr (validate_levels_acyclic hVal)
          simp only [materializeEnv, buildArray_size, Array.size_empty, Nat.zero_add]
          exact h
        levelListsWF := ?_
        nameListsWF := ?_
        exprsWF := ?_
        declsWF := materialize_decls_wf hClosed }
    . intro i hi
      simp only [materializeEnv, buildArray_size, Array.size_empty, Nat.zero_add] at hi |-
      have hGet := buildArray_getD (decodeU32Entry bytes hdr.levelListsOff) 0
        hdr.nLevelLists.toNat 0 #[] i rfl (Nat.zero_le _) (by omega)
      rw [hGet]
      have he := checkRange_ok _ _ 0 hLL i (Nat.zero_le _) (by omega)
      simp only [validateLevelListEntry] at he
      split at he
      . cases he
      . unfold decodeU32Entry; omega
    . intro i hi
      simp only [materializeEnv, buildArray_size, Array.size_empty, Nat.zero_add] at hi |-
      have hGet := buildArray_getD (decodeU32Entry bytes hdr.nameListsOff) 0
        hdr.nNameLists.toNat 0 #[] i rfl (Nat.zero_le _) (by omega)
      rw [hGet]
      have he := checkRange_ok _ _ 0 hNL i (Nat.zero_le _) (by omega)
      simp only [validateNameListEntry] at he
      exact checkNonZeroName_ok he
    . intro i hi
      simp only [materializeEnv, buildArray_size, Array.size_empty, Nat.zero_add] at hi |-
      have hGet := buildArray_getD (decodeExprEntry bytes hdr) (.bvar 0)
        hdr.nExprs.toNat 0 #[] i rfl (Nat.zero_le _) (by omega)
      rw [hGet]
      have (.intro (acc') (.intro _ (.intro _ hEnt))) := validateExprsLoop_entries bytes hdr hdr.nExprs.toNat 0 #[] lbrs rfl hExprs i
        (Nat.zero_le _) (by omega)
      exact decodeExprEntry_wf hEnt

/-- Checking `checkUniqueList raw.declaredNameIds` guarantees `RawEnvUniqueNames raw`. -/
theorem validate_unique_raw_names {raw : RawEnv}
    (h : checkUniqueList raw.declaredNameIds = true) :
    RawEnvUniqueNames raw :=
  validate_unique_names raw.declaredNameIds h

end LambKernel.IR
