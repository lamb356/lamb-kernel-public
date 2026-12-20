import LambKernel.Arena.WordMem

/-!
Primitive 3: `InternPool` over flat `Array UInt32`.
Canonical interning of packed UTF-8 byte slices (4 bytes/word, little-endian)
and hierarchical Lean `Name` DAG nodes (`Anon = 0`, `Str`, `Num`) with O(1)
handle equality, acyclicity `parent < id`, and bijective denotation.
-/

namespace LambKernel.Arena

/-- Abstract hierarchical Lean name. -/
inductive AName where
  | anon
  | str (parent : AName) (bytes : ByteArray)
  | num (parent : AName) (n : UInt64)
  deriving Inhabited

/-- Single-step decoded view of an interned name node. -/
inductive NameView where
  | anon
  | str (parent : Nat) (bytes : ByteArray)
  | num (parent : Nat) (n : UInt64)
  deriving Inhabited

/-- Constant node stride (4 words: `[tag, parent, payloadA, payloadB]`). -/
def nameNodeWords : Nat := 4

def nameTagAnon : UInt32 := 0
def nameTagStr : UInt32 := 1
def nameTagNum : UInt32 := 2
def u32Base : Nat := 4294967296

/-- Byte-array equality check via underlying byte array data. -/
def byteArrayEq (a b : ByteArray) : Bool :=
  a.data == b.data

theorem byteArray_ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

theorem byteArrayEq_iff (a b : ByteArray) : byteArrayEq a b = true <-> a = b := by
  unfold byteArrayEq
  constructor
  . intro h
    exact byteArray_ext_data (beq_iff_eq.mp h)
  . intro h
    subst h
    exact beq_iff_eq.mpr rfl

/-- Pack 4 bytes (little-endian) into one `UInt32` word. -/
def pack4 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))

/-- Extract byte `lane` (`0..3`, little-endian) from a `UInt32` word. -/
def unpackByte (w : UInt32) (lane : Nat) : UInt8 :=
  UInt8.ofNat ((w.toNat / (256 ^ lane)) % 256)

/-- Safe byte read with default 0. -/
def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs.data[i] else 0

/-- Number of `UInt32` words needed to hold `byteLen` packed bytes. -/
def bytesWordCount (byteLen : Nat) : Nat :=
  (byteLen + 3) / 4

/-- Pack one 4-byte word at word index `k` from `bs`. -/
def packWordAt (bs : ByteArray) (k : Nat) : UInt32 :=
  pack4 (byteAt bs (4 * k)) (byteAt bs (4 * k + 1))
    (byteAt bs (4 * k + 2)) (byteAt bs (4 * k + 3))

/-- Pack a `ByteArray` into a contiguous list of `UInt32` words. -/
def packBytes (bs : ByteArray) : List UInt32 :=
  (List.range (bytesWordCount bs.size)).map (packWordAt bs)

/-- Read `byteLen` packed bytes starting at word offset `wordOff`. -/
def readPackedBytes (m : Mem) (wordOff byteLen : Nat) : ByteArray :=
  ByteArray.mk (Array.mk ((List.range byteLen).map (fun i =>
    unpackByte (readWord m (wordOff + i / 4)) (i % 4))))

/-- Split a `UInt64` into low and high `UInt32` halves. -/
def splitU64Lo (n : UInt64) : UInt32 :=
  UInt32.ofNat (n.toNat % u32Base)

def splitU64Hi (n : UInt64) : UInt32 :=
  UInt32.ofNat (n.toNat / u32Base)

/-- Reconstruct a `UInt64` from low and high `UInt32` halves. -/
def joinU64 (lo hi : UInt32) : UInt64 :=
  UInt64.ofNat (lo.toNat + u32Base * hi.toNat)

/-- Flat-arena state for `InternPool` (disjoint node slab + packed byte slab). -/
structure InternState where
  nodesBase : Nat
  nodesCap : Nat
  count : Nat
  bytesBase : Nat
  bytesCap : Nat
  bytesTop : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Memory region holding 4-word name nodes. -/
def InternState.nodesRegion (p : InternState) : Region :=
  Region.mk p.nodesBase (nameNodeWords * p.nodesCap)

/-- Memory region holding packed UTF-8 bytes. -/
def InternState.bytesRegion (p : InternState) : Region :=
  Region.mk p.bytesBase p.bytesCap

/-- Read the 4 words of node `id`. -/
def nodeOff (p : InternState) (id : Nat) : Nat :=
  p.nodesBase + nameNodeWords * id

/-- Decode a single name node step (`Option NameView`). -/
def getName (m : Mem) (p : InternState) (id : Nat) : Option NameView :=
  if id < p.count then
    let off := nodeOff p id
    let tag := readWord m off
    let par := (readWord m (off + 1)).toNat
    let a := readWord m (off + 2)
    let b := readWord m (off + 3)
    if tag == nameTagAnon then some .anon
    else if tag == nameTagStr then
      some (.str par (readPackedBytes m (p.bytesBase + a.toNat) b.toNat))
    else if tag == nameTagNum then
      some (.num par (joinU64 a b))
    else none
  else none

/-- Fuel-bounded recursive denotation of a name handle into `AName`. -/
def denoteNameFuel (m : Mem) (p : InternState) : Nat -> Nat -> AName
  | 0, _ => .anon
  | fuel + 1, id =>
    match getName m p id with
    | some .anon => .anon
    | some (.str par bs) => .str (denoteNameFuel m p fuel par) bs
    | some (.num par n) => .num (denoteNameFuel m p fuel par) n
    | none => .anon

/-- Total denotation of a name handle into `AName`. -/
def denoteName (m : Mem) (p : InternState) (id : Nat) : AName :=
  denoteNameFuel m p (id + 1) id

/-- Initialize an `InternPool` with `id = 0` set to `Name.anon`. -/
def internInit (m : Mem) (nodesBase nodesCap bytesBase bytesCap : Nat) :
    Except ErrorKind (Prod Mem InternState) :=
  if 1 <= nodesCap /\ nodesBase + nameNodeWords * nodesCap <= m.size /\
      bytesBase + bytesCap <= m.size then
    let m' := writeWords m nodesBase [nameTagAnon, 0, 0, 0]
    .ok (m', {
      nodesBase := nodesBase, nodesCap := nodesCap, count := 1,
      bytesBase := bytesBase, bytesCap := bytesCap, bytesTop := 0
    })
  else
    .error .arenaOom

/-- Search `0..k` for an existing `str` node matching `(parent, bytes)`. -/
def findStrAux (m : Mem) (p : InternState) (parent : Nat) (bs : ByteArray) :
    Nat -> Option Nat
  | 0 => none
  | k + 1 =>
    match getName m p k with
    | none => findStrAux m p parent bs k
    | some .anon => findStrAux m p parent bs k
    | some (.str par bs') =>
      if par == parent && byteArrayEq bs' bs then some k
      else findStrAux m p parent bs k
    | some (.num _ _) => findStrAux m p parent bs k

/-- Search `0..k` for an existing `num` node matching `(parent, n)`. -/
def findNumAux (m : Mem) (p : InternState) (parent : Nat) (n : UInt64) :
    Nat -> Option Nat
  | 0 => none
  | k + 1 =>
    match getName m p k with
    | none => findNumAux m p parent n k
    | some .anon => findNumAux m p parent n k
    | some (.str _ _) => findNumAux m p parent n k
    | some (.num par n') =>
      if par == parent && n' == n then some k
      else findNumAux m p parent n k

/-- Intern a `Name.str parent bytes` node; deduplicates or appends cleanly. -/
def internStr (m : Mem) (p : InternState) (parent : Nat) (bs : ByteArray) :
    Except ErrorKind (Prod Nat (Prod Mem InternState)) :=
  if parent < p.count then
    match findStrAux m p parent bs p.count with
    | some id => .ok (id, m, p)
    | none =>
      let words := packBytes bs
      if p.count < p.nodesCap /\ p.bytesTop + words.length <= p.bytesCap /\
          parent < u32Base /\ p.bytesTop < u32Base /\ bs.size < u32Base then
        .ok (p.count,
          writeWords (writeWords m (p.bytesBase + p.bytesTop) words) (nodeOff p p.count)
            [nameTagStr, UInt32.ofNat parent, UInt32.ofNat p.bytesTop, UInt32.ofNat bs.size],
          { p with count := p.count + 1, bytesTop := p.bytesTop + words.length })
      else .error .arenaOom
  else .error .malformedIr

/-- Intern a `Name.num parent n` node; deduplicates or appends cleanly. -/
def internNum (m : Mem) (p : InternState) (parent : Nat) (n : UInt64) :
    Except ErrorKind (Prod Nat (Prod Mem InternState)) :=
  if parent < p.count then
    match findNumAux m p parent n p.count with
    | some id => .ok (id, m, p)
    | none =>
      if p.count < p.nodesCap /\ parent < u32Base then
        .ok (p.count,
          writeWords m (nodeOff p p.count)
            [nameTagNum, UInt32.ofNat parent, splitU64Lo n, splitU64Hi n],
          { p with count := p.count + 1 })
      else .error .arenaOom
  else .error .malformedIr

/-- Per-node well-formedness predicate (bounds, valid tag, acyclicity). -/
def NameNodeWF (m : Mem) (p : InternState) (id : Nat) : Prop :=
  let off := nodeOff p id
  let tag := readWord m off
  let par := (readWord m (off + 1)).toNat
  let a := (readWord m (off + 2)).toNat
  let b := (readWord m (off + 3)).toNat
  (id = 0 <-> tag = nameTagAnon) /\
  (tag = nameTagAnon \/
   (tag = nameTagStr /\ par < id /\ a + bytesWordCount b <= p.bytesTop) \/
   (tag = nameTagNum /\ par < id))

/-- Representation invariant for `InternPool`. -/
structure InternInv (m : Mem) (p : InternState) : Prop where
  countPos : 1 <= p.count
  countCap : p.count <= p.nodesCap
  nodesInBounds : p.nodesBase + nameNodeWords * p.nodesCap <= m.size
  bytesTopCap : p.bytesTop <= p.bytesCap
  bytesInBounds : p.bytesBase + p.bytesCap <= m.size
  disjoint : Region.Disjoint p.nodesRegion p.bytesRegion
  nodesWF : forall id, id < p.count -> NameNodeWF m p id
  unique : forall id1 id2, id1 < p.count -> id2 < p.count ->
    getName m p id1 = getName m p id2 -> id1 = id2

/-! ### Byte packing and `UInt64` round-trip lemmas -/

theorem unpackByte_pack4 (b0 b1 b2 b3 : UInt8) (lane : Nat) (hl : lane < 4) :
    unpackByte (pack4 b0 b1 b2 b3) lane =
      if lane = 0 then b0 else if lane = 1 then b1 else if lane = 2 then b2 else b3 := by
  have h0 : b0.toNat < 256 := b0.toFin.isLt
  have h1 : b1.toNat < 256 := b1.toFin.isLt
  have h2 : b2.toNat < 256 := b2.toFin.isLt
  have h3 : b3.toNat < 256 := b3.toFin.isLt
  have hsum : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < u32Base := by
    unfold u32Base; omega
  have hToNat : (pack4 b0 b1 b2 b3).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    unfold pack4
    exact u32_toNat_ofNat_lt _ hsum
  unfold unpackByte
  rw [hToNat]
  match lane with
  | 0 =>
    have hval : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 256 ^ 0 % 256 =
        b0.toNat := by omega
    rw [hval]; exact UInt8.ofNat_toNat
  | 1 =>
    have hval : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 256 ^ 1 % 256 =
        b1.toNat := by omega
    rw [hval]; exact UInt8.ofNat_toNat
  | 2 =>
    have hval : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 256 ^ 2 % 256 =
        b2.toNat := by omega
    rw [hval]; exact UInt8.ofNat_toNat
  | 3 =>
    have hval : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 256 ^ 3 % 256 =
        b3.toNat := by omega
    rw [hval]; exact UInt8.ofNat_toNat
  | _ + 4 => omega

theorem packBytes_length (bs : ByteArray) :
    (packBytes bs).length = bytesWordCount bs.size := by
  simp [packBytes]

theorem readPackedBytes_congr (m1 m2 : Mem) (wordOff byteLen : Nat)
    (h : forall k, k < bytesWordCount byteLen ->
      readWord m1 (wordOff + k) = readWord m2 (wordOff + k)) :
    readPackedBytes m1 wordOff byteLen = readPackedBytes m2 wordOff byteLen := by
  apply byteArray_ext_data
  apply Array.ext
  . simp [readPackedBytes]
  . intro i hi1 hi2
    have hlt : i < byteLen := by simpa [readPackedBytes] using hi1
    have hk : i / 4 < bytesWordCount byteLen := by unfold bytesWordCount; omega
    simp [readPackedBytes, h (i / 4) hk]

theorem readPackedBytes_writeWords_packBytes (m : Mem) (wordOff : Nat) (bs : ByteArray)
    (hb : wordOff + bytesWordCount bs.size <= m.size) :
    readPackedBytes (writeWords m wordOff (packBytes bs)) wordOff bs.size = bs := by
  apply byteArray_ext_data
  apply Array.ext
  . simp [readPackedBytes]
  . intro i hi1 hi2
    have hlt : i < bs.size := by simpa [readPackedBytes] using hi1
    simp [readPackedBytes]
    have hk : i / 4 < (packBytes bs).length := by
      rw [packBytes_length]; unfold bytesWordCount; omega
    have hb' : wordOff + (packBytes bs).length <= m.size := by
      rw [packBytes_length]; exact hb
    rw [readWord_writeWords_in m wordOff (i / 4) (packBytes bs) hk hb']
    have hget : (packBytes bs)[i / 4] = packWordAt bs (i / 4) := by
      simp [packBytes]
    rw [hget]
    unfold packWordAt
    have hmod : i % 4 < 4 := Nat.mod_lt i (by omega)
    rw [unpackByte_pack4 _ _ _ _ (i % 4) hmod]
    have hdiv : 4 * (i / 4) + i % 4 = i := by omega
    have hcase : forall r, r = i % 4 -> r < 4 ->
        (if r = 0 then byteAt bs (4 * (i / 4))
         else if r = 1 then byteAt bs (4 * (i / 4) + 1)
         else if r = 2 then byteAt bs (4 * (i / 4) + 2)
         else byteAt bs (4 * (i / 4) + 3)) = bs.data[i] := by
      intro r hr hrl
      have hidx : 4 * (i / 4) + r = i := by omega
      match r with
      | 0 =>
        have hi0 : 4 * (i / 4) = i := by omega
        simp [byteAt, hi0, hlt]
      | 1 =>
        have hi1' : 4 * (i / 4) + 1 = i := by omega
        simp [byteAt, hi1', hlt]
      | 2 =>
        have hi2' : 4 * (i / 4) + 2 = i := by omega
        simp [byteAt, hi2', hlt]
      | 3 =>
        have hi3' : 4 * (i / 4) + 3 = i := by omega
        simp [byteAt, hi3', hlt]
      | _ + 4 => omega
    exact hcase (i % 4) rfl hmod

theorem joinU64_split (n : UInt64) : joinU64 (splitU64Lo n) (splitU64Hi n) = n := by
  have hn : n.toNat < u32Base * u32Base := u64_toNat_lt n
  have hlo : (splitU64Lo n).toNat = n.toNat % u32Base := by
    unfold splitU64Lo
    exact u32_toNat_ofNat_lt _ (Nat.mod_lt n.toNat (by unfold u32Base; omega))
  have hhi : (splitU64Hi n).toNat = n.toNat / u32Base := by
    unfold splitU64Hi
    have hdiv : n.toNat / u32Base < u32Base := by unfold u32Base at hn; unfold u32Base; omega
    exact u32_toNat_ofNat_lt _ hdiv
  unfold joinU64
  rw [hlo, hhi]
  have heq : n.toNat % u32Base + u32Base * (n.toNat / u32Base) = n.toNat := by
    have hdm := Nat.div_add_mod n.toNat u32Base
    omega
  rw [heq]
  exact UInt64.ofNat_toNat

/-! ### Acyclicity, anon characterization, and bijective denotation -/

theorem intern_id_zero_iff_anon (hInv : InternInv m p) {nid : Nat} (hid : nid < p.count) :
    nid = 0 <-> denoteName m p nid = .anon := by
  have hwf := hInv.nodesWF nid hid
  constructor
  . intro h0
    subst h0
    have htag : readWord m (nodeOff p 0) = nameTagAnon := hwf.1.mp rfl
    unfold denoteName denoteNameFuel getName
    simp [hid, htag]
  . intro hden
    unfold denoteName denoteNameFuel at hden
    unfold getName at hden
    simp only [hid, ite_true] at hden
    rcases hwf.2 with h0 | h1 | h2
    . exact hwf.1.mpr h0
    . simp [h1.1, nameTagStr, nameTagAnon] at hden
    . simp [h2.1, nameTagNum, nameTagStr, nameTagAnon] at hden

theorem intern_parent_lt (hInv : InternInv m p) {nid : Nat} (hid : nid < p.count) :
    match getName m p nid with
    | some .anon => nid = 0
    | some (.str par _) => par < nid
    | some (.num par _) => par < nid
    | none => False := by
  have hwf := hInv.nodesWF nid hid
  unfold getName
  simp only [hid, ite_true]
  rcases hwf.2 with h0 | h1 | h2
  . rw [h0]
    have h00 : (nameTagAnon == nameTagAnon) = true := rfl
    simp only [h00, ite_true]
    exact hwf.1.mpr h0
  . simp [h1.1, nameTagStr, nameTagAnon, h1.2.1]
  . simp [h2.1, nameTagNum, nameTagAnon, nameTagStr, h2.2]

theorem denoteNameFuel_indep (hInv : InternInv m p) :
    forall fuel1 fuel2 nid, nid < p.count -> nid < fuel1 -> nid < fuel2 ->
      denoteNameFuel m p fuel1 nid = denoteNameFuel m p fuel2 nid := by
  intro fuel1
  induction fuel1 with
  | zero => intro _ _ _ h1 _; omega
  | succ f1 ih =>
    intro fuel2 nid hid h1 h2
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      unfold denoteNameFuel
      have hpar := intern_parent_lt hInv hid
      cases hget : getName m p nid with
      | none => rfl
      | some v =>
        rw [hget] at hpar
        cases v with
        | anon => rfl
        | str par bs =>
          dsimp only
          have hsub : denoteNameFuel m p f1 par = denoteNameFuel m p f2 par :=
            ih f2 par (Nat.lt_trans hpar hid) (by omega) (by omega)
          rw [hsub]
        | num par n =>
          dsimp only
          have hsub : denoteNameFuel m p f1 par = denoteNameFuel m p f2 par :=
            ih f2 par (Nat.lt_trans hpar hid) (by omega) (by omega)
          rw [hsub]

theorem denoteName_eq_step (hInv : InternInv m p) {nid : Nat} (hid : nid < p.count) :
    denoteName m p nid =
      match getName m p nid with
      | some .anon => .anon
      | some (.str par bs) => .str (denoteName m p par) bs
      | some (.num par n) => .num (denoteName m p par) n
      | none => .anon := by
  unfold denoteName
  unfold denoteNameFuel
  have hpar := intern_parent_lt hInv hid
  cases hget : getName m p nid with
  | none => rfl
  | some v =>
    rw [hget] at hpar
    cases v with
    | anon => rfl
    | str par bs =>
      dsimp only
      have hsub := denoteNameFuel_indep hInv nid (par + 1) par
        (Nat.lt_trans hpar hid) hpar (Nat.lt_succ_self par)
      rw [hsub]
      rfl
    | num par n =>
      dsimp only
      have hsub := denoteNameFuel_indep hInv nid (par + 1) par
        (Nat.lt_trans hpar hid) hpar (Nat.lt_succ_self par)
      rw [hsub]
      rfl

private theorem intern_name_injective_aux (hInv : InternInv m p) :
    forall bound id1 id2, id1 < bound -> id1 < p.count -> id2 < p.count ->
      denoteName m p id1 = denoteName m p id2 -> id1 = id2 := by
  intro bound
  induction bound with
  | zero => intro _ _ h; omega
  | succ b ih =>
    intro id1 id2 hb h1 h2 heq
    rw [denoteName_eq_step hInv h1, denoteName_eq_step hInv h2] at heq
    have hp1 := intern_parent_lt hInv h1
    have hp2 := intern_parent_lt hInv h2
    cases hg1 : getName m p id1 with
    | none => rw [hg1] at hp1; exact False.elim hp1
    | some v1 =>
      cases hg2 : getName m p id2 with
      | none => rw [hg2] at hp2; exact False.elim hp2
      | some v2 =>
        rw [hg1] at hp1 heq
        rw [hg2] at hp2 heq
        cases v1 with
        | anon =>
          cases v2 with
          | anon => exact hInv.unique id1 id2 h1 h2 (by rw [hg1, hg2])
          | str _ _ => cases heq
          | num _ _ => cases heq
        | str par1 bs1 =>
          cases v2 with
          | anon => cases heq
          | num _ _ => cases heq
          | str par2 bs2 =>
            injection heq with hparEq hbsEq
            have hpar : par1 = par2 :=
              ih par1 par2 (by omega) (Nat.lt_trans hp1 h1) (Nat.lt_trans hp2 h2) hparEq
            subst hpar; subst hbsEq
            exact hInv.unique id1 id2 h1 h2 (by rw [hg1, hg2])
        | num par1 n1 =>
          cases v2 with
          | anon => cases heq
          | str _ _ => cases heq
          | num par2 n2 =>
            injection heq with hparEq hnEq
            have hpar : par1 = par2 :=
              ih par1 par2 (by omega) (Nat.lt_trans hp1 h1) (Nat.lt_trans hp2 h2) hparEq
            subst hpar; subst hnEq
            exact hInv.unique id1 id2 h1 h2 (by rw [hg1, hg2])

theorem intern_name_bijective
    (hInv : InternInv m p)
    (h1 : id1 < p.count) (h2 : id2 < p.count) :
    id1 = id2 <-> denoteName m p id1 = denoteName m p id2 := by
  constructor
  . intro h; subst h; rfl
  . intro h; exact intern_name_injective_aux hInv p.count id1 id2 h1 h1 h2 h

/-! ### Search & preservation lemmas for `internStr` and `internNum` -/

private theorem findStrAux_some (m : Mem) (p : InternState) (parent : Nat) (bs : ByteArray) :
    forall k id, findStrAux m p parent bs k = some id ->
      id < k /\ getName m p id = some (.str parent bs) := by
  intro k
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro id h
    unfold findStrAux at h
    cases hg : getName m p k with
    | none =>
      rw [hg] at h
      have r := ih id h
      exact And.intro (by omega) r.2
    | some v =>
      rw [hg] at h
      cases v with
      | str par bs' =>
        dsimp only at h
        split at h
        . rename_i hcond
          injection h with hid
          subst hid
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hbs : bs' = bs := (byteArrayEq_iff bs' bs).mp hcond.2
          rw [hcond.1, hbs] at hg
          exact And.intro (Nat.lt_succ_self k) hg
        . have r := ih id h
          exact And.intro (by omega) r.2
      | anon =>
        have r := ih id h
        exact And.intro (by omega) r.2
      | num _ _ =>
        have r := ih id h
        exact And.intro (by omega) r.2

private theorem findStrAux_none (m : Mem) (p : InternState) (parent : Nat) (bs : ByteArray) :
    forall k, findStrAux m p parent bs k = none ->
      forall id, id < k -> Not (getName m p id = some (.str parent bs)) := by
  intro k
  induction k with
  | zero => intro _ id hi; omega
  | succ k ih =>
    intro h id hi
    unfold findStrAux at h
    cases hg : getName m p k with
    | none =>
      rw [hg] at h
      by_cases heq : id = k
      . subst heq; rw [hg]; intro hc; cases hc
      . exact ih h id (by omega)
    | some v =>
      rw [hg] at h
      cases v with
      | str par bs' =>
        dsimp only at h
        split at h
        . cases h
        . rename_i hnc
          by_cases heq : id = k
          . subst heq
            rw [hg]
            intro hc
            injection hc with hv
            injection hv with hpar hbs
            apply hnc
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact And.intro hpar ((byteArrayEq_iff bs' bs).mpr hbs)
          . exact ih h id (by omega)
      | anon =>
        by_cases heq : id = k
        . subst heq; rw [hg]; intro hc; cases hc
        . exact ih h id (by omega)
      | num _ _ =>
        by_cases heq : id = k
        . subst heq; rw [hg]; intro hc; cases hc
        . exact ih h id (by omega)

private theorem findNumAux_some (m : Mem) (p : InternState) (parent : Nat) (n : UInt64) :
    forall k id, findNumAux m p parent n k = some id ->
      id < k /\ getName m p id = some (.num parent n) := by
  intro k
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro id h
    unfold findNumAux at h
    cases hg : getName m p k with
    | none =>
      rw [hg] at h
      have r := ih id h
      exact And.intro (by omega) r.2
    | some v =>
      rw [hg] at h
      cases v with
      | num par n' =>
        dsimp only at h
        split at h
        . rename_i hcond
          injection h with hid
          subst hid
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rw [hcond.1, hcond.2] at hg
          exact And.intro (Nat.lt_succ_self k) hg
        . have r := ih id h
          exact And.intro (by omega) r.2
      | anon =>
        have r := ih id h
        exact And.intro (by omega) r.2
      | str _ _ =>
        have r := ih id h
        exact And.intro (by omega) r.2

private theorem findNumAux_none (m : Mem) (p : InternState) (parent : Nat) (n : UInt64) :
    forall k, findNumAux m p parent n k = none ->
      forall id, id < k -> Not (getName m p id = some (.num parent n)) := by
  intro k
  induction k with
  | zero => intro _ id hi; omega
  | succ k ih =>
    intro h id hi
    unfold findNumAux at h
    cases hg : getName m p k with
    | none =>
      rw [hg] at h
      by_cases heq : id = k
      . subst heq; rw [hg]; intro hc; cases hc
      . exact ih h id (by omega)
    | some v =>
      rw [hg] at h
      cases v with
      | num par n' =>
        dsimp only at h
        split at h
        . cases h
        . rename_i hnc
          by_cases heq : id = k
          . subst heq
            rw [hg]
            intro hc
            injection hc with hv
            injection hv with hpar hn
            apply hnc
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact And.intro hpar hn
          . exact ih h id (by omega)
      | anon =>
        by_cases heq : id = k
        . subst heq; rw [hg]; intro hc; cases hc
        . exact ih h id (by omega)
      | str _ _ =>
        by_cases heq : id = k
        . subst heq; rw [hg]; intro hc; cases hc
        . exact ih h id (by omega)

private theorem denoteNameFuel_congr_existing
    (hInv : InternInv m p)
    (hGet : forall i, i < p.count -> getName m' p' i = getName m p i) :
    forall fuel nid, nid < p.count -> nid < fuel ->
      denoteNameFuel m' p' fuel nid = denoteNameFuel m p fuel nid := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ f ih =>
    intro nid hid hlt
    unfold denoteNameFuel
    rw [hGet nid hid]
    have hpar := intern_parent_lt hInv hid
    cases hg : getName m p nid with
    | none => rfl
    | some v =>
      rw [hg] at hpar
      cases v with
      | anon => rfl
      | str par bs =>
        dsimp only
        rw [ih par (Nat.lt_trans hpar hid) (by omega)]
      | num par n =>
        dsimp only
        rw [ih par (Nat.lt_trans hpar hid) (by omega)]

theorem intern_preserves_existing
    (hInv : InternInv m p)
    (hOk : internStr m p parent bs = .ok (newId, m', p')) :
    InternInv m' p' /\
    newId < p'.count /\
    (forall i, i < p.count -> denoteName m' p' i = denoteName m p i) /\
    denoteName m' p' newId = .str (denoteName m p parent) bs := by
  unfold internStr at hOk
  split at hOk
  . rename_i hPar
    cases hFind : findStrAux m p parent bs p.count with
    | some id =>
      rw [hFind] at hOk
      injection hOk with hPair
      injection hPair with hId hRest
      injection hRest with hMem hPool
      subst hId; subst hMem; subst hPool
      have hf := findStrAux_some m p parent bs p.count id hFind
      refine And.intro hInv (And.intro hf.1 (And.intro (fun _ _ => rfl) ?_))
      rw [denoteName_eq_step hInv hf.1, hf.2]
    | none =>
      rw [hFind] at hOk
      dsimp only at hOk
      split at hOk
      . rename_i hFit
        injection hOk with hPair
        injection hPair with hId hRest
        injection hRest with hMem hPool
        subst hId; subst hMem; subst hPool
        let words := packBytes bs
        let m1 := writeWords m (p.bytesBase + p.bytesTop) words
        let nodeWs := [nameTagStr, UInt32.ofNat parent,
          UInt32.ofNat p.bytesTop, UInt32.ofNat bs.size]
        let m2 := writeWords m1 (nodeOff p p.count) nodeWs
        let pNew : InternState :=
          { p with count := p.count + 1, bytesTop := p.bytesTop + words.length }
        have hSize1 : m1.size = m.size := writeWords_size m _ words
        have hSize2 : m2.size = m.size := by rw [writeWords_size, hSize1]
        have hDisj := hInv.disjoint
        unfold InternState.nodesRegion InternState.bytesRegion Region.Disjoint nameNodeWords at hDisj
        dsimp only at hDisj
        have hReadNodeOld : forall i j, i < p.count -> j < 4 ->
            readWord m2 (nodeOff p i + j) = readWord m (nodeOff p i + j) := by
          intro i j hi hj
          have hout2 : nodeOff p i + j < nodeOff p p.count \/
              nodeOff p p.count + nodeWs.length <= nodeOff p i + j := by
            unfold nodeOff nameNodeWords; exact Or.inl (by omega)
          dsimp only [m2]
          rw [readWord_writeWords_outside m1 (nodeOff p p.count) (nodeOff p i + j) nodeWs hout2]
          have hout1 : nodeOff p i + j < p.bytesBase + p.bytesTop \/
              (p.bytesBase + p.bytesTop) + words.length <= nodeOff p i + j := by
            unfold nodeOff nameNodeWords
            dsimp only [words]
            rcases hDisj with hL | hR
            . exact Or.inl (by have := hInv.countCap; omega)
            . exact Or.inr (by omega)
          exact readWord_writeWords_outside m (p.bytesBase + p.bytesTop) _ words hout1
        have hReadByteOld : forall k, k < p.bytesTop ->
            readWord m2 (p.bytesBase + k) = readWord m (p.bytesBase + k) := by
          intro k hk
          have hout2 : p.bytesBase + k < nodeOff p p.count \/
              nodeOff p p.count + nodeWs.length <= p.bytesBase + k := by
            unfold nodeOff nameNodeWords
            rcases hDisj with hL | hR
            . exact Or.inr (by simp [nodeWs]; omega)
            . exact Or.inl (by have := hInv.bytesTopCap; omega)
          dsimp only [m2]
          rw [readWord_writeWords_outside m1 (nodeOff p p.count) (p.bytesBase + k) nodeWs hout2]
          exact readWord_writeWords_outside m (p.bytesBase + p.bytesTop) (p.bytesBase + k) words
            (Or.inl (by omega))
        have hNodeNew : forall j (hj : j < 4),
            readWord m2 (nodeOff p p.count + j) = nodeWs[j] := by
          intro j hj
          have hb : nodeOff p p.count + nodeWs.length <= m1.size := by
            rw [hSize1]
            have hIn := hInv.nodesInBounds
            unfold nameNodeWords at hIn
            unfold nodeOff nameNodeWords
            simp [nodeWs]; omega
          exact readWord_writeWords_in m1 (nodeOff p p.count) j nodeWs (by simp [nodeWs]; omega) hb
        have hGetOld : forall i, i < p.count -> getName m2 pNew i = getName m p i := by
          intro i hi
          have hi' : i < pNew.count := by dsimp [pNew]; omega
          unfold getName
          simp only [hi, hi', ite_true]
          have hnoff : nodeOff pNew i = nodeOff p i := rfl
          rw [hnoff]
          have w0 := hReadNodeOld i 0 hi (by omega)
          have w1 := hReadNodeOld i 1 hi (by omega)
          have w2 := hReadNodeOld i 2 hi (by omega)
          have w3 := hReadNodeOld i 3 hi (by omega)
          simp only [Nat.add_zero] at w0
          rw [w0, w1, w2, w3]
          have hwf := hInv.nodesWF i hi
          rcases hwf.2 with ht0 | ht1 | ht2
          . simp [ht0]
          . simp only [ht1.1, nameTagStr, nameTagAnon]
            have hne : ((1 : UInt32) == 0) = false := rfl
            have heq1 : ((1 : UInt32) == 1) = true := rfl
            simp only [hne, heq1, Bool.false_eq_true, ite_false, ite_true]
            apply congrArg (fun x => some (NameView.str (readWord m (nodeOff p i + 1)).toNat x))
            apply readPackedBytes_congr
            intro k hk
            have hadd : p.bytesBase + (readWord m (nodeOff p i + 2)).toNat + k =
                p.bytesBase + ((readWord m (nodeOff p i + 2)).toNat + k) := by omega
            rw [hadd]
            have hba := ht1.2.2
            exact hReadByteOld ((readWord m (nodeOff p i + 2)).toNat + k) (by omega)
          . simp [ht2.1, nameTagNum, nameTagStr, nameTagAnon]
        have hGetNew : getName m2 pNew p.count = some (.str parent bs) := by
          unfold getName
          have hlt : p.count < pNew.count := by dsimp [pNew]; omega
          simp only [hlt, ite_true]
          have hnoff : nodeOff pNew p.count = nodeOff p p.count := rfl
          rw [hnoff]
          have w0 := hNodeNew 0 (by omega)
          have w1 := hNodeNew 1 (by omega)
          have w2 := hNodeNew 2 (by omega)
          have w3 := hNodeNew 3 (by omega)
          simp only [Nat.add_zero] at w0
          rw [w0, w1, w2, w3]
          simp only [nodeWs, List.getElem_cons_zero, List.getElem_cons_succ, nameTagStr, nameTagAnon]
          have hne : ((1 : UInt32) == 0) = false := rfl
          have heq1 : ((1 : UInt32) == 1) = true := rfl
          simp only [hne, heq1, Bool.false_eq_true, ite_false, ite_true]
          have hparNat : (UInt32.ofNat parent).toNat = parent :=
            u32_toNat_ofNat_lt parent hFit.2.2.1
          have htopNat : (UInt32.ofNat p.bytesTop).toNat = p.bytesTop :=
            u32_toNat_ofNat_lt p.bytesTop hFit.2.2.2.1
          have hlenNat : (UInt32.ofNat bs.size).toNat = bs.size :=
            u32_toNat_ofNat_lt bs.size hFit.2.2.2.2
          rw [hparNat, htopNat, hlenNat]
          apply congrArg (fun x => some (NameView.str parent x))
          have hReadBytesNew : readPackedBytes m2 (p.bytesBase + p.bytesTop) bs.size =
              readPackedBytes m1 (p.bytesBase + p.bytesTop) bs.size := by
            apply readPackedBytes_congr
            intro k hk
            have hout2 : p.bytesBase + p.bytesTop + k < nodeOff p p.count \/
                nodeOff p p.count + nodeWs.length <= p.bytesBase + p.bytesTop + k := by
              unfold nodeOff nameNodeWords
              have hlenw : (packBytes bs).length = bytesWordCount bs.size := packBytes_length bs
              rcases hDisj with hL | hR
              . exact Or.inr (by simp [nodeWs]; omega)
              . exact Or.inl (by omega)
            exact readWord_writeWords_outside m1 (nodeOff p p.count) _ nodeWs hout2
          rw [hReadBytesNew]
          have hbw : (p.bytesBase + p.bytesTop) + bytesWordCount bs.size <= m.size := by
            have hlenw : (packBytes bs).length = bytesWordCount bs.size := packBytes_length bs
            have := hInv.bytesInBounds
            omega
          exact readPackedBytes_writeWords_packBytes m (p.bytesBase + p.bytesTop) bs hbw
        have hInv' : InternInv m2 pNew := by
          refine {
            countPos := by dsimp [pNew]; have := hInv.countPos; omega
            countCap := by dsimp [pNew]; omega
            nodesInBounds := by rw [hSize2]; exact hInv.nodesInBounds
            bytesTopCap := by dsimp [pNew]; exact hFit.2.1
            bytesInBounds := by rw [hSize2]; exact hInv.bytesInBounds
            disjoint := hInv.disjoint
            nodesWF := ?_
            unique := ?_
          }
          . intro id hid
            by_cases heq : id = p.count
            . subst heq
              unfold NameNodeWF
              dsimp only
              have hnoff : nodeOff pNew p.count = nodeOff p p.count := rfl
              rw [hnoff]
              have w0 := hNodeNew 0 (by omega)
              have w1 := hNodeNew 1 (by omega)
              have w2 := hNodeNew 2 (by omega)
              have w3 := hNodeNew 3 (by omega)
              simp only [Nat.add_zero] at w0
              rw [w0, w1, w2, w3]
              simp only [nodeWs, List.getElem_cons_zero, List.getElem_cons_succ]
              have hparNat : (UInt32.ofNat parent).toNat = parent :=
                u32_toNat_ofNat_lt parent hFit.2.2.1
              have htopNat : (UInt32.ofNat p.bytesTop).toNat = p.bytesTop :=
                u32_toNat_ofNat_lt p.bytesTop hFit.2.2.2.1
              have hlenNat : (UInt32.ofNat bs.size).toNat = bs.size :=
                u32_toNat_ofNat_lt bs.size hFit.2.2.2.2
              have hcntPos := hInv.countPos
              have hlenw : (packBytes bs).length = bytesWordCount bs.size := packBytes_length bs
              constructor
              . constructor
                . intro hc; omega
                . intro hc; cases hc
              . refine Or.inr (Or.inl (And.intro trivial (And.intro (by omega) ?_)))
                dsimp only [pNew, words]
                rw [htopNat, hlenNat, hlenw]
                omega
            . have hidOld : id < p.count := by dsimp [pNew] at hid; omega
              have hwfOld := hInv.nodesWF id hidOld
              unfold NameNodeWF at hwfOld
              unfold NameNodeWF
              dsimp only at hwfOld
              dsimp only
              have hnoff : nodeOff pNew id = nodeOff p id := rfl
              rw [hnoff]
              have w0 := hReadNodeOld id 0 hidOld (by omega)
              have w1 := hReadNodeOld id 1 hidOld (by omega)
              have w2 := hReadNodeOld id 2 hidOld (by omega)
              have w3 := hReadNodeOld id 3 hidOld (by omega)
              simp only [Nat.add_zero] at w0
              rw [w0, w1, w2, w3]
              refine And.intro hwfOld.1 ?_
              rcases hwfOld.2 with h0 | h1 | h2
              . exact Or.inl h0
              . exact Or.inr (Or.inl (And.intro h1.1 (And.intro h1.2.1 (by dsimp [pNew]; have := h1.2.2; omega))))
              . exact Or.inr (Or.inr (And.intro h2.1 h2.2))
          . intro id1 id2 h1 h2 hEq
            have hNone := findStrAux_none m p parent bs p.count hFind
            by_cases c1 : id1 = p.count
            . by_cases c2 : id2 = p.count
              . rw [c1, c2]
              . subst c1
                have h2old : id2 < p.count := by dsimp [pNew] at h2; omega
                rw [hGetNew, hGetOld id2 h2old] at hEq
                exact False.elim (hNone id2 h2old hEq.symm)
            . by_cases c2 : id2 = p.count
              . subst c2
                have h1old : id1 < p.count := by dsimp [pNew] at h1; omega
                rw [hGetOld id1 h1old, hGetNew] at hEq
                exact False.elim (hNone id1 h1old hEq)
              . have h1old : id1 < p.count := by dsimp [pNew] at h1; omega
                have h2old : id2 < p.count := by dsimp [pNew] at h2; omega
                rw [hGetOld id1 h1old, hGetOld id2 h2old] at hEq
                exact hInv.unique id1 id2 h1old h2old hEq
        have hPres : forall i, i < p.count -> denoteName m2 pNew i = denoteName m p i := by
          intro i hi
          exact denoteNameFuel_congr_existing hInv hGetOld (i + 1) i hi (Nat.lt_succ_self i)
        have hDenNew : denoteName m2 pNew p.count = .str (denoteName m p parent) bs := by
          rw [denoteName_eq_step hInv' (by dsimp [pNew]; omega), hGetNew]
          dsimp only
          rw [hPres parent hPar]
        exact And.intro hInv' (And.intro (by dsimp [pNew]; omega) (And.intro hPres hDenNew))
      . cases hOk
  . cases hOk

theorem intern_num_preserves_existing
    (hInv : InternInv m p)
    (hOk : internNum m p parent n = .ok (newId, m', p')) :
    InternInv m' p' /\
    newId < p'.count /\
    (forall i, i < p.count -> denoteName m' p' i = denoteName m p i) /\
    denoteName m' p' newId = .num (denoteName m p parent) n := by
  unfold internNum at hOk
  split at hOk
  . rename_i hPar
    cases hFind : findNumAux m p parent n p.count with
    | some id =>
      rw [hFind] at hOk
      injection hOk with hPair
      injection hPair with hId hRest
      injection hRest with hMem hPool
      subst hId; subst hMem; subst hPool
      have hf := findNumAux_some m p parent n p.count id hFind
      refine And.intro hInv (And.intro hf.1 (And.intro (fun _ _ => rfl) ?_))
      rw [denoteName_eq_step hInv hf.1, hf.2]
    | none =>
      rw [hFind] at hOk
      dsimp only at hOk
      split at hOk
      . rename_i hFit
        injection hOk with hPair
        injection hPair with hId hRest
        injection hRest with hMem hPool
        subst hId; subst hMem; subst hPool
        let nodeWs := [nameTagNum, UInt32.ofNat parent, splitU64Lo n, splitU64Hi n]
        let m1 := writeWords m (nodeOff p p.count) nodeWs
        let pNew : InternState := { p with count := p.count + 1 }
        have hSize1 : m1.size = m.size := writeWords_size m _ nodeWs
        have hDisj := hInv.disjoint
        unfold InternState.nodesRegion InternState.bytesRegion Region.Disjoint nameNodeWords at hDisj
        dsimp only at hDisj
        have hReadNodeOld : forall i j, i < p.count -> j < 4 ->
            readWord m1 (nodeOff p i + j) = readWord m (nodeOff p i + j) := by
          intro i j hi hj
          exact readWord_writeWords_outside m (nodeOff p p.count) (nodeOff p i + j) nodeWs
            (Or.inl (by unfold nodeOff nameNodeWords; omega))
        have hReadByteOld : forall k, k < p.bytesTop ->
            readWord m1 (p.bytesBase + k) = readWord m (p.bytesBase + k) := by
          intro k hk
          apply readWord_writeWords_outside m (nodeOff p p.count) (p.bytesBase + k) nodeWs
          unfold nodeOff nameNodeWords
          rcases hDisj with hL | hR
          . exact Or.inr (by simp [nodeWs]; omega)
          . exact Or.inl (by have := hInv.bytesTopCap; omega)
        have hNodeNew : forall j (hj : j < 4),
            readWord m1 (nodeOff p p.count + j) = nodeWs[j] := by
          intro j hj
          have hb : nodeOff p p.count + nodeWs.length <= m.size := by
            have hIn := hInv.nodesInBounds
            unfold nameNodeWords at hIn
            unfold nodeOff nameNodeWords
            simp [nodeWs]; omega
          exact readWord_writeWords_in m (nodeOff p p.count) j nodeWs (by simp [nodeWs]; omega) hb
        have hGetOld : forall i, i < p.count -> getName m1 pNew i = getName m p i := by
          intro i hi
          have hi' : i < pNew.count := by dsimp [pNew]; omega
          unfold getName
          simp only [hi, hi', ite_true]
          have hnoff : nodeOff pNew i = nodeOff p i := rfl
          rw [hnoff]
          have w0 := hReadNodeOld i 0 hi (by omega)
          have w1 := hReadNodeOld i 1 hi (by omega)
          have w2 := hReadNodeOld i 2 hi (by omega)
          have w3 := hReadNodeOld i 3 hi (by omega)
          simp only [Nat.add_zero] at w0
          rw [w0, w1, w2, w3]
          have hwf := hInv.nodesWF i hi
          rcases hwf.2 with ht0 | ht1 | ht2
          . simp [ht0]
          . simp only [ht1.1, nameTagStr, nameTagAnon]
            have hne : ((1 : UInt32) == 0) = false := rfl
            have heq1 : ((1 : UInt32) == 1) = true := rfl
            simp only [hne, heq1, Bool.false_eq_true, ite_false, ite_true]
            apply congrArg (fun x => some (NameView.str (readWord m (nodeOff p i + 1)).toNat x))
            apply readPackedBytes_congr
            intro k hk
            have hadd : p.bytesBase + (readWord m (nodeOff p i + 2)).toNat + k =
                p.bytesBase + ((readWord m (nodeOff p i + 2)).toNat + k) := by omega
            rw [hadd]
            have hba := ht1.2.2
            exact hReadByteOld ((readWord m (nodeOff p i + 2)).toNat + k) (by omega)
          . simp [ht2.1, nameTagNum, nameTagStr, nameTagAnon]
        have hGetNew : getName m1 pNew p.count = some (.num parent n) := by
          unfold getName
          have hlt : p.count < pNew.count := by dsimp [pNew]; omega
          simp only [hlt, ite_true]
          have hnoff : nodeOff pNew p.count = nodeOff p p.count := rfl
          rw [hnoff]
          have w0 := hNodeNew 0 (by omega)
          have w1 := hNodeNew 1 (by omega)
          have w2 := hNodeNew 2 (by omega)
          have w3 := hNodeNew 3 (by omega)
          simp only [Nat.add_zero] at w0
          rw [w0, w1, w2, w3]
          simp only [nodeWs, List.getElem_cons_zero, List.getElem_cons_succ,
            nameTagNum, nameTagStr, nameTagAnon]
          have hne0 : ((2 : UInt32) == 0) = false := rfl
          have hne1 : ((2 : UInt32) == 1) = false := rfl
          have heq2 : ((2 : UInt32) == 2) = true := rfl
          simp only [hne0, hne1, heq2, Bool.false_eq_true, ite_false, ite_true]
          have hparNat : (UInt32.ofNat parent).toNat = parent :=
            u32_toNat_ofNat_lt parent hFit.2
          rw [hparNat, joinU64_split n]
        have hInv' : InternInv m1 pNew := by
          refine {
            countPos := by dsimp [pNew]; have := hInv.countPos; omega
            countCap := by dsimp [pNew]; omega
            nodesInBounds := by rw [hSize1]; exact hInv.nodesInBounds
            bytesTopCap := hInv.bytesTopCap
            bytesInBounds := by rw [hSize1]; exact hInv.bytesInBounds
            disjoint := hInv.disjoint
            nodesWF := ?_
            unique := ?_
          }
          . intro id hid
            by_cases heq : id = p.count
            . subst heq
              unfold NameNodeWF
              dsimp only
              have hnoff : nodeOff pNew p.count = nodeOff p p.count := rfl
              rw [hnoff]
              have w0 := hNodeNew 0 (by omega)
              have w1 := hNodeNew 1 (by omega)
              simp only [Nat.add_zero] at w0
              rw [w0, w1]
              simp only [nodeWs, List.getElem_cons_zero, List.getElem_cons_succ]
              have hparNat : (UInt32.ofNat parent).toNat = parent :=
                u32_toNat_ofNat_lt parent hFit.2
              have hcntPos := hInv.countPos
              constructor
              . constructor
                . intro hc; omega
                . intro hc; cases hc
              . exact Or.inr (Or.inr (And.intro trivial (by omega)))
            . have hidOld : id < p.count := by dsimp [pNew] at hid; omega
              have hwfOld := hInv.nodesWF id hidOld
              unfold NameNodeWF at hwfOld
              unfold NameNodeWF
              dsimp only at hwfOld
              dsimp only
              have hnoff : nodeOff pNew id = nodeOff p id := rfl
              rw [hnoff]
              have w0 := hReadNodeOld id 0 hidOld (by omega)
              have w1 := hReadNodeOld id 1 hidOld (by omega)
              have w2 := hReadNodeOld id 2 hidOld (by omega)
              have w3 := hReadNodeOld id 3 hidOld (by omega)
              simp only [Nat.add_zero] at w0
              rw [w0, w1, w2, w3]
              exact hwfOld
          . intro id1 id2 h1 h2 hEq
            have hNone := findNumAux_none m p parent n p.count hFind
            by_cases c1 : id1 = p.count
            . by_cases c2 : id2 = p.count
              . rw [c1, c2]
              . subst c1
                have h2old : id2 < p.count := by dsimp [pNew] at h2; omega
                rw [hGetNew, hGetOld id2 h2old] at hEq
                exact False.elim (hNone id2 h2old hEq.symm)
            . by_cases c2 : id2 = p.count
              . subst c2
                have h1old : id1 < p.count := by dsimp [pNew] at h1; omega
                rw [hGetOld id1 h1old, hGetNew] at hEq
                exact False.elim (hNone id1 h1old hEq)
              . have h1old : id1 < p.count := by dsimp [pNew] at h1; omega
                have h2old : id2 < p.count := by dsimp [pNew] at h2; omega
                rw [hGetOld id1 h1old, hGetOld id2 h2old] at hEq
                exact hInv.unique id1 id2 h1old h2old hEq
        have hPres : forall i, i < p.count -> denoteName m1 pNew i = denoteName m p i := by
          intro i hi
          exact denoteNameFuel_congr_existing hInv hGetOld (i + 1) i hi (Nat.lt_succ_self i)
        have hDenNew : denoteName m1 pNew p.count = .num (denoteName m p parent) n := by
          rw [denoteName_eq_step hInv' (by dsimp [pNew]; omega), hGetNew]
          dsimp only
          rw [hPres parent hPar]
        exact And.intro hInv' (And.intro (by dsimp [pNew]; omega) (And.intro hPres hDenNew))
      . cases hOk
  . cases hOk

end LambKernel.Arena
