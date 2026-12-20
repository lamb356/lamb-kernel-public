import LambKernel.Arena.WordMem

/-!
Primitive 7: `MemoTable` (`WhnfMemo`, `DefEqMemo`, `InferMemo`) over flat `Array UInt32`.
Generation-stamped 4-way set-associative (falling back to direct-mapped for `pow2 < 2`)
deterministic caches with eviction-safe soundness (`MemoSound`), exact full-key collision
checking, O(1) generation invalidation (`memoBumpGen`), and frame isolation.
-/

namespace LambKernel.Arena

/-- Which of the three kernel memo tables this state backs. -/
inductive MemoKind where
  | whnf
  | defEq
  | infer
  deriving DecidableEq, Repr, Inhabited

/-- Exact cache lookup key (two primary IDs plus 64-bit local-context hash). -/
structure MemoKey where
  k0 : UInt32
  k1 : UInt32
  ctxLo : UInt32
  ctxHi : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Exact cached payload value plus auxiliary boolean flag (`defEq` verdict / `unfoldDelta`). -/
structure MemoVal where
  val : UInt32
  aux : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Generation / epoch stamp (`0 <= g < memoMaxGen`). -/
abbrev Gen := Nat

/-- 6 words per slot: `[flags_and_gen, k0, k1, ctxLo, ctxHi, val]`. -/
def memoSlotWords : Nat := 6

/-- 29-bit generation ceiling (`2^29`). -/
def memoMaxGen : Nat := 536870912

def memoFlagOccupied : Nat := 2147483648
def memoFlagAux : Nat := 1073741824

/-- Pack `(occupied = true, aux, gen)` into one `UInt32` header word. -/
def packMemoHeader (aux : Bool) (g : Gen) : UInt32 :=
  UInt32.ofNat (memoFlagOccupied + (if aux then memoFlagAux else 0) + g)

/-- Check occupied bit (bit 31) of header word. -/
def memoHeaderOccupied (w : UInt32) : Bool :=
  decide (memoFlagOccupied <= w.toNat)

/-- Extract auxiliary flag (bit 30) from header word. -/
def memoHeaderAux (w : UInt32) : Bool :=
  decide (memoFlagAux <= (w.toNat % memoFlagOccupied))

/-- Extract 29-bit generation stamp (bits 0..28) from header word. -/
def memoHeaderGen (w : UInt32) : Gen :=
  w.toNat % memoMaxGen

/-- Flat-arena state for a `MemoTable`. -/
structure MemoState where
  kind : MemoKind
  base : Nat
  pow2 : Nat
  currentGen : Gen
  deriving DecidableEq, Repr, Inhabited

/-- Typed wrapper aliases for the three kernel caches. -/
abbrev WhnfMemo := MemoState
abbrev DefEqMemo := MemoState
abbrev InferMemo := MemoState

/-- Total slot count `2 ^ pow2`. -/
def memoNumSlots (mt : MemoState) : Nat :=
  1 <<< mt.pow2

/-- Number of ways per set: 4-way set-associative when `pow2 >= 2`, else 1-way. -/
def memoWayCount (mt : MemoState) : Nat :=
  if 2 <= mt.pow2 then 4 else 1

/-- Number of associative sets (`numSlots / wayCount`). -/
def memoNumSets (mt : MemoState) : Nat :=
  if 2 <= mt.pow2 then 1 <<< (mt.pow2 - 2) else 1 <<< mt.pow2

/-- Word offset of slot `s`. -/
def memoSlotOff (mt : MemoState) (slot : Nat) : Nat :=
  mt.base + memoSlotWords * slot

/-- Owned memory region `[base, base + 6 * 2^pow2)`. -/
def MemoState.region (mt : MemoState) : Region :=
  Region.mk mt.base (memoSlotWords * memoNumSlots mt)

/-- Deterministic non-randomized mixing hash (SplitMix32 golden-ratio constant). -/
def memoHash (g : Gen) (k : MemoKey) : Nat :=
  let h0 := (g * 2654435761 + k.k0.toNat) % 4294967296
  let h1 := ((h0 + k.k1.toNat) * 2246822519) % 4294967296
  let h2 := ((h1 + k.ctxLo.toNat) * 3266489917) % 4294967296
  ((h2 + k.ctxHi.toNat) * 668265263) % 4294967296

/-- Canonicalize symmetric `DefEq` keys `(min(e1, e2), max(e1, e2))`. -/
def defEqCanonKey (e1 e2 ctxLo ctxHi : UInt32) : MemoKey :=
  if e1.toNat <= e2.toNat then
    { k0 := e1, k1 := e2, ctxLo := ctxLo, ctxHi := ctxHi }
  else
    { k0 := e2, k1 := e1, ctxLo := ctxLo, ctxHi := ctxHi }

/-- Base slot index of the associative set selected by `(g, k)`. -/
def memoSetBase (mt : MemoState) (g : Gen) (k : MemoKey) : Nat :=
  (memoHash g k % memoNumSets mt) * memoWayCount mt

/-- Decode slot `slot` into `Option (Gen, MemoKey, MemoVal)`. -/
def readSlot (m : Mem) (mt : MemoState) (slot : Nat) :
    Option (Prod Gen (Prod MemoKey MemoVal)) :=
  let off := memoSlotOff mt slot
  let hdr := readWord m off
  if memoHeaderOccupied hdr then
    let g := memoHeaderGen hdr
    let key : MemoKey := {
      k0 := readWord m (off + 1), k1 := readWord m (off + 2),
      ctxLo := readWord m (off + 3), ctxHi := readWord m (off + 4)
    }
    let val : MemoVal := { val := readWord m (off + 5), aux := memoHeaderAux hdr }
    some (g, key, val)
  else none

/-- Scan `rem` ways starting at `baseSlot` for exact `(g, k)` match. -/
def lookupWays (m : Mem) (mt : MemoState) (g : Gen) (k : MemoKey)
    (baseSlot : Nat) : Nat -> Option MemoVal
  | 0 => none
  | rem + 1 =>
    let slot := baseSlot + rem
    match readSlot m mt slot with
    | some (g', k', v) =>
      if g' == g && k' == k then some v
      else lookupWays m mt g k baseSlot rem
    | none => lookupWays m mt g k baseSlot rem

/-- Deterministic cache lookup requiring exact `(g, k)` equality (zero hash-only hits). -/
def memoLookup (m : Mem) (mt : MemoState) (g : Gen) (k : MemoKey) : Option MemoVal :=
  lookupWays m mt g k (memoSetBase mt g k) (memoWayCount mt)

/-- Pick an empty or stale-generation way in the set, if available. -/
def pickFreeWay (m : Mem) (mt : MemoState) (baseSlot : Nat) : Nat -> Option Nat
  | 0 => none
  | rem + 1 =>
    let slot := baseSlot + rem
    match readSlot m mt slot with
    | none => some rem
    | some (g', _, _) =>
      if g' < mt.currentGen then some rem
      else pickFreeWay m mt baseSlot rem

/-- Choose the target slot index inside the selected set for `(g, k)`. -/
def memoTargetSlot (m : Mem) (mt : MemoState) (g : Gen) (k : MemoKey) : Nat :=
  let baseSlot := memoSetBase mt g k
  let ways := memoWayCount mt
  match pickFreeWay m mt baseSlot ways with
  | some w => baseSlot + w
  | none => baseSlot + ((memoHash g k / memoNumSets mt) % ways)

/-- Encode an entry `(g, k, v)` into 6 `UInt32` words. -/
def encodeMemoEntry (g : Gen) (k : MemoKey) (v : MemoVal) : List UInt32 :=
  [packMemoHeader v.aux g, k.k0, k.k1, k.ctxLo, k.ctxHi, v.val]

/-- Insert `(g, k, v)` into the memo table, evicting a colliding way if full. -/
def memoInsert (m : Mem) (mt : MemoState) (g : Gen) (k : MemoKey) (v : MemoVal) : Mem :=
  writeWords m (memoSlotOff mt (memoTargetSlot m mt g k)) (encodeMemoEntry g k v)

/-- O(1) logical invalidation: advance generation without clearing memory. -/
def memoBumpGen (mt : MemoState) : Except ErrorKind MemoState :=
  if mt.currentGen + 1 < memoMaxGen then
    .ok { mt with currentGen := mt.currentGen + 1 }
  else .error .arenaOom

/-- Initialize a `MemoState` over a zeroed region `[base, base + 6 * 2^pow2)`. -/
def memoInit (kind : MemoKind) (m : Mem) (base pow2 : Nat) :
    Except ErrorKind (Prod Mem MemoState) :=
  let nWords := memoSlotWords * (1 <<< pow2)
  if base + nWords <= m.size then
    .ok (writeZeros m base nWords, { kind := kind, base := base, pow2 := pow2, currentGen := 0 })
  else .error .arenaOom

/-- Structural bounds invariant for `MemoTable`. -/
structure MemoInv (m : Mem) (mt : MemoState) : Prop where
  genBound : mt.currentGen < memoMaxGen
  inBounds : mt.base + memoSlotWords * memoNumSlots mt <= m.size

/-- Every occupied slot has generation `<= mt.currentGen`. -/
structure MemoGenBound (m : Mem) (mt : MemoState) : Prop where
  bound : forall slot, slot < memoNumSlots mt ->
    match readSlot m mt slot with
    | none => True
    | some (g, _, _) => g <= mt.currentGen

/-- Soundness invariant parameterized by semantic relation `R`. -/
structure MemoSound (R : Gen -> MemoKey -> MemoVal -> Prop) (m : Mem) (mt : MemoState) : Prop where
  sound : forall slot, slot < memoNumSlots mt ->
    match readSlot m mt slot with
    | none => True
    | some (g, k, v) => g <= mt.currentGen -> R g k v

/-! ### Slot indexing, encoding round-trip, and soundness proofs -/

theorem shiftLeft_one_pos (n : Nat) : 0 < 1 <<< n := by
  simp [Nat.shiftLeft_eq]
  exact Nat.pow_pos (by omega)

theorem memoNumSets_pos (mt : MemoState) : 0 < memoNumSets mt := by
  unfold memoNumSets
  split
  . exact shiftLeft_one_pos (mt.pow2 - 2)
  . exact shiftLeft_one_pos mt.pow2

theorem memoWayCount_pos (mt : MemoState) : 0 < memoWayCount mt := by
  unfold memoWayCount
  split <;> omega

theorem memoNumSets_mul_wayCount (mt : MemoState) :
    memoNumSets mt * memoWayCount mt = memoNumSlots mt := by
  unfold memoNumSets memoWayCount memoNumSlots
  split
  . rename_i hge
    simp only [Nat.shiftLeft_eq, Nat.one_mul]
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, <- Nat.pow_add]
    have hexp : mt.pow2 - 2 + 2 = mt.pow2 := by omega
    rw [hexp]
  . simp

private theorem pickFreeWay_lt (m : Mem) (tbl : MemoState) (baseSlot : Nat) :
    forall rem w, pickFreeWay m tbl baseSlot rem = some w -> w < rem := by
  intro rem
  induction rem with
  | zero => intro _ h; cases h
  | succ r ih =>
    intro w h
    unfold pickFreeWay at h
    dsimp only at h
    cases hr : readSlot m tbl (baseSlot + r) with
    | none =>
      rw [hr] at h
      injection h with hw
      omega
    | some e =>
      rw [hr] at h
      dsimp only at h
      split at h
      . injection h with hw; omega
      . have hsub := ih w h; omega

theorem memoSetBase_add_lt (tbl : MemoState) (g : Gen) (k : MemoKey)
    (w : Nat) (hw : w < memoWayCount tbl) :
    memoSetBase tbl g k + w < memoNumSlots tbl := by
  unfold memoSetBase
  have hsets := memoNumSets_pos tbl
  have hmod : memoHash g k % memoNumSets tbl < memoNumSets tbl := Nat.mod_lt _ hsets
  have hmul : memoNumSets tbl * memoWayCount tbl = memoNumSlots tbl := memoNumSets_mul_wayCount tbl
  have hle : (memoHash g k % memoNumSets tbl + 1) * memoWayCount tbl <=
      memoNumSets tbl * memoWayCount tbl := Nat.mul_le_mul_right _ (by omega)
  have hdist : (memoHash g k % memoNumSets tbl + 1) * memoWayCount tbl =
      memoHash g k % memoNumSets tbl * memoWayCount tbl + memoWayCount tbl := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem memoTargetSlot_lt (m : Mem) (tbl : MemoState) (g : Gen) (k : MemoKey) :
    memoTargetSlot m tbl g k < memoNumSlots tbl := by
  unfold memoTargetSlot
  dsimp only
  cases hp : pickFreeWay m tbl (memoSetBase tbl g k) (memoWayCount tbl) with
  | some w =>
    exact memoSetBase_add_lt tbl g k w (pickFreeWay_lt m tbl _ _ w hp)
  | none =>
    exact memoSetBase_add_lt tbl g k _ (Nat.mod_lt _ (memoWayCount_pos tbl))

private theorem packMemoHeader_toNat (aux : Bool) (g : Gen) (hg : g < memoMaxGen) :
    (packMemoHeader aux g).toNat =
      memoFlagOccupied + (if aux then memoFlagAux else 0) + g := by
  have hgn : g < 536870912 := hg
  unfold packMemoHeader
  apply u32_toNat_ofNat_lt
  unfold memoFlagOccupied memoFlagAux
  cases aux
  . simp only [Bool.false_eq_true, ite_false]
    exact Nat.lt_trans (Nat.add_lt_add_left hgn _) (by decide)
  . simp only [ite_true]
    exact Nat.lt_trans (Nat.add_lt_add_left hgn _) (by decide)

theorem readSlot_write_entry (m : Mem) (tbl : MemoState) (slot : Nat)
    (g : Gen) (k : MemoKey) (v : MemoVal)
    (hg : g < memoMaxGen) (hb : memoSlotOff tbl slot + memoSlotWords <= m.size) :
    readSlot (writeWords m (memoSlotOff tbl slot) (encodeMemoEntry g k v)) tbl slot =
      some (g, k, v) := by
  have hlen : (encodeMemoEntry g k v).length = memoSlotWords := rfl
  have hb' : memoSlotOff tbl slot + (encodeMemoEntry g k v).length <= m.size := by
    rw [hlen]; exact hb
  have r : forall j (hj : j < (encodeMemoEntry g k v).length),
      readWord (writeWords m (memoSlotOff tbl slot) (encodeMemoEntry g k v))
        (memoSlotOff tbl slot + j) = (encodeMemoEntry g k v)[j] :=
    fun j hj => readWord_writeWords_in m (memoSlotOff tbl slot) j _ hj hb'
  unfold readSlot
  dsimp only
  have r0 := r 0 (by simp [encodeMemoEntry]); simp only [Nat.add_zero] at r0
  rw [r0, r 1 (by simp [encodeMemoEntry]), r 2 (by simp [encodeMemoEntry]),
      r 3 (by simp [encodeMemoEntry]), r 4 (by simp [encodeMemoEntry]),
      r 5 (by simp [encodeMemoEntry])]
  simp only [encodeMemoEntry, List.getElem_cons_zero, List.getElem_cons_succ]
  have hnat := packMemoHeader_toNat v.aux g hg
  have hocc : memoHeaderOccupied (packMemoHeader v.aux g) = true := by
    unfold memoHeaderOccupied
    rw [hnat]
    apply decide_eq_true
    omega
  have hgn : g < 536870912 := hg
  have hgen : memoHeaderGen (packMemoHeader v.aux g) = g := by
    unfold memoHeaderGen
    rw [hnat]
    unfold memoFlagOccupied memoFlagAux memoMaxGen
    cases v.aux
    . simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have hmul : (2147483648 : Nat) = 536870912 * 4 := by decide
      rw [hmul, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hgn
    . simp only [ite_true]
      have hmul : (2147483648 + 1073741824 : Nat) = 536870912 * 6 := by decide
      rw [hmul, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hgn
  have haux : memoHeaderAux (packMemoHeader v.aux g) = v.aux := by
    unfold memoHeaderAux
    rw [hnat]
    unfold memoFlagOccupied memoFlagAux
    cases v.aux
    . simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have hmod : (2147483648 + g) % 2147483648 = g := by
        rw [Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hgn (by decide))
      rw [hmod]
      exact decide_eq_false (Nat.not_le_of_gt (Nat.lt_trans hgn (by decide)))
    . simp only [ite_true]
      have hmod : (2147483648 + 1073741824 + g) % 2147483648 = 1073741824 + g := by
        rw [Nat.add_assoc, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hgn 1073741824) (by decide))
      rw [hmod]
      exact decide_eq_true (Nat.le_add_right 1073741824 g)
  simp only [hocc, ite_true, hgen, haux]

theorem readSlot_write_other (m : Mem) (tbl : MemoState) (s1 s2 : Nat)
    (g : Gen) (k : MemoKey) (v : MemoVal) (hne : Not (s1 = s2)) :
    readSlot (writeWords m (memoSlotOff tbl s1) (encodeMemoEntry g k v)) tbl s2 =
      readSlot m tbl s2 := by
  have hlen : (encodeMemoEntry g k v).length = memoSlotWords := rfl
  have hout : forall j, j < memoSlotWords ->
      readWord (writeWords m (memoSlotOff tbl s1) (encodeMemoEntry g k v))
        (memoSlotOff tbl s2 + j) = readWord m (memoSlotOff tbl s2 + j) := by
    intro j hj
    apply readWord_writeWords_outside
    rw [hlen]
    unfold memoSlotOff memoSlotWords at *
    by_cases hlt : s2 < s1
    . exact Or.inl (by omega)
    . exact Or.inr (by omega)
  unfold readSlot
  dsimp only
  have r0 := hout 0 (by unfold memoSlotWords; omega); simp only [Nat.add_zero] at r0
  rw [r0, hout 1 (by unfold memoSlotWords; omega), hout 2 (by unfold memoSlotWords; omega),
      hout 3 (by unfold memoSlotWords; omega), hout 4 (by unfold memoSlotWords; omega),
      hout 5 (by unfold memoSlotWords; omega)]

private theorem lookupWays_sound
    (R : Gen -> MemoKey -> MemoVal -> Prop)
    {m : Mem} {tbl : MemoState}
    (hS : MemoSound R m tbl)
    (g : Gen) (k : MemoKey) (hg : g <= tbl.currentGen) (baseSlot : Nat) :
    forall rem v, baseSlot + rem <= memoNumSlots tbl ->
      lookupWays m tbl g k baseSlot rem = some v -> R g k v := by
  intro rem
  induction rem with
  | zero => intro _ _ h; cases h
  | succ r ih =>
    intro v hle hlk
    unfold lookupWays at hlk
    dsimp only at hlk
    cases hr : readSlot m tbl (baseSlot + r) with
    | none =>
      rw [hr] at hlk
      exact ih v (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ r) baseSlot) hle) hlk
    | some entry =>
      cases entry with
      | mk g' rest =>
        cases rest with
        | mk k' v' =>
          rw [hr] at hlk
          dsimp only at hlk
          split at hlk
          . rename_i hmatch
            have hv : v' = v := Option.some.inj hlk
            subst hv
            have hgb : (g' == g) = true := ((Bool.and_eq_true _ _).mp hmatch).1
            have hkb : (k' == k) = true := ((Bool.and_eq_true _ _).mp hmatch).2
            have hgEq : g' = g := beq_iff_eq.mp hgb
            have hkEq : k' = k := beq_iff_eq.mp hkb
            have hslt : baseSlot + r < memoNumSlots tbl := Nat.lt_of_succ_le hle
            have hs := hS.sound (baseSlot + r) hslt
            rw [hr] at hs
            dsimp only at hs
            rw [hgEq, hkEq] at hs
            exact hs hg
          . exact ih v (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ r) baseSlot) hle) hlk

theorem memo_lookup_sound
    {R : Gen -> MemoKey -> MemoVal -> Prop} {m : Mem} {tbl : MemoState}
    (hS : MemoSound R m tbl)
    (hHit : memoLookup m tbl g k = some v) (hg : g <= tbl.currentGen) :
    R g k v := by
  have hle : memoSetBase tbl g k + memoWayCount tbl <= memoNumSlots tbl := by
    have hlt := memoSetBase_add_lt tbl g k (memoWayCount tbl - 1)
      (Nat.sub_lt (memoWayCount_pos tbl) (Nat.zero_lt_one))
    have hpos := memoWayCount_pos tbl
    omega
  exact lookupWays_sound R hS g k hg (memoSetBase tbl g k) (memoWayCount tbl) v hle hHit

private theorem memoInsert_eq (m : Mem) (tbl : MemoState)
    (g : Gen) (k : MemoKey) (v : MemoVal) :
    memoInsert m tbl g k v =
      writeWords m (memoSlotOff tbl (memoTargetSlot m tbl g k)) (encodeMemoEntry g k v) :=
  rfl

private theorem memo_writeSlot_preserves_sound
    {R : Gen -> MemoKey -> MemoVal -> Prop} {m : Mem} {tbl : MemoState}
    (hInv : MemoInv m tbl) (hS : MemoSound R m tbl)
    (g : Gen) (k : MemoKey) (v : MemoVal) (hg : g < memoMaxGen) (hValid : R g k v)
    (target : Nat)
    (m' : Mem) (hm' : m' = writeWords m (memoSlotOff tbl target) (encodeMemoEntry g k v)) :
    MemoSound R m' tbl := by
  refine { sound := ?_ }
  intro slot hslot
  by_cases heq : target = slot
  . have hb : memoSlotOff tbl target + memoSlotWords <= m.size := by
      have hIn := hInv.inBounds
      unfold memoSlotWords at hIn
      unfold memoSlotOff memoSlotWords
      have hmul : 6 * (target + 1) <= 6 * memoNumSlots tbl := Nat.mul_le_mul_left 6 (by omega)
      omega
    have hr : readSlot m' tbl slot = some (g, k, v) := by
      rw [hm', <- heq]
      exact readSlot_write_entry m tbl target g k v hg hb
    rw [hr]
    exact fun _ => hValid
  . have hr : readSlot m' tbl slot = readSlot m tbl slot := by
      rw [hm']
      exact readSlot_write_other m tbl target slot g k v heq
    rw [hr]
    exact hS.sound slot hslot

theorem memo_insert_preserves_sound
    {R : Gen -> MemoKey -> MemoVal -> Prop} {m : Mem} {tbl : MemoState}
    {g : Gen} {k : MemoKey} {v : MemoVal}
    (hInv : MemoInv m tbl)
    (hS : MemoSound R m tbl)
    (hg : g < memoMaxGen)
    (hValid : R g k v) :
    MemoSound R (memoInsert m tbl g k v) tbl :=
  memo_writeSlot_preserves_sound hInv hS g k v hg hValid
    (memoTargetSlot m tbl g k) (memoInsert m tbl g k v) (memoInsert_eq m tbl g k v)

private theorem memo_writeSlot_preserves_gen_bound
    {m : Mem} {tbl : MemoState}
    (hInv : MemoInv m tbl) (hGB : MemoGenBound m tbl)
    (g : Gen) (k : MemoKey) (v : MemoVal) (hg : g <= tbl.currentGen)
    (target : Nat)
    (m' : Mem) (hm' : m' = writeWords m (memoSlotOff tbl target) (encodeMemoEntry g k v)) :
    MemoGenBound m' tbl := by
  refine { bound := ?_ }
  intro slot hslot
  have hgMax : g < memoMaxGen := Nat.lt_of_le_of_lt hg hInv.genBound
  by_cases heq : target = slot
  . have hb : memoSlotOff tbl target + memoSlotWords <= m.size := by
      have hIn := hInv.inBounds
      unfold memoSlotWords at hIn
      unfold memoSlotOff memoSlotWords
      have hmul : 6 * (target + 1) <= 6 * memoNumSlots tbl := Nat.mul_le_mul_left 6 (by omega)
      omega
    have hr : readSlot m' tbl slot = some (g, k, v) := by
      rw [hm', <- heq]
      exact readSlot_write_entry m tbl target g k v hgMax hb
    rw [hr]
    exact hg
  . have hr : readSlot m' tbl slot = readSlot m tbl slot := by
      rw [hm']
      exact readSlot_write_other m tbl target slot g k v heq
    rw [hr]
    exact hGB.bound slot hslot

theorem memo_insert_preserves_gen_bound
    {m : Mem} {tbl : MemoState}
    {g : Gen} {k : MemoKey} {v : MemoVal}
    (hInv : MemoInv m tbl)
    (hGB : MemoGenBound m tbl)
    (hg : g <= tbl.currentGen) :
    MemoGenBound (memoInsert m tbl g k v) tbl :=
  memo_writeSlot_preserves_gen_bound hInv hGB g k v hg
    (memoTargetSlot m tbl g k) (memoInsert m tbl g k v) (memoInsert_eq m tbl g k v)

theorem memo_bump_gen_preserves_sound
    {R : Gen -> MemoKey -> MemoVal -> Prop} {m : Mem} {tbl tbl' : MemoState}
    (hInv : MemoInv m tbl)
    (hGB : MemoGenBound m tbl)
    (hS : MemoSound R m tbl)
    (hOk : memoBumpGen tbl = .ok tbl') :
    MemoInv m tbl' /\ MemoGenBound m tbl' /\ MemoSound R m tbl' := by
  unfold memoBumpGen at hOk
  split at hOk
  . rename_i hlt
    injection hOk with hmt
    subst hmt
    have hInv' : MemoInv m { tbl with currentGen := tbl.currentGen + 1 } :=
      { genBound := hlt, inBounds := hInv.inBounds }
    have hGB' : MemoGenBound m { tbl with currentGen := tbl.currentGen + 1 } := by
      refine { bound := ?_ }
      intro slot hslot
      have h := hGB.bound slot hslot
      have hread : readSlot m { tbl with currentGen := tbl.currentGen + 1 } slot =
          readSlot m tbl slot := rfl
      rw [hread]
      cases hr : readSlot m tbl slot with
      | none => trivial
      | some e =>
        rw [hr] at h
        exact Nat.le_succ_of_le h
    have hS' : MemoSound R m { tbl with currentGen := tbl.currentGen + 1 } := by
      refine { sound := ?_ }
      intro slot hslot
      have h := hS.sound slot hslot
      have hg := hGB.bound slot hslot
      have hread : readSlot m { tbl with currentGen := tbl.currentGen + 1 } slot =
          readSlot m tbl slot := rfl
      rw [hread]
      cases hr : readSlot m tbl slot with
      | none => trivial
      | some e =>
        rw [hr] at h hg
        exact fun _ => h hg
    exact And.intro hInv' (And.intro hGB' hS')
  . cases hOk

theorem memo_init_sound (R : Gen -> MemoKey -> MemoVal -> Prop)
    {kind : MemoKind} {m m' : Mem} {base pow2 : Nat} {tbl : MemoState}
    (hOk : memoInit kind m base pow2 = .ok (m', tbl)) :
    MemoInv m' tbl /\ MemoGenBound m' tbl /\ MemoSound R m' tbl := by
  unfold memoInit at hOk
  dsimp only at hOk
  split at hOk
  . rename_i hb
    injection hOk with hPair; injection hPair with hm hmt
    subst hm; subst hmt
    have hSize : (writeZeros m base (memoSlotWords * (1 <<< pow2))).size = m.size :=
      writeZeros_size m base _
    have hInv : MemoInv (writeZeros m base (memoSlotWords * (1 <<< pow2)))
        { kind := kind, base := base, pow2 := pow2, currentGen := 0 } :=
      { genBound := by unfold memoMaxGen; exact Nat.zero_lt_succ _
        inBounds := by rw [hSize]; exact hb }
    have hNone : forall slot,
        slot < memoNumSlots { kind := kind, base := base, pow2 := pow2, currentGen := 0 } ->
        readSlot (writeZeros m base (memoSlotWords * (1 <<< pow2)))
          { kind := kind, base := base, pow2 := pow2, currentGen := 0 } slot = none := by
      intro slot hslot
      unfold readSlot
      dsimp only
      have hslot' : slot < 1 <<< pow2 := hslot
      have h0 : readWord (writeZeros m base (memoSlotWords * (1 <<< pow2)))
          (memoSlotOff { kind := kind, base := base, pow2 := pow2, currentGen := 0 } slot) = 0 := by
        apply readWord_writeZeros_in
        . unfold memoSlotWords at hb
          unfold memoSlotOff memoSlotWords
          dsimp only
          have hmul : 6 * (slot + 1) <= 6 * (1 <<< pow2) := Nat.mul_le_mul_left 6 (by omega)
          exact And.intro (by omega) (by omega)
        . unfold memoSlotWords at hb
          unfold memoSlotOff memoSlotWords
          dsimp only
          have hmul : 6 * (slot + 1) <= 6 * (1 <<< pow2) := Nat.mul_le_mul_left 6 (by omega)
          omega
      have hocc0 : memoHeaderOccupied 0 = false := by
        unfold memoHeaderOccupied memoFlagOccupied
        exact decide_eq_false (by change Not (2147483648 <= 0); omega)
      rw [h0, hocc0]
      rfl
    refine And.intro hInv (And.intro ?_ ?_)
    . refine { bound := ?_ }; intro slot hslot; rw [hNone slot hslot]; trivial
    . refine { sound := ?_ }; intro slot hslot; rw [hNone slot hslot]; trivial
  . cases hOk

theorem memo_insert_preserves_outside (m : Mem) (tbl : MemoState)
    (g : Gen) (k : MemoKey) (v : MemoVal)
    (i : Nat) (hi : i < tbl.base \/ tbl.base + memoSlotWords * memoNumSlots tbl <= i) :
    (memoInsert m tbl g k v)[i]? = m[i]? := by
  unfold memoInsert
  apply writeWords_outside
  have hlt := memoTargetSlot_lt m tbl g k
  have hlen : (encodeMemoEntry g k v).length = memoSlotWords := rfl
  rw [hlen]
  unfold memoSlotWords at hi
  unfold memoSlotOff memoSlotWords
  have hmul : 6 * (memoTargetSlot m tbl g k + 1) <= 6 * memoNumSlots tbl :=
    Nat.mul_le_mul_left 6 (by omega)
  rcases hi with hL | hR
  . exact Or.inl (by omega)
  . exact Or.inr (by omega)

end LambKernel.Arena
