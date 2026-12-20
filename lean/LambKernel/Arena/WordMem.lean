/-!
Flat `Array UInt32` word memory model, canonical kernel `ErrorKind`,
disjoint region algebra, and frame preservation lemmas for Stage 2.
-/

namespace LambKernel.Arena

/-- Flat word-addressable arena memory matching `&mut [u32]`. -/
abbrev Mem := Array UInt32

/-- Canonical sentinel word (`u32::MAX`). -/
def sentinel : UInt32 := 0xFFFFFFFF

/-- Canonical kernel error kinds matching `crates/lamb-kernel-core/src/lib.rs`. -/
inductive ErrorKind where
  | arenaOom
  | malformedIr
  | invalidMemoPow2
  | alreadyDeclared
  | unknownConstant
  | declTypeMismatch
  | thmTypeIsNotProp
  | appTypeMismatch
  | exprTypeMismatch
  | letTypeMismatch
  | funExpected
  | typeExpected
  | invalidProj
  | duplicateLevelParam
  | unknownLevelParam
  | levelParamArity
  | invalidInduct
  | invalidQuot
  | unsafeInSafe
  | partialInSafe
  | whnfLimit
  | stackOverflow
  | other
  deriving DecidableEq, Repr, Inhabited

/-- Total word read with default `0` out of bounds. -/
def readWord (m : Mem) (idx : Nat) : UInt32 :=
  m.getD idx 0

/-- Checked word read returning `Option UInt32`. -/
def readWord? (m : Mem) (idx : Nat) : Option UInt32 :=
  m[idx]?

/-- Bounds-checked word write; leaves `m` unchanged if `idx >= m.size`. -/
def writeWord (m : Mem) (idx : Nat) (val : UInt32) : Mem :=
  m.setIfInBounds idx val

/-- Write a contiguous list of words starting at `off`. -/
def writeWords (m : Mem) (off : Nat) : List UInt32 -> Mem
  | [] => m
  | w :: ws => writeWords (writeWord m off w) (off + 1) ws

/-- Read `len` contiguous words starting at `off`. -/
def readWords (m : Mem) (off : Nat) : Nat -> List UInt32
  | 0 => []
  | len + 1 => readWord m off :: readWords m (off + 1) len

/-- Zero `len` contiguous words starting at `off`. -/
def writeZeros (m : Mem) (off : Nat) : Nat -> Mem
  | 0 => m
  | len + 1 => writeZeros (writeWord m off 0) (off + 1) len

/-- Half-open word region `[base, base + len)`. -/
structure Region where
  base : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Membership predicate `base <= i < base + len`. -/
def Region.contains (r : Region) (i : Nat) : Prop :=
  r.base <= i /\ i < r.base + r.len

/-- Region fits within memory `m`. -/
def Region.inBounds (r : Region) (m : Mem) : Prop :=
  r.base + r.len <= m.size

/-- Two regions do not overlap. -/
def Region.Disjoint (r1 r2 : Region) : Prop :=
  r1.base + r1.len <= r2.base \/ r2.base + r2.len <= r1.base

/-- Two memories have equal length and agree outside region `r`. -/
def MemAgreeOutside (m1 m2 : Mem) (r : Region) : Prop :=
  m1.size = m2.size /\
    forall i, (i < r.base \/ r.base + r.len <= i) -> m1[i]? = m2[i]?

/-- Two memories agree at every word inside region `r`. -/
def MemAgreeOn (m1 m2 : Mem) (r : Region) : Prop :=
  forall i, r.contains i -> m1[i]? = m2[i]?

/-! ### Single-word frame lemmas -/

theorem readWord_eq_getD (m : Mem) (idx : Nat) :
    readWord m idx = (m[idx]?).getD 0 := by
  unfold readWord Array.getD
  split <;> rename_i h
  . simp [Array.getElem?_eq_getElem h]
  . simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem writeWord_size (m : Mem) (idx : Nat) (val : UInt32) :
    (writeWord m idx val).size = m.size := by
  simp [writeWord]

theorem readWord?_writeWord_eq (m : Mem) (idx : Nat) (val : UInt32)
    (h : idx < m.size) :
    (writeWord m idx val)[idx]? = some val := by
  simp [writeWord, h]

theorem readWord?_writeWord_ne (m : Mem) (idx i : Nat) (val : UInt32)
    (h : Not (i = idx)) :
    (writeWord m idx val)[i]? = m[i]? := by
  have hne : Not (idx = i) := fun heq => h heq.symm
  simp [writeWord, hne]

theorem readWord_writeWord_eq (m : Mem) (idx : Nat) (val : UInt32)
    (h : idx < m.size) :
    readWord (writeWord m idx val) idx = val := by
  rw [readWord_eq_getD, readWord?_writeWord_eq m idx val h]
  rfl

theorem readWord_writeWord_ne (m : Mem) (idx i : Nat) (val : UInt32)
    (h : Not (i = idx)) :
    readWord (writeWord m idx val) i = readWord m i := by
  rw [readWord_eq_getD, readWord_eq_getD, readWord?_writeWord_ne m idx i val h]

theorem readWord_congr_getElem? (m1 m2 : Mem) (i : Nat)
    (h : m1[i]? = m2[i]?) :
    readWord m1 i = readWord m2 i := by
  rw [readWord_eq_getD, readWord_eq_getD, h]

/-! ### Multi-word write/read frame lemmas -/

theorem writeWords_size (m : Mem) (off : Nat) (ws : List UInt32) :
    (writeWords m off ws).size = m.size := by
  induction ws generalizing m off with
  | nil => rfl
  | cons w ws ih =>
    simp only [writeWords]
    rw [ih, writeWord_size]

theorem writeWords_outside (m : Mem) (off i : Nat) (ws : List UInt32)
    (h : i < off \/ off + ws.length <= i) :
    (writeWords m off ws)[i]? = m[i]? := by
  induction ws generalizing m off with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at h
    simp only [writeWords]
    have h1 : i < off + 1 \/ (off + 1) + ws.length <= i := by omega
    have hne : Not (i = off) := by omega
    rw [ih (writeWord m off w) (off + 1) h1, readWord?_writeWord_ne m off i w hne]

theorem readWord_writeWords_outside (m : Mem) (off i : Nat) (ws : List UInt32)
    (h : i < off \/ off + ws.length <= i) :
    readWord (writeWords m off ws) i = readWord m i :=
  readWord_congr_getElem? _ _ i (writeWords_outside m off i ws h)

theorem writeWords_agreeOutside (m : Mem) (off : Nat) (ws : List UInt32) :
    MemAgreeOutside (writeWords m off ws) m (Region.mk off ws.length) :=
  And.intro (writeWords_size m off ws) (fun i h => writeWords_outside m off i ws h)

theorem readWord_writeWords_in (m : Mem) (off k : Nat) (ws : List UInt32)
    (hk : k < ws.length) (hb : off + ws.length <= m.size) :
    readWord (writeWords m off ws) (off + k) = ws[k] := by
  induction ws generalizing m off k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons w ws ih =>
    simp only [writeWords]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hout : off < off + 1 \/ (off + 1) + ws.length <= off := Or.inl (by omega)
      rw [readWord_writeWords_outside _ (off + 1) off ws hout]
      have hlt : off < m.size := by
        simp only [List.length_cons] at hb
        omega
      exact readWord_writeWord_eq m off w hlt
    | succ k' =>
      simp only [List.getElem_cons_succ]
      have hk' : k' < ws.length := by
        simp only [List.length_cons] at hk
        omega
      have hb' : (off + 1) + ws.length <= (writeWord m off w).size := by
        rw [writeWord_size]
        simp only [List.length_cons] at hb
        omega
      have heq : off + (k' + 1) = (off + 1) + k' := by omega
      rw [heq]
      exact ih (writeWord m off w) (off + 1) k' hk' hb'

theorem readWords_length (m : Mem) (off len : Nat) :
    (readWords m off len).length = len := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [readWords, List.length_cons, ih]

theorem readWords_congr (m1 m2 : Mem) (off len : Nat)
    (h : forall i, off <= i /\ i < off + len -> m1[i]? = m2[i]?) :
    readWords m1 off len = readWords m2 off len := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [readWords]
    have h0 : m1[off]? = m2[off]? := h off (And.intro (Nat.le_refl off) (by omega))
    have hw : readWord m1 off = readWord m2 off := readWord_congr_getElem? m1 m2 off h0
    have hrest : readWords m1 (off + 1) n = readWords m2 (off + 1) n :=
      ih (off + 1) (fun i hi => h i (And.intro (by omega) (by omega)))
    rw [hw, hrest]

theorem readWords_writeWords (m : Mem) (off : Nat) (ws : List UInt32)
    (hb : off + ws.length <= m.size) :
    readWords (writeWords m off ws) off ws.length = ws := by
  induction ws generalizing m off with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons, writeWords, readWords]
    have hout : off < off + 1 \/ (off + 1) + ws.length <= off := Or.inl (by omega)
    have h0 : readWord (writeWords (writeWord m off w) (off + 1) ws) off = w := by
      rw [readWord_writeWords_outside _ (off + 1) off ws hout]
      have hlt : off < m.size := by
        simp only [List.length_cons] at hb
        omega
      exact readWord_writeWord_eq m off w hlt
    have hb' : (off + 1) + ws.length <= (writeWord m off w).size := by
      rw [writeWord_size]
      simp only [List.length_cons] at hb
      omega
    rw [h0, ih (writeWord m off w) (off + 1) hb']

theorem readWords_getElem (m : Mem) (off len k : Nat) (hk : k < len) :
    (readWords m off len)[k]'(by rw [readWords_length]; exact hk) = readWord m (off + k) := by
  induction len generalizing off k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    cases k with
    | zero => simp [readWords]
    | succ k' =>
      have hk' : k' < n := by omega
      have h := ih (off + 1) k' hk'
      have heq : off + 1 + k' = off + (k' + 1) := by omega
      rw [heq] at h
      simpa [readWords] using h

/-! ### Zero-fill lemmas -/

theorem writeZeros_size (m : Mem) (off len : Nat) :
    (writeZeros m off len).size = m.size := by
  induction len generalizing m off with
  | zero => rfl
  | succ n ih =>
    simp only [writeZeros]
    rw [ih, writeWord_size]

theorem writeZeros_outside (m : Mem) (off len i : Nat)
    (h : i < off \/ off + len <= i) :
    (writeZeros m off len)[i]? = m[i]? := by
  induction len generalizing m off with
  | zero => rfl
  | succ n ih =>
    simp only [writeZeros]
    have h1 : i < off + 1 \/ (off + 1) + n <= i := by omega
    have hne : Not (i = off) := by omega
    rw [ih (writeWord m off 0) (off + 1) h1, readWord?_writeWord_ne m off i 0 hne]

theorem readWord_writeZeros_in (m : Mem) (off len i : Nat)
    (hi : off <= i /\ i < off + len) (hb : i < m.size) :
    readWord (writeZeros m off len) i = 0 := by
  induction len generalizing m off with
  | zero => omega
  | succ n ih =>
    simp only [writeZeros]
    by_cases heq : i = off
    . subst heq
      have hout : i < i + 1 \/ (i + 1) + n <= i := Or.inl (by omega)
      rw [readWord_congr_getElem? _ _ i (writeZeros_outside _ (i + 1) n i hout)]
      exact readWord_writeWord_eq m i 0 hb
    . have hi' : off + 1 <= i /\ i < (off + 1) + n := And.intro (by omega) (by omega)
      have hb' : i < (writeWord m off 0).size := by rw [writeWord_size]; exact hb
      exact ih (writeWord m off 0) (off + 1) hi' hb'

/-! ### Disjoint region algebra -/

theorem Region.disjoint_symm {r1 r2 : Region} (h : Region.Disjoint r1 r2) :
    Region.Disjoint r2 r1 := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem Region.disjoint_not_both {r1 r2 : Region} (hd : Region.Disjoint r1 r2)
    (i : Nat) (h1 : r1.contains i) (h2 : r2.contains i) : False := by
  unfold Region.contains at h1 h2
  cases hd with
  | inl h => omega
  | inr h => omega

theorem memAgreeOutside_implies_agreeOn_disjoint {m1 m2 : Mem} {r1 r2 : Region}
    (ha : MemAgreeOutside m1 m2 r1) (hd : Region.Disjoint r1 r2) :
    MemAgreeOn m1 m2 r2 := by
  intro i hi
  apply ha.2 i
  unfold Region.contains at hi
  cases hd with
  | inl h => exact Or.inr (by omega)
  | inr h => exact Or.inl (by omega)

theorem u32_toNat_ofNat_lt (n : Nat) (h : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  have hmod : (UInt32.ofNat n).toNat = n % UInt32.size := UInt32.toNat_ofNat_of_lt' (by
    change n < UInt32.size; exact h) |> fun heq => by
    rw [heq]; exact (Nat.mod_eq_of_lt h).symm
  rw [hmod]
  exact Nat.mod_eq_of_lt h

theorem u64_toNat_lt (n : UInt64) : n.toNat < 4294967296 * 4294967296 :=
  n.toFin.isLt

end LambKernel.Arena
