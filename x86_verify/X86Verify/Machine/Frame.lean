import X86Verify.Machine.Memory

/-! Composition of write footprints at procedure boundaries. Physical memory equality
outside the callee's possible writes suffices to recover any disjoint caller assertion. -/
namespace X86Verify.Machine
open X86 X86.User

/-- A half-open interval of virtual byte addresses. -/
def Region (start : U64) (count : Nat) (la : Nat) : Prop :=
  start.toNat ≤ la ∧ la < start.toNat + count

variable {c : Context} {m m' : Contents} {allowed more : Nat → Prop}
    {p : U64} {n : Nat} {v : Bits n} {image : Image}

theorem Outside.weaken (outside : Outside c m m' allowed)
    (sub : ∀ la, allowed la → more la) : Outside c m m' more :=
  fun a keep => outside a fun la mapped writes => keep la mapped (sub la writes)

theorem Outside.single : Outside c m (c.store m p v) (Region p (n / 8)) :=
  .store fun _ lt => ⟨Nat.le_add_right .., Nat.add_lt_add_left lt _⟩

theorem Outside.pointsTo {kind : AccessKind} {la : Nat} {bytes : List Byte}
    (outside : Outside c m m' allowed) (held : PointsTo c.space c.fp m kind la bytes)
    (apart : ∀ i, i < bytes.length → ¬ allowed (la + i)) :
    PointsTo c.space c.fp m' kind la bytes := by
  refine held.congr fun i a within found _ => outside a fun loc written => ?_
  rw [c.apart _ _ _ _ _ written found]
  exact apart i within

theorem Outside.read (outside : Outside c m m' allowed) (h : Read c m p v)
    (apart : ∀ i, i < n / 8 → ¬ allowed (p.toNat + i)) : Read c m' p v :=
  { h with read := outside.pointsTo h.read (by simpa using apart) }

theorem Outside.cell (outside : Outside c m m' allowed) (h : Cell c m p v)
    (apart : ∀ i, i < n / 8 → ¬ allowed (p.toNat + i)) : Cell c m' p v :=
  ⟨outside.read h.toRead apart, outside.pointsTo h.write (by simpa using apart)⟩


/-- The i-th 64-bit slot below an incoming RSP. Slot zero contains the return address. -/
def slot (sp : U64) (i : Nat) := sp - Bits.ofNat 64 (8 * i)

def Scratch (sp : U64) (n : Nat) (la : Nat) := sp.toNat - 8 * n ≤ la ∧ la < sp.toNat

/-- A return address and `n` initially unconstrained but writable slots below it. -/
structure Stack (c : Context) (m : Contents) (sp ret : U64) (n : Nat) : Prop where
  ra : Read c m sp ret
  low : ret.toNat < 2 ^ 47
  room : 8 * n ≤ sp.toNat
  cells : ∀ i, 0 < i → i ≤ n → ∃ old : U64, Cell c m (slot sp i) old

variable {sp ret : U64} {count i j : Nat}

@[simp] theorem slot_zero (sp : U64) : slot sp 0 = sp := by
  change sp - 0#64 = sp
  simp

theorem slot_next (sp : U64) (i : Nat) : slot sp (i + 1) + 8#64 = slot sp i := by
  unfold slot Bits.ofNat
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem slot_slot (sp : U64) (i j : Nat) : slot (slot sp i) j = slot sp (i + j) := by
  unfold slot Bits.ofNat
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.sub_sub]

theorem Stack.slotNat (h : Stack c m sp ret count) (le : i ≤ count) :
    (slot sp i).toNat = sp.toNat - 8 * i := by
  have room := h.room
  have lt := h.ra.low
  unfold Bits.toNat at *
  unfold slot Bits.ofNat
  have small : 8 * i < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub_of_not_usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [BitVec.usubOverflow_eq, decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  omega

theorem Stack.separate (h : Stack c m sp ret count) (left : i ≤ count) (right : j ≤ count)
    (different : i ≠ j) : Separate (slot sp i) 64 (slot sp j) 64 := by
  have room := h.room
  rw [Separate, h.slotNat left, h.slotNat right]
  omega

theorem Stack.above (h : Stack c m sp ret count) (pos : 0 < i) (le : i ≤ count) :
    Separate sp 64 (slot sp i) 64 := by
  have room := h.room
  rw [Separate, h.slotNat le]
  omega

theorem Stack.store {x : U64} (h : Stack c m sp ret count) (pos : 0 < i) (le : i ≤ count) :
    Outside c m (c.store m (slot sp i) x) (Scratch sp count) := by
  have room := h.room
  refine .store fun j small => ?_
  rw [Scratch, h.slotNat le]
  omega

/-- Reuse a procedure's stack after an update below the return address. -/
theorem Stack.put (h : Stack c m sp ret count) (pos : 0 < i) (le : i ≤ count) (x : U64) :
    Stack c (c.store m (slot sp i) x) sp ret count := by
  refine ⟨h.ra.keep (h.above pos le), h.low, h.room, fun j jpos jle => ?_⟩
  obtain ⟨v, held⟩ := h.cells j jpos jle
  by_cases e : j = i
  · subst j
    exact ⟨x, held.put x⟩
  · exact ⟨v, held.keep (h.separate jle le e)⟩

theorem Stack.keep (h : Stack c m sp ret count)
    (outside : Outside c m m' allowed)
    (apart : ∀ la, sp.toNat - 8 * count ≤ la → la < sp.toNat + 8 → ¬ allowed la) :
    Stack c m' sp ret count := by
  have room := h.room
  refine ⟨outside.read h.ra (fun i small => apart _ (by omega) (by omega)),
    h.low, room, fun i pos le => ?_⟩
  obtain ⟨v, held⟩ := h.cells i pos le
  refine ⟨v, outside.cell held fun j small => ?_⟩
  rw [h.slotNat le]
  exact apart _ (by omega) (by omega)

/-- The hardware stack after pushing a return address into slot `i`. -/
theorem Stack.enter (h : Stack c m sp ret count) {target : U64} {n : Nat}
    (room : i + n ≤ count) (saved : Read c m (slot sp i) target) (low : target.toNat < 2 ^ 47) :
    Stack c m (slot sp i) target n := by
  have capacity := h.room
  refine ⟨saved, low, ?_, fun j pos le => ?_⟩
  · rw [h.slotNat (by omega)]
    omega
  · rw [slot_slot]
    exact h.cells (i + j) (by omega) (by omega)

/-! ## Reconstructing a writable cell when only its permissions were retained -/

private def packed (bytes : List Byte) : Nat :=
  bytes.foldr (fun b acc => b.toNat + 2 ^ 8 * acc) 0

private theorem packed_lt (bytes : List Byte) : packed bytes < 2 ^ (8 * bytes.length) := by
  induction bytes with
  | nil => decide
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    change BitVec.toNat b + 2 ^ 8 * packed bs < _
    have lt := b.isLt
    omega

private theorem packed_byte (bytes : List Byte) {i : Nat} (lt : i < bytes.length) :
    ((packed bytes >>> (8 * i)) % 2 ^ 8) = bytes[i].toNat := by
  induction bytes generalizing i with
  | nil => cases lt
  | cons b bs ih =>
    change (((BitVec.toNat b + 2 ^ 8 * packed bs) >>> (8 * i)) % 2 ^ 8) = _
    have small := b.isLt
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.shiftRight_zero, List.getElem_cons_zero, Bits.toNat]
      omega
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (8 * i), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt small, Nat.zero_add,
        List.getElem_cons_succ]
      exact ih (by simpa using lt)

theorem repack {bytes : List Byte} (size : bytes.length = n / 8) :
    (Bits.ofBytes n bytes).toBytes = bytes := by
  have small : packed bytes < 2 ^ n :=
    Nat.lt_of_lt_of_le (packed_lt bytes) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold Bits.toBytes
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, size]
  intro i _ lt
  rw [List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  change BitVec.toNat (BitVec.setWidth 8 ((BitVec.ofNat n (packed bytes)) >>> (8 * i))) = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact packed_byte bytes lt

/-- No memory equality is needed to recover a slot if its old value is dead. The address
space and footprint in the context are fixed, and only the contents change. -/
theorem Cell.refresh (h : Cell c m p v) (m' : Contents) : ∃ w : Bits n, Cell c m' p w := by
  let atByte (i : Nat) := m'.get ((c.space.lookup .read (p.toNat + i)).getD 0)
  let bytes := (List.range (n / 8)).map atByte
  have size : bytes.length = n / 8 := by simp [bytes]
  have held {kind} (old : PointsTo c.space c.fp m kind p.toNat v.toBytes) :
      PointsTo c.space c.fp m' kind p.toNat (Bits.ofBytes n bytes).toBytes := by
    rw [repack size]
    refine ⟨fun i b inBytes => ?_⟩
    obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.1 inBytes
    have index : i < v.toBytes.length := by rw [bytes_size, ← size]; exact lt
    obtain ⟨a, found, allowed⟩ := old.at index
    obtain ⟨a', read, _⟩ := h.read.at index
    cases AddressSpace.address_unique found read
    refine ⟨a, found, ?_, allowed⟩
    simpa [bytes, atByte, read] using value
  exact ⟨_, ⟨⟨h.low, h.within, held h.read⟩, held h.write⟩⟩

end X86Verify.Machine
