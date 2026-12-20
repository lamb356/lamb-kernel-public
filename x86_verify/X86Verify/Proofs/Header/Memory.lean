import X86Verify.Specs.Header

/-! Byte-level facts about the LKIR input, stack and result buffer. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User Machine

variable {c : Context} {m m' : Contents} {p sp ret : U64} {count n i : Nat}

theorem addNat {q : U64} {d : Nat} (small : q.toNat + d ≤ 2 ^ 47) :
    (q + BitVec.ofNat 64 d).toNat = q.toNat + d := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem Writable.offset (w : Writable c p count) {d : Nat} (le : d ≤ count) :
    (p + BitVec.ofNat 64 d).toNat = p.toNat + d := by
  have := w.low
  exact addNat (by omega)

theorem Writable.slice (w : Writable c p count) {d k : Nat} (le : d + k ≤ count) :
    Writable c (p + BitVec.ofNat 64 d) k := by
  have small := w.low
  have off := w.offset (d := d) (by omega)
  refine ⟨by omega, fun j hj => ?_⟩
  rw [off, Nat.add_assoc]
  exact w.access (d + j) (by omega)

/-- Recover a typed cell from permissions without constraining its previous contents. -/
theorem Writable.cell (w : Writable c p count) (m : Contents) (n : Nat)
    (size : n / 8 ≤ count) (within : p.toNat % 8 + n / 8 ≤ 8) (pos : 0 < count) :
    ∃ v : Bits n, Cell c m p v := by
  have low := w.low
  let empty : Contents := Table.const 0#8
  have rights (kind) (ordinary : kind = AccessKind.read ∨ kind = .write) :
      PointsTo c.space c.fp empty kind p.toNat (Bits.toBytes 0#n) := by
    refine ⟨fun i b found => ?_⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
    have small := lt
    rw [bytes_size] at small
    obtain ⟨a, rd, wr, st, perm⟩ := w.access i (by omega)
    have value : empty.get a = (Bits.toBytes 0#n)[i] := by
      simp [empty, Bits.toBytes, Bits.lane, Bits.slice, Bits.zext]
    rcases ordinary with rfl | rfl
    · exact ⟨a, rd, value, st⟩
    · exact ⟨a, wr, value, st, perm⟩
  have init : Cell c empty p (0#n) :=
    ⟨⟨by omega, within, rights .read (.inl rfl)⟩, rights .write (.inr rfl)⟩
  exact init.refresh m

theorem Writable.atOffset (w : Writable c p count) (aligned : p.toNat % 8 = 0)
    (m : Contents) (d n : Nat) (size : d + n / 8 ≤ count)
    (within : d % 8 + n / 8 ≤ 8) (pos : 0 < n / 8) :
    ∃ v : Bits n, Cell c m (p + BitVec.ofNat 64 d) v := by
  refine (w.slice size).cell m n (Nat.le_refl _) ?_ pos
  rw [w.offset (by omega), Nat.add_mod, aligned, Nat.zero_add, Nat.mod_mod]
  exact within

theorem stackSpace (h : Stack c m sp ret count) (j : Nat) (le : j ≤ count) :
    Writable c (slot sp j) (8 * j) := by
  have room := h.room
  have low := h.ra.low
  have base := h.slotNat le
  refine ⟨by omega, fun k bound => ?_⟩
  have pos : 0 < j - k / 8 := by omega
  have inStack : j - k / 8 ≤ count := by omega
  obtain ⟨v, held⟩ := h.cells (j - k / 8) pos inStack
  have byte : k % 8 < v.toBytes.length := by rw [bytes_size]; omega
  obtain ⟨a, rd, stable⟩ := held.read.at byte
  obtain ⟨b, wr, rights⟩ := held.write.at byte
  obtain rfl := AddressSpace.address_unique rd wr
  have here : (slot sp j).toNat + k = (slot sp (j - k / 8)).toNat + k % 8 := by
    rw [base, h.slotNat inStack]
    omega
  rw [here]
  exact ⟨_, rd, wr, stable, rights.2⟩

theorem stackAligned (h : Stack c m sp ret count) (j : Nat) (le : j ≤ count) :
    (slot sp j).toNat % 8 = 0 := by
  have room := h.room
  have alignment := h.ra.aligned64
  rw [h.slotNat le]
  omega

theorem slotOffset {j k : Nat} (bound : k ≤ j) :
    slot sp j + BitVec.ofNat 64 (8 * k) = slot sp (j - k) := by
  unfold slot Bits.ofNat
  rw [show 8 * j = 8 * (j - k) + 8 * k by omega, BitVec.ofNat_add, ← BitVec.sub_sub,
    BitVec.sub_add_cancel]

theorem Writable.separate (w : Writable c p count) {a b n k : Nat}
    (left : a ≤ count) (right : b ≤ count) (before : a + n / 8 ≤ b) :
    Separate (p + BitVec.ofNat 64 a) n (p + BitVec.ofNat 64 b) k := by
  rw [Separate, w.offset left, w.offset right]
  omega

theorem Writable.start (w : Writable c p count) {b n k : Nat}
    (right : b ≤ count) (before : n / 8 ≤ b) :
    Separate p n (p + BitVec.ofNat 64 b) k := by
  rw [Separate, w.offset right]
  omega

/-- A word in the byte slice may cross an aligned eight-byte block. -/
structure FieldRead (c : Context) (m : Contents) (p : U64) {n : Nat} (v : Bits n) : Prop where
  low : p.toNat + n / 8 ≤ 2 ^ 47
  read : PointsTo c.space c.fp m .read p.toNat v.toBytes

structure Inputs (c : Context) (m : Contents) (p : U64) (r : Raw) : Prop where
  low : p.toNat + 64 ≤ 2 ^ 47
  signature : FieldRead c m p r.signature
  version : FieldRead c m (p + 8#64) r.version
  flags : FieldRead c m (p + 12#64) r.flags
  strings : FieldRead c m (p + 16#64) r.counts.strings
  names : FieldRead c m (p + 20#64) r.counts.names
  levels : FieldRead c m (p + 24#64) r.counts.levels
  levelLists : FieldRead c m (p + 28#64) r.counts.levelLists
  nameLists : FieldRead c m (p + 32#64) r.counts.nameLists
  exprs : FieldRead c m (p + 36#64) r.counts.exprs
  decls : FieldRead c m (p + 40#64) r.counts.decls
  indTypes : FieldRead c m (p + 44#64) r.counts.indTypes
  indCtors : FieldRead c m (p + 48#64) r.counts.indCtors
  mutDefs : FieldRead c m (p + 52#64) r.counts.mutDefs
  reserved0 : FieldRead c m (p + 56#64) r.reserved0
  reserved1 : FieldRead c m (p + 60#64) r.reserved1

theorem Raw.bytes_length (r : Raw) : r.bytes.length = 64 := by
  simp [Raw.bytes, Counts.headerBytes]

/-- Expose one field and continue with the remainder of the input. -/
theorem nextField {d : Nat} {v : Bits n} {rest : List Byte}
    (low : p.toNat + 64 ≤ 2 ^ 47)
    (h : PointsTo c.space c.fp m .read (p.toNat + d) (v.toBytes ++ rest))
    (fits : d + n / 8 ≤ 64) :
    FieldRead c m (p + BitVec.ofNat 64 d) v ∧
    PointsTo c.space c.fp m .read (p.toNat + (d + n / 8)) rest := by
  have off := addNat (q := p) (d := d) (by omega)
  refine ⟨⟨by omega, by rw [off]; exact h.left⟩, ?_⟩
  have tail := h.drop v.toBytes.length
  rw [List.drop_left, bytes_size, Nat.add_assoc] at tail
  exact tail

theorem keepWire {r : Raw} (h : Wire c m p r) (apart : OffStack sp p.toNat 64)
    (out : Outside c m m' (Scratch sp 18)) : Inputs c m' p r := by
  have low := h.low
  have bytes : PointsTo c.space c.fp m' .read p.toNat r.bytes := by
    refine out.pointsTo h.read fun i lt => ?_
    rw [Raw.bytes_length] at lt
    unfold Scratch
    unfold OffStack at apart
    omega
  have remaining : PointsTo c.space c.fp m' .read p.toNat (r.bytes ++ []) := by
    rw [List.append_nil]
    exact bytes
  simp only [Raw.bytes, Counts.headerBytes, List.append_assoc] at remaining
  obtain ⟨signature, rest⟩ := nextField (d := 0) low remaining (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at signature
  obtain ⟨version, rest⟩ := nextField low rest (by decide)
  obtain ⟨flags, rest⟩ := nextField low rest (by decide)
  obtain ⟨strings, rest⟩ := nextField low rest (by decide)
  obtain ⟨names, rest⟩ := nextField low rest (by decide)
  obtain ⟨levels, rest⟩ := nextField low rest (by decide)
  obtain ⟨levelLists, rest⟩ := nextField low rest (by decide)
  obtain ⟨nameLists, rest⟩ := nextField low rest (by decide)
  obtain ⟨exprs, rest⟩ := nextField low rest (by decide)
  obtain ⟨decls, rest⟩ := nextField low rest (by decide)
  obtain ⟨indTypes, rest⟩ := nextField low rest (by decide)
  obtain ⟨indCtors, rest⟩ := nextField low rest (by decide)
  obtain ⟨mutDefs, rest⟩ := nextField low rest (by decide)
  obtain ⟨reserved0, rest⟩ := nextField low rest (by decide)
  obtain ⟨reserved1, _⟩ := nextField low rest (by decide)
  exact ⟨low, signature, version, flags, strings, names, levels, levelLists, nameLists, exprs,
    decls, indTypes, indCtors, mutDefs, reserved0, reserved1⟩

set_option maxRecDepth 4096 in
theorem magic_pin : (List.range' 0x42afdf 8).map rodataImage.get = magic.toBytes := by decide +kernel

theorem magic_read (h : MagicAt c m) (apart : OffStack sp 0x42afdf 8)
    (out : Outside c m m' (Scratch sp 18)) :
    PointsTo c.space c.fp m' .read 0x42afdf magic.toBytes := by
  unfold MagicAt at h
  rw [magic_pin] at h
  refine out.pointsTo h fun i lt => ?_
  rw [bytes_size] at lt
  unfold Scratch OffStack at *
  omega

theorem Counts.bytes_length (s : Counts) : s.bytes.length = 48 := by
  simp [Counts.bytes, Counts.headerBytes]

end X86Verify.Header
