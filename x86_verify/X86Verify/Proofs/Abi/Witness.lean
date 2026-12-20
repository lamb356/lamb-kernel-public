import X86Verify.Specs.Abi

/-!
An identity-mapped user space witnessing both sides of the layout guard.
The loaded text is the exact linked image. Arbitrary input bytes up to 64 KiB,
a 2 MiB arena, output words and a separate 128 KiB stack fit below the text.
The same initial memory can witness the interior call contract, so that
its premise cannot be discharged simply by contradiction on the buffers.
-/
namespace X86Verify.Abi.Witness
open X86 X86.User Machine

def space : AddressSpace := .ofFn fun page =>
  if page < 1024 then some ⟨page, true, true, false, none⟩
  else if page < 1066 then some ⟨page, true, false, true, none⟩
  else if page < 1068 then some ⟨page, true, false, false, none⟩
  else none

def footprint : Footprint where
  stable := fun _ => True
  writable := fun a => a < 0x400000
  code := fun a => 0x400000 ≤ a ∧ a < 0x42a000

private theorem idAddr (p : Nat) : p / pageBytes * pageBytes + p % pageBytes = p := by
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem unique (k : AccessKind) (p a : Nat)
    (h : space.lookup k p = some a) : p = a := by
  simp only [AddressSpace.lookup, space, Table.ofFn, Table.get] at h
  split at h
  · cases k <;> simp only [Option.filter, Mapping.allows, ↓reduceIte, Option.map,
      Option.some.injEq, idAddr] at h <;> first | exact h | cases h
  · split at h
    · cases k <;> simp only [Option.filter, Mapping.allows, ↓reduceIte, Option.map,
      Option.some.injEq, idAddr] at h <;> first | exact h | cases h
    · split at h
      · cases k <;> simp only [Option.filter, Mapping.allows, ↓reduceIte, Option.map,
          Option.some.injEq, idAddr] at h <;> first | exact h | cases h
      · cases h

def ctx : Context where
  space := space
  fp := footprint
  apart := fun k l p q a h j => (unique k p a h).trans (unique l q a j).symm
  valid := fun _ h => ⟨trivial, Nat.not_lt.mpr h.1⟩

theorem dataAt {p : Nat} (lo : p < 0x400000)
    (k : AccessKind) (data : k = .read ∨ k = .write) :
    ctx.space.lookup k p = some p ∧ ctx.fp.allows k p := by
  have small : p / pageBytes < 1024 := by unfold pageBytes; omega
  rcases data with rfl | rfl <;>
    simp [ctx, AddressSpace.lookup, space, Table.get, Table.ofFn, small, Mapping.allows,
          Option.filter, Option.map, idAddr, Footprint.allows, footprint, lo]

def sp : U64 := 0x380008#64
def ret : U64 := 0x40d4d4#64

def mem (input : List Byte) : Contents := .ofFn fun a =>
  if 0x400000 ≤ a then (if a < 0x42a000 then programImage.get a else rodataImage.get a)
  else if sp.toNat ≤ a then ret.toBytes[a - sp.toNat]?.getD 0
  else if (slot sp 31).toNat ≤ a then (Bits.toBytes (4#64 : U64))[a - (slot sp 31).toNat]?.getD 0
  else if (slot sp 32).toNat ≤ a then (Bits.toBytes (0x40d651#64 : U64))[a - (slot sp 32).toNat]?.getD 0
  else if a < 0x20000 then input[a - 0x10000]?.getD 0
  else 0

theorem loaded (bs : List Byte) : programImage.Loaded ctx (mem bs) := by
  intro p lo hi
  change 0x401000 ≤ p at lo
  change p < 0x4290f7 at hi
  have first : ¬ p / pageBytes < 1024 := by unfold pageBytes; omega
  have last : p / pageBytes < 1066 := by unfold pageBytes; omega
  refine ⟨fun i b ith => ?_⟩
  cases i with
  | succ i => simp at ith
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ith
    subst b
    refine ⟨p, ?_, ?_, (show 0x400000 ≤ p ∧ p < 0x42a000 by omega)⟩
    · simp [ctx, AddressSpace.lookup, space, Table.get, Table.ofFn, first, last,
            Mapping.allows, Option.filter, Option.map, idAddr]
    · change (mem bs).lookup p = _
      simp only [mem, Table.ofFn, if_pos (show 0x400000 ≤ p by omega),
        if_pos (show p < 0x42a000 by omega)]

theorem constants (bs : List Byte) (p : Nat)
    (lo : rodataImage.base ≤ p) (hi : p < rodataImage.stop) :
    PointsTo ctx.space ctx.fp (mem bs) .read p [rodataImage.get p] := by
  change 0x42a000 ≤ p at lo
  change p < 0x42b8a4 at hi
  have first : ¬ p / pageBytes < 1024 := by unfold pageBytes; omega
  have past : ¬ p / pageBytes < 1066 := by unfold pageBytes; omega
  have last : p / pageBytes < 1068 := by unfold pageBytes; omega
  refine ⟨fun i b ith => ?_⟩
  cases i with
  | succ i => simp at ith
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ith
    subst b
    refine ⟨p, ?_, ?_, trivial⟩
    · simp [ctx, AddressSpace.lookup, space, Table.get, Table.ofFn, first, past, last,
            Mapping.allows, Option.filter, Option.map, idAddr]
    · change (mem bs).lookup p = _
      simp only [mem, Table.ofFn, if_pos (show 0x400000 ≤ p by omega),
        if_neg (Nat.not_lt.mpr lo)]

private theorem zeros {p n : Nat} (lt : p + n ≤ 0x400000) (k : AccessKind)
    (data : k = .read ∨ k = .write) :
    PointsTo ctx.space ctx.fp (.const 0) k p (List.replicate n 0) := by
  refine ⟨fun i b ith => ?_⟩
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp ith
  rw [List.length_replicate] at bound
  rw [List.getElem_replicate] at eq
  obtain ⟨map, allow⟩ := dataAt (p := p+i) (by omega) k data
  exact ⟨_, map, eq, allow⟩

private theorem cell {p : U64} {n : Nat} (bs : List Byte)
    (size : n = 32 ∨ n = 64) (lt : p.toNat + n/8 ≤ 0x400000)
    (aligned : p.toNat % 8 + n/8 ≤ 8) : ∃ w : Bits n, Cell ctx (mem bs) p w := by
  have eq : (Bits.ofNat n 0).toBytes = List.replicate (n/8) 0 := by
    rcases size with rfl | rfl <;> rfl
  have old : Cell ctx (.const 0) p (Bits.ofNat n 0) := by
    refine ⟨⟨by omega, aligned, ?_⟩, ?_⟩ <;> rw [eq]
    · exact zeros lt _ (Or.inl rfl)
    · exact zeros lt _ (Or.inr rfl)
  exact old.refresh _

private theorem ra (bs : List Byte) : Read ctx (mem bs) sp ret := by
  refine ⟨by decide, by decide, ⟨fun i b ith => ?_⟩⟩
  have bound := (List.getElem?_eq_some_iff.mp ith).1
  rw [bytes_size] at bound
  have low : sp.toNat + i < 0x400000 := by change 0x380008 + i < _; omega
  obtain ⟨map, allow⟩ := dataAt low .read (.inl rfl)
  refine ⟨_, map, ?_, allow⟩
  simp only [mem, Table.get, Table.ofFn, Nat.not_le.mpr low, ↓reduceIte,
    Nat.le_add_right, Nat.add_sub_cancel_left, ith, Option.getD_some]

theorem stack (bs : List Byte) : Stack ctx (mem bs) sp ret (32 + 16384) := by
  refine ⟨ra bs, by decide, by decide, fun i _ le => cell bs (.inr rfl) ?_ ?_⟩
  all_goals
    have off : (slot sp i).toNat = 0x380008 - 8*i := by
      unfold slot sp Bits.toNat Bits.ofNat
      have small : 8 * i < 2^64 := by omega
      have val : (BitVec.ofNat 64 (8 * i)).toNat = 8 * i :=
        (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)
      rw [BitVec.toNat_sub_of_not_usubOverflow, val]
      · rfl
      · rw [BitVec.usubOverflow_eq, decide_eq_true_eq, BitVec.lt_def, val]
        change ¬ 0x380008 < 8*i
        omega
    rw [off]
    omega


def call (bs : List Byte) (memo : Word) : Call where
  input := 0x10000#64
  len := Bits.ofNat 64 bs.length
  arena := 0x20000#64
  words := 524288#64
  memo := memo
  out := 0x240000#64
  sp := sp
  ret := ret
  depth := 16384
  data := bs

variable {bs : List Byte} {memo : Word}

theorem size (h : bs.length ≤ 65536) : (call bs memo).len.toNat = bs.length :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))

theorem valid (h : bs.length ≤ 65536) : (call bs memo).valid := by
  unfold Call.valid Layout.Valid
  rw [size h]
  change 0x10000 ≠ 0 ∧ 0x20000 ≠ 0 ∧ 0x240000 ≠ 0 ∧ 0x20000 % 4 = 0 ∧
    0x240000 % 4 = 0 ∧ bs.length < 2^63 ∧ 524288 < 2^61 ∧
    0x10000 + bs.length < 2^64 ∧ 0x20000 + 524288 * 4 < 2^64 ∧ 0x240000 + 32 < 2^64 ∧
    (0x10000 + bs.length ≤ 0x20000 ∨ 0x20000 + 524288 * 4 ≤ 0x10000) ∧
    (0x10000 + bs.length ≤ 0x240000 ∨ 0x240000 + 32 ≤ 0x10000) ∧
    (0x20000 + 524288 * 4 ≤ 0x240000 ∨ 0x240000 + 32 ≤ 0x20000)
  omega

private theorem byteAt (bs : List Byte) {p : Nat} (lo : p < 0x400000)
    (k : AccessKind) (data : k = .read ∨ k = .write) :
    PointsTo ctx.space ctx.fp (mem bs) k p [(mem bs).get p] := by
  refine ⟨fun i b ith => ?_⟩
  cases i with
  | succ i => simp at ith
  | zero =>
    obtain ⟨map, allow⟩ := dataAt lo k data
    exact ⟨_, map, Option.some.inj ith, allow⟩

theorem buffers (h : bs.length ≤ 65536) : Buffers ctx (mem bs) (call bs memo) := by
  refine ⟨size h, ?_, ?_, ?_, ?_, constants _, ?_, ⟨fun i b ith => ?_⟩, ?_, ?_,
    by change 0x240000 + 32 ≤ 2^47; decide, ?_⟩
  · rw [size h]
    change 0x10000 + bs.length ≤ 2^47
    omega
  · change 0x20000 + 4*524288 ≤ 2^47
    decide
  · change 0x380008 % 16 = 8
    decide
  · change 70 ≤ 16384
    decide
  · intro p lo _
    change 0x42a000 ≤ p at lo
    exact ⟨fun h => (show ¬p < 0x380008 by omega) h.2,
      fun h => (show ¬p < 0x20000 + 4*524288 by omega) h.2,
      fun h => (show ¬p < 0x240000+32 by omega) h.2⟩
  · change bs[i]? = some b at ith
    have bound := (List.getElem?_eq_some_iff.mp ith).1
    have low : 0x10000 + i < 0x20000 := by omega
    obtain ⟨map, allow⟩ := dataAt (p := 0x10000+i) (by omega) .read (.inl rfl)
    refine ⟨_, map, ?_, allow⟩
    change (mem bs).get (0x10000+i) = b
    simp only [mem, Table.get, Table.ofFn, if_neg (show ¬0x400000 ≤ 0x10000+i by omega),
      if_neg (show ¬sp.toNat ≤ 0x10000+i by change ¬0x380008 ≤ _; omega),
      if_neg (show ¬(slot sp 31).toNat ≤ 0x10000+i by change ¬0x37ff10 ≤ _; omega),
      if_neg (show ¬(slot sp 32).toNat ≤ 0x10000+i by change ¬0x37ff08 ≤ _; omega),
      if_pos low, Nat.add_sub_cancel_left, ith, Option.getD_some]
  · intro p inside
    change 0x20000 ≤ p ∧ p < 0x20000 + 4*524288 at inside
    exact ⟨_, byteAt bs (by omega) _ (.inl rfl), byteAt bs (by omega) _ (.inr rfl)⟩
  · intro i lt
    have atField : ((call bs memo).field i).toNat = 0x240000 + 4*i := by
      change ((0x240000#64) + BitVec.ofNat 64 (4*i)).toNat = _
      have off : (BitVec.ofNat 64 (4*i)).toNat = 4*i :=
        (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
      rw [BitVec.toNat_add, off]
      exact Nat.mod_eq_of_lt (show 0x240000 + 4*i < 2^64 by omega)
    exact cell bs (.inl rfl) (by rw [atField]; omega) (by rw [atField]; omega)
  · intro p lo hi
    change 0x380008 - 8*(32+16384) ≤ p at lo
    change p < 0x380008 + 8 at hi
    change ¬(0x10000 ≤ p ∧ p < 0x10000+bs.length) ∧
      ¬(0x20000 ≤ p ∧ p < 0x20000 + 4*524288) ∧ ¬(0x240000 ≤ p ∧ p < 0x240000+32)
    omega

end X86Verify.Abi.Witness
