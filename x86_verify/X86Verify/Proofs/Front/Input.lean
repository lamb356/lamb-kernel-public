import X86Verify.Specs.Front
import X86Verify.Proofs.Header.Memory

/-! A total little-endian decomposition of the input's first 64 bytes.
No hypothesis about the magic bytes, alignment, flags or counts is used. -/
namespace X86Verify.Front
open X86 X86.User Machine

private theorem addWord {bs : List Byte} (i : Nat) (fit : i + 4 ≤ bs.length) :
    bs.take i ++ (word bs i).toBytes = bs.take (i + 4) := by
  rw [word, repack, List.take_add]
  simp only [List.length_take, List.length_drop]
  omega

theorem header_bytes {bs : List Byte} (fit : 64 ≤ bs.length) :
    (header bs).bytes = bs.take 64 := by
  have sig : (Bits.ofBytes 64 (bs.take 8)).toBytes = bs.take 8 :=
    repack (by rw [List.length_take]; omega)
  simp only [Header.Raw.bytes, Header.Counts.headerBytes, header, sig, ← List.append_assoc]
  rw [addWord 8 (by omega), addWord 12 (by omega), addWord 16 (by omega),
    addWord 20 (by omega), addWord 24 (by omega), addWord 28 (by omega),
    addWord 32 (by omega), addWord 36 (by omega), addWord 40 (by omega),
    addWord 44 (by omega), addWord 48 (by omega), addWord 52 (by omega),
    addWord 56 (by omega), addWord 60 (by omega)]

variable {c : Context} {m : Contents} {x : Abi.Call}

theorem wire (data : Abi.Buffers c m x) (fit : 64 ≤ x.len.toNat) :
    Header.Wire c m x.input (header x.data) := by
  have low := data.inputLow
  have size := data.size
  refine ⟨by omega, ?_⟩
  rw [header_bytes (by omega)]
  have all := data.bytes
  conv at all => arg 6; rw [← List.take_append_drop 64 x.data]
  exact all.left

theorem magic (data : Abi.Buffers c m x) : Header.MagicAt c m := by
  refine ⟨fun i b ith => ?_⟩
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp ith
  simp only [List.length_map, List.length_range'] at lt
  rw [List.getElem_map, List.getElem_range'] at eq
  have pin := data.constants (0x42afdf + i)
    (by change 0x42a000 ≤ _; omega) (by change _ < 0x42b8a4; omega)
  apply pin.byte 0
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  simpa using eq

/-- The C stack includes all eighteen slots below the nested parser call. -/
theorem offStack {p n : Nat} (positive : 0 < n) (stack : Stack c m x.sp x.ret (32+x.depth))
    (data : Abi.Buffers c m x)
    (apart : ∀ q, p ≤ q → q < p+n → ¬ x.inStack q) :
    Header.OffStack (slot x.sp 84) p n := by
  have deep := data.parserRoom
  have room := stack.room
  unfold Header.OffStack
  rw [stack.slotNat (by omega)]
  by_cases small : p+n ≤ x.sp.toNat - 8*84 - 144
  · exact Or.inl small
  right
  apply Classical.byContradiction
  intro bad
  let q := max p (x.sp.toNat - 8*84 - 144)
  have hi : q < p+n := by unfold q; omega
  exact apart q (Nat.le_max_left ..) hi (by unfold Abi.Call.inStack Scratch q; omega)

theorem headerReady (stack : Stack c m x.sp x.ret (32+x.depth))
    (data : Abi.Buffers c m x) (fit : 64 ≤ x.len.toNat) :
    Header.Wire c m x.input (header x.data) ∧ Header.OffStack (slot x.sp 84) x.input.toNat 64 ∧
      Header.MagicAt c m ∧ Header.OffStack (slot x.sp 84) 0x42afdf 8 := by
  refine ⟨wire data fit, offStack (by decide) stack data ?_, magic data, offStack (by decide) stack data ?_⟩
  · intro q lo hi inside
    have size := data.size
    exact (data.apart q inside.1 (Nat.lt_trans inside.2 (by omega))).1 ⟨lo, by omega⟩
  · intro q lo hi
    exact (data.constantsApart q (by change 0x42a000 ≤ q; omega)
      (by change q < 0x42b8a4; omega)).1

end X86Verify.Front
