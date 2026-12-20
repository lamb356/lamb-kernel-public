import X86Verify.Proofs.MemoTable.Basic

/-!
A set occupies exactly 80 bytes. The compiled PLRU routine writes one entire
metadata word and only the high byte of another. Reassemble the latter as a
32-bit cell and preserve every other word, including the other two ways.
-/
namespace X86Verify.MemoTable
open X86 X86.User Machine

set_option pp.maxSteps 160
set_option pp.deepTerms false

variable {c : Context} {m n z : Contents} {p : U64} {s : Bucket} {w : Way}
    {allowed : Nat → Prop}

theorem Row.keep (h : Row c m p w) (low : p.toNat + 20 ≤ 2 ^ 47)
    (out : Outside c m n allowed) (sep : ∀ la, Region p 20 la → ¬ allowed la) :
    Row c n p w := by
  refine ⟨out.cell h.x ?_, out.cell h.y ?_, out.cell h.lo ?_, out.cell h.hi ?_,
    out.cell h.metadata ?_⟩
  · intro j lt
    exact sep _ (by unfold Region; omega)
  · intro j lt
    rw [addNat p 4 (by omega)]
    exact sep _ (by unfold Region; omega)
  · intro j lt
    rw [addNat p 8 (by omega)]
    exact sep _ (by unfold Region; omega)
  · intro j lt
    rw [addNat p 12 (by omega)]
    exact sep _ (by unfold Region; omega)
  · intro j lt
    rw [addNat p 16 (by omega)]
    exact sep _ (by unfold Region; omega)

theorem Rows.keep (h : Rows c m p s) (low : p.toNat + 80 ≤ 2 ^ 47)
    (out : Outside c m n allowed) (sep : ∀ la, Region p 80 la → ¬ allowed la) :
    Rows c n p s :=
  fun i => (h i).keep (wayLow low i) out fun la inside => sep la (wayInside low i inside)

theorem Row.withMetadata {x : Word} (h : Row c m p w) (low : p.toNat + 20 ≤ 2 ^ 47)
    (out : Outside c m n (Region (p + 16#64) 4)) (cell : Cell c n (p + 16#64) x) :
    Row c n p { w with metadata := x } := by
  refine ⟨out.cell h.x ?_, out.cell h.y ?_, out.cell h.lo ?_, out.cell h.hi ?_, cell⟩
  · intro j lt
    rw [Region, addNat p 16 (by omega)]
    omega
  · intro j lt
    rw [Region, addNat p 16 (by omega), addNat p 4 (by omega)]
    omega
  · intro j lt
    rw [Region, addNat p 16 (by omega), addNat p 8 (by omega)]
    omega
  · intro j lt
    rw [Region, addNat p 16 (by omega), addNat p 12 (by omega)]
    omega

theorem Rows.replaceWay (h : Rows c m p s) (low : p.toNat + 80 ≤ 2 ^ 47)
    (i : WayNo) (out : Outside c m n (Region (wayAddr p i) 20))
    (row : Row c n (wayAddr p i) w) : Rows c n p (replace s i w) := by
  intro j
  unfold replace
  split
  · subst j; exact row
  · rename_i diff
    apply (h j).keep (wayLow low j) out
    intro la inside
    rw [Region, wayNat low] at inside ⊢
    have ne : j.val ≠ i.val := fun eq => diff (Fin.ext eq)
    omega

/-- Later steps can recover the outer heap from this set-local frame. -/
structure Changed (c : Context) (m n : Contents) (p : U64) (after : Bucket) : Prop where
  code : programImage.Loaded c n
  rows : Rows c n p after
  frame : Outside c m n (Region p 80)

theorem Changed.trans {s' : Bucket} (h : Changed c m n p s) (k : Changed c n z p s') :
    Changed c m z p s' := ⟨k.code, k.rows, h.frame.trans k.frame⟩

theorem Rows.changeTag (h : Rows c m p s) (low : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo)
    {x : Word} (out : Outside c m n (Region (tag p i) 4)) (code : programImage.Loaded c n)
    (new : Cell c n (tag p i) x) :
    Changed c m n p (replace s i { s i with metadata := x }) := by
  have rowFrame := out.weaken (more := Region (wayAddr p i) 20) (fun _ => tagInside low i)
  exact ⟨code, h.replaceWay low i rowFrame ((h i).withMetadata (wayLow low i) out new),
    rowFrame.weaken (fun _ => wayInside low i)⟩

theorem Rows.putTag (h : Rows c m p s) (low : p.toNat + 80 ≤ 2 ^ 47)
    (code : programImage.Loaded c m) (i : WayNo) (x : Word) :
    Changed c m (c.store m (tag p i) x) p (replace s i { s i with metadata := x }) :=
  h.changeTag low i .single ((h i).metadata.loaded code x) ((h i).metadata.put x)

def flagWord (x : Word) (bit : Bool) : Word :=
  if bit then x ||| 0x20000000#32 else x &&& 0xdfffffff#32

def flagByte (x : Byte) (bit : Bool) : Byte :=
  if bit then x ||| 0x20#8 else x &&& 0xdf#8

abbrev topByte (v : Word) : Byte := Bits.lane v 8 3

private theorem flagBytes (x : Word) (b : Bool) :
    (flagWord x b).toBytes = x.toBytes.take 3 ++ (flagByte (topByte x) b).toBytes := by
  rw [byteBytes]
  change [Bits.lane (flagWord x b) 8 0, Bits.lane (flagWord x b) 8 1,
    Bits.lane (flagWord x b) 8 2, Bits.lane (flagWord x b) 8 3] =
    [Bits.lane x 8 0, Bits.lane x 8 1, Bits.lane x 8 2, flagByte (topByte x) b]
  cases b
  · have d (j : Nat) (lt : j < 3) :
        Bits.lane (0xdfffffff#32) 8 j = BitVec.allOnes 8 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have e (j : Nat) : Bits.lane (x &&& 0xdfffffff#32) 8 j =
        Bits.lane x 8 j &&& Bits.lane (0xdfffffff#32) 8 j := by
      simp only [Bits.lane, Bits.slice, Bits.zext, BitVec.ushiftRight_and_distrib,
        BitVec.setWidth_and]
    simp only [flagWord, Bool.false_eq_true, if_false, e, d 0 (by decide), d 1 (by decide),
      d 2 (by decide), BitVec.and_allOnes]
    rfl
  · have d (j : Nat) (lt : j < 3) : Bits.lane (0x20000000#32) 8 j = 0#8 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have e (j : Nat) : Bits.lane (x ||| 0x20000000#32) 8 j =
        Bits.lane x 8 j ||| Bits.lane (0x20000000#32) 8 j := by
      simp only [Bits.lane, Bits.slice, Bits.zext, BitVec.ushiftRight_or_distrib,
        BitVec.setWidth_or]
    simp only [flagWord, if_true, e, d 0 (by decide), d 1 (by decide), d 2 (by decide),
      BitVec.or_zero]
    rfl

private theorem putByte {x : Word} (h : Cell c m p x) (low : p.toNat + 4 ≤ 2 ^ 47) (b : Bool) :
    Cell c (c.store m (p + 3#64) (flagByte (topByte x) b)) p (flagWord x b) := by
  have pos := addNat p 3 (by omega)
  have old := subByte h 3 (by decide) low
  have new := old.put (flagByte (topByte x) b)
  let mem := c.store m (p + 3#64) (flagByte (topByte x) b)
  have bytes {kind} (held : PointsTo c.space c.fp m kind p.toNat x.toBytes)
      (last : PointsTo c.space c.fp mem kind (p + 3#64).toNat (flagByte (topByte x) b).toBytes) :
      PointsTo c.space c.fp mem kind p.toNat (flagWord x b).toBytes := by
    rw [flagBytes]
    apply PointsTo.append
    · exact (held.take 3).store_outside c.apart (.inl (by
        rw [List.length_take, bytes_size, pos]; omega))
    · rw [List.length_take, bytes_size]
      rw [pos] at last
      exact last
  exact ⟨⟨h.low, h.within, bytes h.read new.read⟩, bytes h.write new.write⟩

theorem Rows.highByte (h : Rows c m p s) (low : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo) :
    Cell c m (tag p i + 3#64) (topByte (s i).metadata) :=
  subByte (h i).metadata 3 (by decide) (tagLow low i)

theorem Rows.markHigh (h : Rows c m p s) (low : p.toNat + 80 ≤ 2 ^ 47)
    (code : programImage.Loaded c m) (i : WayNo) (bit : Bool) :
    Changed c m (c.store m (tag p i + 3#64) (flagByte (topByte (s i).metadata) bit))
      p (mark s i bit) := by
  have bound := tagLow low i
  refine h.changeTag (x := flagWord (s i).metadata bit) low i ?_
    ((h.highByte low i).loaded code _) (putByte (h i).metadata bound bit)
  refine .store fun j lt => ?_
  rw [Region, addNat (tag p i) 3 (by omega)]
  omega

end X86Verify.MemoTable
