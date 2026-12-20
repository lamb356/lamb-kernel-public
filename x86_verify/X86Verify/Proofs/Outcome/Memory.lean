import X86Verify.Specs.Outcome
import X86Verify.Proofs.Header.Memory
import X86Verify.Proofs.Header.Unaligned

/-! A store log for the result record. The physical frame tracks the whole
call, while the offset predicate lets us retain the fields written before
the two REP instructions. A field need not fit one aligned machine read
until we expose it to the caller. -/
namespace X86Verify.Outcome
open X86 X86.User Machine

def window (d size i : Nat) : Prop := d ≤ i ∧ i < d + size

structure Change (c : Context) (x : Abi.Call) (m n : Contents) (P : Nat → Prop) : Prop where
  code : programImage.Loaded c n
  outside : Outside c m n (fun p => writes x p ∧ ∀ i, p = x.result.toNat + i → P i)

def Field (c : Context) (x : Abi.Call) (m : Contents) (d : Nat) {k : Nat} (v : Bits k) : Prop :=
  PointsTo c.space c.fp m .read (x.result.toNat + d) v.toBytes

variable {c : Context} {x : Abi.Call} {m n o : Contents} {P Q : Nat → Prop}
    {d size k : Nat} {v : Bits k}

theorem Change.frame (h : Change c x m n P) : Outside c m n (writes x) :=
  h.outside.weaken fun _ hp => hp.1

theorem Change.seq (first : Change c x m n P) (second : Change c x n o Q) :
    Change c x m o (fun i => P i ∨ Q i) :=
  ⟨second.code,
    (first.outside.weaken fun _ h => ⟨h.1, fun i e => Or.inl (h.2 i e)⟩).trans
    (second.outside.weaken fun _ h => ⟨h.1, fun i e => Or.inr (h.2 i e)⟩)⟩

theorem Change.region (w : Header.Writable c x.result 176) (fit : d + size ≤ 176)
    (code : programImage.Loaded c n)
    (out : Outside c m n (Region (x.result + BitVec.ofNat 64 d) size)) :
    Change c x m n (window d size) := by
  refine ⟨code, out.weaken fun p h => ?_⟩
  rw [Region, w.offset (by omega)] at h
  exact ⟨Or.inr (by unfold Region; omega), fun i e => by unfold window; omega⟩

theorem Change.store (w : Header.Writable c x.result 176) (code : programImage.Loaded c m)
    (d : Nat) (v : Bits k) (fit : d + k / 8 ≤ 176) :
    let n := c.store m (x.result + BitVec.ofNat 64 d) v
    Change c x m n (window d (k / 8)) ∧ Field c x n d v := by
  obtain ⟨_, len, rd, wr⟩ := (w.slice fit).points m
  have same := (bytes_size v).trans len.symm
  refine ⟨.region w fit (code.store wr same) .single, ?_⟩
  have new := rd.store wr c.apart (Nat.le_of_eq same)
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq same.symm), List.append_nil] at new
  unfold Field
  rw [← w.offset (by omega : d ≤ 176)]
  exact new

theorem Field.keep (held : Field c x m d v) (h : Change c x m n P)
    (apart : ∀ i, i < k / 8 → ¬ P (d + i)) : Field c x n d v := by
  refine h.outside.pointsTo held fun i hi touched => ?_
  rw [bytes_size] at hi
  exact apart i hi (touched.2 _ (Nat.add_assoc ..))

theorem Field.read (held : Field c x m d v) (w : Header.Writable c x.result 176)
    (aligned : x.result.toNat % 8 = 0) (fit : d < 176)
    (within : d % 8 + k / 8 ≤ 8) : Read c m (x.result + BitVec.ofNat 64 d) v := by
  have off := w.offset (by omega : d ≤ 176)
  have low := w.low
  refine ⟨by omega, ?_, by rw [off]; exact held⟩
  rw [off, Nat.add_mod, aligned, Nat.zero_add, Nat.mod_mod]
  exact within

/-- The AND at offset 156 clears both words even though its operand
straddles the boundary between two aligned eight-byte blocks. -/
theorem Field.splitZero (held : Field c x m 156 0#64) :
    Field c x m 156 0#32 ∧ Field c x m 160 0#32 := by
  change PointsTo c.space c.fp m .read (x.result.toNat + 156)
    ((Bits.toBytes 0#32) ++ (Bits.toBytes 0#32)) at held
  exact ⟨held.left, held.drop 4⟩

end X86Verify.Outcome
