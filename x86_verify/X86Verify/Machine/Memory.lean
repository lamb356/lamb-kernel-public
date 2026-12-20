import X86Verify.Machine.Exec

/-!
Little-endian memory predicates and a frame rule for stable, writable cells. In particular, a
store to a stack slot cannot change any fetched byte, since code is never writable in a valid
Rattle footprint. All addresses below refer to virtual addresses before Rattle translation.
-/
namespace X86Verify.Machine
open X86 X86.User

variable {c : Context} {m : Contents} {p q : U64} {n k : Nat}
  {v w : Bits n} {u : Bits k} {image : Image}

/-- A read entirely inside one aligned 8-byte block. -/
structure Read (c : Context) (m : Contents) (p : U64) (v : Bits n) : Prop where
  low : p.toNat < 2 ^ 47
  within : p.toNat % 8 + n / 8 ≤ 8
  read : PointsTo c.space c.fp m .read p.toNat v.toBytes

/-- A mutable cell with both read and write permissions. -/
structure Cell (c : Context) (m : Contents) (p : U64) (v : Bits n) : Prop extends Read c m p v where
  write : PointsTo c.space c.fp m .write p.toNat v.toBytes

def Context.store (c : Context) (m : Contents) (p : U64) (v : Bits n) : Contents :=
  c.space.store m p.toNat v.toBytes

def Separate (p : U64) (n : Nat) (q : U64) (k : Nat) : Prop :=
  p.toNat + n / 8 ≤ q.toNat ∨ q.toNat + k / 8 ≤ p.toNat

theorem Separate.symm (sep : Separate p n q k) : Separate q k p n := Or.symm sep

@[simp] theorem bytes_size (v : Bits n) : v.toBytes.length = n / 8 := by
  simp [Bits.toBytes]

theorem Read.keep (h : Read c m p v) (sep : Separate p n q k) :
    Read c (c.store m q u) p v :=
  { h with read := h.read.store_outside c.apart (by simpa [Separate] using sep) }

theorem Cell.keep (h : Cell c m p v) (sep : Separate p n q k) :
    Cell c (c.store m q u) p v :=
  ⟨h.toRead.keep sep, h.write.store_outside c.apart (by simpa [Separate] using sep)⟩

theorem Cell.put (h : Cell c m p v) (w : Bits n) : Cell c (c.store m p w) p w := by
  have same : w.toBytes.length = v.toBytes.length := by simp
  have written {kind} (held : PointsTo c.space c.fp m kind p.toNat v.toBytes) :
      PointsTo c.space c.fp (c.store m p w) kind p.toNat w.toBytes := by
    have new := held.store h.write c.apart (bytes := w.toBytes) (Nat.le_of_eq same)
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq same.symm), List.append_nil] at new
    exact new
  exact ⟨⟨h.low, h.within, written h.read⟩, written h.write⟩

theorem Cell.loaded (h : Cell c m p v) (code : image.Loaded c m) (w : Bits n) :
    image.Loaded c (c.store m p w) := code.store h.write (by simp)

theorem Read.aligned64 {v : U64} (h : Read c m p v) : p.toNat % 8 = 0 := by
  have := h.within
  omega

/-- Physical memory is unchanged except at writable translations of the specified virtual bytes. -/
def Outside (c : Context) (m m' : Contents) (mayWrite : Nat → Prop) : Prop :=
  ∀ a, (∀ la, c.space.lookup .write la = some a → ¬ mayWrite la) → m'.get a = m.get a

theorem Outside.refl {allowed} : Outside c m m allowed := fun _ _ => rfl

theorem Outside.trans {m' m'' allowed} (a : Outside c m m' allowed)
    (b : Outside c m' m'' allowed) : Outside c m m'' allowed :=
  fun _ keep => (b _ keep).trans (a _ keep)

theorem Outside.store {allowed} (covers : ∀ i, i < n / 8 → allowed (p.toNat + i)) :
    Outside c m (c.store m p v) allowed := by
  intro a keep
  rw [Context.store, AddressSpace.store, Contents.get_write]
  apply written_outside
  intro inside
  obtain ⟨i, lt, found⟩ := AddressSpace.mem_loc (mem_of_zip inside)
  exact keep _ found (covers i (by simpa using lt))

end X86Verify.Machine
