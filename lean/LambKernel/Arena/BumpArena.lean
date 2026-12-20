import LambKernel.Arena.WordMem

/-!
Primitive 1: `BumpArena` over flat `Array UInt32`.
Monotonic bump allocation, high-water peak tracking, zero-initialized allocation,
and O(1) scoped checkpoint/rewind with fail-closed `ErrorKind.arenaOom`.
-/

namespace LambKernel.Arena

/-- Bump allocator state stored in registers/struct fields (zero hidden heap). -/
structure BumpState where
  top : Nat
  peak : Nat
  cap : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Representation invariant for `BumpArena`. -/
structure BumpInv (m : Mem) (b : BumpState) : Prop where
  bounds : b.top <= b.peak /\ b.peak <= b.cap /\ b.cap <= m.size

/-- Initialize an empty bump allocator over `[0, cap)`. -/
def bumpInit (cap : Nat) : BumpState :=
  { top := 0, peak := 0, cap := cap }

/-- Allocate `n` words from the bump arena; fails closed with `arenaOom`. -/
def bumpAlloc (m : Mem) (b : BumpState) (n : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem BumpState)) :=
  if b.top + n <= b.cap then
    let off := b.top
    let newTop := b.top + n
    let newPeak := Nat.max b.peak newTop
    .ok (off, m, { b with top := newTop, peak := newPeak })
  else
    .error .arenaOom

/-- Allocate `n` zero-initialized words from the bump arena; fails closed on OOM. -/
def bumpAllocZeroed (m : Mem) (b : BumpState) (n : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem BumpState)) :=
  if b.top + n <= b.cap then
    let off := b.top
    let newTop := b.top + n
    let newPeak := Nat.max b.peak newTop
    let m' := writeZeros m off n
    .ok (off, m', { b with top := newTop, peak := newPeak })
  else
    .error .arenaOom

/-- Capture current bump cursor as a rewind checkpoint. -/
def bumpCheckpoint (b : BumpState) : Nat :=
  b.top

/-- Rewind bump cursor to `mark` (clamped at `b.top`), preserving `peak`. -/
def bumpRewind (b : BumpState) (mark : Nat) : BumpState :=
  { b with top := Nat.min mark b.top }

/-! ### Algebraic invariants & soundness theorems -/

theorem bump_init_inv (m : Mem) (cap : Nat) (hCap : cap <= m.size) :
    BumpInv m (bumpInit cap) :=
  BumpInv.mk (by simp [bumpInit]; omega)

theorem bump_alloc_sound
    (hInv : BumpInv m b)
    (hOk : bumpAlloc m b n = .ok (off, m', b')) :
    BumpInv m' b' /\
    off = b.top /\
    b'.top = b.top + n /\
    m'.size = m.size /\
    (forall i, i < b.top -> m'[i]? = m[i]?) /\
    Region.Disjoint (Region.mk 0 b.top) (Region.mk off n) := by
  unfold bumpAlloc at hOk
  split at hOk
  . rename_i hFit
    injection hOk with hPair
    injection hPair with hOff hRest
    injection hRest with hMem hSt
    subst hOff; subst hMem; subst hSt
    have hb := hInv.bounds
    have hInv' : BumpInv m { b with top := b.top + n, peak := Nat.max b.peak (b.top + n) } :=
      BumpInv.mk (And.intro (Nat.le_max_right b.peak (b.top + n))
        (And.intro (Nat.max_le.mpr (And.intro hb.2.1 hFit)) hb.2.2))
    refine And.intro hInv'
      (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro (fun _ _ => rfl) (Or.inl (by dsimp; omega))))))
  . cases hOk

theorem bump_alloc_zeroed_sound
    (hInv : BumpInv m b)
    (hOk : bumpAllocZeroed m b n = .ok (off, m', b')) :
    BumpInv m' b' /\
    off = b.top /\
    b'.top = b.top + n /\
    m'.size = m.size /\
    (forall i, i < b.top -> m'[i]? = m[i]?) /\
    (forall i, off <= i /\ i < off + n -> readWord m' i = 0) := by
  unfold bumpAllocZeroed at hOk
  split at hOk
  . rename_i hFit
    injection hOk with hPair
    injection hPair with hOff hRest
    injection hRest with hMem hSt
    subst hOff; subst hMem; subst hSt
    have hb := hInv.bounds
    have hInv' : BumpInv (writeZeros m b.top n)
        { b with top := b.top + n, peak := Nat.max b.peak (b.top + n) } :=
      BumpInv.mk (And.intro (Nat.le_max_right b.peak (b.top + n))
        (And.intro (Nat.max_le.mpr (And.intro hb.2.1 hFit))
          (by rw [writeZeros_size]; exact hb.2.2)))
    refine And.intro hInv'
      (And.intro rfl (And.intro rfl (And.intro (writeZeros_size m b.top n) (And.intro ?_ ?_))))
    . intro i hi
      exact writeZeros_outside m b.top n i (Or.inl hi)
    . intro i hi
      exact readWord_writeZeros_in m b.top n i hi (by omega)
  . cases hOk

theorem bump_alloc_oom_preserves (m : Mem) (b : BumpState) (n : Nat)
    (hOom : b.cap < b.top + n) :
    bumpAlloc m b n = .error .arenaOom /\
    bumpAllocZeroed m b n = .error .arenaOom := by
  have hNot : Not (b.top + n <= b.cap) := by omega
  simp [bumpAlloc, bumpAllocZeroed, hNot]

theorem bump_rewind_sound
    (hInv : BumpInv m b) (hMark : mark <= b.top) :
    let b' := bumpRewind b mark
    BumpInv m b' /\ b'.top = mark /\ b'.peak = b.peak := by
  have hb := hInv.bounds
  have hMin : Nat.min mark b.top = mark := Nat.min_eq_left hMark
  exact And.intro (BumpInv.mk (by simp [bumpRewind, hMin]; omega))
    (And.intro (by simp [bumpRewind, hMin]) rfl)

theorem bump_peak_mono_alloc
    (hOk : bumpAlloc m b n = .ok (off, m', b')) :
    b.peak <= b'.peak := by
  unfold bumpAlloc at hOk
  split at hOk
  . injection hOk with hPair
    injection hPair with _ hRest
    injection hRest with _ hSt
    subst hSt
    exact Nat.le_max_left b.peak (b.top + n)
  . cases hOk

theorem bump_peak_mono_alloc_zeroed
    (hOk : bumpAllocZeroed m b n = .ok (off, m', b')) :
    b.peak <= b'.peak := by
  unfold bumpAllocZeroed at hOk
  split at hOk
  . injection hOk with hPair
    injection hPair with _ hRest
    injection hRest with _ hSt
    subst hSt
    exact Nat.le_max_left b.peak (b.top + n)
  . cases hOk

theorem bump_peak_mono_rewind (b : BumpState) (mark : Nat) :
    b.peak <= (bumpRewind b mark).peak :=
  Nat.le_refl b.peak

theorem bump_peak_mono (b : BumpState) (mark : Nat) :
    (bumpRewind b mark).peak = b.peak :=
  rfl

end LambKernel.Arena
