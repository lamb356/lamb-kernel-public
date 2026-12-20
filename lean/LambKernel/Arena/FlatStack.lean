import LambKernel.Arena.WordMem

/-!
Primitive 2: `FlatStack` over flat `Array UInt32`.
Explicit bounded LIFO call stack for iterative kernel state machines
(zero recursion, fail-closed `ErrorKind.stackOverflow`, strict frame isolation).
-/

namespace LambKernel.Arena

/-- Bounded stack state over contiguous region `[base, base + cap)`. -/
structure StackState where
  base : Nat
  cap : Nat
  sp : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Representation invariant for `FlatStack`. -/
structure StackInv (m : Mem) (st : StackState) : Prop where
  bounds : st.sp <= st.cap /\ st.base + st.cap <= m.size

/-- Memory region owned exclusively by the stack. -/
def StackState.region (st : StackState) : Region :=
  Region.mk st.base st.cap

/-- Initialize an empty stack at `[base, base + cap)`. -/
def stackInit (base cap : Nat) : StackState :=
  { base := base, cap := cap, sp := 0 }

/-- Check whether the stack is empty. -/
def stackIsEmpty (st : StackState) : Bool :=
  st.sp == 0

/-- Return current word depth on the stack. -/
def stackDepth (st : StackState) : Nat :=
  st.sp

/-- Clear the stack cursor in O(1). -/
def stackClear (st : StackState) : StackState :=
  { st with sp := 0 }

/-- Push a single `UInt32` word onto the stack. -/
def stackPushWord (m : Mem) (st : StackState) (w : UInt32) :
    Except ErrorKind (Prod Mem StackState) :=
  if st.sp + 1 <= st.cap then
    .ok (writeWord m (st.base + st.sp) w, { st with sp := st.sp + 1 })
  else
    .error .stackOverflow

/-- Pop a single `UInt32` word from the stack. -/
def stackPopWord (m : Mem) (st : StackState) :
    Except ErrorKind (Prod UInt32 StackState) :=
  if 1 <= st.sp then
    let newSp := st.sp - 1
    .ok (readWord m (st.base + newSp), { st with sp := newSp })
  else
    .error .stackOverflow

/-- Push a multi-word frame onto the stack; fails closed with `stackOverflow`. -/
def stackPush (m : Mem) (st : StackState) (frame : List UInt32) :
    Except ErrorKind (Prod Mem StackState) :=
  if st.sp + frame.length <= st.cap then
    let m' := writeWords m (st.base + st.sp) frame
    .ok (m', { st with sp := st.sp + frame.length })
  else
    .error .stackOverflow

/-- Pop a `k`-word frame from the stack; fails closed on underflow. -/
def stackPop (m : Mem) (st : StackState) (k : Nat) :
    Except ErrorKind (Prod (List UInt32) StackState) :=
  if k <= st.sp then
    let newSp := st.sp - k
    .ok (readWords m (st.base + newSp) k, { st with sp := newSp })
  else
    .error .stackOverflow

/-! ### LIFO, bounds, isolation, and fail-closed theorems -/

theorem stack_init_inv (m : Mem) (base cap : Nat) (h : base + cap <= m.size) :
    StackInv m (stackInit base cap) :=
  StackInv.mk (And.intro (Nat.zero_le cap) h)

theorem stack_clear_inv (hInv : StackInv m st) :
    StackInv m (stackClear st) /\ (stackClear st).sp = 0 :=
  And.intro (StackInv.mk (And.intro (Nat.zero_le st.cap) hInv.bounds.2)) rfl

theorem flat_stack_push_pop
    (hInv : StackInv m st)
    (hPush : stackPush m st frame = .ok (m1, st1)) :
    StackInv m1 st1 /\
    stackPop m1 st1 frame.length = .ok (frame, st) /\
    (forall i, i < st.base \/ st.base + st.cap <= i -> m1[i]? = m[i]?) := by
  unfold stackPush at hPush
  split at hPush
  . rename_i hFit
    injection hPush with hPair
    injection hPair with hMem hSt
    subst hMem; subst hSt
    have hb := hInv.bounds
    have hSize : (writeWords m (st.base + st.sp) frame).size = m.size :=
      writeWords_size m (st.base + st.sp) frame
    have hInv1 : StackInv (writeWords m (st.base + st.sp) frame)
        { st with sp := st.sp + frame.length } :=
      StackInv.mk (And.intro hFit (by rw [hSize]; exact hb.2))
    have hPop : stackPop (writeWords m (st.base + st.sp) frame)
        { st with sp := st.sp + frame.length } frame.length = .ok (frame, st) := by
      unfold stackPop
      have hLe : frame.length <= st.sp + frame.length := by omega
      simp only [hLe, ite_true, Nat.add_sub_cancel]
      have hBound : (st.base + st.sp) + frame.length <= m.size := by omega
      rw [readWords_writeWords m (st.base + st.sp) frame hBound]
    refine And.intro hInv1 (And.intro hPop ?_)
    intro i hi
    apply writeWords_outside m (st.base + st.sp) i frame
    cases hi with
    | inl hlt => exact Or.inl (by omega)
    | inr hge => exact Or.inr (by omega)
  . cases hPush

theorem flat_stack_push_word_pop_word
    (hInv : StackInv m st)
    (hPush : stackPushWord m st w = .ok (m1, st1)) :
    StackInv m1 st1 /\
    stackPopWord m1 st1 = .ok (w, st) /\
    (forall i, i < st.base \/ st.base + st.cap <= i -> m1[i]? = m[i]?) := by
  unfold stackPushWord at hPush
  split at hPush
  . rename_i hFit
    injection hPush with hPair
    injection hPair with hMem hSt
    subst hMem; subst hSt
    have hb := hInv.bounds
    have hInv1 : StackInv (writeWord m (st.base + st.sp) w) { st with sp := st.sp + 1 } :=
      StackInv.mk (And.intro hFit (by rw [writeWord_size]; exact hb.2))
    have hPop : stackPopWord (writeWord m (st.base + st.sp) w)
        { st with sp := st.sp + 1 } = .ok (w, st) := by
      unfold stackPopWord
      have hLe : 1 <= st.sp + 1 := by omega
      simp only [hLe, ite_true, Nat.add_sub_cancel]
      rw [readWord_writeWord_eq m (st.base + st.sp) w (by omega)]
    refine And.intro hInv1 (And.intro hPop ?_)
    intro i hi
    apply readWord?_writeWord_ne
    omega
  . cases hPush

theorem flat_stack_push_overflow (m : Mem) (st : StackState) (frame : List UInt32)
    (hOver : st.cap < st.sp + frame.length) :
    stackPush m st frame = .error .stackOverflow := by
  have hNot : Not (st.sp + frame.length <= st.cap) := by omega
  simp [stackPush, hNot]

theorem flat_stack_push_word_overflow (m : Mem) (st : StackState) (w : UInt32)
    (hOver : st.cap < st.sp + 1) :
    stackPushWord m st w = .error .stackOverflow := by
  have hNot : Not (st.sp + 1 <= st.cap) := by omega
  simp [stackPushWord, hNot]

theorem flat_stack_pop_underflow (m : Mem) (st : StackState) (k : Nat)
    (hUnder : st.sp < k) :
    stackPop m st k = .error .stackOverflow := by
  have hNot : Not (k <= st.sp) := by omega
  simp [stackPop, hNot]

theorem flat_stack_push_preserves_below_sp
    (hPush : stackPush m st frame = .ok (m1, st1))
    (j : Nat) (hj : j < st.sp) :
    m1[st.base + j]? = m[st.base + j]? := by
  unfold stackPush at hPush
  split at hPush
  . injection hPush with hPair
    injection hPair with hMem _
    subst hMem
    exact writeWords_outside m (st.base + st.sp) (st.base + j) frame (Or.inl (by omega))
  . cases hPush

end LambKernel.Arena
