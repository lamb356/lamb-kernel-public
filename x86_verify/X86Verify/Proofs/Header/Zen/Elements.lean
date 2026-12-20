import X86Verify.Proofs.Header.Zen.Operands

/-! Align the two prefix lengths when the model loads the source before translating
the target. The order may change and some trailing moves may be abandoned. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn StringCopy

structure Active (s : WpEnv) (r : Regs) (x : InstrState) (d : Row) (n : Nat) : Prop where
  area : Window s.space s.footprint r.gpr x.mem d n
  forward : r.flags.df = false
  ordinary : Ordinary s.config r
  plain : Plain x.saved.user
  restart : s.Restarts x
  profile : ProfileForCopy s.config.cfg.profile

variable {s : WpEnv} {r : Regs} {x y : InstrState} {d : Row} {n m i : Nat}
  {plan : StringBatch}

theorem Active.atIndex (h : Active s r x d n) (lt : i < n) :
    Access s r x i (d i).src (d i).dst (d i).val :=
  ⟨h.area.source i lt, h.area.target i lt, h.area.stable i lt, h.area.value i lt,
    h.forward, h.ordinary, h.plain, h.restart, h.profile⟩

theorem Active.valid (h : Active s r x d n) (le : m ≤ n) (xy : Extends x y) :
    Valid s d y.mem m := by
  rw [xy.memory]
  exact ⟨fun i lt => ⟨_, (h.area.source i (by omega)).found⟩,
    fun i lt => h.area.stable i (by omega), fun i lt => h.area.value i (by omega),
    fun i lt => ⟨_, (h.area.target i (by omega)).found⟩, fun i lt => h.area.writable i (by omega),
    fun i lt j bound => h.area.apart i (by omega) j (by omega),
    fun i lt j bound => h.area.unique i (by omega) j (by omega)⟩

private def fromMemory (d : Row) (i : Nat) : Loc × Byte := ([(d i).src], (d i).val)
private def location (d : Row) (i : Nat) : Loc := [(d i).dst]

private theorem combine (d : Row) (m n : Nat) (redo again : Bool) :
    let loaded := (List.range' 0 m).map (fromMemory d)
    let targets := (List.range' 0 n).map (location d)
    let sources := loaded.zipIdx.map fun x =>
      if again && (redo || x.2 != 0) then MoveSource.memory x.1.1 else .value x.1.2
    ((sources.zip targets).map fun x => (⟨x.1, x.2⟩ : DataMove 8)) =
      moves d (fun i => again && (redo || i != 0)) (min m n) := by
  dsimp only
  apply List.ext_getElem
  · simp [moves]
  · intro i lhs rhs
    simp only [moves, op, List.getElem_map, List.getElem_zip, List.getElem_zipIdx,
      List.getElem_range', Nat.one_mul, Nat.zero_add]
    rfl

private theorem fromValues {Q} (h : Active s r x d n) (enough : plan.ahead < n)
    (k : ∀ (mode : Nat → Bool) y k, Extends x y → 0 < k → k ≤ n →
      Q (moves d mode k) r y) :
    s.Runs (byteMove.copyLoaded plan .ds) r x Q := by
  rw [StringInstr.copyLoaded]
  refine Runs.bind (m := StringInstr.batch plan (byteMove.loadCopied .ds))
    (batch (f := fromMemory d) (fun i le => loaded (h.atIndex (by omega))) ?_)
  rintro _ y ⟨ns, pos, le, rfl⟩ xy
  refine Runs.bind (m := StringInstr.batch plan (byteMove.target .write))
    (batch (f := location d) (fun i lt => target ((h.atIndex (by omega : i < n)).grow xy)) ?_)
  rintro _ z ⟨nt, pos', le', rfl⟩ yz
  dsimp only
  refine Runs.done rfl ?_
  erw [combine d ns nt plan.redo]
  exact k _ z (min ns nt) (xy.trans yz) (by omega) (by omega)

theorem fromAddresses {Q} (h : Active s r x d n) (enough : plan.ahead < n)
    (k : ∀ (mode : Nat → Bool) y k, Extends x y → 0 < k → k ≤ n →
      Q (moves d mode k) r y) :
    s.Runs (StringInstr.batch plan (byteMove.copy .ds)) r x Q := by
  refine batch (f := op d (fun _ => true)) (fun i le => direct (h.atIndex (by omega))) ?_
  rintro _ y ⟨m, pos, limit, rfl⟩ xy
  exact k (fun _ => true) y m xy pos (by omega)

theorem choice {d : Choice} {Q : Bool → Regs → InstrState → Prop} (k : ∀ b, Q b r x) :
    s.Runs (Sem.shows d) r x Q := ⟨trivial, fun b _ => k b⟩

theorem choose {k : Nat} {Q : Nat → Regs → InstrState → Prop}
    (bound : ∀ j, j ≤ k → Q j r x) : s.Runs (Sem.anyUpTo k) r x Q :=
  .lift (upTo bound)

private theorem leave {Q : Nat → Regs → InstrState → Prop} (pos : 0 < m)
    (k : ∀ drop, drop < m → Q drop r x) : s.Runs (byteMove.abandoned plan m) r x Q := by
  rw [StringInstr.abandoned]
  split
  · exact k 0 pos
  · exact choose fun j le => k j (by omega)

private theorem store {mode : Nat → Bool} {Q} (h : Active s r x d n)
    (once : plan.redo = false) (xy : Extends x y) (pos : 0 < m) (le : m ≤ n)
    (k : ∀ len z, 0 < len → len ≤ n → z.saved = x.saved → Written d len x.mem z.mem →
      Q len r z) :
    s.Runs (byteMove.storeAll plan (moves d mode m)) r y Q := by
  have len : (moves d mode m).length = m := by simp [moves]
  erw [StringInstr.storeAll, len]
  refine Runs.bind (leave pos ?_)
  intro drop small
  dsimp only
  erw [moves, ← List.map_take, List.take_range'_of_length_ge (Nat.sub_le m drop)]
  refine Runs.bind (.done rfl ?_)
  refine Runs.bind (transfer (memory := mode) (h.valid (m := m - drop) (by omega) xy) ?_)
  intro z saved effects
  rw [once]
  refine Runs.bind (.done rfl (.done rfl ?_))
  have size : ((List.range' 0 (m - drop)).map (op d mode)).length = m - drop := by simp
  erw [size, Nat.sub_zero]
  rw [xy.memory] at effects
  exact k _ _ (by omega) (by omega) (saved.trans xy.saved) effects

theorem elements {Q} (h : Active s r x d n) (enough : plan.ahead < n)
    (once : plan.redo = false)
    (k : ∀ len z, 0 < len → len ≤ n → z.saved = x.saved → Written d len x.mem z.mem →
      Q len r z) :
    s.Runs (byteMove.elements plan) r x Q := by
  refine Runs.bind (m := Sem.shows .accessesReorder) (choice ?_)
  intro order
  cases order
  · refine Runs.bind (m := StringInstr.batch plan (byteMove.copy .ds))
      (g := byteMove.storeAll plan) ?_
    exact fromAddresses h enough fun _ _ _ xy pos le => store h once xy pos le k
  · refine Runs.bind (m := byteMove.copyLoaded plan .ds) (g := byteMove.storeAll plan) ?_
    exact fromValues h enough fun _ _ _ xy pos le => store h once xy pos le k

end X86Verify.Header.Zen
