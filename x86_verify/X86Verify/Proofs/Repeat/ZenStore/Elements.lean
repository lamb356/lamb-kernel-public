import X86Verify.Proofs.Header.Zen.Elements
import X86Verify.Proofs.Repeat.Fill

/-! STOSB pairs the byte from AL with a translated destination.
Reusing the scheduler's projection onto each move number leaves exactly one
store per completed element, even when the stores occur out of order. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Repeat.ZenStore
open X86 X86.User X86.User.WpEnv X86.Insn Header Header.Zen
open Fill (byteStore)

/-- All moves carry the value of AL, so the scheduler never reads a source address. -/
def row (d : Nat → PAddr) : Row := fun i => ⟨0, d i, 0#8⟩

def Window (space : AddressSpace) (fp : Footprint) (gpr : Table Gpr U64)
    (d : Nat → PAddr) (n : Nat) : Prop :=
  ∀ i, i < n → StringCopy.Site space .write (offset gpr .rdi i) (d i) ∧ fp.writable (d i)

structure Active (s : WpEnv) (r : Regs) (x : InstrState) (d : Nat → PAddr) (n : Nat) : Prop where
  area : Window s.space s.footprint r.gpr d n
  forward : r.flags.df = false
  al : Bits.zext 8 (r.gpr.get .rax) = 0#8
  ordinary : Ordinary s.config r
  plain : Plain x.saved.user
  restart : s.Restarts x
  profile : ProfileForCopy s.config.cfg.profile

variable {s : WpEnv} {r : Regs} {x y : InstrState} {d : Nat → PAddr}
  {n i m : Nat} {plan : StringBatch}

private theorem locate {p : U64} {a : PAddr} (h : Active s r x d n)
    (site : StringCopy.Site s.space .write p a) :
    Exact s (Sem.locate .es p 1 .write) r x [a] := by
  have span : Span p 1 := ⟨site.low, by decide⟩
  have page : min 1 (pageBytes - p.toNat % pageBytes) = 1 := by unfold pageBytes; omega
  have line : 1 ≤ lineBytes - p.toNat % lineBytes := by unfold lineBytes; omega
  refine .bind (.done (h.ordinary.linearAligned (.flat rfl span) span)) ?_
  refine .bind (.done (h.ordinary.programAccess _)) ?_
  change Probe s (· = ([a], r)) ((Physical.locate p 1 ⟨.write, .user, .b64⟩).bind
    (fun loc => .ret (loc, r))) x
  rw [Physical.locate, page, if_pos (beq_iff_eq.mpr rfl), Physical.locateLines,
    if_pos (leb_iff.mpr line), Physical.locateInPage]
  change Probe s _ (((Physical.translate p ⟨.write, .user, .b64⟩).bind
    fun pa => .ret (List.range' pa 1)).bind fun loc => .ret (loc, r)) x
  rw [Prog.bind_assoc]
  refine Probe.bind (Probe.translate h.plain site.low site.found h.restart) ?_
  rintro _ rfl
  exact rfl

private theorem operand (h : Active s r x d n) (lt : i < n) :
    Exact s (byteStore.fill i) r x (op (row d) (fun _ => false) i) := by
  have al : readGpr .b8 .rax s.env r = .ret (0#8, r) := by
    change Prog.ret (Bits.zext 8 (r.gpr.get .rax), r) = _
    rw [h.al]
  refine .bind (.done al) (.bind (a := [d i]) ?_ (.done rfl))
  refine .bind (.done (pointer h.forward .rdi i)) ?_
  exact locate h (h.area i lt).1

/-- The byte is either still scheduled or already zero. A store of zero
preserves this invariant even for a second write to the same address. -/
private def Pending (d : Nat → PAddr) (m : Nat) (as : List MovePart) (w : Contents) :=
  ∀ i, i < m → put (row d) i ∈ as ∨ w.get (d i) = 0#8

private theorem perform {Q} {v : List Byte} {as : List MovePart}
    (area : Window s.space s.footprint r.gpr d n) (le : m ≤ n)
    (zeros : ∀ i, i < m → v.getD i 0#8 = 0#8)
    (parts : ∀ p ∈ as, ∃ i, i < m ∧ p = put (row d) i)
    (pending : Pending d m as x.mem)
    (k : ∀ y : InstrState, y.saved = x.saved → Written (row d) m x.mem y.mem → Q () y) :
    s.Wp (Physical.perform .string v as) x Q := by
  induction as generalizing x with
  | nil =>
    refine k x rfl ⟨fun _ _ => rfl, fun j lt => ?_⟩
    exact (pending j lt).resolve_left (by simp)
  | cons p rest ih =>
    obtain ⟨j, lt, rfl⟩ := parts p (.head _)
    obtain ⟨site, rights⟩ := area j (Nat.lt_of_lt_of_le lt le)
    rw [put, Physical.perform, Physical.storePiece, zeros j lt]
    refine ⟨List.forall_mem_singleton.mpr ⟨_, site.found⟩,
      List.forall_mem_singleton.mpr rights, ?_⟩
    refine ih (x := x.write [(d j, 0#8)]) (fun p hp => parts p (.tail _ hp)) ?_ ?_
    · intro i bound
      change _ ∨ (x.mem.write [(d j, 0#8)]).get (d i) = _
      rw [Contents.get_write, written_cons]
      split
      · exact .inr rfl
      · rcases pending i bound with mem | zero
        · rcases List.mem_cons.mp mem with eq | tail
          · have same : i = j := congrArg MovePart.move eq
            subst i
            contradiction
          · exact .inl tail
        · exact .inr zero
    · intro y saved writes
      refine k y saved ⟨fun a apart => ?_, writes.output⟩
      rw [writes.frame a apart]
      change (x.mem.write [(d j, 0#8)]).get a = _
      rw [Contents.get_write, written_cons, if_neg (show a ≠ d j from apart j lt)]
      rfl

private theorem transfer {Q} {order : MoveOrder} (area : Window s.space s.footprint r.gpr d n)
    (le : m ≤ n)
    (k : ∀ y : InstrState, y.saved = x.saved → Written (row d) m x.mem y.mem → Q () r y) :
    s.Runs (Sem.transfer .ordinary .string order (moves (row d) (fun _ => false) m)) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.transfer]
  refine Wp.bind (schedule _ fun as eq => perform area le ?_ ?_ ?_ k)
  · intro i lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, moves, List.getElem?_map,
      List.getElem?_range' lt]
    rfl
  · intro p mem
    have here : p ∈ select p.move as := List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr rfl⟩
    rw [eq] at here
    split at here
    · exact ⟨p.move, by assumption, List.mem_singleton.mp here⟩
    · contradiction
  · intro i lt
    have here : put (row d) i ∈ select i as := by
      rw [eq, if_pos lt]
      exact .head _
    exact .inl (List.mem_filter.mp here).1

private theorem leave {Q : Nat → Regs → InstrState → Prop} (pos : 0 < m)
    (k : ∀ drop, drop < m → Q drop r x) : s.Runs (byteStore.abandoned plan m) r x Q := by
  rw [StringInstr.abandoned]
  split
  · exact k 0 pos
  · exact choose fun j le => k j (by omega)

private theorem store {Q} (h : Active s r x d n) (once : plan.redo = false)
    (xy : Extends x y) (pos : 0 < m) (le : m ≤ n)
    (k : ∀ len z, 0 < len → len ≤ n → z.saved = x.saved → Written (row d) len x.mem z.mem →
      Q len r z) :
    s.Runs (byteStore.storeAll plan (moves (row d) (fun _ => false) m)) r y Q := by
  have len : (moves (row d) (fun _ => false) m).length = m := by simp [moves]
  erw [StringInstr.storeAll, len]
  refine Runs.bind (leave pos ?_)
  intro drop small
  dsimp only
  erw [moves, ← List.map_take, List.take_range'_of_length_ge (Nat.sub_le m drop)]
  refine Runs.bind (.done rfl ?_)
  refine Runs.bind (transfer h.area (m := m - drop) (by omega) ?_)
  intro z saved effects
  rw [once]
  refine Runs.bind (.done rfl (.done rfl ?_))
  have size : ((List.range' 0 (m - drop)).map (op (row d) (fun _ => false))).length =
      m - drop := by simp
  erw [size, Nat.sub_zero]
  rw [xy.memory] at effects
  exact k _ _ (by omega) (by omega) (saved.trans xy.saved) effects

theorem elements {Q} (h : Active s r x d n) (enough : plan.ahead < n)
    (once : plan.redo = false)
    (k : ∀ len z, 0 < len → len ≤ n → z.saved = x.saved → Written (row d) len x.mem z.mem →
      Q len r z) :
    s.Runs (byteStore.elements plan) r x Q := by
  refine Runs.bind (m := StringInstr.batch plan byteStore.fill) (g := byteStore.storeAll plan) ?_
  refine batch (f := op (row d) (fun _ => false)) (fun i le => operand h (by omega)) ?_
  rintro _ y ⟨m, pos, limit, rfl⟩ xy
  exact store h once xy pos (by omega) k

end X86Verify.Repeat.ZenStore
