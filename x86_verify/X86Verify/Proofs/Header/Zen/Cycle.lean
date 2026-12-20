import X86Verify.Proofs.Header.Zen.Iterate

/-! Counted forward copies, through the actual hardware fetch and decoder. A
page fault after committed progress and a completed cycle with bytes left both
supply exactly the invariant needed to resume at the same PC. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn Machine StringCopy

variable {s : WpEnv} {I F : Post} {next : U64} {m : Contents} {c : Context}
  {a : IntRegs} {Q : Unit → Regs → InstrState → Prop}

private theorem dispatchAll
    (h : Control s I F next (count (intRegs s.env.start.user)) Q)
    (inv : I (intRegs s.env.start.user) m)
    (again : s.Restarts ⟨s.env.start, m, false⟩) :
    s.Runs byteMove.run (working s.env.start (intRegs s.env.start.user) next)
      ⟨s.env.start, m, false⟩ Q := by
  let a := intRegs s.env.start.user
  let r := working s.env.start a next
  obtain ⟨_, ok⟩ := h.step a m inv
  have left : byteMove.remaining s.env r = .ret (count a, r) := rfl
  have positive : (count a != 0) = true := bne_iff_ne.mpr (Nat.ne_of_gt ok.pos)
  refine .bind (.done rfl (.bind (.done left ?_)))
  refine .when (fun _ => ?_) (fun no => False.elim (by rw [positive] at no; contradiction))
  refine .bind (choice ?_)
  intro goes
  refine .bind (.done rfl (.bind (choose ?_)))
  intro fuel _
  refine Runs.bind (m := byteMove.iterate fuel) ?_
  refine iterate (s := s) (a := a) (b := a) (next := next) (I := I) (F := F)
    (limit := count a) ?_ fuel inv rfl (Nat.le_refl _) rfl rfl again (.inl rfl)
  refine ⟨h.ordinary, h.profile, h.step, h.restart, ?_⟩
  intro b rf y history resume finished
  refine .bind (.done rfl (.when ?_ (fun _ => h.post b rf y history resume finished)))
  intro stepping
  change (s.env.start.systemFlags.tf && !s.env.start.debug.debugCtl.btf) = true at stepping
  rw [h.ordinary.user.noStep] at stepping
  contradiction

/-- One fetched cycle at an arbitrary certified REP MOVSB. -/
theorem fetched {pc : U64} {bs : List Byte}
    (enc : Encoding programImage pc next (.string byteMove) bs)
    (loaded : programImage.Loaded c m) (rip : a.rip = pc) (inv : I a m)
    (step : ∀ a m, I a m → ∃ d, Ready c.space c.fp next I F a m d) :
    Step c a m (Decreased I F (count a)) := by
  intro h cpu r fault s cmov profile o eq again
  subst a
  change r.rip = pc at rip
  subst pc
  rw [o.system.cycle]
  refine WpEnv.Wp.cycle (s := s) (subset := fun _ _ _ => true) rfl rfl o rfl enc.low
    (loaded.code enc) (enc.decode cpu cmov) again.1 ?_
  have work : { r with user := X86.User.fetched r.user bs.length } =
      working r (intRegs r.user) next := by
    rw [← enc.after]
    rfl
  rw [work]
  refine dispatchAll (F := F) (I := I) (s := s) (next := next) ?_ inv again.1
  refine ⟨o, profile, step, again.2, ?_⟩
  intro b rf y history resume less
  exact ⟨o.user.noStep, history, packed o b rf, rfl, resume, less⟩

theorem loop {pc : U64} {bs : List Byte}
    (enc : Encoding programImage pc next (.string byteMove) bs) (inv : I a m)
    (rip : ∀ a m, I a m → a.rip = pc)
    (loaded : ∀ a m, I a m → programImage.Loaded c m)
    (step : ∀ a m, I a m → ∃ d, Ready c.space c.fp next I (Exec c F) a m d) :
    MoveRun pc c F a m := by
  suffices all : ∀ n a m, count a ≤ n → I a m → MoveRun pc c F a m from
    all (count a) a m (Nat.le_refl _) inv
  intro n
  induction n with
  | zero =>
    intro b w le h
    obtain ⟨_, ready⟩ := step b w h
    have := ready.pos
    omega
  | succ n ih =>
    intro b w le h
    refine .copy (rip b w h) _ (fetched enc (loaded b w h) (rip b w h) h step)
      (fun _ _ p => p.1) ?_
    rintro z y ⟨lt, next | done⟩
    · exact ih z y (by omega) next
    · exact .scalar done

end X86Verify.Header.Zen
