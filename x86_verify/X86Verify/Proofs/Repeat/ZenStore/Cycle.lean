import X86Verify.Proofs.Header.Zen.Iterate
import X86Verify.Proofs.Repeat.ZenStore.Dispatch
import X86Verify.Specs.Repeat

/-! A fetch may perform many STOSB batches. A partial transfer can suspend
with the entry or earlier saved registers, or commit a new restart point
before another batch. Both paths strictly decrease the entry count. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Repeat.ZenStore
open X86 X86.User X86.User.WpEnv X86.Insn Machine Header Header.Zen
open Fill (byteStore)

structure Ready (space : AddressSpace) (fp : Footprint) (next : U64)
    (I F : Post) (a : IntRegs) (m : Contents) (d : Nat → PAddr) : Prop where
  dir : a.flags.df = false
  al : Bits.zext 8 (a.gpr.get .rax) = 0#8
  pos : 0 < count a
  window : Window space fp a.gpr d (count a)
  more : ∀ k w, 0 < k → k < count a → Written (row d) k m w → I (stored a k a.rip) w
  done : ∀ w, Written (row d) (count a) m w → F (stored a (count a) next) w

private structure Cycle (s : WpEnv) (I F : Post) (next : U64) (limit : Nat)
    (Q : Unit → Regs → InstrState → Prop) : Prop where
  ordinary : Ordinary s.config s.env.start
  profile : ProfileForCopy s.config.cfg.profile
  step : ∀ a m, I a m → ∃ d, Ready s.space s.footprint next I F a m d
  restart : ∀ a m, a.rip = s.env.start.rip → Decreased I F limit a m →
    s.Restarts ⟨withIntRegs s.env.start a, m, false⟩
  post : ∀ a rf (y : InstrState), Saved s.env.start y.saved (Decreased I F limit) →
    (rf = false ∨ a.rip = s.env.start.rip) →
    Decreased I F limit a y.mem → Q () (pack s.env.start a rf) y

variable {s : WpEnv} {I F : Post} {next : U64} {limit : Nat}
  {Q : Unit → Regs → InstrState → Prop} {m : Contents} {a : IntRegs} {x : InstrState}

private theorem previous {start saved : Regs} {P : Post} (hist : Saved start saved P) :
    ∃ b : IntRegs, b.rip = start.rip ∧ saved = withIntRegs start b := by
  rcases hist with rfl | ⟨b, _, eq, pc, _⟩
  · exact ⟨intRegs saved.user, rfl, rfl⟩
  · exact ⟨b, pc, eq⟩

private theorem runBatch {g : Flags → Sem Unit} (h : Cycle s I F next limit Q)
    (inv : I a x.mem) (atPc : a.rip = s.env.start.rip) (small : count a ≤ limit)
    (again : s.Restarts x) (history : Saved s.env.start x.saved (Decreased I F limit))
    (k : ∀ b (y : InstrState), I b y.mem → b.rip = s.env.start.rip → count b < limit →
      Saved s.env.start y.saved (Decreased I F limit) →
      s.Runs (g a.flags) (working s.env.start b next) y Q) :
    s.Runs (byteStore.runBatch g) (working s.env.start a next) x Q := by
  obtain ⟨d, ready⟩ := h.step a x.mem inv
  have plain : Plain x.saved.user := by
    obtain ⟨b, _, eq⟩ := previous history
    rw [eq]
    exact {h.ordinary.user with}
  have active : Active s (working s.env.start a next) x d (count a) :=
    ⟨ready.window, ready.dir, ready.al, packed h.ordinary _ _, plain, again, h.profile⟩
  refine dispatch active ready.pos rfl ?_ ?_
  · intro y same writes
    refine h.post (stored a (count a) next) false y (same.symm ▸ history) (.inl rfl)
      ⟨?_, .inr (ready.done y.mem writes)⟩
    have := ready.pos
    rw [remaining]
    omega
  · intro len y pos lt same writes
    refine k (stored a len a.rip) y (ready.more len _ pos lt writes) atPc ?_ (same.symm ▸ history)
    rw [remaining]
    omega

private theorem iterate (h : Cycle s I F next limit Q) (fuel : Nat)
    (inv : I a x.mem) (atPc : a.rip = s.env.start.rip) (small : count a ≤ limit)
    (again : s.Restarts x) (history : Saved s.env.start x.saved (Decreased I F limit)) :
    s.Runs (byteStore.iterate fuel) (working s.env.start a next) x Q := by
  induction fuel generalizing a x with
  | zero =>
    rw [StringInstr.iterate]
    refine runBatch h inv atPc small again history ?_
    intro b y live pc less past
    refine suspended h.ordinary pc ?_
    exact fun rf => h.post b rf y past (.inr pc) ⟨less, .inl live⟩
  | succ fuel ih =>
    rw [StringInstr.iterate]
    refine runBatch h inv atPc small again history ?_
    intro b y live pc less past
    obtain ⟨prior, rip, saved⟩ := previous past
    refine Runs.bind (m := byteStore.mayShowOldFlags a.flags) (.done rfl ?_)
    refine Runs.bind (m := Sem.commitProgress) (commit h.ordinary pc rip saved ?_)
    have retry := h.restart b y.mem pc ⟨less, .inl live⟩
    refine ih (a := b) (x := { y with saved := withIntRegs s.env.start b })
      live pc (Nat.le_of_lt less) ?_ (.inr ⟨b, y.mem, rfl, pc, less, .inl live⟩)
    exact restartAfter retry ⟨rfl, rfl, by simp⟩

private theorem repeated
    (h : Cycle s I F next (count (intRegs s.env.start.user)) Q)
    (inv : I (intRegs s.env.start.user) m)
    (again : s.Restarts ⟨s.env.start, m, false⟩) :
    s.Runs byteStore.run (working s.env.start (intRegs s.env.start.user) next)
      ⟨s.env.start, m, false⟩ Q := by
  let a := intRegs s.env.start.user
  let r := working s.env.start a next
  obtain ⟨_, ok⟩ := h.step a m inv
  have rcx : byteStore.remaining s.env r = .ret (count a, r) := rfl
  have positive : (count a != 0) = true := bne_iff_ne.mpr (Nat.ne_of_gt ok.pos)
  refine .bind (.done rfl (.bind (.done rcx ?_)))
  refine .when (fun _ => ?_) (fun no => False.elim (by rw [positive] at no; contradiction))
  refine .bind (choice ?_)
  intro goes
  refine .bind (.done rfl (.bind (choose ?_)))
  intro fuel _
  refine Runs.bind (m := byteStore.iterate fuel) ?_
  refine iterate (s := s) (a := a) (next := next) (I := I) (F := F)
    (limit := count a) ?_ fuel inv rfl (Nat.le_refl _) again (.inl rfl)
  refine ⟨h.ordinary, h.profile, h.step, h.restart, ?_⟩
  intro b rf y history resume finished
  refine .bind (.done rfl (.when ?_ (fun _ => h.post b rf y history resume finished)))
  intro stepping
  change (s.env.start.systemFlags.tf && !s.env.start.debug.debugCtl.btf) = true at stepping
  rw [h.ordinary.user.noStep] at stepping
  contradiction

variable {c : Context} {pc : U64} {bs : List Byte}

private theorem fetched (enc : Encoding programImage pc next (.string byteStore) bs)
    (loaded : programImage.Loaded c m) (rip : a.rip = pc) (inv : I a m)
    (step : ∀ a m, I a m → ∃ d, Ready c.space c.fp next I F a m d) :
    Zen.Step c a m (Decreased I F (count a)) := by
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
  refine repeated (F := F) (I := I) (s := s) (next := next) ?_ inv again.1
  refine ⟨o, profile, step, again.2, ?_⟩
  intro b rf y history resume less
  exact ⟨o.user.noStep, history, packed o b rf, rfl, resume, less⟩

theorem loop (enc : Encoding programImage pc next (.string byteStore) bs) (inv : I a m)
    (rip : ∀ a m, I a m → a.rip = pc)
    (loaded : ∀ a m, I a m → programImage.Loaded c m)
    (step : ∀ a m, I a m → ∃ d, Ready c.space c.fp next I F a m d) :
    Machine.Run c F a m := by
  suffices all : ∀ n a m, count a ≤ n → I a m → Machine.Run c F a m from
    all (count a) a m (Nat.le_refl _) inv
  intro n
  induction n with
  | zero =>
    intro b w le live
    obtain ⟨_, ready⟩ := step b w live
    have := ready.pos
    omega
  | succ n ih =>
    intro b w le live
    refine .cycle _ (fetched enc (loaded b w live) (rip b w live) live step) ?_
    rintro z y ⟨lt, active | done⟩
    · exact ih z y (by omega) active
    · exact .done done

end X86Verify.Repeat.ZenStore
