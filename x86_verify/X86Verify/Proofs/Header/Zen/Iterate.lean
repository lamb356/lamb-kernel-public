import X86Verify.Proofs.Header.Zen.Progress

/-! A single fetched instruction may run many batches. Between them the saved
registers point back to the instruction with fewer bytes left to copy. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn Machine StringCopy

structure Ready (space : AddressSpace) (fp : Footprint) (next : U64)
    (I F : Post) (a : IntRegs) (m : Contents) (d : Row) : Prop where
  dir : a.flags.df = false
  pos : 0 < count a
  window : Window space fp a.gpr m d (count a)
  more : ∀ k w, 0 < k → k < count a → Written d k m w → I (after a k a.rip) w
  done : ∀ w, Written d (count a) m w → F (after a (count a) next) w

def Decreased (I F : Post) (limit : Nat) : Post := fun b w =>
  count b < limit ∧ (I b w ∨ F b w)

variable {s : WpEnv} {I F : Post} {next : U64} {limit : Nat}
  {Q : Unit → Regs → InstrState → Prop} {m : Contents}

/-- The continuation covers either a suspended prefix with smaller RCX or the final transfer. -/
structure Control (s : WpEnv) (I F : Post) (next : U64) (limit : Nat)
    (Q : Unit → Regs → InstrState → Prop) : Prop where
  ordinary : Ordinary s.config s.env.start
  profile : ProfileForCopy s.config.cfg.profile
  step : ∀ a m, I a m → ∃ d, Ready s.space s.footprint next I F a m d
  restart : ∀ a m, a.rip = s.env.start.rip → Decreased I F limit a m →
    s.Restarts ⟨withIntRegs s.env.start a, m, false⟩
  post : ∀ a rf (y : InstrState), Saved s.env.start y.saved (Decreased I F limit) →
    (rf = false ∨ a.rip = s.env.start.rip) →
    Decreased I F limit a y.mem → Q () (pack s.env.start a rf) y

variable {a b : IntRegs} {x : InstrState}

private theorem runBatch {g : Flags → Sem Unit} (h : Control s I F next limit Q)
    (inv : I a x.mem) (atPc : a.rip = s.env.start.rip) (small : count a ≤ limit)
    (saved : x.saved = withIntRegs s.env.start b) (again : s.Restarts x)
    (history : Saved s.env.start x.saved (Decreased I F limit))
    (k : ∀ a' (y : InstrState), I a' y.mem → a'.rip = s.env.start.rip →
      count a' < limit → y.saved = withIntRegs s.env.start b →
      s.Runs (g a.flags) (working s.env.start a' next) y Q) :
    s.Runs (byteMove.runBatch g) (working s.env.start a next) x Q := by
  obtain ⟨d, ready⟩ := h.step a x.mem inv
  have plain : Plain x.saved.user := by
    rw [saved]
    exact {h.ordinary.user with}
  have active : Active s (working s.env.start a next) x d (count a) :=
    ⟨ready.window, ready.dir, packed h.ordinary _ _, plain, again, h.profile⟩
  refine dispatch active ready.pos rfl ?_ ?_
  · intro y same writes
    refine h.post (after a (count a) next) false y (same.symm ▸ history) (.inl rfl) ⟨?_, .inr (ready.done y.mem writes)⟩
    have := ready.pos
    rw [left]
    omega
  · intro len y pos lt same writes
    refine k (after a len a.rip) y (ready.more len _ pos lt writes) atPc ?_ (same.trans saved)
    rw [left]
    omega

private theorem commitMore {g : Sem Unit} (h : Control s I F next limit Q)
    (inv : I a x.mem) (atPc : a.rip = s.env.start.rip) (lt : count a < limit)
    (prior : b.rip = s.env.start.rip) (saved : x.saved = withIntRegs s.env.start b)
    (k : ∀ y : InstrState, y.mem = x.mem → y.saved = withIntRegs s.env.start a →
      s.Restarts y → s.Runs g (working s.env.start a next) y Q) :
    s.Runs (Sem.commitProgress >>= fun _ => g) (working s.env.start a next) x Q := by
  refine .bind (commit h.ordinary atPc prior saved ?_)
  refine k _ rfl rfl ?_
  have retry := h.restart a x.mem atPc ⟨lt, .inl inv⟩
  exact restartAfter retry ⟨rfl, rfl, by simp⟩

theorem iterate (h : Control s I F next limit Q) (fuel : Nat)
    (inv : I a x.mem) (atPc : a.rip = s.env.start.rip) (small : count a ≤ limit)
    (prior : b.rip = s.env.start.rip) (saved : x.saved = withIntRegs s.env.start b)
    (again : s.Restarts x) (history : Saved s.env.start x.saved (Decreased I F limit)) :
    s.Runs (byteMove.iterate fuel) (working s.env.start a next) x Q := by
  induction fuel generalizing a b x with
  | zero =>
    rw [StringInstr.iterate]
    refine runBatch h inv atPc small saved again history ?_
    intro c y live pc less eq
    refine suspended h.ordinary pc ?_
    have past := eq.trans saved.symm
    exact fun rf => h.post c rf y (past.symm ▸ history) (.inr pc) ⟨less, .inl live⟩
  | succ fuel ih =>
    rw [StringInstr.iterate]
    refine runBatch h inv atPc small saved again history ?_
    intro c y live pc less eq
    refine Runs.bind (m := byteMove.mayShowOldFlags a.flags) (.done rfl ?_)
    refine commitMore h live pc less prior eq ?_
    intro z same saved' new
    exact ih (a := c) (b := c) (same.symm ▸ live) pc (Nat.le_of_lt less) pc saved' new
      (.inr ⟨c, y.mem, saved', pc, less, .inl live⟩)

end X86Verify.Header.Zen
