import X86Verify.Specs.Execution
import X86Verify.Proofs.ExecutionPath.Steps

/-!
Realization of finite block contracts. Accept a restart only after a delayed
translation. Immediate replies therefore select a returning path through every
instruction WP, including unlocked updates and suspended REP cycles.
-/
namespace X86Verify.Machine
open X86 X86.User ExecutionPath

variable {c : Context} {h : UserConfig} {cpu : CpuModel}
  {r : Regs} {a : IntRegs} {m : Contents} {Q : Post}

private theorem restart {config space fp env x} :
    WpEnv.Restarts ⟨config, space, fp, fault, env⟩ x :=
  fun _ _ _ _ => rfl

private def Finishes (c : Context) (h : UserConfig) (cpu : CpuModel)
    (r : Regs) (m : Contents) (Q : Post) : Prop :=
  ∃ b n, FaultFree c h cpu r m b n ∧ Ordinary h b ∧ Q (intRegs b.user) n

private theorem retire {P : Regs → InstrState → Prop} (ordinary : Ordinary h r)
    (wp : User.Wp h c.space c.fp P fault (x86Isa cpu r .instruction) ⟨r, m, false⟩)
    (next : ∀ b y, P b y → Finishes c h cpu b y.mem Q) :
    Finishes c h cpu r m Q := by
  obtain ⟨b, saved, n, requests, post⟩ := requests_of_wp (c := c) wp
  obtain ⟨u, final, rest, valid, q⟩ := next _ _ post
  exact ⟨u, final, .retire ordinary requests rest, valid, q⟩

private theorem execThen {R : Post} (part : Exec c R a m) (cmov : cpu.has .cmov = true)
    (ordinary : Ordinary h r) (eq : intRegs r.user = a)
    (next : ∀ b n, R b n → ∀ {u : Regs}, Ordinary h u → intRegs u.user = b →
      Finishes c h cpu u n Q) :
    Finishes c h cpu r m Q := by
  induction part generalizing r with
  | done post => exact next _ _ post ordinary eq
  | cons _ first _ ih =>
    apply retire ordinary (first h cpu r fault cmov ordinary eq restart)
    rintro _ _ ⟨_, valid, _, post⟩
    exact ih _ _ post valid rfl
  | @rmw a _ _ first _ ih =>
    apply retire ordinary (first h cpu r fault a.flags cmov ordinary eq (fun _ => restart))
    rintro _ _ ⟨_, valid, _, post⟩
    exact ih _ _ post valid rfl

/-- A finite, fault-free path of Rattle instructions, using the actual registers
and memory left by each instruction for the next one. -/
theorem Run.faultFree (run : Run c Q a m) (cmov : cpu.has .cmov = true)
    (profile : Header.Zen.ProfileForCopy h.cfg.profile) (ordinary : Ordinary h r)
    (eq : intRegs r.user = a) :
    ∃ b n, FaultFree c h cpu r m b n ∧ Ordinary h b ∧ Q (intRegs b.user) n := by
  change Finishes c h cpu r m Q
  induction run generalizing r with
  | done post => exact ⟨r, _, .done ordinary, ordinary, eq.symm ▸ post⟩
  | scalar _ part _ ih => exact execThen part cmov ordinary eq ih
  | cycle _ first _ ih =>
    apply retire ordinary (first h cpu r fault cmov profile ordinary eq
      ⟨restart, fun _ _ _ _ => restart⟩)
    rintro _ _ ⟨_, valid, _, _, post⟩
    exact ih _ _ post valid rfl
  | @update a _ _ first _ ih =>
    apply retire ordinary (first h cpu r fault a.flags cmov ordinary rfl eq (fun _ _ => restart))
    rintro _ _ ⟨_, valid, _, _, post⟩
    exact ih _ _ post valid rfl

/-- With a processor from the configuration the witness also runs from ready
to ready in Rattle's single-thread user machine. -/
theorem Run.userSteps (run : Run c Q a m) (j : Fin (h.lastCore + 1))
    (cmov : (h.cfg.cpu j).has .cmov = true) (profile : Header.Zen.ProfileForCopy h.cfg.profile)
    (ordinary : Ordinary h r) (eq : intRegs r.user = a) :
    ∃ b n, Steps h (ready c r m) (ready c b n) ∧ Ordinary h b ∧ Q (intRegs b.user) n := by
  obtain ⟨b, n, path, valid, post⟩ := run.faultFree cmov profile ordinary eq
  exact ⟨b, n, path.steps, valid, post⟩

/-- A block contract with an ordinary initial state has an inhabited postcondition. -/
theorem Run.realizable (run : Run c Q a m) (cmov : cpu.has .cmov = true)
    (profile : Header.Zen.ProfileForCopy h.cfg.profile) (ordinary : Ordinary h r)
    (eq : intRegs r.user = a) : ∃ b n, Q b n := by
  obtain ⟨b, n, _, _, post⟩ := run.faultFree cmov profile ordinary eq
  exact ⟨intRegs b.user, n, post⟩

end X86Verify.Machine
