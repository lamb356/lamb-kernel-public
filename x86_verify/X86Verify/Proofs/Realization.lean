import X86Verify.Proofs.Profile
import X86Verify.Proofs.ExecutionPath

/-! A postcondition follows along an actual finite trace of the user machine.
The configuration and initial full registers exist for any integer registers. -/
namespace X86Verify.Machine
open X86 X86.User ExecutionPath

variable {c : Context} {Q : Post} {a : IntRegs} {m : Contents}

theorem Run.measured (run : Run c Q a m) {h : UserConfig} (j : Fin (h.lastCore + 1))
    (valid : h.Valid (.measured .zen4)) (exact : h.cfg.Exact (.measured .zen4))
    {r : Regs} (ordinary : Ordinary h r) (eq : intRegs r.user = a) :
    ∃ b n, Steps h (ready c r m) (ready c b n) ∧ Ordinary h b ∧ Q (intRegs b.user) n :=
  run.userSteps j (supportsCmov valid j) (Header.Zen.profile_of_exact exact) ordinary eq

theorem Run.traced (run : Run c Q a m) : Trace c Q a m := by
  obtain ⟨h, r, good, exact, ordinary, eq⟩ := configured_witness a
  obtain ⟨b, n, steps, valid, post⟩ := run.measured 0 good exact ordinary eq
  exact ⟨h, r, b, n, good, exact, ordinary, eq, steps, valid, post⟩

theorem Exec.traced (run : Exec c Q a m) : Trace c Q a m :=
  (Run.lift run).traced

theorem Run.inhabited (run : Run c Q a m) : ∃ b n, Q b n := by
  obtain ⟨_, _, _, cmov, profile, ordinary, eq⟩ := profile_witness a
  exact run.realizable cmov profile ordinary eq

theorem Exec.inhabited (run : Exec c Q a m) : ∃ b n, Q b n :=
  (Run.lift run).inhabited

end X86Verify.Machine
