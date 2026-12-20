import X86Verify.Specs.Zen

/-!
A scalar CALL may enter code with REP string instructions. Their restart
behavior admits RF while RIP stays put. This closure allows that behavior
inside a called procedure without weakening ordinary scalar steps. Both
kinds of step use the Rattle ISA and its memory model.
-/
namespace X86Verify.Machine
open X86 X86.User

/-- An unlocked update may persist arithmetic flags across a recoverable
fault. For a following string instruction the direction flag must survive.
Both the initial and the permitted retry states quantify over every flag
assignment with the original DF. -/
def RmwDFStep (c : Context) (a : IntRegs) (m : Contents) (Q : Post) : Prop :=
  ∀ (h : UserConfig) (cpu : CpuModel) (r : Regs) (fault : Exception → InstrState → Prop)
      (f0 : Flags),
    let s : WpEnv := ⟨h, c.space, c.fp, fault, cpu, r⟩
    cpu.has .cmov = true → Ordinary h r → f0.df = a.flags.df →
    intRegs r.user = { a with flags := f0 } →
    (∀ f : Flags, f.df = a.flags.df → s.Restarts ⟨{ r with flags := f }, m, false⟩) →
    s.Wp (x86Isa cpu r .instruction) ⟨r, m, false⟩ fun r' y =>
      y.saved = r ∧ Ordinary h r' ∧
      r' = withIntRegs { r with systemFlags.rf := false } (intRegs r'.user) ∧
      r'.flags.df = a.flags.df ∧ Q (intRegs r'.user) y.mem

/-- A finite run with scalar regions and possibly restarted string cycles.
One cycle can suspend with the same RIP, and ordinary instructions can
resume after it. No oracle for a whole procedure is a constructor. -/
inductive Run (c : Context) (Q : Post) : Post where
  | done {a m} (post : Q a m) : Run c Q a m
  | scalar {a m} (R : Post) (part : Exec c R a m)
      (rest : ∀ b n, R b n → Run c Q b n) : Run c Q a m
  | cycle {a m} (R : Post) (first : Header.Zen.Step c a m R)
      (rest : ∀ b n, R b n → Run c Q b n) : Run c Q a m
  | update {a m} (R : Post) (first : RmwDFStep c a m R)
      (rest : ∀ b n, R b n → Run c Q b n) : Run c Q a m

variable {c : Context} {P Q : Post} {a : IntRegs} {m : Contents}

theorem Run.lift (steps : Exec c Q a m) : Run c Q a m :=
  .scalar Q steps fun _ _ q => .done q

theorem Run.bind (run : Run c P a m) (k : ∀ b n, P b n → Run c Q b n) :
    Run c Q a m := by
  induction run with
  | done p => exact k _ _ p
  | scalar _ step _ ih => exact .scalar _ step ih
  | cycle _ step _ ih => exact .cycle _ step ih
  | update _ step _ ih => exact .update _ step ih

theorem Run.ofMove {pc} (run : Header.Zen.MoveRun pc c Q a m) : Run c Q a m := by
  induction run with
  | scalar steps => exact .lift steps
  | copy _ _ first _ _ ih => exact .cycle _ first ih

/-- Scalar and repeated instruction sequences can both be followed by a
scalar caller. The cut is a true Hoare postcondition. -/
theorem Run.resume (run : Run c P a m) (k : Triple c P Q) : Run c Q a m :=
  run.bind fun b n p => .lift (k b n p)

end X86Verify.Machine
