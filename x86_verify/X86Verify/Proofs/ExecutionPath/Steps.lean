import X86Verify.Proofs.ExecutionPath.Requests

/-!
A finite path of returning instructions. The CPU argument of a block contract
is independent of the system configuration. When it is a configured processor,
the same path also gives a finite execution of Rattle's user machine.
-/
namespace X86Verify.Machine.ExecutionPath
open X86 X86.User

/-- Each retiring instruction starts in the preceding one's actual result
registers. Its request path records the actual saved registers, which may
change across a REP batch or a flag-persisting write. -/
inductive FaultFree (c : Context) (h : UserConfig) (cpu : CpuModel) :
    Regs → Contents → Regs → Contents → Prop where
  | done {r m} (ordinary : Ordinary h r) : FaultFree c h cpu r m r m
  | retire {r m r' saved n b final} (ordinary : Ordinary h r)
      (requests : Requests c h (x86Isa cpu r .instruction) r m r' saved n)
      (rest : FaultFree c h cpu r' n b final) :
      FaultFree c h cpu r m b final

variable {c : Context} {h : UserConfig} {cpu : CpuModel}
  {r b : Regs} {m n : Contents}

theorem FaultFree.ordinary (path : FaultFree c h cpu r m b n) : Ordinary h r := by
  cases path with
  | done o | retire o => exact o

private theorem prepend {s t u label} (step : User.Step x86Isa h kernel s label t)
    (rest : Steps h t u) : Steps h s u := by
  obtain ⟨labels, path⟩ := rest
  exact ⟨label :: labels, .cons step path⟩

private theorem Requests.steps {t saved last} (path : Requests c h t r m b saved n)
    (finish : Steps h (machine c (.running saved false (.ret b)) (.initial n)) last) :
    Steps h (machine c (.running r false t) (.initial m)) last := by
  induction path with
  | ret => exact finish
  | @ask q k r m v r' n result saved final _ _ reply _ ih =>
    obtain ⟨after, answer, drains⟩ := reply
    refine prepend (t := machine c (.running r' false (k v)) after)
      (.user (i := 0) rfl (.answer answer)) ?_
    rcases drains with rfl | step
    · exact ih finish
    · exact prepend (.memory (i := 0) step) (ih finish)

/-- The machine starts ready on thread 0 and returns ready with all buffers
empty. Each cycle uses a start, its user answers and propagations, and a commit. -/
theorem FaultFree.steps {j : Fin (h.lastCore + 1)}
    (path : FaultFree c h (h.cfg.cpu j) r m b n) :
    Steps h (ready c r m) (ready c b n) := by
  induction path with
  | done => exact ⟨[], .nil⟩
  | @retire r m r' saved n b final ordinary requests rest ih =>
    have user : r'.inUserMode = true := beq_iff_eq.mpr rest.ordinary.system.ring3
    refine prepend (.user (i := 0) rfl
      (.start (r := r) j ⟨ordinary.system, rfl⟩ ordinary.hidden)) ?_
    exact requests.steps (prepend (.user (i := 0) rfl (.commit user)) ih)

end X86Verify.Machine.ExecutionPath
