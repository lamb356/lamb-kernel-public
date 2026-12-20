import X86Verify.Specs.Reach
import X86Verify.Proofs.Abi.Call
import X86Verify.Proofs.Dispatch.Check

/-! Factor the verified paths at the two loop entries. Each result is a
finite run from the C entry, with the machine state at the linked CALL. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine

variable {c : Context} {x : Abi.Call} {a : IntRegs} {m : Contents}

private theorem toValidator (front : Front.Correct) (ready : early x = none)
    (pre : Abi.CorePre c x a m) : Run c (AtValidator c x a m) a m := by
  refine (front c x a m pre).bind ?_
  rintro b n (bad | parsed)
  · simp [early, bad.bad] at ready
  refine .lift ((inspect pre b n parsed).bind ?_)
  rintro d u (⟨failed, _⟩ | ok)
  · rw [failed] at ready
    contradiction
  refine (capacity d u ok).bind ?_
  rintro t w (⟨failed, _⟩ | enough)
  · rw [failed] at ready
    contradiction
  exact enterValidator pre t w enough

theorem reachesValidator (layout : Layout.Correct) (front : Front.Correct) :
    ReachesValidator := by
  intro c x a m pre valid ready
  refine (Run.lift (Abi.reaches layout valid a m pre)).bind ?_
  intro _ _ core
  exact (toValidator front ready core).bind fun _ _ atCall => .done atCall.entry

theorem reachesChecker (layout : Layout.Correct) (front : Front.Correct) :
    ReachesChecker := by
  intro c x a m pre valid ready view r validator
  refine (Run.lift (Abi.reaches layout valid a m pre)).bind ?_
  intro _ _ core
  refine (toValidator front ready core).bind ?_
  intro b n entered
  refine (validator b n entered.entry).bind ?_
  intro d u back
  have next := afterValidator core entered back
  have viewReady := branchView (view := view) next back.rip back.tag
  exact .lift ((viewReady.bind (enterChecker core)).mono fun _ _ atCall => atCall.entry)

end X86Verify.Dispatch
