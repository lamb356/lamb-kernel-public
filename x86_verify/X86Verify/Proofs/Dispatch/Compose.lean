import X86Verify.Proofs.Dispatch.Check

/-!
Composition from the parser return through both Rust call sites and the
shared epilogue. The two calls are used only after all early guards pass.
-/
namespace X86Verify.Dispatch
open X86 X86.User Machine

variable {c : Context} {x : Abi.Call} {a b : IntRegs} {m n : Contents}
  {v : Option Abi.Answer}

private theorem afterGuards (outcome : Outcome.Correct) (pre : Abi.CorePre c x a m)
    (good : Accepted c x a m b n) (calls : Loops c x v) :
    Run c (Abi.CorePost c x (response x v) a m) b n := by
  obtain ⟨view, validate, check⟩ := calls
  rw [response, good.ready]
  refine (Run.lift (enterValidator pre b n good)).bind ?_
  intro d u entered
  refine (validate d u entered.entry).bind ?_
  intro t w parsed
  have h := afterValidator pre entered parsed
  cases v with
  | none =>
    have invalid := branchEmpty h parsed.rip parsed.tag
    exact fail outcome pre ((invalid.bind (badBody pre)).bind malformed)
  | some r =>
    have ok := branchView (view := view) h parsed.rip parsed.tag
    refine (Run.lift (ok.bind (enterChecker pre))).bind ?_
    intro z state checking
    refine (check r rfl z state checking.entry).bind ?_
    exact fun _ _ checked => .lift (afterCheck pre checking checked)

private theorem finish (outcome : Outcome.Correct) (pre : Abi.CorePre c x a m)
    (loops : early x = none → Loops c x v) (stop : Front.Stop c x a m b n) :
    Run c (Abi.CorePost c x (response x v) a m) b n := by
  rcases stop with bad | parsed
  · have failure : early x = some 2 := by simp [early, bad.bad]
    rw [response, failure]
    exact fail outcome pre (badMemo pre bad)
  refine (Run.lift (inspect pre b n parsed)).bind ?_
  rintro d u (⟨failed, invalid⟩ | ok)
  · rw [response, failed]
    exact fail outcome pre ((badHeader pre d u invalid).bind malformed)
  refine (Run.lift (capacity d u ok)).bind ?_
  rintro t w (⟨failed, short⟩ | ready)
  · rw [response, failed]
    exact fail outcome pre (oom pre t w short)
  exact afterGuards outcome pre ready (loops ready.ready)

theorem correct (front : Front.Correct) (outcome : Outcome.Correct) : Correct :=
  fun c x _v loops a m pre => (front c x a m pre).bind fun _ _ h => finish outcome pre loops h

theorem linked (dispatch : Correct) (wrapper : Abi.Correct) : Linked :=
  fun body c x a m calls =>
    let v := body x.data x.words.toNat x.memo
    wrapper (fun _ _ _ => response x v) c x a m fun valid => dispatch c x v (calls valid)

/-- No premise about the body, its validation or the checker implementation. -/
theorem earlyReturn (complete : Linked) : EarlyReturn := by
  intro c x e a m stop
  have link := complete (fun _ _ _ => none) c x a m (fun _ ready => by
    rw [stop] at ready
    contradiction)
  simpa only [response, stop] using link

end X86Verify.Dispatch
