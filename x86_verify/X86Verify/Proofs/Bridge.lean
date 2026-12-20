import X86Verify.Specs.Spec
import X86Verify.Proofs.Abi
import X86Verify.Proofs.Front.Parser
import X86Verify.Proofs.Dispatch.Compose
import X86Verify.Proofs.Dispatch.Reach
import X86Verify.Proofs.Outcome
import X86Verify.Proofs.Zero
import X86Verify.Proofs.Repeat
import X86Verify.Proofs.BumpArena
import X86Verify.Proofs.FlatStack
import X86Verify.Proofs.Header
import X86Verify.Proofs.Header.Zen
import X86Verify.Proofs.MemoTable
import X86Verify.Proofs.Realization

/-! Compose the checked procedures without introducing a checker-loop axiom. -/
namespace X86Verify.Proofs
open Machine Specs

def statement {P : Prop} (_proof : P) : Prop := P

theorem image_pin : ImagePin := ⟨rfl, rfl⟩

theorem primitives :
    BumpArena.Correct ∧ FlatStack.Correct ∧ MemoTable.Correct ∧
    Header.Correct ∧ Header.Zen.MoveCorrect ∧ Header.Zen.Correct ∧ Layout.Correct :=
  ⟨BumpArena.correct, FlatStack.correct, MemoTable.correct, Header.correct,
    Header.Zen.move, Header.Zen.correct, Layout.correct⟩

theorem parser_runs :
    ∀ c a m t, Triple c (Header.ParsePre c a m t) (Run c (Header.Returned c a m t)) :=
  fun c a m t b n h => (Header.Zen.correct c a m t b n h).mono fun _ _ run => .ofMove run

/-- Enter the actual parser and discharge its contract at the linked CALL. -/
theorem check_prefix :
    ∀ c x a m, Abi.CorePre c x a m → Run c (Front.Stop c x a m) a m :=
  Front.checked Header.Zen.correct

theorem error_result : Outcome.Correct := Outcome.correct Zero.correct Repeat.correct

theorem validator_entry :
    ∀ c x a m, Abi.Pre c x a m a m → x.valid → Dispatch.early x = none →
      Run c (Dispatch.ValidateEntry c x) a m :=
  Dispatch.reachesValidator Layout.correct check_prefix

theorem checker_entry :
    ∀ c x a m, Abi.Pre c x a m a m → x.valid → Dispatch.early x = none →
      ∀ view r, (∀ b n, Dispatch.ValidateEntry c x b n →
        Run c (Dispatch.Validated c x view (some r) b n) b n) →
      Run c (Dispatch.CheckEntry c x view) a m :=
  Dispatch.reachesChecker Layout.correct check_prefix

/-- The Rust dispatch procedure calls two loops only on the guarded path. -/
theorem dispatch :
    ∀ c x v, (Dispatch.early x = none → Dispatch.Loops c x v) →
      Abi.CoreRefines c x (Dispatch.response x v) :=
  Dispatch.correct check_prefix error_result

theorem checker_linked :
    ∀ (body : Dispatch.Body) c (x : Abi.Call) a m,
      let v := body x.data x.words.toNat x.memo
      (x.valid → Dispatch.early x = none → Dispatch.Loops c x v) →
      Triple c (Abi.Pre c x a m) (Run c (Abi.Returned c x (Dispatch.response x v) a m)) :=
  Dispatch.linked dispatch Abi.correct

theorem early_return :
    ∀ c x e a m, Dispatch.early x = some e →
      Triple c (Abi.Pre c x a m) (Run c (Abi.Returned c x (Outcome.answer e) a m)) :=
  Dispatch.earlyReturn checker_linked

theorem realization :
    ∀ c Q a m, Run c Q a m → ExecutionPath.Trace c Q a m :=
  fun _ _ _ _ run => run.traced

theorem checker_trace :
    ∀ (body : Dispatch.Body) c (x : Abi.Call) a m,
      let v := body x.data x.words.toNat x.memo
      (x.valid → Dispatch.early x = none → Dispatch.Loops c x v) →
      Abi.Pre c x a m a m →
      ExecutionPath.Trace c (Abi.Returned c x (Dispatch.response x v) a m) a m := by
  intro body c x a m _ loops pre
  have exec := checker_linked body c x a m loops a m pre
  exact ((Run.lift exec).bind fun _ _ run => run).traced

/-- Freeze the inferred interfaces separately from their implementations. -/
theorem refinement_bridge : CompiledCheckerSpec =
    (statement image_pin ∧ statement primitives ∧ statement parser_runs ∧
      statement (@Abi.invalid) ∧ statement (@Abi.correct) ∧ statement (@check_prefix) ∧
      statement (@Zero.correct) ∧ statement (@Repeat.correct) ∧ statement (@error_result) ∧
      statement (@validator_entry) ∧ statement (@checker_entry) ∧
      statement (@dispatch) ∧ statement (@early_return) ∧ statement (@checker_linked) ∧
      statement (@Run.measured) ∧ statement (@realization) ∧ statement (@checker_trace)) := rfl

theorem linked :
    ImagePin ∧ PrimitiveSpec ∧ HeaderRun ∧ InvalidLayout ∧ Abi.Correct ∧
      Front.Correct ∧ Zero.Correct ∧ Repeat.Correct ∧ Outcome.Correct ∧
      Dispatch.ReachesValidator ∧ Dispatch.ReachesChecker ∧ Dispatch.Correct ∧
      Dispatch.EarlyReturn ∧ Dispatch.Linked ∧ Measured ∧ Realization ∧ CheckerTrace :=
  ⟨image_pin, primitives, parser_runs, Abi.invalid, Abi.correct, check_prefix,
    Zero.correct, Repeat.correct, error_result, validator_entry, checker_entry,
    dispatch, early_return, checker_linked,
    @Run.measured, realization, checker_trace⟩

end X86Verify.Proofs
