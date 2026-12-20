import X86Verify.Guarantee
import X86Verify.Proofs.Traces
import X86Verify.Proofs.WireExamples
import X86Verify.Proofs.StackExamples
import X86Verify.Proofs.MemoExamples
import X86Verify.Proofs.Repeat.StoreStep

/-! Compiler-output verification in the isolated Lean 4.33.1 toolchain. -/
namespace X86Verify

theorem early_examples : Dispatch.Examples.Cases :=
  Dispatch.Examples.cases_checked Proofs.early_return

end X86Verify
