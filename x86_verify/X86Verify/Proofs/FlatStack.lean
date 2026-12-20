import X86Verify.Proofs.FlatStack.Pop
import X86Verify.Proofs.FlatStack.Push

namespace X86Verify.FlatStack

/-- Every branch of the linked FlatStack::pop and FlatStack::push satisfies its ABI
contract, including the exact array and stack-depth updates. -/
theorem correct : Correct := ⟨pop, push⟩

end X86Verify.FlatStack
