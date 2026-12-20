import X86Verify.Specs.Spec
import X86Verify.Proofs.Bridge

/-! Public machine guarantee for the byte-pinned scalar ABI. -/
namespace X86Verify

theorem guarantee_pin : Specs.CompiledCheckerSpec = Proofs.statement (@Proofs.linked) := rfl

/-- The primitive and bad-layout triples are unconditional on checker behavior.
Invalid memo powers, malformed headers and insufficient scratch space
return without any loop hypothesis. Otherwise the two call contracts in
Dispatch.Loops describe the remaining obligation. The user-machine trace
exists for each ordinary state on a valid, exact Rattle Zen 4 configuration.
The proof allows multi-byte REP batches. Scheduler fairness and physical
hardware conformance remain outside the claim.
The Lean 4.34 source theorem is deliberately outside this Lean 4.33.1 project. -/
theorem compiled_checker_refines_spec : Specs.CompiledCheckerSpec := Proofs.linked

end X86Verify
