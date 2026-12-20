import X86Verify.Proofs.Header.Copy

/-! Machine correctness of the LKIR v1 size routine, the parser through validation,
and return from the parser with the v1 header or its precise first error. -/
namespace X86Verify.Header

theorem correct : Correct := ⟨totalBytes_correct, parseHeader_correct, parseHeader_return⟩

end X86Verify.Header
