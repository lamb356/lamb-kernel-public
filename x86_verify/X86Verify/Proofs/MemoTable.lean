import X86Verify.Proofs.MemoTable.Lookup
import X86Verify.Proofs.MemoTable.Insert

/-! The complete MemoTable contract for the release ELF, stated separately in
`X86Verify.Specs.MemoTable` and proved against the instruction-level WP. -/
namespace X86Verify.MemoTable

theorem correct : Correct := ⟨setBaseCorrect, lookup_defeq, insert_defeq⟩

end X86Verify.MemoTable
