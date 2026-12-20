import X86Verify.Proofs.Repeat.ZenMove
import X86Verify.Proofs.Repeat.ZenStore

/-! Both linked REP operations in CheckOutcome.error admit interrupted
multi-byte batches on Rattle's measured Zen 4 profile. -/
namespace X86Verify.Repeat

theorem move : MoveCorrect := zenMove
theorem store : StoreCorrect := zenStore
theorem correct : Correct := ⟨move, store⟩

end X86Verify.Repeat
