import X86Verify.Specs.Repeat
import X86Verify.Proofs.Repeat.Code
import X86Verify.Proofs.Header.Unaligned
import X86Verify.Proofs.Header.Zen.Move

/-! Instantiate the general forward copy theorem at the linked error-result copy.
All 56 source bytes are recovered from memory without any value assumption. -/
namespace X86Verify.Repeat
open X86 X86.User Machine

theorem zenMove : MoveCorrect := by
  intro c a m src dst code rip dir rcx rsi rdi input output apart
  obtain ⟨bs, len, read, _⟩ := input.points m
  have pre : Header.Zen.MovePre c 0x41d612#64 a m bs := by
    refine ⟨code, rip, dir, ?_, ?_, ?_, ?_, ?_, .inl ?_⟩
    · rw [len, rcx]; rfl
    · rw [len]; decide
    · rw [rsi, len]; exact input.low
    · rw [rsi]; exact read
    · rw [rdi, len]; exact output
    · rw [rsi, rdi, len]; exact apart
  have run := Header.Zen.move _ _ _ Code.i41d612 c a m bs pre
  refine (Run.ofMove run).bind fun b w h => .done ?_
  have frame := h.frame
  rw [rdi, len] at frame
  rw [h.registers]
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, h.code, frame⟩

end X86Verify.Repeat
