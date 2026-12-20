import X86Verify.Proofs.Abi.Status
import X86Verify.Proofs.Layout

/-! The wrapper is linked to the proved layout guard. The checker call at
0x40e53c remains the sole behavioral premise on well laid out inputs. -/
namespace X86Verify.Abi
open X86 X86.User Machine

theorem correct : Correct := by
  intro ref c x a m r core b n pre
  refine (enter Layout.correct b n pre).bind ?_
  intro t u checked
  exact (dispatch checked pre.storage core pack).mono fun _ _ run => run.resume leave

/-- No callback obligation on a rejected layout. -/
theorem invalid (c : Context) (x : Call) (a : IntRegs) (m : Contents) (bad : ¬ x.valid)
    (r : Answer) : Triple c (Pre c x a m) (Returned c x r a m) := by
  intro b n pre
  refine (enter Layout.correct b n pre).bind ?_
  intro t u h
  refine .testSelf Code.i40d629 h.spills.code h.rip ?_
  intro f zero
  refine .branch (¬ x.valid) Code.i40d62b h.spills.code rfl (by decide) ?_ ?_ ?_
  · change f.zf = _
    rw [zero]
    change (Bits.zext 8 (t.gpr.get .rax) == 0#8) = _
    rw [h.al]
    simp [bad]
  · exact fun _ =>
      (invalidLayout (r := r) (b := ⟨t.gpr, 0x40d6bd#64, f⟩) bad h.spills rfl h.rsp).bind leave
  · exact fun valid => (valid bad).elim

end X86Verify.Abi
