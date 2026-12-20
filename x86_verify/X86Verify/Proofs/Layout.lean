import X86Verify.Proofs.Layout.Separation

/-! End-to-end execution of the linked `valid_layout` procedure on arbitrary arguments. -/
namespace X86Verify.Layout
open X86 X86.User Machine

private theorem Call.start (s : Call) : s.run s.a := by
  refine s.nonnull s.entry.rip ⟨fun _ _ => rfl, s.entry.rdi, s.entry.rsi, s.entry.rcx⟩ rfl ?_
  rintro _ pc live df ⟨ni, na, no⟩
  refine s.alignment pc live df ?_
  rintro _ pc live df ⟨aa, ao⟩
  refine s.sizes pc live df ?_
  rintro _ pc live df ⟨l, w⟩
  refine s.inputBound pc live df fun _ pc live df i => ?_
  refine s.arenaBound pc live df w fun _ pc live df a => ?_
  refine s.outputBound pc live df fun _ pc live df o => ?_
  have e := s.ends w i a o
  refine s.inputArena pc live df e fun _ pc live df ia => ?_
  refine s.inputOut pc live df e fun io => ?_
  rw [e.arena, e.out]
  exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ => h,
    fun h => ⟨ni, na, no, aa, ao, l, w, i, a, o, ia, io, h⟩⟩

theorem correct : Correct := by
  intro c a m sp ret input len arena words out b m' h
  have regs := h.regs
  have mem := h.mem
  subst b m'
  exact Call.start ⟨c, a, m, sp, ret, input, len, arena, words, out, h⟩

end X86Verify.Layout
