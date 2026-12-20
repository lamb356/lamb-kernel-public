import X86Verify.Proofs.Layout.Guards

/-! The unsigned comparisons used for the three pairwise separation tests. The first
two reject an intersection. The third computes the exact return byte without branching. -/
namespace X86Verify.Layout.Call
open X86 X86.User X86.Insn Machine Code Rules

variable (s : Call) {b : IntRegs}

structure Ends : Prop where
  input : s.inputEnd.toNat = s.input.toNat + s.len.toNat
  arena : s.arenaEnd.toNat = s.arena.toNat + s.words.toNat * 4
  out : s.outEnd.toNat = s.out.toNat + 32

theorem ends (small : s.words.toNat < 2 ^ 61)
    (i : s.input.toNat + s.len.toNat < 2 ^ 64)
    (a : s.arena.toNat + s.words.toNat * 4 < 2 ^ 64)
    (o : s.out.toNat + 32 < 2 ^ 64) : s.Ends := by
  refine ⟨Checks.endNat s.len s.input i, ?_, ?_⟩
  · have w := Checks.wordsBytes s.words small
    have fits : s.arena.toNat + Bits.toNat (s.words <<< 2) < 2 ^ 64 := by rwa [w]
    exact (Checks.endNat _ _ fits).trans (congrArg (s.arena.toNat + ·) w)
  · unfold outEnd Bits.toNat
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt o

theorem inputArena (rip : b.rip = 0x40d5c3#64) (live : s.Live b.gpr s.inputEnd s.arenaEnd)
    (df : b.flags.df = s.a.flags.df)
    (e : s.Ends)
    (k : ∀ a : IntRegs, a.rip = 0x40d5d5#64 → s.Live a.gpr s.inputEnd s.arenaEnd →
      a.flags.df = s.a.flags.df →
      (s.input.toNat + s.len.toNat ≤ s.arena.toNat ∨
        s.arena.toNat + s.words.toNat * 4 ≤ s.input.toNat) → s.run a) : s.run b := by
  refine cmpSet i40d5c3 i40d5c6 s.entry.code rip live.rsi live.keep.rdx
    (above_compare _ _) fun _ => ?_
  refine cmpSet i40d5c9 i40d5cc s.entry.code rfl live.rcx live.rdi
    (above_compare _ _) fun _ => ?_
  refine andBool (decide (s.arena.toNat < s.inputEnd.toNat))
    (decide (s.input.toNat < s.arenaEnd.toNat)) i40d5d0 s.entry.code rfl
    (Checks.lowByte _ _) (Checks.lowByte _ _) fun f z => ?_
  refine s.guardLive i40d5d3 rfl rfl ((live.writeRax _).writeR9 _) df
    (fun ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h) ?_ k
  change (!f.zf) = false ↔ _
  rw [z, Bool.not_not, Checks.separate, e.input, e.arena]

theorem arenaOut (rip : b.rip = 0x40d5ec#64) (keep : s.Keep b.gpr)
    (df : b.flags.df = s.a.flags.df)
    (rcx : b.gpr.get .rcx = s.arenaEnd) (rax : b.gpr.get .rax = s.outEnd)
    (valid : s.ok ↔ s.arenaEnd.toNat ≤ s.out.toNat ∨ s.outEnd.toNat ≤ s.arena.toNat) :
    s.run b := by
  refine cmpSet i40d5ec i40d5ef s.entry.code rip rcx keep.r8
    (belowOrEqual_compare _ _) fun _ => ?_
  refine cmpSet i40d5f2 i40d5f5 s.entry.code rfl rax keep.rdx
    (belowOrEqual_compare _ _) fun _ => ?_
  refine orBool (decide (s.outEnd.toNat ≤ s.arena.toNat))
    (decide (s.arenaEnd.toNat ≤ s.out.toNat)) i40d5f8 s.entry.code rfl
    (Checks.lowByte _ _) (Checks.lowByte _ _) fun _ _ => ?_
  refine finish i40d5fa rfl (((keep.set (dst := .rcx) _ (by decide)).set
    (dst := .rax) _ (by decide)).set (dst := .rax) _ (by decide)) df ?_
  exact (Checks.lowByte _ _).trans (Checks.result _ _ valid)

theorem inputOut (rip : b.rip = 0x40d5d5#64) (live : s.Live b.gpr s.inputEnd s.arenaEnd)
    (df : b.flags.df = s.a.flags.df)
    (e : s.Ends)
    (remaining : (s.input.toNat + s.len.toNat ≤ s.out.toNat ∨ s.out.toNat + 32 ≤ s.input.toNat) →
      (s.ok ↔ s.arenaEnd.toNat ≤ s.out.toNat ∨ s.outEnd.toNat ≤ s.arena.toNat)) : s.run b := by
  refine lea64 i40d5d5 s.entry.code rip live.keep.r8 ?_
  refine cmpSet i40d5d9 i40d5dc s.entry.code rfl live.rsi live.keep.r8
    (above_compare _ _) fun _ => ?_
  refine cmpSet i40d5e0 i40d5e3 s.entry.code rfl (x := s.outEnd) rfl live.rdi
    (above_compare _ _) fun _ => ?_
  refine andBool (decide (s.out.toNat < s.inputEnd.toNat))
    (decide (s.input.toNat < s.outEnd.toNat)) i40d5e7 s.entry.code rfl
    (Checks.lowByte _ _) (Checks.lowByte _ _) fun f z => ?_
  refine s.guard i40d5ea rfl rfl (((live.writeRax _).writeRsi _).keep.set (dst := .rdi) _ (by decide)) df
    (fun ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ => h) ?_ ?_
  · change (!f.zf) = false ↔ _
    rw [z, Bool.not_not, Checks.separate, e.input, e.out]
  · intro io
    exact s.arenaOut rfl (((live.writeRax _).writeRsi _).keep.set (dst := .rdi) _ (by decide))
      df live.rcx rfl (remaining io)

end X86Verify.Layout.Call
