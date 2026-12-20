import X86Verify.Proofs.Header.Zen.Progress
import X86Verify.Proofs.Repeat.ZenStore.Elements

/-! One batch of counted STOSB. Only RDI advances, and the amount subtracted
from RCX is the length actually transferred after any abandoned suffix. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Repeat.ZenStore
open X86 X86.User X86.User.WpEnv X86.Insn Header Header.Zen
open Fill (byteStore)

variable {s : WpEnv} {r : Regs} {x : InstrState} {d : Nat → PAddr} {n : Nat}

private theorem never {c : Choice} {P : Bool → Regs → InstrState → Prop}
    (no : s.config.cfg.profile c = .never) (k : P false r x) :
    s.Runs (Sem.shows c) r x P := by
  refine ⟨trivial, fun b allowed => ?_⟩
  cases b
  · exact k
  · rw [no] at allowed
    contradiction

private theorem anyOrder {P : MoveOrder → Regs → InstrState → Prop}
    (k : ∀ o, P o r x) : s.Runs StringInstr.chooseOrder r x P := by
  refine .bind (choice ?_)
  intro loads
  cases loads
  · exact k _
  · exact .bind (choice fun _ => k _)

private theorem plan {P : StringBatch → Regs → InstrState → Prop}
    (h : Active s r x d n) (positive : 0 < n)
    (k : ∀ p, p.ahead < n → p.redo = false → P p r x) :
    s.Runs (byteStore.choosePlan n) r x P := by
  have noStep : r.stepsInstructions = false := by
    rw [Regs.stepsInstructions, h.ordinary.user.noStep]
    rfl
  rw [StringInstr.choosePlan]
  refine .bind (.done rfl ?_)
  dsimp only
  rw [noStep]
  refine .bind (anyOrder ?_)
  intro order
  refine .bind (never h.profile.once (.bind (.done rfl ?_)))
  change s.Runs (Sem.anyUpTo ((if order != .inOrder || false then n else min n 1) - 1)
    >>= fun a => pure ⟨a, order, false⟩) r x P
  refine .bind (choose ?_)
  intro a small
  refine k ⟨a, order, false⟩ ?_ rfl
  change a < n
  split at small <;> omega

private def progress (gpr : Table Gpr U64) (k n : Nat) :=
  (gpr.set .rdi (offset gpr .rdi k)).set .rcx (Bits.ofNat 64 (n - k))

def stored (a : IntRegs) (k : Nat) (pc : U64) : IntRegs :=
  ⟨progress a.gpr k (count a), pc, a.flags⟩

theorem remaining (a : IntRegs) (k : Nat) (pc : U64) :
    count (stored a k pc) = count a - k := by
  have bound : count a < 2 ^ 64 := (a.gpr.get .rcx).isLt
  change (BitVec.ofNat 64 (count a - k)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem advanced (env : Sem.Env) (forward : r.flags.df = false) (k : Nat) :
    byteStore.advance k env r = .ret ((), { r with gpr := r.gpr.set .rdi (offset r.gpr .rdi k) }) := by
  change Prog.ret ((), { r with
    gpr := r.gpr.set .rdi (r.gpr.get .rdi + negateIf r.flags.df (Bits.ofNat 64 (k * 1))) }) = _
  rw [forward, Nat.mul_one]
  rfl

variable {next : Flags → Sem Unit} {Q : Unit → Regs → InstrState → Prop}

private theorem finish {before : Flags} {last : Prog Unit} {k : Nat}
    (profile : ProfileForCopy s.config.cfg.profile) (bound : k ≤ n)
    (done : k = n → Q () r x)
    (more : k < n → s.Runs (next before) r x Q) :
    s.Runs (do
      let stopped := byteStore.compares && !byteStore.continues (← Sem.regs).flags
      let over := k == n || stopped
      Sem.when over (Sem.fence (.buffered .endString))
      Sem.when (!over) do
        byteStore.probeLast last
        next before) r x Q := by
  refine .bind (.done rfl ?_)
  dsimp only
  by_cases eq : k = n
  · rw [beq_iff_eq.mpr eq]
    exact ⟨trivial, done eq⟩
  · rw [beq_eq_false_iff_ne.mpr eq]
    refine .bind (.done rfl (.bind (.bind (never profile.probe (.done rfl ?_)))))
    exact more (by omega)

private theorem detach {m : Sem Unit} {g : Prog Unit → Sem Unit}
    (k : ∀ last, s.Runs (g last) r x Q) :
    s.Runs (Sem.detach m >>= g) r x Q := k _

section
attribute [local irreducible] StringInstr.recheck Sem.detach WpEnv.Runs StringInstr.elements

theorem dispatch (h : Active s r x d n) (positive : 0 < n)
    (rcx : (r.gpr.get .rcx).toNat = n)
    (done : ∀ y : InstrState, y.saved = x.saved → Written (row d) n x.mem y.mem →
      Q () { r with gpr := progress r.gpr n n } y)
    (more : ∀ k (y : InstrState), 0 < k → k < n → y.saved = x.saved →
      Written (row d) k x.mem y.mem →
      s.Runs (next r.flags) { r with gpr := progress r.gpr k n } y Q) :
    s.Runs (byteStore.runBatch next) r x Q := by
  have left : byteStore.remaining s.env r = .ret (n, r) := by
    change Prog.ret ((r.gpr.get .rcx).toNat, r) = _
    rw [rcx]
  refine .bind (.done rfl (.bind (.done left ?_)))
  refine .bind (.bind (never h.profile.probe (.done rfl ?_)))
  refine .bind (plan h positive ?_)
  intro p le once
  refine .bind (elements h le once ?_)
  intro k y pos bound saved writes
  refine detach ?_
  intro last
  refine Runs.bind (m := byteStore.advance k) (.done (advanced _ h.forward k) ?_)
  refine .bind (.done rfl ?_)
  refine finish (last := last) (r := { r with gpr := progress r.gpr k n }) h.profile bound ?_ ?_
  · rintro rfl
    exact done y saved writes
  · exact fun lt => more k y pos lt saved writes

end
end X86Verify.Repeat.ZenStore
