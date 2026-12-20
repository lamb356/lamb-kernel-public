import X86Verify.Proofs.Header.Zen.Elements

/-! Rattle may choose any batch length, a shorter completed prefix and any move
order. Positive RCX decreases by at least one before a suspension or commit. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn StringCopy

variable {s : WpEnv} {r : Regs} {x : InstrState} {d : Row} {n : Nat}

private theorem no {d : Choice} {P : Bool → Regs → InstrState → Prop}
    (choice : s.config.cfg.profile d = .never) (k : P false r x) :
    s.Runs (Sem.shows d) r x P := by
  refine ⟨trivial, fun b allowed => ?_⟩
  cases b
  · exact k
  · rw [choice] at allowed
    contradiction

private theorem anyOrder {P : MoveOrder → Regs → InstrState → Prop}
    (k : ∀ o, P o r x) : s.Runs StringInstr.chooseOrder r x P := by
  refine .bind (choice ?_)
  intro loads
  cases loads
  · exact k _
  · exact .bind (choice fun _ => k _)

private theorem plan {P : StringBatch → Regs → InstrState → Prop}
    (profile : ProfileForCopy s.config.cfg.profile) (ordinary : Ordinary s.config r)
    (positive : 0 < n)
    (k : ∀ p, p.ahead < n → p.redo = false → P p r x) :
    s.Runs (byteMove.choosePlan n) r x P := by
  have noStep : r.stepsInstructions = false := by
    rw [Regs.stepsInstructions, ordinary.user.noStep]
    rfl
  rw [StringInstr.choosePlan]
  refine .bind (.done rfl ?_)
  dsimp only
  rw [noStep]
  refine .bind (anyOrder ?_)
  intro order
  refine .bind (no profile.once ?_)
  refine .bind (.done rfl ?_)
  change s.Runs (Sem.anyUpTo ((if order != .inOrder || false then n else min n 1) - 1)
    >>= fun a => pure ⟨a, order, false⟩) r x P
  refine .bind (choose ?_)
  intro a small
  refine k ⟨a, order, false⟩ ?_ rfl
  change a < n
  split at small <;> omega

def pointers (gpr : Table Gpr U64) (k : Nat) :=
  (gpr.set .rsi (offset gpr .rsi k)).set .rdi (offset gpr .rdi k)

def advance (r : Regs) (k n : Nat) : Regs :=
  { r with gpr := (pointers r.gpr k).set .rcx (Bits.ofNat 64 (n - k)) }

private theorem advanced (env : Sem.Env) (forward : r.flags.df = false) (k : Nat) :
    byteMove.advance k env r = .ret ((), { r with gpr := pointers r.gpr k }) := by
  change Prog.ret ((), { r with
    gpr := (r.gpr.set .rsi (r.gpr.get .rsi + negateIf r.flags.df (Bits.ofNat 64 (k * 1)))).set
      .rdi (r.gpr.get .rdi + negateIf r.flags.df (Bits.ofNat 64 (k * 1))) }) = _
  rw [forward, Nat.mul_one]
  rfl

variable {next : Flags → Sem Unit} {Q : Unit → Regs → InstrState → Prop}

private theorem finish {before : Flags} {last : Prog Unit} {k : Nat}
    (profile : ProfileForCopy s.config.cfg.profile) (limit : k ≤ n)
    (done : k = n → Q () r x)
    (more : k < n → s.Runs (next before) r x Q) :
    s.Runs (do
      let stopped := byteMove.compares && !byteMove.continues (← Sem.regs).flags
      let over := k == n || stopped
      Sem.when over (Sem.fence (.buffered .endString))
      Sem.when (!over) do
        byteMove.probeLast last
        next before) r x Q := by
  refine .bind (.done rfl ?_)
  dsimp only
  by_cases eq : k = n
  · rw [beq_iff_eq.mpr eq]
    exact ⟨trivial, done eq⟩
  · rw [beq_eq_false_iff_ne.mpr eq]
    refine .bind (.done rfl (.bind (.bind (no profile.probe (.done rfl ?_)))))
    exact more (by omega)

private theorem detach {m : Sem Unit} {g : Prog Unit → Sem Unit}
    (k : ∀ last, s.Runs (g last) r x Q) :
    s.Runs (Sem.detach m >>= g) r x Q := k _

section
attribute [local irreducible] StringInstr.recheck Sem.detach WpEnv.Runs StringInstr.elements

set_option maxHeartbeats 800000 in
theorem dispatch (h : Active s r x d n) (positive : 0 < n)
    (count : (r.gpr.get .rcx).toNat = n)
    (done : ∀ y : InstrState, y.saved = x.saved → Written d n x.mem y.mem →
      Q () (advance r n n) y)
    (more : ∀ k (y : InstrState), 0 < k → k < n → y.saved = x.saved →
      Written d k x.mem y.mem → s.Runs (next r.flags) (advance r k n) y Q) :
    s.Runs (byteMove.runBatch next) r x Q := by
  have left : byteMove.remaining s.env r = .ret (n, r) := by
    change Prog.ret ((r.gpr.get .rcx).toNat, r) = _
    rw [count]
  refine .bind (.done rfl (.bind (.done left ?_)))
  refine .bind (.bind (no h.profile.probe (.done rfl ?_)))
  refine .bind (plan h.profile h.ordinary positive ?_)
  intro p le once
  refine .bind (elements h le once ?_)
  intro k y pos bound saved writes
  refine detach ?_
  intro last
  refine Runs.bind (m := byteMove.advance k) (.done (advanced _ h.forward k) ?_)
  refine .bind (.done rfl ?_)
  refine finish (last := last) (r := advance r k n) h.profile bound ?_ ?_
  · rintro rfl
    exact done y saved writes
  · exact fun lt => more k y pos lt saved writes

end
end X86Verify.Header.Zen
