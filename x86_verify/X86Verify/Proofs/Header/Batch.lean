import X86Verify.Proofs.Header.Transfer

/-!
A counted MOVSB at positive RCX. Under ByteProfile one cycle does exactly one byte.
Until RCX is zero the model re-fetches the REP, optionally setting RF. No assumptions
are made on the choice of RF or the order in which memory operands are prepared.
-/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.StringCopy
open X86 X86.User X86.User.WpEnv X86.Insn Machine

variable {s : WpEnv} {r : Regs} {x : InstrState} {src dst : PAddr} {v : Byte}
  {n : Nat} {Q : Unit → Regs → InstrState → Prop}

private theorem off {d : Choice} {P : Bool → Regs → InstrState → Prop}
    (choice : s.config.cfg.profile d = .never) (k : P false r x) :
    s.Runs (Sem.shows d) r x P := by
  refine ⟨trivial, fun b allowed => ?_⟩
  cases b
  · exact k
  · rw [choice] at allowed
    contradiction

private theorem planned {P : StringBatch → Regs → InstrState → Prop}
    (standard : ByteProfile s.config.cfg.profile) (ordinary : Ordinary s.config r)
    (k : P plan r x) : s.Runs (byteMove.choosePlan (n + 1)) r x P := by
  have noStep : r.stepsInstructions = false := by
    rw [Regs.stepsInstructions, ordinary.user.noStep]
    rfl
  rw [StringInstr.choosePlan]
  refine .bind (.done rfl ?_)
  dsimp only
  rw [noStep]
  refine .bind (.bind (off standard.order (.done rfl ?_)))
  refine .bind (off standard.once ?_)
  refine .bind (.done rfl ?_)
  have small : min (n + 1) 1 - 1 = 0 := by omega
  change s.Runs (Sem.anyUpTo (min (n + 1) 1 - 1) >>= fun a => pure ⟨a, .inOrder, false⟩) r x P
  rw [small]
  exact k

private def pointers (r : Regs) :=
  (r.gpr.set .rsi (r.gpr.get .rsi + 1#64)).set .rdi (r.gpr.get .rdi + 1#64)

def progressed (r : Regs) (n : Nat) : Regs :=
  { r with gpr := (pointers r).set .rcx (Bits.ofNat 64 n) }

private theorem advanced (env : Sem.Env) (forward : r.flags.df = false) :
    byteMove.advance 1 env r = .ret ((), { r with gpr := pointers r }) := by
  change Prog.ret ((), { r with
    gpr := (r.gpr.set .rsi (r.gpr.get .rsi + negateIf r.flags.df 1#64)).set .rdi
      (r.gpr.get .rdi + negateIf r.flags.df 1#64) }) = _
  rw [forward]
  rfl

private theorem restart (start : s.env.start.interruptShadow = .none)
    (clear : r.interruptShadow = .none)
    (k : Q () { r with rip := s.env.start.rip } x) :
    s.Runs Sem.restart r x Q := by
  have shadow : Sem.unfinishedShadow s.env r = .ret (.none, r) := by
    change (if (s.env.start.interruptShadow == InterruptShadow.none) then
      pure InterruptShadow.none else Sem.anyOf .none [s.env.start.interruptShadow]) s.env r = _
    rw [start]
    rfl
  refine .bind (.done rfl (.bind (.done shadow ?_)))
  have eq : { r with rip := s.env.start.rip, interruptShadow := .none } =
      { r with rip := s.env.start.rip } := by
    rw [← clear]
  refine .done rfl ?_
  rw [← eq] at k
  exact k

private theorem suspendOne (start : s.env.start.interruptShadow = .none)
    (clear : r.interruptShadow = .none)
    (k : ∀ rf, Q () { r with rip := s.env.start.rip, systemFlags.rf := rf } x) :
    s.Runs Sem.suspendInstruction r x Q := by
  refine .bind (.done rfl (.bind ⟨trivial, fun keep _ => ?_⟩))
  refine .bind (.when (fun _ => .done rfl ?_) (fun _ => ?_))
  · exact restart start clear (k true)
  · exact restart start clear (k r.systemFlags.rf)

private theorem suspend {before : Flags} (start : s.env.start.interruptShadow = .none)
    (clear : r.interruptShadow = .none)
    (k : ∀ rf, Q () { r with rip := s.env.start.rip, systemFlags.rf := rf } x) :
    s.Runs (byteMove.suspend before) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine .bind (.when (fun _ => .done rfl ?_) (fun _ => ?_))
  · exact suspendOne start clear k
  · exact suspendOne start clear k

def result (r start : Regs) (n : Nat) (rf : Bool) : Regs :=
  { progressed r n with rip := if n = 0 then r.rip else start.rip, systemFlags.rf := rf }

private theorem finish {last : Prog Unit}
    (standard : ByteProfile s.config.cfg.profile)
    (start : s.env.start.interruptShadow = .none) (clear : r.interruptShadow = .none)
    (k : ∀ rf, (n = 0 → rf = r.systemFlags.rf) → Q () (result r s.env.start n rf) x) :
    s.Runs (do
      let stopped := byteMove.compares && !byteMove.continues (← Sem.regs).flags
      let over := 1 == (n + 1) || stopped
      Sem.when over (Sem.fence (.buffered .endString))
      Sem.when (!over) do
        byteMove.probeLast last
        byteMove.suspend r.flags) (progressed r n) x Q := by
  cases n with
  | zero => exact ⟨trivial, k _ (fun _ => rfl)⟩
  | succ n =>
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    refine .bind (.bind (off standard.probe (.done rfl ?_)))
    exact suspend start clear fun rf => k rf (by simp)

private theorem detach {m : Sem Unit} {g : Prog Unit → Sem Unit}
    (k : ∀ last, s.Runs (g last) r x Q) :
    s.Runs (Sem.detach m >>= g) r x Q := k _

-- A detached recheck is never issued when probing is disabled.
section
attribute [local irreducible] StringInstr.recheck Sem.detach WpEnv.Runs

set_option maxHeartbeats 800000 in
private theorem batch (h : Accesses s r x src dst v)
    (start : s.env.start.interruptShadow = .none)
    (clear : r.interruptShadow = .none)
    (count : (r.gpr.get .rcx).toNat = n + 1)
    (k : ∀ rf y, (n = 0 → rf = r.systemFlags.rf) → Extends x y →
      Q () (result r s.env.start n rf) (y.write [(dst, v)])) :
    s.Runs (byteMove.runBatch byteMove.suspend) r x Q := by
  have remaining : byteMove.remaining s.env r = .ret (n + 1, r) := by
    change Prog.ret ((r.gpr.get .rcx).toNat, r) = _
    rw [count]
  refine .bind (.done rfl (.bind (.done remaining ?_)))
  refine .bind (.bind (off h.profile.probe (.done rfl ?_)))
  refine .bind (planned h.profile h.ordinary ?_)
  refine .bind (elements h ?_)
  intro y xy
  refine detach ?_
  intro last
  refine Runs.bind (m := byteMove.advance 1) (.done (advanced _ h.forward) ?_)
  refine .bind (.done rfl ?_)
  exact finish (last := last) (n := n) (r := r) h.profile start clear fun rf hf => k rf y hf xy

end

theorem repeated (h : Accesses s r x src dst v)
    (start : s.env.start.interruptShadow = .none)
    (clear : r.interruptShadow = .none)
    (count : (r.gpr.get .rcx).toNat = n + 1)
    (k : ∀ rf y, (n = 0 → rf = r.systemFlags.rf) → Extends x y →
      Q () (result r s.env.start n rf) (y.write [(dst, v)])) :
    s.Runs byteMove.run r x Q := by
  have remaining : byteMove.remaining s.env r = .ret (n + 1, r) := by
    change Prog.ret ((r.gpr.get .rcx).toNat, r) = _
    rw [count]
  refine .bind (.done rfl (.bind (.done remaining ?_)))
  refine .bind (off h.profile.fetch (.bind (.done rfl (.bind (.done rfl ?_)))))
  refine .bind (batch h start clear count ?_)
  intro rf y hf xy
  refine .bind (.done rfl (.when ?_ (fun _ => k rf y hf xy)))
  intro step
  change (r.systemFlags.tf && !r.debug.debugCtl.btf) = true at step
  rw [h.ordinary.user.noStep] at step
  contradiction

end X86Verify.Header.StringCopy
