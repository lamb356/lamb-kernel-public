import X86Verify.Proofs.Repeat.Fill
import X86Verify.Proofs.Header.Compare

/-! A complete fetched REP STOSB cycle, including the two RF choices
when the processor suspends an unfinished instruction. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Repeat.Fill
open X86 X86.User X86.User.WpEnv X86.Insn Machine Header

variable {s : WpEnv} {r : Regs} {x : InstrState} {old : Byte}
  {n : Nat} {Q : Unit → Regs → InstrState → Prop}

private theorem never {d : Choice} {P : Bool → Regs → InstrState → Prop}
    (choice : s.config.cfg.profile d = .never) (k : P false r x) :
    s.Runs (Sem.shows d) r x P := by
  refine ⟨trivial, fun b allowed => ?_⟩
  cases b
  · exact k
  · rw [choice] at allowed
    contradiction

private theorem plan {P : StringBatch → Regs → InstrState → Prop}
    (h : Target s r x old) (k : P StringCopy.plan r x) :
    s.Runs (byteStore.choosePlan (n + 1)) r x P := by
  have noStep : r.stepsInstructions = false := by
    rw [Regs.stepsInstructions, h.ordinary.user.noStep]
    rfl
  rw [StringInstr.choosePlan]
  refine .bind (.done rfl ?_)
  dsimp only
  rw [noStep]
  refine .bind (.bind (never h.profile.order (.done rfl ?_)))
  refine .bind (never h.profile.once ?_)
  refine .bind (.done rfl ?_)
  change s.Runs (Sem.anyUpTo (min (n + 1) 1 - 1) >>= fun a => pure ⟨a, .inOrder, false⟩) r x P
  rw [show min (n + 1) 1 - 1 = 0 by omega]
  exact k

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
      { r with rip := s.env.start.rip } := by rw [← clear]
  refine .done rfl ?_
  rw [← eq] at k
  exact k

private theorem pause (start : s.env.start.interruptShadow = .none)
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
    s.Runs (byteStore.suspend before) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine .bind (.when (fun _ => .done rfl ?_) (fun _ => ?_))
  · exact pause start clear k
  · exact pause start clear k

private def progress (g : Table Gpr U64) (n : Nat) :=
  (g.set .rdi (g.get .rdi + 1#64)).set .rcx (Bits.ofNat 64 n)

private def result (r start : Regs) (n : Nat) (rf : Bool) : Regs :=
  { r with
    gpr := progress r.gpr n
    rip := if n = 0 then r.rip else start.rip
    systemFlags.rf := rf }

private theorem finish {last : Prog Unit}
    (prof : ByteProfile s.config.cfg.profile)
    (start : s.env.start.interruptShadow = .none) (clear : r.interruptShadow = .none)
    (k : ∀ rf, (n = 0 → rf = r.systemFlags.rf) → Q () (result r s.env.start n rf) x) :
    s.Runs (do
      let stopped := byteStore.compares && !byteStore.continues (← Sem.regs).flags
      let over := 1 == (n + 1) || stopped
      Sem.when over (Sem.fence (.buffered .endString))
      Sem.when (!over) do
        byteStore.probeLast last
        byteStore.suspend r.flags) { r with gpr := progress r.gpr n } x Q := by
  cases n with
  | zero => exact ⟨trivial, k _ (fun _ => rfl)⟩
  | succ n =>
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    refine .bind (.bind (never prof.probe (.done rfl ?_)))
    exact suspend start clear fun rf => k rf (by simp)

private theorem advanceOne (env : Sem.Env) (forward : r.flags.df = false) :
    byteStore.advance 1 env r =
      .ret ((), { r with gpr := r.gpr.set .rdi (r.gpr.get .rdi + 1#64) }) := by
  change Prog.ret ((), { r with
    gpr := r.gpr.set .rdi (r.gpr.get .rdi + negateIf r.flags.df 1#64) }) = _
  rw [forward]
  rfl

private theorem detach {m : Sem Unit} {g : Prog Unit → Sem Unit}
    (k : ∀ last, s.Runs (g last) r x Q) :
    s.Runs (Sem.detach m >>= g) r x Q := k _

private theorem remaining (count : (r.gpr.get .rcx).toNat = n + 1) :
    byteStore.remaining s.env r = .ret (n + 1, r) := by
  change Prog.ret ((r.gpr.get .rcx).toNat, r) = _
  rw [count]

attribute [local irreducible] StringInstr.recheck Sem.detach WpEnv.Runs in
set_option maxHeartbeats 650000 in
private theorem batch (h : Target s r x old)
    (start : s.env.start.interruptShadow = .none) (clear : r.interruptShadow = .none)
    (count : (r.gpr.get .rcx).toNat = n + 1)
    (k : ∀ rf, (n = 0 → rf = r.systemFlags.rf) →
      Q () (result r s.env.start n rf) (written s r x)) :
    s.Runs (byteStore.runBatch byteStore.suspend) r x Q := by
  refine .bind (.done rfl (.bind (.done (remaining (s := s) count) ?_)))
  refine .bind (.bind (never h.profile.probe (.done rfl ?_)))
  refine .bind (plan h ?_)
  refine .bind (elements h ?_)
  refine detach ?_
  intro last
  refine Runs.bind (m := byteStore.advance 1) (.done (advanceOne _ h.forward) ?_)
  refine .bind (.done rfl ?_)
  exact finish (last := last) (n := n) (r := r) h.profile start clear k

private theorem repeated (h : Target s r x old)
    (start : s.env.start.interruptShadow = .none) (clear : r.interruptShadow = .none)
    (count : (r.gpr.get .rcx).toNat = n + 1)
    (k : ∀ rf, (n = 0 → rf = r.systemFlags.rf) →
      Q () (result r s.env.start n rf) (written s r x)) :
    s.Runs byteStore.run r x Q := by
  refine .bind (.done rfl (.bind (.done (remaining (s := s) count) ?_)))
  refine .bind (never h.profile.fetch (.bind (.done rfl (.bind (.done rfl ?_)))))
  refine .bind (batch h start clear count ?_)
  intro rf hf
  refine .bind (.done rfl (.when ?_ (fun _ => k rf hf)))
  intro step
  change (r.systemFlags.tf && !r.debug.debugCtl.btf) = true at step
  rw [h.ordinary.user.noStep] at step
  contradiction

def advance (a : IntRegs) (next : U64) (n : Nat) : IntRegs :=
  { a with gpr := progress a.gpr n, rip := if n = 0 then next else a.rip }

private theorem effect (r : Regs) (size n : Nat) (rf : Bool) :
    intRegs (result { r with user := fetched r.user size } r n rf).user =
      advance (intRegs r.user) (r.rip + Bits.ofNat 64 size) n := rfl

theorem fetchedByte {c : Context} {a : IntRegs} {m : Contents} {P : Post}
    {q pc next : U64} {bytes : List Byte}
    (enc : Encoding programImage pc next (.string byteStore) bytes)
    (code : programImage.Loaded c m) (rip : a.rip = pc)
    (dir : a.flags.df = false) (count : (a.gpr.get .rcx).toNat = n + 1)
    (al : Bits.zext 8 (a.gpr.get .rax) = 0#8) (rdi : a.gpr.get .rdi = q)
    (target : Cell c m q old)
    (k : P (advance a next n) (c.store m q 0#8)) : CopyStep c a m P := by
  have output := target.write
  rw [byteBytes] at output
  intro h cpu r fault s cmov prof o eq restarts
  subst a
  change r.rip = pc at rip
  subst pc
  change r.gpr.get .rdi = q at rdi
  subst q
  let work : Regs := { r with user := fetched r.user bytes.length }
  let x : InstrState := ⟨r, m, false⟩
  have access : Target s work x old :=
    ⟨target.low, output, al, dir, o.fetched _, o.user, restarts, prof⟩
  have clear : r.interruptShadow = .none := by
    change r.hidden.interruptShadow = _
    rw [o.hidden]
    rfl
  rw [o.system.cycle]
  refine WpEnv.Wp.cycle (s := s) (subset := fun _ _ _ => true) rfl rfl o rfl enc.low
    (code.code enc) (enc.decode cpu cmov) restarts ?_
  refine repeated access clear clear count ?_
  intro rf last
  refine ⟨o.user.noStep, rfl, ⟨{ o.user with }, o.system, o.hidden⟩, rfl, ?_, ?_⟩
  · by_cases done : n = 0
    · exact Or.inl (last done)
    · exact Or.inr (if_neg done)
  · change P (intRegs (result { r with user := fetched r.user bytes.length } r n rf).user)
      (c.space.store m (r.gpr.get .rdi).toNat [0#8])
    rw [effect, enc.after]
    rw [Context.store, byteBytes] at k
    exact k

end X86Verify.Repeat.Fill
