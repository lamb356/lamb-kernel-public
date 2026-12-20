import X86Verify.Proofs.Header.Zen.Dispatch

/-! Progress may be saved between batches of the same fetch. Saved registers
point back to the REP, keeping the initial RF. Suspensions may set RF instead. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User X86.User.WpEnv X86.Insn StringCopy

def count (a : IntRegs) := (a.gpr.get .rcx).toNat

def after (a : IntRegs) (k : Nat) (pc : U64) : IntRegs :=
  ⟨(pointers a.gpr k).set .rcx (Bits.ofNat 64 (count a - k)), pc, a.flags⟩

def pack (start : Regs) (a : IntRegs) (rf : Bool) :=
  withIntRegs { start with systemFlags.rf := rf } a

def working (start : Regs) (a : IntRegs) (next : U64) :=
  pack start { a with rip := next } false

theorem left (a : IntRegs) (k : Nat) (pc : U64) : count (after a k pc) = count a - k := by
  have bound : count a < 2 ^ 64 := (a.gpr.get .rcx).isLt
  change (BitVec.ofNat 64 (count a - k)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem packed {h : UserConfig} {start : Regs} (o : Ordinary h start) (a : IntRegs) (rf : Bool) :
    Ordinary h (pack start a rf) := ⟨{o.user with}, o.system, o.hidden⟩

variable {s : WpEnv} {r : Regs} {x : InstrState} {a b : IntRegs} {next : U64}
  {Q : Unit → Regs → InstrState → Prop}

private theorem clear (o : Ordinary s.config s.env.start) :
    s.env.start.interruptShadow = .none := by
  change s.env.start.hidden.interruptShadow = _
  rw [o.hidden]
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

theorem suspended {before : Flags} (o : Ordinary s.config s.env.start) (atPc : a.rip = s.env.start.rip)
    (k : ∀ rf, Q () (pack s.env.start a rf) x) :
    s.Runs (byteMove.suspend before) (working s.env.start a next) x Q := by
  refine suspend (clear o) (clear o) ?_
  intro rf
  change Q () (pack s.env.start { a with rip := s.env.start.rip } rf) x
  rw [← atPc]
  exact k rf

private theorem same : ∀ z, RestoreKept z z
  | none => trivial
  | some _ => .inr ⟨_, rfl, fun _ => id⟩

theorem commit (o : Ordinary s.config s.env.start) (atPc : a.rip = s.env.start.rip)
    (prior : b.rip = s.env.start.rip) (saved : x.saved = withIntRegs s.env.start b)
    (k : Q () (working s.env.start a next) {x with saved := withIntRegs s.env.start a}) :
    s.Runs Sem.commitProgress (working s.env.start a next) x Q := by
  have shadow : Sem.unfinishedShadow s.env (working s.env.start a next) =
      .ret (.none, working s.env.start a next) := by
    change (if (s.env.start.interruptShadow == InterruptShadow.none) then
      pure InterruptShadow.none else Sem.anyOf .none [s.env.start.interruptShadow]) s.env
        (working s.env.start a next) = _
    rw [clear o]
    rfl
  let changeSaved (old : Regs) : Regs :=
    { working s.env.start a next with
      rip := old.rip, interruptShadow := .none, systemFlags.rf := old.systemFlags.rf }
  have changed : changeSaved x.saved = withIntRegs s.env.start a := by
    rw [saved]
    change { withIntRegs s.env.start a with rip := b.rip, interruptShadow := .none } = _
    rw [prior, ← atPc, ← clear o]
    rfl
  refine Runs.bind (.done rfl (.bind (.done shadow ?_)))
  change PrivilegedUnchanged x.saved (changeSaved x.saved) ∧
    Q () (working s.env.start a next) {x with saved := changeSaved x.saved}
  rw [changed]
  refine ⟨?_, k⟩
  rw [saved]
  exact ⟨rfl, ⟨o.hidden, same _⟩, ⟨rfl, rfl, o.user.data⟩, ⟨rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩⟩

end X86Verify.Header.Zen
