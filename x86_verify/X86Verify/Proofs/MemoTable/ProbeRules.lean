import X86Verify.Proofs.MemoTable.Scalar

/-! Instruction effects for the probe loops and their branches. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.User.WpEnv X86.Insn Machine

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Machine.Image}
    {pc next : U64} {bytes : List Byte} {base dst src : Gpr}
    {disp p : U64} {idx : Option Index} {sz : Size} {v : Bits sz.bits}

theorem cmpMemImm {imm : Bits sz.bits} (enc : Encoding image pc next
      (.arithmetic (.cmp sz (.mem (operand base disp idx) (.imm imm)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p v)
    (k : Exec c Q ⟨a.gpr, next, compareFlags v imm a.flags⟩ m) :
    Exec c Q a m := by
  refine Exec.effect enc code rip (fun b => { b with flags := compareFlags v imm b.flags }) m k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind ?_))
  exact readData o plain restart (eq ▸ atAddr) held.read held.within held.low ⟨rfl, rfl, rfl⟩

theorem testMemImm {imm : Bits sz.bits} (enc : Encoding image pc next
      (.arithmetic (.test sz (.mem (operand base disp idx)) (.imm imm))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p v)
    (k : ∀ f : Flags, f.zf = (v &&& imm == 0#sz.bits) →
      Exec c Q ⟨a.gpr, next, f⟩ m) : Exec c Q a m := by
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ plain restart r o eq
  have ge : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have ip : r.rip = next := congrArg IntRegs.rip eq
  rw [← ge, ← ip] at k
  refine .bind (.done rfl (.bind ?_))
  refine readData o plain restart (ge ▸ atAddr) held.read held.within held.low ?_
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl⟩⟩

theorem testSign
    (enc : Encoding image pc next
      (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.sf = Bits.msb (readRegAt a.gpr sz dst) →
      Exec c Q ⟨a.gpr, next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.sf = Bits.msb (readRegAt b.gpr sz dst) →
        R ⟨b.gpr, b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) b x R := by
    rintro r _ rfl
    rw [← BitVec.and_self (x := readRegAt _ sz dst)] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, finish _ rfl⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl⟩⟩
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem aluImm {op : AluOp}
    (enc : Encoding image pc next
      (.arithmetic (.alu op sz (.inPlace (.reg (.low dst) (.imm v))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = (op.apply (readRegAt a.gpr sz dst) v == 0#sz.bits) →
      Exec c Q ⟨writeRegAt a.gpr dst (op.apply (readRegAt a.gpr sz dst) v), next, f⟩ m) :
    Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = (op.apply (readRegAt b.gpr sz dst) v == 0#sz.bits) →
        R ⟨writeRegAt b.gpr dst (op.apply (readRegAt b.gpr sz dst) v), b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.alu op sz (.inPlace (.reg (.low dst) (.imm v))) .set)) b x R := by
    rintro r _ rfl
    cases op
    case add | sub => exact ⟨rfl, _, rfl, finish _ rfl⟩
    all_goals
      refine ⟨trivial, fun free _ => ?_⟩
      cases free
      · exact ⟨rfl, _, rfl, finish _ rfl⟩
      · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl⟩⟩
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem aluReg {op : AluOp}
    (enc : Encoding image pc next (alu op sz dst src) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf =
      (op.apply (readRegAt a.gpr sz dst) (readRegAt a.gpr sz src) == 0#sz.bits) →
      Exec c Q ⟨writeRegAt a.gpr dst (op.apply (readRegAt a.gpr sz dst)
        (readRegAt a.gpr sz src)), next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf =
        (op.apply (readRegAt b.gpr sz dst) (readRegAt b.gpr sz src) == 0#sz.bits) →
        R ⟨writeRegAt b.gpr dst (op.apply (readRegAt b.gpr sz dst)
          (readRegAt b.gpr sz src)), b.rip, f⟩ x.mem) :
      s.Computes (alu op sz dst src) b x R := by
    rintro r _ rfl
    cases op
    case add | sub => exact ⟨rfl, _, rfl, finish _ rfl⟩
    all_goals
      refine ⟨trivial, fun free _ => ?_⟩
      cases free
      · exact ⟨rfl, _, rfl, finish _ rfl⟩
      · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl⟩⟩
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem incReg
    (enc : Encoding image pc next
      (.arithmetic (.unary .inc .b64 (.inPlace (.reg (.low dst))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨a.gpr.set dst (a.gpr.get dst + 1#64), next, f⟩ m) :
    Exec c Q a m := by
  refine sets (dst := dst) (value := fun g => g.get dst + 1#64) ?_ enc code rip k
  rintro _ _ _ _ finish r _ rfl
  exact ⟨rfl, _, rfl, finish _⟩

theorem setcc {cond : Cond}
    (enc : Encoding image pc next (.bitOps (.setcc cond (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (Bits.ofBool 8 (cond.holds a.flags)), next, a.flags⟩ m) :
    Exec c Q a m := by
  refine Exec.effect enc code rip (fun b =>
    { b with gpr := writeRegAt b.gpr dst (Bits.ofBool 8 (cond.holds b.flags)) }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem sbbZero
    (enc : Encoding image pc next (.arithmetic (.withCarry .sbb .b64
      (.inPlace (.reg (.low dst) (.imm 0#64))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨a.gpr.set dst (a.gpr.get dst - 0#64 - Bits.ofBool 64 a.flags.cf),
      next, f⟩ m) : Exec c Q a m := by
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _ r _ eq
  have ge : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have ip : r.rip = next := congrArg IntRegs.rip eq
  have flags : r.flags = a.flags := congrArg IntRegs.flags eq
  rw [← ge, ← ip, ← flags] at k
  exact ⟨rfl, _, rfl, k _⟩

theorem shift32 (direction : Direction) {amount : Byte}
    (enc : Encoding image pc next (.shift (.shift (direction.pick .shl .shr) .b32
      (.inPlace (.reg (.low dst))) (.imm amount) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨writeRegAt a.gpr dst ((direction.pick ShiftOp.shl .shr).apply
      (readRegAt a.gpr .b32 dst) (amount.field 0 5)), next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f, R ⟨writeRegAt b.gpr dst ((direction.pick ShiftOp.shl .shr).apply
        (readRegAt b.gpr .b32 dst) (amount.field 0 5)), b.rip, f⟩ x.mem) :
      s.Computes (.shift (.shift (direction.pick .shl .shr) .b32
        (.inPlace (.reg (.low dst))) (.imm amount) .set)) b x R := by
    rintro r _ rfl
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    refine .bind (.done (when_done rfl) (.bind (.done rfl (.when (fun _ => ?_)
      (fun _ => ⟨rfl, _, rfl, finish _⟩)))))
    cases direction <;>
      exact .bind (.done rfl (.bind (.done rfl (.undefine fun _ => ⟨rfl, _, rfl, finish _⟩))))
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem compareEq {n : Nat} (x y : Bits n) (f : Flags) :
    Cond.equal.holds (compareFlags x y f) = decide (x = y) := by
  apply Bool.eq_iff_iff.2
  rw [Cond.holds, compareFlags, zero_sub, decide_eq_true_eq, decide_eq_true_eq,
    Bits.toNat, Bits.toNat, BitVec.toNat_inj]

theorem compareNe {n : Nat} (x y : Bits n) (f : Flags) :
    Cond.notEqual.holds (compareFlags x y f) = decide (x ≠ y) := by
  change (!Cond.equal.holds (compareFlags x y f)) = _
  simp only [compareEq, decide_not]

end X86Verify.MemoTable
