import X86Verify.Machine.Scalar

/-! Arithmetic instructions used by the scalar Rust routines. Carry, borrow and equality
are kept exactly. For shifts we forget the flags, since Rattle leaves some undefined. -/
namespace X86Verify.Machine
open X86 X86.User X86.User.WpEnv X86.Insn

/-- ADD and SUB update all arithmetic flags deterministically. -/
inductive SumOp | add | sub

def SumOp.alu : SumOp → AluOp
  | .add => .add
  | .sub => .sub

def SumOp.flags {n : Nat} (x y : Bits n) (f : Flags) : SumOp → Flags
  | .add => addFlags x y (x + y) f
  | .sub => subFlags x y (x - y) f

def sumResult (op : SumOp) (sz : Size) (g : Gpr) (a : IntRegs) (v : Bits sz.bits) : IntRegs :=
  let x := readRegAt a.gpr sz g
  { a with gpr := writeRegAt a.gpr g (op.alu.apply x v), flags := op.flags x v a.flags }

def selectReg (cond : Cond) (size : Size16Up) (dst src : Gpr) (a : IntRegs) : Table Gpr U64 :=
  writeRegAt a.gpr dst (if cond.holds a.flags then readRegAt a.gpr size.size src
    else readRegAt a.gpr size.size dst)

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Image}
    {pc next : U64} {bytes : List Byte} {base dst src : Gpr}
    {disp p : U64} {idx : Option Index} {sz : Size} {v : Bits sz.bits}

namespace Exec

theorem sum (op : SumOp) (enc : Encoding image pc next (alu op.alu sz dst src) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q (sumResult op sz dst { a with rip := next } (readRegAt a.gpr sz src)) m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b => sumResult op sz dst b (readRegAt b.gpr sz src)) m k ?_
  cases op <;> exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem sumImm (op : SumOp)
    (enc : Encoding image pc next
      (.arithmetic (.alu op.alu sz (.inPlace (.reg (.low dst) (.imm v))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q (sumResult op sz dst { a with rip := next } v) m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b => sumResult op sz dst b v) m k ?_
  cases op <;> exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem sumLoad (op : SumOp)
    (enc : Encoding image pc next (.arithmetic (.alu op.alu sz
      (.inPlace (.reg (.low dst) (.mem (operand base disp idx)))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p v)
    (k : Exec c Q (sumResult op sz dst { a with rip := next } v) m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b => sumResult op sz dst b v) m k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind ?_))
  cases op <;>
    exact readData o plain restart (eq ▸ atAddr) held.read held.within held.low ⟨rfl, rfl, rfl⟩

theorem cmov {cond : Cond} {size : Size16Up}
    (enc : Encoding image pc next
      (.move (.cmovcc cond size (.inPlace dst) (.reg (.low src)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨selectReg cond size dst src a, next, a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b => { b with gpr := selectReg cond size dst src b }) m k ?_
  intro _ _ _ _ _ _ _ r _ _
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  simp only [selectReg, intRegs]
  by_cases take : cond.holds r.flags = true
  · simp only [if_pos take]
    refine ⟨rfl, ?_, rfl⟩
    change _ = withIntRegs r ⟨writeRegAt r.gpr dst (if cond.holds r.flags then
      readRegAt r.gpr size.size src else readRegAt r.gpr size.size dst), r.rip, r.flags⟩
    rw [if_pos take]
    rfl
  · simp only [if_neg take]
    refine .bind ⟨trivial, fun skip _ => ?_⟩
    cases skip <;> refine ⟨rfl, ?_, rfl⟩
    all_goals
      change _ = withIntRegs r ⟨writeRegAt r.gpr dst (if cond.holds r.flags then
        readRegAt r.gpr size.size src else readRegAt r.gpr size.size dst), r.rip, r.flags⟩
      rw [if_neg take]
      rfl

theorem xorSelf32
    (enc : Encoding image pc next (alu .xor .b32 dst dst) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨a.gpr.set dst 0#64, next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f, R ⟨b.gpr.set dst 0#64, b.rip, f⟩ x.mem) :
      s.Computes (alu .xor .b32 dst dst) b x R := by
    rintro r _ rfl
    let val := readRegAt r.gpr .b32 dst
    have zero : Bits.zext 64 (val ^^^ val) = 0#64 := by rw [BitVec.xor_self]; rfl
    rw [← zero] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, finish _⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _⟩⟩
  refine compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem testSelf
    (enc : Encoding image pc next
      (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = (readRegAt a.gpr sz dst == 0#sz.bits) →
      Exec c Q ⟨a.gpr, next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = (readRegAt b.gpr sz dst == 0#sz.bits) →
        R ⟨b.gpr, b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) b x R := by
    rintro r _ rfl
    rw [← BitVec.and_self (x := readRegAt _ sz dst)] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, finish _ rfl⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl⟩⟩
  refine compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem shift64 (direction : Direction) {amount : Byte}
    (enc : Encoding image pc next (.shift (.shift (direction.pick .shl .shr) .b64
      (.inPlace (.reg (.low dst))) (.imm amount) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨a.gpr.set dst ((direction.pick ShiftOp.shl .shr).apply
      (a.gpr.get dst) (amount.field 0 6)), next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f, R ⟨b.gpr.set dst ((direction.pick ShiftOp.shl .shr).apply
        (b.gpr.get dst) (amount.field 0 6)), b.rip, f⟩ x.mem) :
      s.Computes (.shift (.shift (direction.pick .shl .shr) .b64
        (.inPlace (.reg (.low dst))) (.imm amount) .set)) b x R := by
    rintro r _ rfl
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    refine .bind (.done (when_done rfl) (.bind (.done rfl (.when (fun _ => ?_)
      (fun _ => ⟨rfl, _, rfl, finish _⟩)))))
    cases direction <;>
      exact .bind (.done rfl (.bind (.done rfl (.undefine fun _ => ⟨rfl, _, rfl, finish _⟩))))
  refine compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k


/-- State the selected value explicitly to avoid carrying the test and the old
register values through subsequent instructions. -/
theorem cmovValue {cond : Cond} {size : Size16Up} (value : Bits size.bits)
    (enc : Encoding image pc next
      (.move (.cmovcc cond size (.inPlace dst) (.reg (.low src)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (selected : (if cond.holds a.flags then readRegAt a.gpr size.size src
      else readRegAt a.gpr size.size dst) = value)
    (k : Exec c Q ⟨writeRegAt a.gpr dst value, next, a.flags⟩ m) :
    Exec c Q a m := by
  refine cmov enc code rip ?_
  unfold selectReg
  rwa [selected]

end Exec
end X86Verify.Machine
