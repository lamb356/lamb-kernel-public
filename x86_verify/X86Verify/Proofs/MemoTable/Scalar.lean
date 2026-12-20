import X86Verify.Machine.Arithmetic
import X86Verify.Machine.Control

/-! Scalar rules needed for hashing and table probes. IMUL may leave flags undefined.
The logic rules retain the zero flag at branches and quantify over all other flags. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.User.WpEnv X86.Insn Machine

set_option pp.maxSteps 160
set_option pp.deepTerms false

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Machine.Image}
    {pc next : U64} {bytes : List Byte} {base dst src : Gpr}
    {disp p : U64} {idx : Option Index} {sz : Size} {v : Bits sz.bits}

theorem sets {i : Instr} {value : Table Gpr U64 → U64}
    (rule : Sets i dst value) (enc : Encoding image pc next i bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨a.gpr.set dst (value a.gpr), next, f⟩ m) : Exec c Q a m := by
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule _ _ _ _ k

/-- The low half of a signed product is ordinary multiplication modulo the width. -/
private theorem lowProduct_eq {n : Nat} (x y : Bits n) :
    Bits.slice (Sign.product .signed x y) 0 n = x * y := by
  simp only [Bits.slice, Sign.product, Sign.extend, Bits.sext, Bits.zext, BitVec.ushiftRight_zero]
  rw [BitVec.setWidth_mul _ _ (by omega)]
  congr 1 <;> (ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega)

theorem imulImm {size : Size16Up} {factor : Bits size.bits}
    (enc : Encoding image pc next
      (.arithmetic (.imulImm size dst (.reg (.low src)) factor .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨writeRegAt a.gpr dst (readRegAt a.gpr size.size src * factor),
      next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f, R ⟨writeRegAt b.gpr dst (readRegAt b.gpr size.size src * factor),
        b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.imulImm size dst (.reg (.low src)) factor .set)) b x R := by
    rintro r _ rfl
    rw [← lowProduct_eq] at finish
    refine .bind (.done rfl ?_)
    refine .bind (.done rfl (.bind (.bind (.bind (.done rfl (.undefine fun _ => ?_))))))
    exact ⟨rfl, _, rfl, finish _⟩
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem andLoad
    (enc : Encoding image pc next (.arithmetic (.alu .and sz
      (.inPlace (.reg (.low dst) (.mem (operand base disp idx)))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p v)
    (k : ∀ f, Exec c Q ⟨writeRegAt a.gpr dst (readRegAt a.gpr sz dst &&& v), next, f⟩ m) :
    Exec c Q a m := by
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ plain restart r o eq
  have ge : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have ip : r.rip = next := congrArg IntRegs.rip eq
  refine .bind (.done rfl (.bind ?_))
  refine readData o plain restart (ge ▸ atAddr) held.read held.within held.low ?_
  rw [← ge, ← ip] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _⟩⟩

end X86Verify.MemoTable
