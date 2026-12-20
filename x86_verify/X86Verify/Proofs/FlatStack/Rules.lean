import X86Verify.Machine.Arithmetic
import X86Verify.Machine.Control

/-! Register-only Rattle rules for the depth updates and the pop return tag.
No continuation assumes a value for flags that these instructions leave undefined. -/
namespace X86Verify.FlatStack
open X86 X86.User X86.User.WpEnv X86.Insn Machine

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Machine.Image}
    {pc next : U64} {bytes : List Byte} {dst src : Gpr}

theorem unary32 {op : UnaryOp}
    (enc : Encoding image pc next (.arithmetic (.unary op .b32
      (.inPlace (.reg (.low dst))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨writeRegAt a.gpr dst (op.apply (readRegAt a.gpr .b32 dst)), next, f⟩ m) :
    Exec c Q a m := by
  refine Exec.effect enc code rip (fun b =>
    let x := readRegAt b.gpr .b32 dst
    { b with gpr := writeRegAt b.gpr dst (op.apply x), flags := op.flags x (op.apply x) b.flags })
    m (k _) ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem setcc {cond : Cond}
    (enc : Encoding image pc next (.bitOps (.setcc cond (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (Bits.ofBool 8 (cond.holds a.flags)), next, a.flags⟩ m) :
    Exec c Q a m := by
  refine Exec.effect enc code rip (fun b =>
    { b with gpr := writeRegAt b.gpr dst (Bits.ofBool 8 (cond.holds b.flags)) }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem or64 (enc : Encoding image pc next (alu .or .b64 dst src) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f, Exec c Q ⟨writeRegAt a.gpr dst
      (readRegAt a.gpr .b64 dst ||| readRegAt a.gpr .b64 src), next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f, R ⟨writeRegAt b.gpr dst
        (readRegAt b.gpr .b64 dst ||| readRegAt b.gpr .b64 src), b.rip, f⟩ x.mem) :
      s.Computes (alu .or .b64 dst src) b x R := by
    rintro r _ rfl
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, finish _⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _⟩⟩
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

end X86Verify.FlatStack
