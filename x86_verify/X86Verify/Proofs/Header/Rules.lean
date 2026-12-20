-- The flag lemmas below adapt Rattle X86Demo.Proofs.Instructions (Anthropic PBC, Apache-2.0).
import X86Verify.Machine.Arithmetic
import X86Verify.Machine.Control

/-! Arithmetic, low-byte and flag effects used by the header code. Undefined arithmetic
flags are allowed to vary, but the direction flag must reach MOVSB unchanged. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Rule
open X86 X86.User X86.User.WpEnv X86.Insn Machine

private theorem undefDF {s : WpEnv} {r : Regs} {x : InstrState} {u n operands flags Q}
    (k : ∀ f : Flags, f.df = r.flags.df → Q () { r with flags := f } x) :
    s.Runs (Sem.undefine u (n := n) operands flags) r x Q := by
  refine .bind ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
    generalize Flags.ofBits _ = own
    induction flags generalizing r with
    | nil => exact k _ rfl
    | cons flag _ ih =>
      cases flag <;> exact ih (r := { r with flags := _ }) k
  · show s.Runs (Sem.forM _ flags) r x Q
    induction flags generalizing r with
    | nil => exact k _ rfl
    | cons flag _ ih =>
      cases flag <;> exact ⟨trivial, fun _ _ => ih (r := { r with flags := _ }) k⟩

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post}
    {pc next : U64} {bytes : List Byte} {dst src base : Gpr} {image : Machine.Image}

theorem imul {factor : U64}
    (enc : Encoding image pc next
      (.arithmetic (.imulImm .b64 dst (.reg (.low src)) factor .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.df = a.flags.df →
      Exec c Q ⟨a.gpr.set dst (a.gpr.get src * factor), next, f⟩ m) :
    Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.df = b.flags.df →
        R ⟨b.gpr.set dst (b.gpr.get src * factor), b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.imulImm .b64 dst (.reg (.low src)) factor .set)) b x R := by
    rintro r _ rfl
    refine .bind (.done rfl ?_)
    refine .bind (.done rfl (.bind (.bind (.bind (.done rfl (undefDF ?_))))))
    intro f df
    rw [← low_product] at finish
    exact ⟨rfl, _, rfl, finish f df⟩
  refine .compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem shl {amount : Byte}
    (enc : Encoding image pc next (.shift (.shift .shl .b64
      (.inPlace (.reg (.low dst))) (.imm amount) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.df = a.flags.df →
      Exec c Q ⟨a.gpr.set dst (ShiftOp.shl.apply (a.gpr.get dst) (amount.field 0 6)), next, f⟩ m) :
    Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.df = b.flags.df → R ⟨b.gpr.set dst
        (ShiftOp.shl.apply (b.gpr.get dst) (amount.field 0 6)), b.rip, f⟩ x.mem) :
      s.Computes (.shift (.shift .shl .b64
        (.inPlace (.reg (.low dst))) (.imm amount) .set)) b x R := by
    rintro r _ rfl
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    refine .bind (.done (when_done rfl) (.bind (.done rfl (.when (fun _ => ?_)
      (fun _ => ⟨rfl, _, rfl, finish _ (by rfl)⟩)))))
    exact .bind (.done rfl (.bind (.done rfl (undefDF fun _ h => ⟨rfl, _, rfl, finish _ h⟩))))
  refine .compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem test {sz : Size}
    (enc : Encoding image pc next
      (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.df = a.flags.df →
      f.zf = (readRegAt a.gpr sz dst == 0#sz.bits) →
      Exec c Q ⟨a.gpr, next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.df = b.flags.df →
        f.zf = (readRegAt b.gpr sz dst == 0#sz.bits) →
        R ⟨b.gpr, b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) b x R := by
    rintro r _ rfl
    rw [← BitVec.and_self (x := readRegAt _ sz dst)] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, finish _ (by rfl) (by rfl)⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ (by rfl) (by rfl)⟩⟩
  refine .compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem zero32
    (enc : Encoding image pc next (alu .xor .b32 dst dst) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.df = a.flags.df → Exec c Q ⟨a.gpr.set dst 0#64, next, f⟩ m) :
    Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.df = b.flags.df → R ⟨b.gpr.set dst 0#64, b.rip, f⟩ x.mem) :
      s.Computes (alu .xor .b32 dst dst) b x R := by
    rintro r _ rfl
    let val := readRegAt r.gpr .b32 dst
    have zero : Bits.zext 64 (val ^^^ val) = 0#64 := by rw [BitVec.xor_self]; rfl
    rw [← zero] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, finish _ (by rfl)⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ (by rfl)⟩⟩
  refine .compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

theorem sete
    (enc : Encoding image pc next (.bitOps (.setcc .equal (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (Bits.ofBool 8 a.flags.zf), next, a.flags⟩ m) :
    Exec c Q a m := by
  refine .effect enc code rip
    (fun b => { b with gpr := writeRegAt b.gpr dst (Bits.ofBool 8 b.flags.zf) }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

end X86Verify.Header.Rule
