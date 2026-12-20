import X86Verify.Proofs.Layout.Checks
import X86Verify.Machine.Arithmetic
import X86Verify.Machine.Control

/-! Additional scalar rules for the layout guards. The condition flags consumed by the
following instruction and the direction flag are retained for every allowed processor choice. -/
namespace X86Verify.Layout.Rules
open X86 X86.User X86.User.WpEnv X86.Insn Machine

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Machine.Image}
    {pc next : U64} {bytes : List Byte} {dst src : Gpr} {sz : Size}

theorem setcc {cond : Cond}
    (enc : Encoding image pc next (.bitOps (.setcc cond (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (Bits.ofBool 8 (cond.holds a.flags)), next, a.flags⟩ m) :
    Exec c Q a m := by
  refine Exec.effect enc code rip
    (fun b => { b with gpr := writeRegAt b.gpr dst (Bits.ofBool 8 (cond.holds b.flags)) }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

/-- Give the continuation the actual arithmetic flags and the original DF. -/
private theorem keepDF {f : Flags} {df : Bool} {r : Table Gpr U64}
    (same : f.df = df)
    (k : Exec c Q ⟨r, next, { f with df := df }⟩ m) : Exec c Q ⟨r, next, f⟩ m := by
  rw [← same] at k
  exact k

theorem test64 (enc : Encoding image pc next (X86.User.testSelf dst) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = (a.gpr.get dst == 0#64) → f.sf = Bits.msb (a.gpr.get dst) →
      Exec c Q ⟨a.gpr, next, { f with df := a.flags.df }⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = (b.gpr.get dst == 0#64) → f.sf = Bits.msb (b.gpr.get dst) →
        f.df = b.flags.df → R ⟨b.gpr, b.rip, f⟩ x.mem) :
      s.Computes (X86.User.testSelf dst) b x R := by
    rintro r _ rfl
    rw [← BitVec.and_self (x := Table.get _ dst)] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, finish _ rfl rfl ?_⟩
      rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl rfl ?_⟩⟩
      rfl
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule fun f z sign df => keepDF df (k f z sign)

theorem testByte
    (enc : Encoding image pc next
      (.arithmetic (.test .b8 (.reg (.low dst)) (.reg (.low src)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = ((Bits.zext 8 (a.gpr.get dst) &&& Bits.zext 8 (a.gpr.get src)) == 0#8) →
      Exec c Q ⟨a.gpr, next, { f with df := a.flags.df }⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = ((Bits.zext 8 (b.gpr.get dst) &&& Bits.zext 8 (b.gpr.get src)) == 0#8) →
        f.df = b.flags.df → R ⟨b.gpr, b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.test .b8 (.reg (.low dst)) (.reg (.low src)))) b x R := by
    rintro r _ rfl
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, finish _ rfl ?_⟩
      rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl ?_⟩⟩
      rfl
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule fun f z df => keepDF df (k f z)

theorem testMask {mask : Byte}
    (enc : Encoding image pc next
      (.arithmetic (.test .b8 (.reg (.low dst)) (.imm mask))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = ((Bits.zext 8 (a.gpr.get dst) &&& mask) == 0#8) →
      Exec c Q ⟨a.gpr, next, { f with df := a.flags.df }⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = ((Bits.zext 8 (b.gpr.get dst) &&& mask) == 0#8) →
        f.df = b.flags.df → R ⟨b.gpr, b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.test .b8 (.reg (.low dst)) (.imm mask))) b x R := by
    rintro r _ rfl
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, finish _ rfl ?_⟩
      rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl ?_⟩⟩
      rfl
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule fun f z df => keepDF df (k f z)

theorem orReg (enc : Encoding image pc next (alu .or sz dst src) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = ((readRegAt a.gpr sz dst ||| readRegAt a.gpr sz src) == 0#sz.bits) →
      Exec c Q ⟨writeRegAt a.gpr dst (readRegAt a.gpr sz dst ||| readRegAt a.gpr sz src),
        next, { f with df := a.flags.df }⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = ((readRegAt b.gpr sz dst ||| readRegAt b.gpr sz src) == 0#sz.bits) →
        f.df = b.flags.df → R ⟨writeRegAt b.gpr dst (readRegAt b.gpr sz dst ||| readRegAt b.gpr sz src),
          b.rip, f⟩ x.mem) :
      s.Computes (alu .or sz dst src) b x R := by
    rintro r _ rfl
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, finish _ rfl ?_⟩
      rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl ?_⟩⟩
      rfl
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule fun f z df => keepDF df (k f z)

/-- XOR EAX,EAX clears the full register but does not clear DF. -/
theorem clear32 (enc : Encoding image pc next (alu .xor .b32 dst dst) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, Exec c Q ⟨a.gpr.set dst 0#64, next, { f with df := a.flags.df }⟩ m) :
    Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.df = b.flags.df → R ⟨b.gpr.set dst 0#64, b.rip, f⟩ x.mem) :
      s.Computes (alu .xor .b32 dst dst) b x R := by
    rintro r _ rfl
    let v := readRegAt r.gpr .b32 dst
    have zero : Bits.zext 64 (v ^^^ v) = 0#64 := by rw [BitVec.xor_self]; rfl
    rw [← zero] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, finish _ ?_⟩
      rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ ?_⟩⟩
      rfl
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule fun f df => keepDF df (k f)

/-- SHR by 61 tests the top three bits. SHL by 2 converts words to bytes. The two
counts leave AF and OF undefined. Neither choice changes ZF or DF. -/
theorem sizeShift (dir : Direction)
    (enc : Encoding image pc next (.shift (.shift (dir.pick .shl .shr) .b64
      (.inPlace (.reg (.low dst))) (.imm (dir.pick 2#8 61#8)) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = (dir.pick (a.gpr.get dst <<< 2) (a.gpr.get dst >>> 61) == 0#64) →
      Exec c Q ⟨a.gpr.set dst (dir.pick (a.gpr.get dst <<< 2) (a.gpr.get dst >>> 61)),
        next, { f with df := a.flags.df }⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = (dir.pick (b.gpr.get dst <<< 2) (b.gpr.get dst >>> 61) == 0#64) →
        f.df = b.flags.df →
        R ⟨b.gpr.set dst (dir.pick (b.gpr.get dst <<< 2) (b.gpr.get dst >>> 61)), b.rip, f⟩ x.mem) :
      s.Computes (.shift (.shift (dir.pick .shl .shr) .b64
        (.inPlace (.reg (.low dst))) (.imm (dir.pick 2#8 61#8)) .set)) b x R := by
    rintro r _ rfl
    cases dir
    all_goals
      refine .bind (.done rfl (.bind (.done rfl ?_)))
      refine .bind (.done (when_done rfl) (.bind (.done rfl ?_)))
      refine .bind (.done rfl (.bind (.done rfl ?_)))
      refine ⟨trivial, fun free _ => ?_⟩
      cases free
      · refine ⟨rfl, _, rfl, finish _ rfl ?_⟩
        rfl
      · refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ rfl ?_⟩⟩⟩
        rfl
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule fun f z df => keepDF df (k f z)

/-- SETcc with the predicate resolved from earlier flag facts. -/
theorem setBool (value : Bool) {cond : Cond}
    (enc : Encoding image pc next (.bitOps (.setcc cond (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (holds : cond.holds a.flags = value)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (Bits.ofBool 8 value), next, a.flags⟩ m) :
    Exec c Q a m := by
  subst value
  exact setcc enc code rip k

/-- Byte OR on booleans produced by SETcc. -/
theorem orBool (p q : Bool) (enc : Encoding image pc next (alu .or .b8 dst src) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (left : Bits.zext 8 (a.gpr.get dst) = Bits.ofBool 8 p)
    (right : Bits.zext 8 (a.gpr.get src) = Bits.ofBool 8 q)
    (k : ∀ f : Flags, f.zf = !(p || q) →
      Exec c Q ⟨writeRegAt a.gpr dst (Bits.ofBool 8 (p || q)), next, { f with df := a.flags.df }⟩ m) :
    Exec c Q a m := by
  refine orReg enc code rip ?_
  simpa only [readRegAt, Size.bits, left, right, Checks.boolOr, Checks.boolZero] using k

/-- Byte TEST on booleans produced by SETcc. -/
theorem andBool (p q : Bool) (enc : Encoding image pc next
      (.arithmetic (.test .b8 (.reg (.low dst)) (.reg (.low src)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (left : Bits.zext 8 (a.gpr.get dst) = Bits.ofBool 8 p)
    (right : Bits.zext 8 (a.gpr.get src) = Bits.ofBool 8 q)
    (k : ∀ f : Flags, f.zf = !(p && q) → Exec c Q ⟨a.gpr, next, { f with df := a.flags.df }⟩ m) :
    Exec c Q a m := by
  refine testByte enc code rip ?_
  simpa only [left, right, Checks.boolAnd, Checks.boolZero] using k

/-- Use a named 64-bit sum and expose just its carry to the overflow check. -/
theorem add64 (x y : U64) (enc : Encoding image pc next (alu .add .b64 dst src) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (left : a.gpr.get dst = x) (right : a.gpr.get src = y)
    (k : ∀ f : Flags, f.cf = decide (2 ^ 64 ≤ x.toNat + y.toNat) →
      Exec c Q ⟨a.gpr.set dst (x + y), next, { f with df := a.flags.df }⟩ m) : Exec c Q a m := by
  subst x y
  refine Exec.sum .add enc code rip ?_
  exact k (addFlags (a.gpr.get dst) (a.gpr.get src) (a.gpr.get dst + a.gpr.get src) a.flags)
    (carry_add _ _ _)

/-- Resolve SETA or SETBE immediately after its unsigned 64-bit comparison. -/
theorem cmpSet {middle x y : U64} {d : Gpr} {cond : Cond} {value : Bool} {bytes' : List Byte}
    (cmp : Encoding image pc middle
      (.arithmetic (.cmp .b64 (.reg (.low dst) (.reg (.low src))))) bytes)
    (set : Encoding image middle next (.bitOps (.setcc cond (.reg (.low d)))) bytes')
    (code : image.Loaded c m) (rip : a.rip = pc)
    (left : a.gpr.get dst = x) (right : a.gpr.get src = y)
    (holds : ∀ f, cond.holds (compareFlags x y f) = value)
    (k : ∀ f : Flags, Exec c Q ⟨writeRegAt a.gpr d (Bits.ofBool 8 value), next,
      { f with df := a.flags.df }⟩ m) :
    Exec c Q a m := by
  subst x y
  refine Exec.cmp cmp code rip ?_
  exact setBool value set code rfl (holds a.flags)
    (k (compareFlags (a.gpr.get dst) (a.gpr.get src) a.flags))

theorem lea64 {base : Gpr} {disp x : U64}
    (enc : Encoding image pc next (.move (.lea .b64 dst (operand base disp))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (source : a.gpr.get base = x)
    (k : Exec c Q ⟨a.gpr.set dst (x + disp), next, a.flags⟩ m) : Exec c Q a m := by
  refine Exec.lea enc code rip ?_
  rw [addr_base, source]
  exact k

end X86Verify.Layout.Rules
