import X86Verify.Proofs.FlatStack.Rules
import X86Verify.Specs.FlatStack

/-! Values crossing the boundaries between Rust's natural-number model, the temporary
packed checked index, and the 32-bit and 64-bit x86 registers. -/
namespace X86Verify.FlatStack
open X86 X86.User X86.Insn Machine

theorem narrow (x : Word) : Bits.zext 32 (Bits.zext 64 x) = x := by
  simp [Bits.zext]

theorem lowByte (x : U64) (b : Byte) : Bits.zext 8 (regValue x b) = b := by
  change Bits.zext 8 (Bits.splice x 0 b) = b
  simp [Bits.splice, Bits.slice, Bits.zext, ← BitVec.xor_assoc]

theorem regSum (x y : Word) :
    Bits.zext 32 (Bits.zext 64 x + Bits.zext 64 y) = x + y := by
  unfold Bits.zext
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp

theorem scaleOne (r : Table Gpr U64) (x y : Gpr) :
    addr r x 0#64 (some ⟨y, .x1⟩) = r.get x + r.get y := by
  simp [addr, Scale.shift]

theorem scaleFour (r : Table Gpr U64) (x y : Gpr) :
    addr r x 0#64 (some ⟨y, .x4⟩) = r.get x + (r.get y <<< 2) := by
  simp [addr, Scale.shift]

theorem shr32 (x : U64) :
    (Direction.right.pick ShiftOp.shl .shr).apply x (Bits.field 0x20#8 0 6) = x >>> 32 := rfl

theorem poppedDepth (s : State) : s.popped.depth.toNat = s.depth.toNat - 1 := by
  have lt := s.depth.isLt
  unfold Bits.toNat
  simp only [State.popped, Bits.ofNat, Bits.toNat, BitVec.toNat_ofNat]
  omega

theorem poppedEmpty (s : State) (h : s.depth.toNat = 0) : s.popped = s := by
  have e : s.popped.depth = s.depth := BitVec.eq_of_toNat_eq (by
    change s.popped.depth.toNat = s.depth.toNat
    rw [poppedDepth, h])
  exact congrArg (fun d => { s with depth := d }) e

theorem poppedNonempty (s : State) (h : s.depth.toNat ≠ 0) :
    s.depth - 1#32 = s.popped.depth := by
  have le : 1#32 ≤ s.depth := BitVec.le_def.mpr (Nat.pos_of_ne_zero h)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le le]
  exact (poppedDepth s).symm

theorem pushedDepth (s : State) (t : Layout) (v : Word) (h : s.canPush t) :
    s.depth + 1#32 = (s.pushed t v).depth := by
  rw [State.pushed, if_pos h]
  rfl

/-- Both routines use the high dword for a checked index and the low byte for its tag.
The LEA computes depth + base and ADD computes carry from base + depth. -/
def packed (base depth : Word) : U64 :=
  if 2 ^ 32 ≤ base.toNat + depth.toNat then 0x1501#64
  else Bits.zext 64 (depth + base) <<< 32

theorem choosePop (x y : Word) (f : Flags) (carry : f.cf = decide (2 ^ 32 ≤ x.toNat + y.toNat))
    {r : Table Gpr U64} (err : r.get .rax = 0x1501#64)
    (sum : r.get .rcx = Bits.zext 64 (y + x) <<< 32) :
    (if Cond.below.holds f then readRegAt r .b64 .rax else readRegAt r .b64 .rcx) = packed x y := by
  rw [Cond.holds, carry, readRegAt, readRegAt, err, sum]
  simp only [decide_eq_true_eq]
  rfl

theorem choosePush (x y : Word) (f : Flags) (carry : f.cf = decide (2 ^ 32 ≤ x.toNat + y.toNat))
    {r : Table Gpr U64} (err : r.get .r8 = 0x1501#64)
    (sum : r.get .r9 = Bits.zext 64 (y + x) <<< 32) :
    (if Cond.aboveOrEqual.holds f then readRegAt r .b64 .r9 else readRegAt r .b64 .r8) =
      packed x y := by
  rw [Cond.holds, carry, readRegAt, readRegAt, err, sum, packed]
  by_cases h : 2 ^ 32 ≤ x.toNat + y.toNat
  · rw [decide_eq_true h, if_pos h]
    rfl
  · rw [decide_eq_false h, if_neg h]
    rfl

private theorem tagZero (x : U64) : Bits.zext 8 (x <<< 32) = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem popOverflow (x y : Word) (f : Flags) :
    Cond.equal.holds (compareFlags (Bits.zext 8 (packed x y)) 1#8 f) =
      decide (2 ^ 32 ≤ x.toNat + y.toNat) := by
  unfold packed
  split
  · rename_i h
    rw [decide_eq_true h]
    rfl
  · rename_i h
    rw [decide_eq_false h, tagZero]
    rfl

theorem pushFits (x y : Word) :
    (Bits.zext 8 (packed x y) == 0#8) = decide (x.toNat + y.toNat < 2 ^ 32) := by
  unfold packed
  split
  · rename_i h
    rw [decide_eq_false (Nat.not_lt.mpr h)]
    rfl
  · rename_i h
    rw [decide_eq_true (Nat.lt_of_not_ge h), tagZero]
    rfl

theorem unpack (x y : Word) (h : x.toNat + y.toNat < 2 ^ 32) :
    packed x y >>> 32 = Bits.ofNat 64 (x.toNat + y.toNat) := by
  rw [packed, if_neg (Nat.not_le.mpr h)]
  apply BitVec.eq_of_toNat_eq
  unfold Bits.toNat at *
  simp only [Bits.zext, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem indexNat (i : Nat) (lt : i < 2 ^ 32) : (Bits.ofNat 64 i).toNat = i := by
  rw [Bits.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem emptyFlag (x : Word) (f : Flags)
    (flag : f.zf = (Bits.zext 32 (Bits.zext 64 x) == 0#32)) :
    Cond.equal.holds f = decide (x.toNat = 0) := by
  rw [Cond.holds, flag, narrow]
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  rfl

theorem fullFlag (x y : Word) (f : Flags) :
    Cond.aboveOrEqual.holds (compareFlags (Bits.zext 32 (Bits.zext 64 x)) y f) =
      decide (y.toNat ≤ x.toNat) := by
  rw [narrow, Cond.holds, compareFlags, borrow_sub]
  apply Bool.eq_iff_iff.2
  simp

theorem pushOverflow (x y : Word) (f : Flags)
    (flag : f.zf = (Bits.zext 8 (packed x y) == 0#8)) :
    Cond.notEqual.holds f = decide (2 ^ 32 ≤ x.toNat + y.toNat) := by
  rw [Cond.holds, flag, pushFits]
  apply Bool.eq_iff_iff.2
  simp

theorem insideFlag (n : U64) (i : Nat) (small : i < 2 ^ 32) (f : Flags) :
    Cond.above.holds (compareFlags n (Bits.ofNat 64 i) f) = decide (i < n.toNat) := by
  rw [above_compare, indexNat _ small]

theorem outsideFlag (n : U64) (i : Nat) (small : i < 2 ^ 32) (f : Flags) :
    Cond.belowOrEqual.holds (compareFlags n (Bits.ofNat 64 i) f) = decide (n.toNat ≤ i) := by
  rw [belowOrEqual_compare, indexNat _ small]

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Machine.Image}
    {pc next : U64} {bytes : List Byte} {dst base idx : Gpr}

theorem unaryValue (v : Word) {op : UnaryOp}
    (enc : Encoding image pc next (.arithmetic (.unary op .b32
      (.inPlace (.reg (.low dst))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (value : op.apply (readRegAt a.gpr .b32 dst) = v)
    (k : ∀ f, Exec c Q ⟨writeRegAt a.gpr dst v, next, f⟩ m) : Exec c Q a m := by
  subst v
  exact unary32 enc code rip k

theorem leaSum (x y : Word)
    (enc : Encoding image pc next (.move (.lea .b32 dst
      (operand base 0#64 (some ⟨idx, .x1⟩)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (left : a.gpr.get base = Bits.zext 64 x) (right : a.gpr.get idx = Bits.zext 64 y)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (x + y), next, a.flags⟩ m) : Exec c Q a m := by
  refine .lea enc code rip ?_
  rw [scaleOne, left, right, regSum]
  exact k

/-- Only CF survives to CMOV as an observable flag. Naming the updated flags here
keeps all of the earlier register states out of the carry proof. -/
theorem addWords (x y : Word) {src : Gpr}
    (enc : Encoding image pc next (alu .add .b32 dst src) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (left : a.gpr.get dst = Bits.zext 64 x) (right : a.gpr.get src = Bits.zext 64 y)
    (k : ∀ f : Flags, f.cf = decide (2 ^ 32 ≤ x.toNat + y.toNat) →
      Exec c Q ⟨writeRegAt a.gpr dst (x + y), next, f⟩ m) : Exec c Q a m := by
  have l : readRegAt a.gpr .b32 dst = x := by rw [readRegAt, left]; exact narrow x
  have r : readRegAt a.gpr .b32 src = y := by rw [readRegAt, right]; exact narrow y
  refine .sum .add enc code rip ?_
  simp only [sumResult, SumOp.alu, SumOp.flags, AluOp.apply, l, r]
  exact k _ (carry_add x y a.flags)

theorem shrIndex (i : Nat)
    (enc : Encoding image pc next (.shift (.shift .shr .b64
      (.inPlace (.reg (.low dst))) (.imm 0x20#8) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (value : a.gpr.get dst >>> 32 = Bits.ofNat 64 i)
    (k : ∀ f, Exec c Q ⟨a.gpr.set dst (Bits.ofNat 64 i), next, f⟩ m) : Exec c Q a m := by
  refine .shift64 .right enc code rip ?_
  rw [shr32, value]
  exact k

theorem baseAddr {r : Table Gpr U64} {g : Gpr} {p : U64} (h : r.get g = p) :
    addr r g 0#64 = p := by rw [addr_base, h, BitVec.add_zero]

theorem elemAddr (t : Layout) (i : Nat) {r : Table Gpr U64} {base idx : Gpr}
    (p : r.get base = t.buf) (x : r.get idx = Bits.ofNat 64 i) :
    addr r base 0#64 (some ⟨idx, .x4⟩) = t.elem i := by
  rw [scaleFour, p, x]
  rfl

end X86Verify.FlatStack
