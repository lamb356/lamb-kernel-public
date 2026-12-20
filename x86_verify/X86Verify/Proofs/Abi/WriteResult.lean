import X86Verify.Proofs.Abi.ReadResult

/-! The ABI writes exactly eight little-endian words in a disjoint output buffer.
After writing a field the proof retains every earlier field and all six saves. -/
namespace X86Verify.Abi
open X86 X86.User Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c : Context} {x : Call} {a b : IntRegs} {m n : Contents} {r : Answer}
    {i j : Nat} {pc next : U64} {bytes : List Byte}

theorem Buffers.fieldNat (h : Buffers c m x) (small : i < 8) :
    (x.field i).toNat = x.out.toNat + 4 * i := by
  have low := h.low
  unfold Call.field Bits.toNat Bits.ofNat at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]

theorem Buffers.fieldApart (h : Buffers c m x) (small : i < 8) (less : j < i) :
    Separate (x.field j) 32 (x.field i) 32 := by
  unfold Separate
  rw [h.fieldNat small, h.fieldNat (Nat.lt_trans less small)]
  omega

structure Packed (c : Context) (x : Call) (r : Answer) (a : IntRegs) (m : Contents)
    (count : Nat) (n : Contents) : Prop extends Live c x a m n where
  output : ∀ j, j < count → Read c n (x.field j) (r.field x j)

theorem Packed.put (h : Packed c x r a m i n) (valid : x.valid) (storage : Buffers c m x)
    (small : i < 8) :
    Packed c x r a m (i+1) (c.store n (x.field i) (r.field x i)) := by
  obtain ⟨_, prior⟩ := storage.output _ small
  obtain ⟨_, cell⟩ := prior.refresh n
  have write : Outside c n (c.store n (x.field i) (r.field x i)) x.inOutput := by
    refine .store fun j lt => ?_
    rw [Call.inOutput, Region, storage.fieldNat small]
    omega
  refine ⟨h.toLive.afterWrite valid storage (cell.loaded h.code _) write, ?_⟩
  intro j lt
  by_cases equal : j = i
  · subst j
    exact (cell.put _).toRead
  · exact (h.output j (by omega)).keep (storage.fieldApart small (by omega))

/-- Registers are unchanged by the first seven stores. Preserve this fact
uniformly, so that the state of the memory need not be expanded in later steps. -/
structure Writing (c : Context) (x : Call) (r : Answer) (a : IntRegs) (m : Contents)
    (count : Nat) (pc : U64) (b : IntRegs) (n : Contents) : Prop where
  packed : Packed c x r a m count n
  rip : b.rip = pc
  rsp : b.gpr.get .rsp = slot x.sp 29
  rbx : b.gpr.get .rbx = x.out
  al : Bits.zext 8 (b.gpr.get .rax) = r.tag
  regs : ∀ i, i < 8 → readRegAt b.gpr .b32 (outputReg i) = r.field x i

theorem fieldStep (valid : x.valid) (storage : Buffers c m x) (small : i < 8)
    (enc : Encoding programImage pc next
      (.move (.mov .b32 (.mem (operand .rbx (Bits.ofNat 64 (4 * i))) (.reg (.low (outputReg i))))))
      bytes) :
    Triple c (Writing c x r a m i pc) (Writing c x r a m (i+1) next) := by
  intro b n h
  obtain ⟨_, prior⟩ := storage.output i small
  obtain ⟨_, cell⟩ := prior.refresh n
  have dest : addr b.gpr .rbx (Bits.ofNat 64 (4 * i)) = x.field i := by
    rw [addr_base, h.rbx]
    rfl
  refine .store enc h.packed.code h.rip dest cell (h.regs i small) ?_
  exact .done ⟨h.packed.put valid storage small, rfl, h.rsp, h.rbx, h.al, h.regs⟩

theorem writeSeven (valid : x.valid) (storage : Buffers c m x) :
    Triple c (Loaded c x r a m) (Writing c x r a m 7 0x40d6a6#64) := by
  intro b n h
  have start : Writing c x r a m 0 0x40d68f#64 b n :=
    ⟨⟨h.live, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩, h.rip, h.rsp, h.rbx, h.al, h.regs⟩
  have first := fieldStep valid storage (i := 0) (by decide) i40d68f b n start
  refine first.bind ?_
  exact (fieldStep valid storage (i := 1) (by decide) i40d691).seq
    ((fieldStep valid storage (i := 2) (by decide) i40d694).seq
    ((fieldStep valid storage (i := 3) (by decide) i40d697).seq
    ((fieldStep valid storage (i := 4) (by decide) i40d69a).seq
    ((fieldStep valid storage (i := 5) (by decide) i40d69e).seq
     (fieldStep valid storage (i := 6) (by decide) i40d6a2)))))

end X86Verify.Abi
