import X86Verify.Proofs.Front.Code
import X86Verify.Proofs.Front.Frame
import X86Verify.Machine.Control
import X86Verify.Machine.Arithmetic

/-! From the Rust entry point through the unsigned memo check. The CMOV
saturates arena length at UInt32::MAX, preserving an exact public budget. -/
namespace X86Verify.Front
open X86 X86.User X86.Insn Machine Code

set_option pp.maxSteps 300
set_option pp.deepTerms false
set_option maxRecDepth 4096

variable {c : Context} {x : Abi.Call} {a b : IntRegs} {m n : Contents} {k : Nat}
    {pc next : U64} {bytes : List Byte}

structure Saving (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (k : Nat) (pc : U64) (b : IntRegs) (n : Contents) : Prop where
  frame : Frame c x a m k n
  rip : b.rip = pc
  rsp : b.gpr.get .rsp = slot x.sp (32+k)
  kept : ∀ g : Gpr, g ≠ .rsp → b.gpr.get g = a.gpr.get g
  df : b.flags.df = false

private theorem spill (deep : 70 ≤ x.depth) (small : k < 6)
    (enc : Encoding programImage pc next (.stack (.push .b64 (.reg (.low (saved (k+1)))))) bytes) :
    Triple c (Saving c x a m k pc) (Saving c x a m (k+1) next) := by
  intro b n h
  have fit : 32+(k+1) ≤ 32+x.depth := by omega
  obtain ⟨_, held⟩ := h.frame.stack.cells (32+(k+1)) (by omega) fit
  have reg : saved (k+1) ≠ .rsp := by unfold saved; split <;> decide
  refine .push enc h.frame.code h.rip (h.rsp.trans (slot_next x.sp (32+k)).symm) held ?_
  rw [h.kept _ reg]
  refine .done ⟨h.frame.push (by omega), rfl, rfl, ?_, h.df⟩
  intro g ne
  simp [Table.get_set, ne, h.kept _ ne]

theorem saveAll (pre : Abi.CorePre c x a m) : Exec c (Saving c x a m 6 0x40e546#64) a m := by
  have start : Saving c x a m 0 0x40e53c#64 a m :=
    ⟨⟨pre.code, pre.stack, fun _ _ _ => by omega, .refl, pre.ra, pre.ptr, pre.count⟩,
      pre.rip, pre.rsp, fun _ _ => rfl, pre.forward⟩
  have deep := pre.buffers.parserRoom
  exact ((spill (k := 0) deep (by decide) i40e53c).seq
    ((spill (k := 1) deep (by decide) i40e53d).seq
    ((spill (k := 2) deep (by decide) i40e53f).seq
    ((spill (k := 3) deep (by decide) i40e541).seq
    ((spill (k := 4) deep (by decide) i40e543).seq
     (spill (k := 5) deep (by decide) i40e545)))))) a m start

structure GoodMemo (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Common c x a m b n where
  good : x.memo.toNat ≤ 24
  rip : b.rip = 0x40e573#64
  result : b.gpr.get .rbx = x.result
  input : b.gpr.get .rsi = x.input
  len : b.gpr.get .rdx = x.len
  arena : b.gpr.get .rcx = x.arena
  words : b.gpr.get .r8 = x.words

private theorem clamp (x : Abi.Call) (f : Flags) :
    (if Cond.below.holds (compareFlags x.words 0xffffffff#64 f)
     then x.words else 0xffffffff#64) = Bits.zext 64 x.budget := by
  simp only [below_compare, decide_eq_true_eq]
  apply BitVec.eq_of_toNat_eq
  unfold Bits.zext Abi.Call.budget Bits.toNat Bits.ofNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change BitVec.toNat (if x.words.toNat < 4294967295 then x.words else 0xffffffff#64) =
    min x.words.toNat 4294967295
  split
  · exact (Nat.min_eq_left (show x.words.toNat ≤ 4294967295 by omega)).symm
  · exact (Nat.min_eq_right (show 4294967295 ≤ x.words.toNat by omega)).symm

private theorem adjust (sp : U64) : slot sp 38 - 360#64 = slot sp 83 := by
  rw [slot, BitVec.sub_sub]
  rfl

def Routed (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents) : Post := fun b n =>
  BadMemo c x a m b n ∨ GoodMemo c x a m b n

set_option maxHeartbeats 800000 in
private theorem checkMemo (pre : Abi.CorePre c x a m)
    (h : Saving c x a m 6 0x40e546#64 b n) : Exec c (Routed c x a m) b n := by
  have code := h.frame.code
  have rsp := (congrArg (· - 360#64) h.rsp).trans (adjust x.sp)
  have words := (h.kept .r8 (by decide)).trans pre.r8
  have memo : Bits.zext 32 (b.gpr.get .r9) = x.memo := by rw [h.kept .r9 (by decide), pre.r9]
  have result := (h.kept .rdi (by decide)).trans pre.rdi
  refine .sumImm .sub i40e546 code h.rip ?_
  refine .mov i40e54d code rfl ?_
  refine .mov i40e550 code rfl ?_
  refine .movImm i40e553 code rfl ?_
  refine .cmp i40e559 code rfl ?_
  refine .cmovValue (size := .b64) (Bits.zext 64 x.budget) i40e55c code rfl ?_ ?_
  · change (if Cond.below.holds (compareFlags (b.gpr.get .r8) 0xffffffff#64 _)
      then b.gpr.get .r8 else 0xffffffff#64) = _
    rw [words]
    exact clamp _ _
  refine .cmpImm i40e560 code rfl ?_
  refine .branch (x.memo.toNat ≤ 24) i40e564 code rfl (by decide) ?_ ?_ ?_
  · rw [belowOrEqual_compare]
    change decide ((Bits.zext 32 (b.gpr.get .r9)).toNat ≤ 24) = _
    rw [memo]
  · intro ok
    refine .done (.inr ⟨⟨h.frame, rsp, rfl, congrArg (Bits.zext 64) memo, h.df⟩, ok, rfl,
      result, (h.kept .rsi (by decide)).trans pre.rsi, (h.kept .rdx (by decide)).trans pre.rdx,
      (h.kept .rcx (by decide)).trans pre.rcx, words⟩)
  · intro bad
    exact .done (.inl ⟨⟨h.frame, rsp, rfl, congrArg (Bits.zext 64) memo, h.df⟩, by omega, rfl, result⟩)

theorem prologue (pre : Abi.CorePre c x a m) : Exec c (Routed c x a m) a m :=
  (saveAll pre).bind fun _ _ h => checkMemo pre h

end X86Verify.Front
