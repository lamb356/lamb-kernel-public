import X86Verify.Proofs.Dispatch.Reject
import X86Verify.Proofs.Header.Rules

/-! The entry point reads n_exprs from the parser result. Scratch is an
array of that many words. If capacity is too small the arena length fits
in a u32, so the otherwise saturating budget is exact. -/
namespace X86Verify.Dispatch
open X86 X86.User X86.User.WpEnv X86.Insn Machine Code

variable {c : Context} {x : Abi.Call} {a b : IntRegs} {m n : Contents} {Q : Post}

set_option maxRecDepth 4096
set_option pp.maxSteps 250
set_option pp.deepTerms false

theorem exprField (pre : Abi.CorePre c x a m) (s : Saved c x a m n)
    (payload : PointsTo c.space c.fp n .read ((slot x.sp 80).toNat + 4)
      (Front.header x.data).counts.bytes) :
    Read c n (slot x.sp 76) (exprs x) := by
  have deep := pre.buffers.parserRoom
  have room := s.stack.room
  have out := Header.stackSpace s.stack 80 (by omega)
  have low := out.low
  have at76 : (slot x.sp 76).toNat = (slot x.sp 80).toNat + 32 := by
    rw [s.stack.slotNat (by omega), s.stack.slotNat (by omega)]
    omega
  refine ⟨by omega, by rw [Header.stackAligned s.stack 76 (by omega)]; decide, ?_⟩
  let h := (Front.header x.data).counts
  let prefixBytes := Bits.toBytes 1#32 ++ Bits.toBytes 0#32 ++ h.strings.toBytes ++
    h.names.toBytes ++ h.levels.toBytes ++ h.levelLists.toBytes ++ h.nameLists.toBytes
  let suffixBytes := h.decls.toBytes ++ h.indTypes.toBytes ++
    h.indCtors.toBytes ++ h.mutDefs.toBytes
  have length : prefixBytes.length = 28 := by simp [prefixBytes]
  have data : PointsTo c.space c.fp n .read ((slot x.sp 80).toNat + 4)
      (prefixBytes ++ (exprs x).toBytes ++ suffixBytes) := by
    simpa only [Header.Counts.bytes, Header.Counts.headerBytes, List.append_assoc, prefixBytes,
      suffixBytes, exprs, h] using payload
  have only := data.left.drop prefixBytes.length
  rw [List.drop_left, length, Nat.add_assoc] at only
  rw [at76]
  exact only

private theorem exactBudget (short : x.words.toNat < (exprs x).toNat) :
    Bits.zext 32 x.words = x.budget := by
  have top : (exprs x).toNat < 2^32 := (exprs x).isLt
  change Bits.zext 32 x.words = Bits.ofNat 32 (min x.words.toNat (2^32 - 1))
  rw [Nat.min_eq_left (by omega)]
  rfl

structure LoadCount (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Front.Common c x a m b n where
  memoOk : x.memo.toNat ≤ 24
  headerOk : (Front.header x.data).error x.len = none
  rip : b.rip = 0x40e5c8#64
  field : Read c n (slot x.sp 76) (exprs x)
  words : b.gpr.get .r14 = x.words
  len : b.gpr.get .r13 = x.len
  input : b.gpr.get .r12 = x.input
  arena : Read c n (slot x.sp 81) x.arena
  result : Read c n (slot x.sp 82) x.result

structure Accepted (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Front.Common c x a m b n where
  ready : early x = none
  rip : b.rip = 0x40e5e9#64
  size : b.gpr.get .r8 = Bits.zext 64 (exprs x)
  words : b.gpr.get .r14 = x.words
  len : b.gpr.get .r13 = x.len
  input : b.gpr.get .r12 = x.input
  arena : Read c n (slot x.sp 81) x.arena
  result : Read c n (slot x.sp 82) x.result

structure Short (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Front.Common c x a m b n where
  rip : b.rip = 0x40e5d2#64
  short : x.words.toNat < (exprs x).toNat
  words : b.gpr.get .r14 = x.words
  result : Read c n (slot x.sp 82) x.result

theorem oom (pre : Abi.CorePre c x a m) :
    Triple c (Short c x a m) (Args c x 0 a m) := by
  intro b n h
  have s := saved h.toFrame
  have deep := pre.buffers.parserRoom
  obtain ⟨_, old⟩ := noneCell s deep
  have next := s.put pre old (by omega) (by decide) 0xff#8
  have dest : addr b.gpr .rsp 80#64 = slot x.sp 73 := addrSp h.rsp 10 (by decide)
  have res : Read c (c.store n (slot x.sp 73) 0xff#8) (slot x.sp 82) x.result := by
    have room := s.stack.room
    apply h.result.keep
    rw [Separate, s.stack.slotNat (by omega), s.stack.slotNat (by omega)]
    omega
  refine .lea i40e5d2 s.code h.rip ?_
  refine .storeImm i40e5d7 s.code rfl ?_ old ?_
  · rw [addr_base, BitVec.add_zero]
    exact dest
  refine .load i40e5da next.code rfl ?_ res ?_
  · rw [addr_base]
    change b.gpr.get .rsp + 8#64 = _
    rw [h.rsp, slot_next x.sp 82]
  refine .mov i40e5df next.code rfl ?_
  refine Header.Rule.zero32 i40e5e2 next.code rfl ?_
  intro f direction
  refine .mov i40e5e4 next.code rfl ?_
  refine .jmp i40e5e7 next.code rfl (by decide) ?_
  refine .done ⟨next, rfl, h.rsp, rfl, rfl, ⟨73, by decide, by decide, dest⟩,
    ?_, h.memo, direction.trans h.forward⟩
  change Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .r14))) = _
  rw [narrow, h.words, exactBudget h.short]

def Capacity (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents) : Post :=
  fun b n => (early x = some 0 ∧ Short c x a m b n) ∨ Accepted c x a m b n

private theorem enough (w : U64) (v : Abi.Word) (f : Flags) :
    Cond.aboveOrEqual.holds (compareFlags w (Bits.zext 64 v) f) =
      decide (v.toNat ≤ w.toNat) := by
  have room : v.toNat < 2^64 := Nat.lt_trans v.isLt (by decide)
  have value : (Bits.zext 64 v).toNat = v.toNat := by
    unfold Bits.zext Bits.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt room]
  apply Bool.eq_iff_iff.2
  simp [Cond.holds, compareFlags, value]

theorem capacity : Triple c (LoadCount c x a m) (Capacity c x a m) := by
  intro b n h
  have good : ¬24 < x.memo.toNat := Nat.not_lt.mpr h.memoOk
  refine .load i40e5c8 h.code h.rip (addrSp h.rsp 7 (by decide)) h.field ?_
  refine .cmp i40e5cd h.code rfl ?_
  refine .branch ((exprs x).toNat ≤ x.words.toNat) i40e5d0 h.code rfl (by decide) ?_ ?_ ?_
  · change Cond.aboveOrEqual.holds
      (compareFlags (b.gpr.get .r14) (Bits.zext 64 (exprs x)) b.flags) = _
    rw [h.words, enough]
  · intro fit
    exact .done (.inr ⟨⟨h.toFrame, h.rsp, h.budget, h.memo, h.forward⟩,
      by simp [early, good, h.headerOk, Nat.not_lt.mpr fit], rfl, rfl,
      h.words, h.len, h.input, h.arena, h.result⟩)
  · intro bad
    have short := Nat.lt_of_not_ge bad
    exact .done (.inl ⟨by simp [early, good, h.headerOk, short],
      ⟨⟨h.toFrame, h.rsp, h.budget, h.memo, h.forward⟩, rfl, short, h.words, h.result⟩⟩)

end X86Verify.Dispatch
