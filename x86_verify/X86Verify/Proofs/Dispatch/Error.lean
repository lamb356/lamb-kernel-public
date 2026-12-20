import X86Verify.Proofs.Dispatch.Return

/-! Marshal a Rust error, call CheckOutcome::error, and recover the
caller's frame after both repeated byte instructions have finished. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine Code

variable {c : Context} {x : Abi.Call} {a b : IntRegs} {m n : Contents} {e : Fin 23}

set_option maxRecDepth 4096
set_option pp.maxSteps 250
set_option pp.deepTerms false

structure Args (c : Context) (x : Abi.Call) (e : Fin 23) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  saved : Saved c x a m n
  rip : b.rip = 0x40e5ab#64
  rsp : b.gpr.get .rsp = slot x.sp 83
  result : b.gpr.get .rdi = x.result
  tag : Bits.zext 8 (b.gpr.get .rsi) = Bits.ofNat 8 e.val
  payload : ∃ i, 65 ≤ i ∧ i ≤ 80 ∧ b.gpr.get .rdx = slot x.sp i
  budget : Bits.zext 32 (b.gpr.get .rcx) = x.budget
  memo : b.gpr.get .rbp = Bits.zext 64 x.memo
  forward : b.flags.df = false

theorem narrow (w : Abi.Word) : Bits.zext 32 (Bits.zext 64 w) = w := by simp [Bits.zext]

theorem setup (s : Saved c x a m n) (rip : b.rip = 0x40e5a5#64)
    (rsp : b.gpr.get .rsp = slot x.sp 83) (result : b.gpr.get .rbx = x.result)
    (tag : Bits.zext 8 (b.gpr.get .rsi) = Bits.ofNat 8 e.val)
    (payload : ∃ i, 65 ≤ i ∧ i ≤ 80 ∧ b.gpr.get .rdx = slot x.sp i)
    (budget : b.gpr.get .r15 = Bits.zext 64 x.budget)
    (memo : b.gpr.get .rbp = Bits.zext 64 x.memo) (forward : b.flags.df = false) :
    Exec c (Args c x e a m) b n := by
  refine .mov i40e5a5 s.code rip ?_
  refine .mov i40e5a8 s.code rfl ?_
  refine .done ⟨s, rfl, rsp, result, tag, payload, ?_, memo, forward⟩
  change Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .r15))) = _
  rw [narrow, budget, narrow]

def Calling (c : Context) (x : Abi.Call) (e : Fin 23) (a : IntRegs) (m : Contents) : Post :=
  fun b n => Saved c x a m n ∧ ∃ src, Outcome.Entry c x e src b n

theorem callError (pre : Abi.CorePre c x a m) (h : Args c x e a m b n) :
    Exec c (Calling c x e a m) b n := by
  obtain ⟨i, lo, hi, loc⟩ := h.payload
  have deep := pre.buffers.parserRoom
  have fit : 84 ≤ 32 + x.depth := by omega
  obtain ⟨_, cell⟩ := h.saved.stack.cells _ (by decide) fit
  have s := h.saved.put pre cell fit (by decide) 0x40e5b3#64
  have stack := s.stack
  have room := stack.room
  have source := Header.stackSpace stack i (by omega)
  have target := Header.stackSpace stack 28 (by omega)
  refine .mov i40e5ab h.saved.code h.rip ?_
  refine .call i40e5ae h.saved.code rfl (h.rsp.trans (slot_next x.sp 83).symm) cell
    (by decide) ?_
  refine .done ⟨s, slot x.sp i, s.code, rfl, h.forward, h.result, h.tag, loc, h.budget,
    ?_, rfl, stack.enter (by omega) (cell.put _).toRead (by decide),
    ⟨by have := source.low; omega, fun j lt => source.access j (by omega)⟩,
    ⟨by have := target.low; unfold Abi.Call.result; omega, fun j lt => target.access j (by omega)⟩,
    Header.stackAligned stack 28 (by omega), ?_, ?_⟩
  · change Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .rbp))) = _
    rw [narrow, h.memo, narrow]
  · rw [stack.slotNat (by omega), stack.slotNat (by omega)]
    omega
  · rw [Abi.Call.result, stack.slotNat (by omega), stack.slotNat (by omega)]
    omega

theorem fail (outcome : Outcome.Correct) (pre : Abi.CorePre c x a m)
    (args : Exec c (Args c x e a m) b n) :
    Run c (Abi.CorePost c x (Outcome.answer e) a m) b n := by
  refine (Run.lift (args.bind fun _ _ h => callError pre h)).bind ?_
  rintro d u ⟨s, src, entry⟩
  refine (outcome c x e src d u entry).bind ?_
  intro t w ret
  have done := s.keep pre ret.outside ret.code (fun _ => s.finish pre)
  exact .lift (leave t w ⟨done, ret.rip, ret.rsp, ret.result⟩)

end X86Verify.Dispatch
