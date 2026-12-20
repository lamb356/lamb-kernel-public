import X86Verify.Proofs.Front.Input
import X86Verify.Proofs.Front.Prologue

/-! Compose the emitted CALL with the full parser, including its REP path.
The output field layout is that of this exact Rust build. -/
namespace X86Verify.Front
open X86 X86.User Machine Code

set_option maxRecDepth 4096
set_option pp.maxSteps 300
set_option pp.deepTerms false

variable {c : Context} {x : Abi.Call} {a b t : IntRegs} {m n u : Contents}

structure Calling (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop extends Frame c x a m 6 n where
  entry : Header.ParseEntry c (parser x) b n
  good : x.memo.toNat ≤ 24
  budget : b.gpr.get .r15 = Bits.zext 64 x.budget
  memo : b.gpr.get .rbp = Bits.zext 64 x.memo
  dst : b.gpr.get .rbx = (parser x).dst
  words : b.gpr.get .r14 = x.words
  len : b.gpr.get .r13 = x.len
  input : b.gpr.get .r12 = x.input
  arena : Read c n (slot x.sp 81) x.arena
  result : Read c n (slot x.sp 82) x.result

private theorem parseEntry (pre : Abi.CorePre c x a m) (f : Frame c x a m 6 n)
    (rip : b.rip = 0x421335#64) (rsp : b.gpr.get .rsp = slot x.sp 84)
    (dst : b.gpr.get .rdi = slot x.sp 80) (input : b.gpr.get .rsi = x.input)
    (len : b.gpr.get .rdx = x.len) (forward : b.flags.df = false)
    (ra : Read c n (slot x.sp 84) 0x40e593#64) :
    Header.ParseEntry c (parser x) b n := by
  have data := f.buffers pre
  have deep := data.parserRoom
  have room := f.stack.room
  have localMem := Header.stackSpace f.stack 80 (by omega)
  refine ⟨f.code, rip, rsp, dst, input, len, forward, f.stack.enter (by omega) ra (by change 0x40e593 < 2^47; decide),
    ⟨by have := localMem.low; change (slot x.sp 80).toNat + 56 ≤ _; omega,
     fun i bound => localMem.access i (by omega)⟩,
    Header.stackAligned f.stack 80 (by omega), ?_, headerReady f.stack data⟩
  change Header.OffStack (slot x.sp 84) (slot x.sp 80).toNat 56
  rw [Header.OffStack, f.stack.slotNat (by omega), f.stack.slotNat (by omega)]
  omega

private theorem dest (h : GoodMemo c x a m b n) :
    addr b.gpr .rsp 24#64 = (parser x).dst := by
  rw [addr_base, h.rsp]
  exact Header.slotOffset (j := 83) (k := 3) (by decide)

set_option maxHeartbeats 800000 in
theorem invoke (pre : Abi.CorePre c x a m) (h : GoodMemo c x a m b n) :
    Exec c (Calling c x a m) b n := by
  have deep := pre.buffers.parserRoom
  have room81 : 81 ≤ 32 + x.depth := by omega
  have room82 : 82 ≤ 32 + x.depth := by omega
  have room84 : 84 ≤ 32 + x.depth := by omega
  obtain ⟨_, ar⟩ := h.stack.cells 81 (by decide) room81
  have arFrame := h.toFrame.put (by decide : 32+6 < 81) room81 x.arena
  obtain ⟨_, res⟩ := arFrame.stack.cells 82 (by decide) room82
  have resFrame := arFrame.put (by decide : 32+6 < 82) room82 x.result
  obtain ⟨_, ra⟩ := resFrame.stack.cells 84 (by decide) room84
  have f := resFrame.put (by decide : 32+6 < 84) room84 0x40e593#64
  refine .mov i40e573 h.code h.rip ?_
  refine .mov i40e576 h.code rfl ?_
  refine .mov i40e579 h.code rfl ?_
  refine .store i40e57c h.code rfl ?_ ar h.arena ?_
  · rw [addr_base]
    change b.gpr.get .rsp + 16#64 = _
    rw [h.rsp]
    exact Header.slotOffset (j := 83) (k := 2) (by decide)
  refine .store i40e581 arFrame.code rfl ?_ res h.result ?_
  · rw [addr_base]
    change b.gpr.get .rsp + 8#64 = _
    rw [h.rsp, slot_next x.sp 82]
  refine .lea i40e586 resFrame.code rfl ?_
  refine .mov i40e58b resFrame.code rfl ?_
  refine .call i40e58e resFrame.code rfl (h.rsp.trans (slot_next x.sp 83).symm) ra (by decide) ?_
  refine .done ⟨f, parseEntry pre f rfl rfl ?_ h.input h.len h.forward (ra.put _).toRead,
    h.good, h.budget, h.memo, ?_, h.words, h.len, h.input, ?_, ?_⟩
  · exact dest (b := b) h
  · exact dest (b := b) h
  · exact ((ar.put _).toRead.keep (arFrame.stack.separate room81 room82 (by decide))).keep
      (resFrame.stack.separate room81 room84 (by decide))
  · exact (res.put _).toRead.keep (resFrame.stack.separate room82 room84 (by decide))

theorem Calling.returned (pre : Abi.CorePre c x a m) (h : Calling c x a m b n)
    (ret : Header.Returned c b n (parser x) t u) : Parsed c x a m t u := by
  have deep := pre.buffers.parserRoom
  have room := h.stack.room
  have write := ret.1.frame
  have kept := ret.1.kept
  have f := h.toFrame.keep (by omega) write ret.1.code fun _ loc =>
    (parseWrites h.toFrame deep loc).1
  have localRead {i : Nat} {v : U64} (lo : 81 ≤ i) (hi : i ≤ 82)
      (r : Read c n (slot x.sp i) v) : Read c u (slot x.sp i) v := by
    refine write.read r fun j lt hit => ?_
    have range := (parseWrites h.toFrame deep hit).2
    rw [h.stack.slotNat (by omega)] at range
    omega
  exact ⟨⟨f, ret.1.rsp.trans (slot_next x.sp 83), kept.r15.trans h.budget, kept.rbp.trans h.memo,
    kept.df.trans h.entry.forward⟩, h.good, ret.1.rip, kept.rbx.trans h.dst, kept.r14.trans h.words,
    kept.r13.trans h.len, kept.r12.trans h.input, localRead (by decide) (by decide) h.arena,
    localRead (by decide) (by decide) h.result, ret.2⟩

theorem checked (parserRuns : Header.Zen.Correct) : Correct := by
  intro c x a m pre
  refine (Run.lift (prologue pre)).bind ?_
  rintro b n (bad | good)
  · exact .done (.inl bad)
  refine (Run.lift (invoke pre good)).bind ?_
  intro d s called
  refine (Run.lift (parserRuns c d s (parser x) d s ⟨rfl, rfl, called.entry⟩)).bind ?_
  intro e u run
  exact (Run.ofMove run).bind fun _ _ post => .done (.inr (called.returned pre post))

end X86Verify.Front
