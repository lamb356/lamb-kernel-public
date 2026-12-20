import X86Verify.Proofs.Header.Pack
import X86Verify.Proofs.Header.Total

/-! Discharge the actual nested total_bytes call, including its two result stores.
A SizeOverflow error cannot be reached for any of the ten input words. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User X86.Insn Machine Code

variable {c : Context} {a b : IntRegs} {m n w : Contents} {t : Call} {Q : Post}

private theorem Packet.push (p : Packet c t n) (e : ParseEntry c t a m) (v : U64) :
    Packet c t (c.store n (slot t.sp 18) v) := by
  have := e.stack.room
  refine p.store_outside c.apart (.inr ?_)
  rw [bytes_size, e.stack.slotNat (by decide), e.stack.slotNat (by decide)]
  omega

private theorem totalSpace (e : ParseEntry c t a m) {la : Nat}
    (changed : TotalWrites (slot t.sp 10) la) :
    Local t.sp la ∧ ¬ Region (slot t.sp 16) 48 la := by
  have := e.stack.room
  unfold TotalWrites Region at changed
  rw [slot_next t.sp 9, e.stack.slotNat (by decide), e.stack.slotNat (by decide)] at changed
  rw [Local, Region, e.stack.slotNat (by decide)]
  omega

private theorem measured (e : ParseEntry c t a m) (h : Body c a m t b n) (p : Packet c t n)
    (rip : b.rip = 0x421461#64) (rsi : b.gpr.get .rsi = slot t.sp 16)
    (k : ∀ z u, Body c a m t z u → z.rip = 0x42146e#64 → z.gpr.get .r14 = slot t.sp 10 →
      Packet c t u → Read c u (slot t.sp 10) 0xff#8 →
      (∃ v : U64, Read c u (slot t.sp 9) v ∧ v.toNat = t.raw.counts.total) →
      Exec c Q z u) : Exec c Q b n := by
  have dest : addr b.gpr .rsp 56#64 = slot t.sp 10 := by
    rw [addr_base, h.fixed.rsp]
    exact slotOffset (j := 17) (k := 7) (by decide)
  obtain ⟨_, old⟩ := e.stack.cells 18 (by decide) (by decide)
  obtain ⟨_, cell⟩ := old.refresh n
  let called := c.store n (slot t.sp 18) 0x42146e#64
  have code := cell.loaded h.code 0x42146e#64
  have frame := stackOutside e (i := 18) (by decide) (by decide) n 0x42146e#64
  have kept := p.push e 0x42146e#64
  have ra := (cell.put 0x42146e#64).toRead
  have stack : Stack c called (slot t.sp 18) 0x42146e#64 0 :=
    ⟨ra, by decide, Nat.zero_le _, fun i lo hi => False.elim (by omega)⟩
  have place := stackSpace e.stack 10 (by decide)
  have tag := place.cell called 8 (by decide)
    (by rw [stackAligned e.stack 10 (by decide)]; decide) (by decide)
  have result := place.atOffset (stackAligned e.stack 10 (by decide)) called 8 64
    (by decide) (by decide) (by decide)
  have apart : (slot t.sp 18).toNat + 8 ≤ (slot t.sp 10).toNat := by
    have := e.stack.room
    rw [e.stack.slotNat (by decide), e.stack.slotNat (by decide)]
    omega
  refine .lea i421461 h.code rip ?_
  refine .mov i421466 h.code rfl ?_
  refine .call i421469 h.code rfl (h.fixed.rsp.trans (slot_next t.sp 17).symm) cell
    (by decide) ?_
  refine Exec.bind (totalBytes_correct c _ called (slot t.sp 16) (slot t.sp 10)
    (slot t.sp 18) 0x42146e#64 t.raw.counts _ _ ⟨rfl, rfl,
      ⟨code, rfl, rsi, dest, rfl, stack, kept.counts e, tag, result, Or.inr apart⟩⟩) ?_
  intro z u returned
  have out := frame.trans (returned.frame.weaken fun _ h => (totalSpace e h).1)
  have state : Body c a m t z u := h.afterLocal e out returned.code
    ⟨returned.rsp.trans (slot_next t.sp 17), returned.kept.rbx.trans h.fixed.rbx,
      returned.kept.r12.trans h.fixed.r12, returned.kept.r13.trans h.fixed.r13,
      returned.kept.r15.trans h.fixed.r15, returned.kept.df.trans h.fixed.df⟩
  have intact : Packet c t u := by
    refine returned.frame.pointsTo kept ?_
    intro i lt changed
    rw [Counts.bytes_length] at lt
    exact (totalSpace e changed).2 ⟨Nat.le_add_right .., Nat.add_lt_add_left lt _⟩
  obtain ⟨v, bytes, exactSize⟩ := returned.size
  rw [slot_next t.sp 9] at bytes
  exact k z u state returned.rip (returned.kept.r14.trans dest) intact returned.tag.toRead
    ⟨v, bytes.toRead, exactSize⟩

private theorem prepareCopy (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x42146e#64) (r14 : b.gpr.get .r14 = slot t.sp 10) (p : Packet c t n)
    (tag : Read c n (slot t.sp 10) 0xff#8)
    (size : ∃ v : U64, Read c n (slot t.sp 9) v ∧ v.toNat = t.raw.counts.total)
    (ok : t.error = none) : Exec c (ParsePost c a m t) b n := by
  have isOk : (compareFlags (Bits.zext 8 (regValue (b.gpr.get .rax) 0xff#8))
      0xff#8 b.flags).zf = true := by rw [lowByte, cmpZero]; rfl
  have dst : addr b.gpr .rbx 4#64 = t.dst + 4#64 := by rw [addr_base, h.fixed.rbx]
  obtain ⟨_, old⟩ := e.stack.cells 18 (by decide) (by decide)
  obtain ⟨_, cell⟩ := old.refresh n
  have code := cell.loaded h.code 48#64
  have out := stackOutside e (i := 18) (by decide) (by decide) n 48#64
  have saved := h.saves.keep e out (fun _ lo _ bad => Nat.not_le_of_lt bad.2 lo)
  obtain ⟨v, data, exactSize⟩ := size
  have measured := data.keep (u := 48#64)
    (e.stack.separate (i := 9) (j := 18) (by decide) (by decide) (by decide))
  refine .load i42146e h.code rip ?_ tag ?_
  · rw [addr_base, BitVec.add_zero]; exact r14
  refine .cmpImm i421471 h.code rfl ?_
  refine .jcc i421473 h.code rfl (by decide) (fun _ => ?_)
    (fun no => False.elim (Bool.noConfusion (isOk.symm.trans no)))
  refine .lea i4214c6 h.code rfl ?_
  refine .pushImm i4214ca h.code rfl (h.fixed.rsp.trans (slot_next t.sp 17).symm) cell ?_
  refine .pop i4214cc code rfl rfl (cell.put 48#64).toRead ?_
  refine .lea i4214cd code rfl (.done ?_)
  rw [ParsePost, ok]
  refine ⟨code, rfl, slot_next t.sp 17, h.fixed.rbx, ?_, dst, rfl, h.fixed.r12, h.fixed.r13,
    h.fixed.r15, h.fixed.df.trans e.forward, saved.rbp, saved.r14, saved.rbx, p.push e _,
    ⟨v, measured, exactSize⟩, h.frame.trans (localOutside out)⟩
  change (slot t.sp 18 + 8#64 + 0#64 + 8#64) = _
  rw [BitVec.add_zero, slot_next, slot_next]

theorem stage (e : ParseEntry c t a m) (h : Body c a m t b n) (wire : Inputs c n t.p t.raw)
    (rip : b.rip = 0x421412#64) (r14 : b.gpr.get .r14 = t.p)
    (names : b.gpr.get .rax = Bits.zext 64 t.raw.counts.names)
    (levels : b.gpr.get .rcx = Bits.zext 64 t.raw.counts.levels)
    (ok : t.error = none) : Exec c (ParsePost c a m t) b n :=
  pack e h wire rip r14 names levels fun _ _ h₁ pc base packet =>
    measured e h₁ packet pc base fun _ _ h₂ after result intact tag size =>
      prepareCopy e h₂ after result intact tag size ok

end X86Verify.Header
