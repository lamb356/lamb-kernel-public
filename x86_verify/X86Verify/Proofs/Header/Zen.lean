import X86Verify.Proofs.Header.Zen.Move
import X86Verify.Proofs.Header.Guards

/-! A second return proof for the linked parser. This one admits all copy choices
from Rattle's measured Zen 4 profile, including commits between batches. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Zen
open X86 X86.User Machine Code

variable {c : Context} {t : Call} {a b z : IntRegs} {m n w : Contents}

private theorem outputOffset (e : ParseEntry c t a m) (h : Prepared c a m t b n) :
    (b.gpr.get .rdi).toNat = t.dst.toNat + 4 := by
  rw [h.rdi]
  exact e.output.offset (by decide)

private theorem source (e : ParseEntry c t a m) (h : Prepared c a m t b n) :
    MovePre c 0x4214d2#64 b n t.raw.counts.bytes := by
  refine ⟨h.code, h.rip, h.forward, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.rcx, Counts.bytes_length]
    rfl
  · rw [Counts.bytes_length]
    decide
  · have low := (stackSpace e.stack 16 (by decide)).low
    rw [h.rsi, Counts.bytes_length]
    omega
  · rw [h.rsi]
    exact h.bytes
  · rw [h.rdi, Counts.bytes_length]
    exact e.output.slice (d := 4) (by decide)
  · have sep := e.separate
    have room := e.stack.room
    rw [h.rsi, e.stack.slotNat (by decide), outputOffset e h, Counts.bytes_length]
    unfold OffStack at sep
    omega

private theorem epilogue (e : ParseEntry c t a m) (h : Prepared c a m t b n)
    (ok : t.error = none) (transferred : MovePost c 0x4214d4#64 b n t.raw.counts.bytes z w) :
    Exec c (Returned c a m t) z w := by
  rw [transferred.registers]
  have fixed : Fixed a t b :=
    ⟨h.rsp, h.rbx, h.r12, h.r13, h.r15, h.forward.trans e.forward.symm⟩
  have body : Body c a m t b n :=
    ⟨h.code, fixed, ⟨h.rbpSaved, h.r14Saved, h.rbxSaved⟩, h.frame⟩
  have kept : Fixed a t (completed b 0x4214d4#64) :=
    ⟨fixed.rsp, fixed.rbx, fixed.r12, fixed.r13, fixed.r15, fixed.df⟩
  obtain ⟨_, tag⟩ := e.output.cell w 8 (by decide) (by rw [e.aligned]; decide) (by decide)
  have output : Machine.Outside c n w (Region t.dst 56) := by
    refine transferred.frame.weaken fun la inside => ?_
    rw [Region, outputOffset e h, Counts.bytes_length] at inside
    unfold Region
    omega
  have frame : Machine.Outside c w (c.store w t.dst 0xff#8) (Region t.dst 56) :=
    .store fun i lt => by unfold Region; omega
  have bytes := transferred.output
  rw [outputOffset e h] at bytes
  have code := tag.loaded transferred.code 0xff#8
  refine .storeImm i4214d4 transferred.code rfl (atTag kept) tag ?_
  refine .jmp i4214d7 code rfl (by decide) ?_
  refine outputReturn e body code (output.trans frame)
    ⟨kept.rsp, kept.rbx, kept.r12, kept.r13, kept.r15, kept.df⟩ rfl ?_
  intro final ret
  rw [Returned, ok]
  exact ⟨ret, (tag.put 0xff#8).toRead,
    bytes.store_outside c.apart (Or.inr (by
      rw [bytes_size]
      change t.dst.toNat + 1 ≤ t.dst.toNat + 4
      omega))⟩

theorem copy (e : ParseEntry c t a m) (h : Prepared c a m t b n) (ok : t.error = none) :
    Run c (Returned c a m t) b n :=
  (move _ _ _ i4214d2 c b n t.raw.counts.bytes (source e h)).resume fun _ _ post =>
    epilogue e h ok post

theorem correct : Correct := by
  rintro c a m t b n ⟨hb, hn, e⟩
  subst b n
  refine (parseHeader_correct c a m t a m ⟨rfl, rfl, e⟩).mono ?_
  intro b n post
  unfold ParsePost at post
  cases why : t.error with
  | some reason =>
    rw [why] at post
    refine .scalar (.done ?_)
    rw [Returned, why]
    exact post
  | none =>
    rw [why] at post
    exact copy e post why

end X86Verify.Header.Zen
