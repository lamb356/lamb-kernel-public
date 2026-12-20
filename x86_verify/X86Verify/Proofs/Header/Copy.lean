import X86Verify.Proofs.Header.CopyStep
import X86Verify.Proofs.Header.Guards

/-! Copy all 48 bytes into the caller's result, write the success tag, and restore the
original stack. The induction decreases on the list of bytes still to be transferred. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User Machine Code

namespace StringCopy

private def src (t : Call) (i : Nat) := slot t.sp 16 + BitVec.ofNat 64 i
private def dst (t : Call) (i : Nat) := t.dst + BitVec.ofNat 64 (4 + i)

private structure Cursor (c : Context) (a : IntRegs) (t : Call) (n : Contents)
    (done todo : List Byte) (b : IntRegs) (w : Contents) : Prop where
  code : programImage.Loaded c w
  fixed : Fixed a t b
  rip : b.rip = if todo.length = 0 then 0x4214d4#64 else 0x4214d2#64
  rsi : b.gpr.get .rsi = src t done.length
  rdi : b.gpr.get .rdi = dst t done.length
  rcx : (b.gpr.get .rcx).toNat = todo.length
  whole : done ++ todo = t.raw.counts.bytes
  input : PointsTo c.space c.fp w .read ((slot t.sp 16).toNat + done.length) todo
  output : PointsTo c.space c.fp w .read (t.dst.toNat + 4) done
  frame : Outside c n w (Region t.dst 56)

variable {c : Context} {a b z : IntRegs} {t : Call} {m n w : Contents}
  {done todo : List Byte} {v old : Byte}

private theorem length (h : Cursor c a t n done todo b w) : done.length + todo.length = 48 := by
  rw [← List.length_append, h.whole, Counts.bytes_length]

private theorem read (e : ParseEntry c t a m) (h : Cursor c a t n done (v :: todo) b w) :
    Read c w (src t done.length) v := by
  have total := length h
  rw [List.length_cons] at total
  have room := stackSpace e.stack 16 (by decide)
  have bound := room.low
  have off := room.offset (d := done.length) (by omega)
  unfold src
  refine ⟨by omega, by omega, ?_⟩
  rw [byteBytes, off]
  exact h.input.take 1

private theorem next (e : ParseEntry c t a m) (h : Cursor c a t n done (v :: todo) b w)
    (cell : Cell c w (dst t done.length) old) :
    Cursor c a t n (done ++ [v]) todo (advance b 0x4214d4#64 todo.length)
      (c.store w (dst t done.length) v) := by
  have total := length h
  rw [List.length_cons] at total
  have pc : b.rip = 0x4214d2#64 := h.rip
  have off : (dst t done.length).toNat = t.dst.toNat + 4 + done.length := by
    rw [dst, e.output.offset (by omega), Nat.add_assoc]
  have part : Outside c w (c.store w (dst t done.length) v) (Region t.dst 56) := by
    refine Outside.store fun j small => ?_
    rw [Region, off]
    omega
  refine ⟨cell.loaded h.code v,
    ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, h.fixed.df⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.frame.trans part⟩
  · change (if todo.length = 0 then 0x4214d4#64 else b.rip) = _
    rw [pc]
  · change b.gpr.get .rsi + 1#64 = _
    rw [h.rsi, List.length_append, src, src, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · change b.gpr.get .rdi + 1#64 = _
    rw [h.rdi, List.length_append, dst, dst, ← Nat.add_assoc,
      BitVec.ofNat_add (4 + done.length), BitVec.add_assoc]
    rfl
  · change (BitVec.ofNat 64 todo.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [List.append_assoc]; exact h.whole
  · rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
    refine part.pointsTo h.input.tail fun j small => ?_
    have low := e.stack.room
    have apart := e.separate
    rw [e.stack.slotNat (by decide)]
    unfold OffStack at apart
    unfold Region
    omega
  · refine PointsTo.append (h.output.store_outside c.apart (Or.inl (Nat.le_of_eq off.symm))) ?_
    have value := (cell.put v).read
    rw [byteBytes, off] at value
    exact value

private theorem copyEnd (e : ParseEntry c t a m) (body : Body c a m t z n)
    (h : Cursor c a t n done [] b w) (ok : t.error = none) :
    Exec c (Returned c a m t) b w := by
  obtain ⟨_, tag⟩ := e.output.cell w 8 (by decide) (by rw [e.aligned]; decide) (by decide)
  have frame : Outside c w (c.store w t.dst 0xff#8) (Region t.dst 56) :=
    .store fun i lt => by unfold Region; omega
  have bytes : PointsTo c.space c.fp (c.store w t.dst 0xff#8) .read (t.dst.toNat + 4)
      t.raw.counts.bytes := by
    have all := h.whole
    rw [List.append_nil] at all
    rw [← all]
    exact h.output.store_outside c.apart (Or.inr (by rw [bytes_size]; omega))
  have code := tag.loaded h.code 0xff#8
  refine .storeImm i4214d4 h.code h.rip (atTag h.fixed) tag ?_
  refine .jmp i4214d7 code rfl (by decide) ?_
  refine outputReturn e body code (h.frame.trans frame)
    ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, h.fixed.df⟩ rfl ?_
  intro final returned
  rw [Returned, ok]
  exact ⟨returned, (tag.put 0xff#8).toRead, bytes⟩

private theorem copyLoop (e : ParseEntry c t a m) (body : Body c a m t z n)
    (h : Cursor c a t n done todo b w) (ok : t.error = none) :
    CopyExec c (Returned c a m t) b w := by
  induction todo generalizing done b w with
  | nil => exact .scalar (copyEnd e body h ok)
  | cons v todo ih =>
    have total := length h
    rw [List.length_cons] at total
    obtain ⟨_, cell⟩ := e.output.atOffset e.aligned w (4 + done.length) 8
      (by omega) (by omega) (by decide)
    refine cycle (n := todo.length) h.code h.rip (h.fixed.df.trans e.forward) h.rcx
      h.rsi h.rdi (read e h) cell ?_
    exact ih (next e h cell)

theorem copy (e : ParseEntry c t a m) (h : Prepared c a m t b n) (ok : t.error = none) :
    CopyExec c (Returned c a m t) b n := by
  have fixed : Fixed a t b :=
    ⟨h.rsp, h.rbx, h.r12, h.r13, h.r15, h.forward.trans e.forward.symm⟩
  have body : Body c a m t b n :=
    ⟨h.code, fixed, ⟨h.rbpSaved, h.r14Saved, h.rbxSaved⟩, h.frame⟩
  refine copyLoop e body (done := []) (todo := t.raw.counts.bytes) ?_ ok
  refine ⟨h.code, fixed, ?_, ?_, h.rdi, ?_, rfl, h.bytes, .nil, .refl⟩
  · rw [Counts.bytes_length]
    exact h.rip
  · rw [src, List.length_nil, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h.rsi
  · rw [h.rcx, Counts.bytes_length]
    rfl

end StringCopy

theorem parseHeader_return : ReturnCorrect := by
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
    exact StringCopy.copy e post why

end X86Verify.Header
