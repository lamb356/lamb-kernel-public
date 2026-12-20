import X86Verify.Proofs.Header.Procedure

/-! Construct the IrHeader in the six consecutive stack slots starting at RSP+8.
The growing list of written bytes is also the source of the final string copy. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User Machine Code

variable {c : Context} {m n w : Contents} {a b : IntRegs} {t : Call} {Q : Post}

def Packet (c : Context) (t : Call) (w : Contents) : Prop :=
  PointsTo c.space c.fp w .read (slot t.sp 16).toNat t.raw.counts.bytes

theorem Packet.counts (h : Packet c t w) (e : ParseEntry c t a m) :
    CountsAt c w (slot t.sp 16) t.raw.counts := by
  have space := stackSpace e.stack 16 (by decide)
  have base := stackAligned e.stack 16 (by decide)
  have low : (slot t.sp 16).toNat + 64 ≤ 2 ^ 47 := by have := space.low; omega
  have word (d : Nat) {v : Word} (field : FieldRead c w (slot t.sp 16 + BitVec.ofNat 64 d) v)
      (fit : d + 4 ≤ 48) (aligned : d % 8 + 4 ≤ 8) :
      Read c w (slot t.sp 16 + BitVec.ofNat 64 d) v := by
    have := field.low
    refine ⟨by omega, ?_, field.read⟩
    rw [space.offset (by omega), Nat.add_mod, base, Nat.zero_add, Nat.mod_mod]
    exact aligned
  have data : PointsTo c.space c.fp w .read (slot t.sp 16).toNat (t.raw.counts.bytes ++ []) := by
    rw [List.append_nil]
    exact h
  simp only [Counts.bytes, Counts.headerBytes, List.append_assoc] at data
  obtain ⟨_, rest⟩ := nextField (d := 0) low data (by decide)
  obtain ⟨_, rest⟩ := nextField low rest (by decide)
  obtain ⟨strings, rest⟩ := nextField low rest (by decide)
  obtain ⟨names, rest⟩ := nextField low rest (by decide)
  obtain ⟨levels, rest⟩ := nextField low rest (by decide)
  obtain ⟨levelLists, rest⟩ := nextField low rest (by decide)
  obtain ⟨nameLists, rest⟩ := nextField low rest (by decide)
  obtain ⟨exprs, rest⟩ := nextField low rest (by decide)
  obtain ⟨decls, rest⟩ := nextField low rest (by decide)
  obtain ⟨indTypes, rest⟩ := nextField low rest (by decide)
  obtain ⟨indCtors, rest⟩ := nextField low rest (by decide)
  obtain ⟨mutDefs, _⟩ := nextField low rest (by decide)
  exact ⟨word 8 strings (by decide) (by decide), word 12 names (by decide) (by decide),
    word 16 levels (by decide) (by decide), word 20 levelLists (by decide) (by decide),
    word 24 nameLists (by decide) (by decide), word 28 exprs (by decide) (by decide),
    word 32 decls (by decide) (by decide), word 36 indTypes (by decide) (by decide),
    word 40 indCtors (by decide) (by decide), word 44 mutDefs (by decide) (by decide)⟩

private structure Values (s : Counts) (b : IntRegs) : Prop where
  strings : b.gpr.get .rdx = Bits.zext 64 s.strings
  names : b.gpr.get .rax = Bits.zext 64 s.names
  levels : b.gpr.get .rcx = Bits.zext 64 s.levels
  levelLists : b.gpr.get .rdi = Bits.zext 64 s.levelLists
  nameLists : b.gpr.get .r8 = Bits.zext 64 s.nameLists
  exprs : b.gpr.get .r9 = Bits.zext 64 s.exprs
  decls : b.gpr.get .r10 = Bits.zext 64 s.decls
  indTypes : b.gpr.get .r11 = Bits.zext 64 s.indTypes
  indCtors : b.gpr.get .rbp = Bits.zext 64 s.indCtors
  mutDefs : b.gpr.get .r14 = Bits.zext 64 s.mutDefs

private theorem collect (h : Body c a m t b n) (wire : Inputs c n t.p t.raw)
    (rip : b.rip = 0x421412#64) (r14 : b.gpr.get .r14 = t.p)
    (names : b.gpr.get .rax = Bits.zext 64 t.raw.counts.names)
    (levels : b.gpr.get .rcx = Bits.zext 64 t.raw.counts.levels)
    (k : ∀ z, Body c a m t z n → z.rip = 0x421437#64 → z.gpr.get .rsi = slot t.sp 16 →
      Values t.raw.counts z → Exec c Q z n) : Exec c Q b n := by
  have start (d : U64) : addr b.gpr .r14 d = t.p + d := by rw [addr_base, r14]
  have dst : addr b.gpr .rsp 8#64 = slot t.sp 16 := by
    rw [addr_base, h.fixed.rsp]
    exact slot_next t.sp 16
  refine Unaligned.load i421412 h.code rip (start _) wire.strings ?_
  refine Unaligned.load i421416 h.code rfl ?_ wire.levelLists ?_
  · rw [addr_base]; exact congrArg (· + 28#64) r14
  refine Unaligned.load i42141a h.code rfl ?_ wire.nameLists ?_
  · rw [addr_base]; exact congrArg (· + 32#64) r14
  refine Unaligned.load i42141e h.code rfl ?_ wire.exprs ?_
  · rw [addr_base]; exact congrArg (· + 36#64) r14
  refine Unaligned.load i421422 h.code rfl ?_ wire.decls ?_
  · rw [addr_base]; exact congrArg (· + 40#64) r14
  refine Unaligned.load i421426 h.code rfl ?_ wire.indTypes ?_
  · rw [addr_base]; exact congrArg (· + 44#64) r14
  refine Unaligned.load i42142a h.code rfl ?_ wire.indCtors ?_
  · rw [addr_base]; exact congrArg (· + 48#64) r14
  refine Unaligned.load i42142e h.code rfl ?_ wire.mutDefs ?_
  · rw [addr_base]; exact congrArg (· + 52#64) r14
  refine .lea i421432 h.code rfl ?_
  exact k _ (h.withRegs ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13,
    h.fixed.r15, h.fixed.df⟩) rfl dst ⟨rfl, names, levels, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private structure Writing (c : Context) (t : Call) (n : Contents) (bs : List Byte)
    (w : Contents) : Prop where
  code : programImage.Loaded c w
  frame : Outside c n w (Local t.sp)
  front : PointsTo c.space c.fp w .read (slot t.sp 16).toNat bs

private theorem appendWord {bs bytes : List Byte} {pc next : U64} {src : Gpr} {v : Word}
    (e : ParseEntry c t a m) (h : Writing c t n bs w) (d : Nat)
    (enc : Encoding programImage pc next
      (.move (.mov .b32 (.mem (operand .rsi (BitVec.ofNat 64 d)) (.reg (.low src))))) bytes)
    (rip : b.rip = pc) (rsi : b.gpr.get .rsi = slot t.sp 16)
    (value : b.gpr.get src = Bits.zext 64 v) (len : bs.length = d)
    (limit : d + 4 ≤ 48) (aligned : d % 8 + 4 ≤ 8)
    (k : ∀ u, Writing c t n (bs ++ v.toBytes) u → Exec c Q { b with rip := next } u) :
    Exec c Q b w := by
  have space := stackSpace e.stack 16 (by decide)
  have base := stackAligned e.stack 16 (by decide)
  have off := space.offset (d := d) (by omega)
  have start := e.stack.slotNat (i := 16) (by decide)
  have room := e.stack.room
  obtain ⟨_, cell⟩ := space.atOffset base w d 32 (by omega) aligned (by decide)
  refine .store (v := v) enc h.code rip ?_ cell ?_ ?_
  · rw [addr_base, rsi]
  · change Bits.zext 32 (b.gpr.get src) = v
    rw [value, lowWord]
  refine k _ ⟨cell.loaded h.code v, h.frame.trans (.store ?_), ?_⟩
  · intro i lt
    change i < 4 at lt
    rw [Local, off, start]
    omega
  · refine PointsTo.append (h.front.store_outside c.apart (.inl ?_)) ?_
    · rw [off, len]
      exact Nat.le_refl _
    · rw [len, ← off]
      exact (cell.put v).read

private theorem writeHeader (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x421437#64) (rsi : b.gpr.get .rsi = slot t.sp 16)
    (values : Values t.raw.counts b)
    (k : ∀ z u, Body c a m t z u → z.rip = 0x421461#64 → z.gpr.get .rsi = slot t.sp 16 →
      Packet c t u → Exec c Q z u) : Exec c Q b n := by
  obtain ⟨_, start⟩ := e.stack.cells 16 (by decide) (by decide)
  obtain ⟨_, cell⟩ := start.refresh n
  have w₀ : Writing c t n (Bits.toBytes 1#32 ++ Bits.toBytes 0#32) (c.store n (slot t.sp 16) 1#64) :=
    ⟨cell.loaded h.code 1#64, stackOutside e (i := 16) (by decide) (by decide) n 1#64, (cell.put 1#64).read⟩
  refine .storeImm i421437 h.code rip ?_ cell ?_
  · rw [addr_base, BitVec.add_zero, rsi]
  refine appendWord e w₀ 8 i42143e rfl rsi values.strings rfl (by decide) (by decide) fun _ w₁ => ?_
  refine appendWord e w₁ 12 i421441 rfl rsi values.names rfl (by decide) (by decide) fun _ w₂ => ?_
  refine appendWord e w₂ 16 i421444 rfl rsi values.levels rfl (by decide) (by decide) fun _ w₃ => ?_
  refine appendWord e w₃ 20 i421447 rfl rsi values.levelLists rfl (by decide) (by decide) fun _ w₄ => ?_
  refine appendWord e w₄ 24 i42144a rfl rsi values.nameLists rfl (by decide) (by decide) fun _ w₅ => ?_
  refine appendWord e w₅ 28 i42144e rfl rsi values.exprs rfl (by decide) (by decide) fun _ w₆ => ?_
  refine appendWord e w₆ 32 i421452 rfl rsi values.decls rfl (by decide) (by decide) fun _ w₇ => ?_
  refine appendWord e w₇ 36 i421456 rfl rsi values.indTypes rfl (by decide) (by decide) fun _ w₈ => ?_
  refine appendWord e w₈ 40 i42145a rfl rsi values.indCtors rfl (by decide) (by decide) fun _ w₉ => ?_
  refine appendWord e w₉ 44 i42145d rfl rsi values.mutDefs rfl (by decide) (by decide) fun _ done => ?_
  exact k _ _ (h.afterLocal e done.frame done.code
    ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, h.fixed.df⟩) rfl rsi done.front

theorem pack (e : ParseEntry c t a m) (h : Body c a m t b n) (wire : Inputs c n t.p t.raw)
    (rip : b.rip = 0x421412#64) (r14 : b.gpr.get .r14 = t.p)
    (names : b.gpr.get .rax = Bits.zext 64 t.raw.counts.names)
    (levels : b.gpr.get .rcx = Bits.zext 64 t.raw.counts.levels)
    (k : ∀ z u, Body c a m t z u → z.rip = 0x421461#64 → z.gpr.get .rsi = slot t.sp 16 →
      Packet c t u → Exec c Q z u) : Exec c Q b n :=
  collect h wire rip r14 names levels fun _ current pc base regs =>
    writeHeader e current pc base regs k

end X86Verify.Header
