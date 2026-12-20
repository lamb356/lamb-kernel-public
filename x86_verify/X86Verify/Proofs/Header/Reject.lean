import X86Verify.Proofs.Header.Procedure

/-! Scalar error paths. The rejection record contains the exact first offending word,
name pointer and string length when present. Padding is left unconstrained. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User Machine Code

variable {c : Context} {a b : IntRegs} {m n w : Contents} {t : Call} {Q : Post}
  {tag : Byte} {pc next : U64} {bytes : List Byte}

/-- State after writing a discriminant, with only result-buffer writes since n. -/
structure Output (c : Context) (t : Call) (n : Contents) (tag : Byte) (w : Contents) : Prop where
  code : programImage.Loaded c w
  frame : Outside c n w (Region t.dst 56)
  mark : Read c w t.dst tag

theorem Output.put {d k : Nat} {old : Bits k} (h : Output c t n tag w) (e : ParseEntry c t a m)
    (p : Cell c w (t.dst + BitVec.ofNat 64 d) old) (value : Bits k)
    (pos : 0 < d) (size : d + k / 8 ≤ 56) :
    Output c t n tag (c.store w (t.dst + BitVec.ofNat 64 d) value) := by
  have off := e.output.offset (d := d) (by omega)
  refine ⟨p.loaded h.code value, h.frame.trans (.store ?_), h.mark.keep ?_⟩
  · intro j lt
    rw [Region, off]
    omega
  · rw [Separate, off]
    omega

theorem atDst (h : Fixed a t b) (d : U64) : addr b.gpr .rbx d = t.dst + d := by
  rw [addr_base, h.rbx]

theorem atTag (h : Fixed a t b) : addr b.gpr .rbx 0#64 = t.dst := by
  rw [atDst h, BitVec.add_zero]

theorem emitTag (e : ParseEntry c t a m) (h : Body c a m t b n)
    (enc : Encoding programImage pc next
      (.move (.mov .b8 (.mem (operand .rbx 0#64) (.imm tag)))) bytes)
    (rip : b.rip = pc)
    (k : ∀ w, Output c t n tag w → Exec c Q { b with rip := next } w) : Exec c Q b n := by
  obtain ⟨_, p⟩ := e.output.cell n 8 (by decide) (by rw [e.aligned]; decide) (by decide)
  refine .storeImm enc h.code rip (atTag h.fixed) p ?_
  exact k _ ⟨p.loaded h.code tag, .store (fun i lt => by change i < 1 at lt; unfold Region; omega), (p.put tag).toRead⟩

theorem rejectEnd {reason : Failure} (e : ParseEntry c t a m) (h : Body c a m t b n)
    (written : Output c t n tag w) (result : t.error = some reason)
    (fields : Rejection c w t reason) :
    Exec c (ParsePost c a m t) { b with rip := 0x4213ee#64 } w := by
  refine outputReturn e h written.code written.frame
    ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, h.fixed.df⟩ rfl ?_
  intro z ret
  rw [ParsePost, result]
  exact ⟨ret, fields⟩

private theorem sep4_8 (e : ParseEntry c t a m) :
    Separate (t.dst + 4#64) 32 (t.dst + 8#64) 64 :=
  e.output.separate (by decide) (by decide) (by decide)

private theorem sep4_16 (e : ParseEntry c t a m) :
    Separate (t.dst + 4#64) 32 (t.dst + 16#64) 64 :=
  e.output.separate (by decide) (by decide) (by decide)

private theorem sep8_16 (e : ParseEntry c t a m) :
    Separate (t.dst + 8#64) 64 (t.dst + 16#64) 64 :=
  e.output.separate (by decide) (by decide) (by decide)

theorem truncated (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x421346#64) (rdx : b.gpr.get .rdx = t.len)
    (err : t.error = some .truncated) : Exec c (ParsePost c a m t) b n := by
  refine emitTag e h i421346 rip fun w₀ out₀ => ?_
  obtain ⟨_, p⟩ := e.output.atOffset e.aligned w₀ 8 64 (by decide) (by decide) (by decide)
  have out₁ := out₀.put e p 64#64 (by decide) (by decide)
  obtain ⟨_, q⟩ := e.output.atOffset e.aligned (c.store w₀ (t.dst + 8#64) 64#64)
    16 64 (by decide) (by decide) (by decide)
  have out₂ := out₁.put e q t.len (by decide) (by decide)
  refine .storeImm i421349 out₀.code rfl (atDst h.fixed _) p ?_
  refine .store (v := t.len) i421351 out₁.code rfl (atDst h.fixed _) q (by exact rdx) ?_
  refine .jmp i421355 out₂.code rfl (by decide) ?_
  exact rejectEnd (b := b) e h out₂ err ⟨out₂.mark, (p.put 64#64).toRead.keep (sep8_16 e),
    (q.put t.len).toRead⟩

theorem badVersion (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x4213b0#64) (eax : Bits.zext 32 (b.gpr.get .rax) = t.raw.version)
    (err : t.error = some .unsupportedVersion) : Exec c (ParsePost c a m t) b n := by
  refine emitTag e h i4213b0 rip fun w out => ?_
  obtain ⟨_, p⟩ := e.output.atOffset e.aligned w 4 32 (by decide) (by decide) (by decide)
  have final := out.put e p t.raw.version (by decide) (by decide)
  refine .store (v := t.raw.version) i4213b3 out.code rfl (atDst h.fixed _) p (by exact eax) ?_
  refine .jmp i4213b6 final.code rfl (by decide) ?_
  exact rejectEnd (b := b) e h final err ⟨final.mark, (p.put _).toRead⟩

/-- Common three writes of a NonZeroHeaderField error. -/
private theorem fieldStart {value : Word} {name p₁ p₂ p₃ : U64} {bs₁ bs₂ bs₃}
    (e : ParseEntry c t a m) (h : Body c a m t b n) (rip : b.rip = pc)
    (eax : Bits.zext 32 (b.gpr.get .rax) = value)
    (enc₁ : Encoding programImage pc p₁
      (.move (.mov .b8 (.mem (operand .rbx 0#64) (.imm 4#8)))) bs₁)
    (enc₂ : Encoding programImage p₁ p₂
      (.move (.mov .b32 (.mem (operand .rbx 4#64) (.reg (.low .rax))))) bs₂)
    (enc₃ : Encoding programImage p₂ p₃
      (.move (.mov .b64 (.mem (operand .rbx 8#64) (.imm name)))) bs₃)
    (k : ∀ w, Output c t n 4#8 w → Read c w (t.dst + 4#64) value →
      Read c w (t.dst + 8#64) name → Exec c Q { b with rip := p₃ } w) :
    Exec c Q b n := by
  refine emitTag e h enc₁ rip fun w₀ out₀ => ?_
  obtain ⟨_, p⟩ := e.output.atOffset e.aligned w₀ 4 32 (by decide) (by decide) (by decide)
  have out₁ := out₀.put e p value (by decide) (by decide)
  obtain ⟨_, q⟩ := e.output.atOffset e.aligned (c.store w₀ (t.dst + 4#64) value)
    8 64 (by decide) (by decide) (by decide)
  have out₂ := out₁.put e q name (by decide) (by decide)
  refine .store (v := value) enc₂ out₀.code rfl (atDst h.fixed _) p (by exact eax) ?_
  refine .storeImm enc₃ out₁.code rfl (atDst h.fixed _) q ?_
  exact k _ out₂ ((p.put value).toRead.keep (sep4_8 e)) (q.put name).toRead

private theorem reservedEnd {value : Word} {name : U64} {reason : Failure}
    (e : ParseEntry c t a m) (h : Body c a m t b n)
    (out : Output c t n 4#8 w) (data : Read c w (t.dst + 4#64) value)
    (ptr : Read c w (t.dst + 8#64) name) (err : t.error = some reason)
    (asField : ∀ u, FieldError c u t.dst name 9#64 value → Rejection c u t reason) :
    Exec c (ParsePost c a m t) { b with rip := 0x4213e6#64 } w := by
  obtain ⟨_, p⟩ := e.output.atOffset e.aligned w 16 64 (by decide) (by decide) (by decide)
  have final := out.put e p 9#64 (by decide) (by decide)
  refine .storeImm i4213e6 out.code rfl (atDst h.fixed _) p ?_
  exact rejectEnd (b := b) e h final err (asField _ ⟨final.mark, data.keep (sep4_16 e),
    ptr.keep (sep8_16 e), (p.put _).toRead⟩)

theorem badFlags (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x42138b#64) (eax : Bits.zext 32 (b.gpr.get .rax) = t.raw.flags)
    (err : t.error = some .flags) : Exec c (ParsePost c a m t) b n := by
  refine fieldStart e h rip eax i42138b i42138e i421391 fun w out data ptr => ?_
  obtain ⟨_, p⟩ := e.output.atOffset e.aligned w 16 64 (by decide) (by decide) (by decide)
  have final := out.put e p 5#64 (by decide) (by decide)
  refine .storeImm i421399 out.code rfl (atDst h.fixed _) p ?_
  refine .jmp i4213a1 final.code rfl (by decide) ?_
  exact rejectEnd (b := b) e h final err ⟨final.mark, data.keep (sep4_16 e), ptr.keep (sep8_16 e),
    (p.put _).toRead⟩

theorem badReserved0 (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x4213c0#64) (eax : Bits.zext 32 (b.gpr.get .rax) = t.raw.reserved0)
    (err : t.error = some .reserved0) : Exec c (ParsePost c a m t) b n := by
  refine fieldStart e h rip eax i4213c0 i4213c3 i4213c6 fun w out data ptr => ?_
  refine .jmp i4213ce out.code rfl (by decide) ?_
  exact reservedEnd (b := b) e h out data ptr err (fun _ h => h)

theorem badReserved1 (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x4213d8#64) (eax : Bits.zext 32 (b.gpr.get .rax) = t.raw.reserved1)
    (err : t.error = some .reserved1) : Exec c (ParsePost c a m t) b n := by
  refine fieldStart e h rip eax i4213d8 i4213db i4213de fun _ out data ptr => ?_
  exact reservedEnd (b := b) e h out data ptr err (fun _ h => h)

theorem emptyNames (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x42149e#64) (err : t.error = some .names) :
    Exec c (ParsePost c a m t) b n := by
  refine emitTag e h i42149e rip fun w₀ out₀ => ?_
  obtain ⟨_, p⟩ := e.output.atOffset e.aligned w₀ 8 64 (by decide) (by decide) (by decide)
  have out₁ := out₀.put e p 0x42aff7#64 (by decide) (by decide)
  obtain ⟨_, q⟩ := e.output.atOffset e.aligned (c.store w₀ (t.dst + 8#64) 0x42aff7#64)
    16 64 (by decide) (by decide) (by decide)
  have final := out₁.put e q 5#64 (by decide) (by decide)
  refine .storeImm i4214a1 out₀.code rfl (atDst h.fixed _) p ?_
  refine .jmp i4214a9 out₁.code rfl (by decide) ?_
  refine .storeImm i421399 out₁.code rfl (atDst h.fixed _) q ?_
  refine .jmp i4213a1 final.code rfl (by decide) ?_
  exact rejectEnd (b := b) e h final err ⟨final.mark, (p.put _).toRead.keep (sep8_16 e), (q.put _).toRead⟩

theorem emptyLevels (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x4214ae#64) (err : t.error = some .levels) :
    Exec c (ParsePost c a m t) b n := by
  refine emitTag e h i4214ae rip fun w₀ out₀ => ?_
  obtain ⟨_, p⟩ := e.output.atOffset e.aligned w₀ 8 64 (by decide) (by decide) (by decide)
  have out₁ := out₀.put e p 0x42affc#64 (by decide) (by decide)
  obtain ⟨_, q⟩ := e.output.atOffset e.aligned (c.store w₀ (t.dst + 8#64) 0x42affc#64)
    16 64 (by decide) (by decide) (by decide)
  have final := out₁.put e q 6#64 (by decide) (by decide)
  refine .storeImm i4214b1 out₀.code rfl (atDst h.fixed _) p ?_
  refine .storeImm i4214b9 out₁.code rfl (atDst h.fixed _) q ?_
  refine .jmp i4214c1 final.code rfl (by decide) ?_
  exact rejectEnd (b := b) e h final err ⟨final.mark, (p.put _).toRead.keep (sep8_16 e), (q.put _).toRead⟩

end X86Verify.Header
