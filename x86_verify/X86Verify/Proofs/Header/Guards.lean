import X86Verify.Proofs.Header.BadMagic
import X86Verify.Proofs.Header.Stage

/-! In program order, compare the length, all eight magic bytes, version, flags,
both reserved words and the two mandatory nonempty tables. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User X86.Insn Machine Code

variable {c : Context} {a b : IntRegs} {m n : Contents} {t : Call} {Q : Post}

private theorem Body.flags (h : Body c a m t b n) (pc : U64) {f : Flags} (df : f.df = b.flags.df) :
    Body c a m t ⟨b.gpr, pc, f⟩ n :=
  h.withRegs ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, df.trans h.fixed.df⟩

private theorem Body.rax (h : Body c a m t b n) (pc : U64) (v : Word) {f : Flags}
    (df : f.df = b.flags.df) : Body c a m t ⟨writeRegAt b.gpr .rax v, pc, f⟩ n :=
  h.withRegs ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, df.trans h.fixed.df⟩

private theorem Body.rcx (h : Body c a m t b n) (pc : U64) (v : Word) {f : Flags}
    (df : f.df = b.flags.df) : Body c a m t ⟨writeRegAt b.gpr .rcx v, pc, f⟩ n :=
  h.withRegs ⟨h.fixed.rsp, h.fixed.rbx, h.fixed.r12, h.fixed.r13, h.fixed.r15, df.trans h.fixed.df⟩

private theorem lengthGuard (n : U64) (f : Flags) :
    Cond.aboveOrEqual.holds (compareFlags n 64#64 f) = decide (64 ≤ n.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cond.holds, compareFlags, Bits.toNat]

private theorem byteGuard (signature : U64) :
    (Bits.ofBool 8 (decide (signature = magic)) == 0#8) = decide (signature ≠ magic) := by
  by_cases eq : signature = magic <;> simp [eq, Bits.ofBool, Bits.ofNat]

private theorem versionGuard (v : Word) (f : Flags) :
    Cond.notEqual.holds (compareFlags (Bits.zext 32 (Bits.zext 64 v)) 1#32 f) =
      decide (v ≠ 1#32) := by
  rw [lowWord, Cond.holds, cmpZero]
  simp

private theorem zeroGuard (v : Word) :
    (Bits.zext 32 (Bits.zext 64 v) == 0#32) = decide (v = 0#32) := by
  rw [lowWord, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

/-- One of the five MOV/TEST/JE triples in the parser. -/
private theorem testWord {pc p₁ p₂ next off d : U64} {bs₁ bs₂ bs₃} {dst : Gpr} {v : Word}
    (h : Body c a m t b n) (rip : b.rip = pc) (r14 : b.gpr.get .r14 = t.p)
    (read : FieldRead c n (t.p + d) v)
    (mov : Encoding programImage pc p₁
      (.move (.mov .b32 (.reg (.low dst) (.mem (operand .r14 d))))) bs₁)
    (test : Encoding programImage p₁ p₂
      (.arithmetic (.test .b32 (.reg (.low dst)) (.reg (.low dst)))) bs₂)
    (je : Encoding programImage p₂ next (.branch (.jcc .equal .b64 off)) bs₃)
    (low : (next + off).toNat < 2 ^ 47)
    (zero : ∀ f : Flags, f.df = b.flags.df → v = 0#32 →
      Exec c Q ⟨writeRegAt b.gpr dst v, next + off, f⟩ n)
    (nonzero : ∀ f : Flags, f.df = b.flags.df → v ≠ 0#32 →
      Exec c Q ⟨writeRegAt b.gpr dst v, next, f⟩ n) : Exec c Q b n := by
  refine Unaligned.load mov h.code rip ?_ read ?_
  · rw [addr_base, r14]
  refine Rule.test test h.code rfl fun f df zf => ?_
  refine .branch (v = 0#32) je h.code rfl low ?_ (zero f df) (nonzero f df)
  change f.zf = _
  rw [zf]
  change (Bits.zext 32 ((writeRegAt b.gpr dst v).get dst) == 0#32) = _
  rw [writeRegAt, Table.get_set, if_pos (beq_iff_eq.mpr rfl), regValue32]
  exact zeroGuard v

private theorem checkTables (e : ParseEntry c t a m) (h : Body c a m t b n)
    (wire : Inputs c n t.p t.raw) (rip : b.rip = 0x4213fa#64) (r14 : b.gpr.get .r14 = t.p)
    (checked : t.error = if t.raw.counts.names = 0#32 then some .names
      else if t.raw.counts.levels = 0#32 then some .levels else none) :
    Exec c (ParsePost c a m t) b n := by
  refine testWord h rip r14 wire.names i4213fa i4213fe i421400 (by decide) ?_ ?_
  · intro f df zero
    rw [if_pos zero] at checked
    exact emptyNames e (h.rax _ _ df) rfl checked
  intro f df names
  rw [if_neg names] at checked
  refine testWord (h.rax _ _ df) rfl r14 wire.levels i421406 i42140a i42140c (by decide) ?_ ?_
  · intro g dg zero
    rw [if_pos zero] at checked
    exact emptyLevels e ((h.rax _ _ df).rcx _ _ dg) rfl checked
  intro g dg levels
  rw [if_neg levels] at checked
  exact stage e ((h.rax _ _ df).rcx _ _ dg) wire rfl r14 rfl rfl checked

private theorem checkFields (e : ParseEntry c t a m) (h : Body c a m t b n)
    (wire : Inputs c n t.p t.raw) (rip : b.rip = 0x421383#64) (r14 : b.gpr.get .r14 = t.p)
    (checked : t.error =
      if t.raw.flags ≠ 0#32 then some .flags
      else if t.raw.reserved0 ≠ 0#32 then some .reserved0
      else if t.raw.reserved1 ≠ 0#32 then some .reserved1
      else if t.raw.counts.names = 0#32 then some .names
      else if t.raw.counts.levels = 0#32 then some .levels else none) :
    Exec c (ParsePost c a m t) b n := by
  refine testWord h rip r14 wire.flags i421383 i421387 i421389 (by decide) ?_ ?nonzero
  case nonzero =>
    intro f df bad
    rw [if_pos bad] at checked
    exact badFlags e (h.rax _ _ df) rfl (lowWord _) checked
  intro f df clean
  rw [if_neg (not_not_intro clean)] at checked
  refine testWord (h.rax _ _ df) rfl r14 wire.reserved0 i4213b8 i4213bc i4213be
    (by decide) ?_ ?nonzero
  case nonzero =>
    intro g dg bad
    rw [if_pos bad] at checked
    exact badReserved0 e ((h.rax _ _ df).rax _ _ dg) rfl (lowWord _) checked
  intro g dg clear
  rw [if_neg (not_not_intro clear)] at checked
  refine testWord ((h.rax _ _ df).rax _ _ dg) rfl r14 wire.reserved1
    i4213d0 i4213d4 i4213d6 (by decide) ?_ ?_
  · intro j dj last
    rw [if_neg (not_not_intro last)] at checked
    exact checkTables e (((h.rax _ _ df).rax _ _ dg).rax _ _ dj) wire rfl r14 checked
  · intro j dj bad
    rw [if_pos bad] at checked
    exact badReserved1 e (((h.rax _ _ df).rax _ _ dg).rax _ _ dj) rfl (lowWord _) checked

private theorem checkVersion (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x42137a#64) (r14 : b.gpr.get .r14 = t.p)
    (enough : 64 ≤ t.len.toNat) (good : t.raw.signature = magic) :
    Exec c (ParsePost c a m t) b n := by
  obtain ⟨input, apart, _⟩ := e.header enough
  have wire := keepWire input apart h.frame
  have checked := (show t.error = t.raw.error t.len from rfl)
  rw [Raw.error, if_neg (Nat.not_lt.mpr enough), if_neg (not_not_intro good)] at checked
  refine Unaligned.load i42137a h.code rip ?_ wire.version ?_
  · rw [addr_base, r14]
  refine .cmpImm i42137e h.code rfl ?_
  refine .branch (t.raw.version ≠ 1#32) i421381 h.code rfl (by decide)
    (versionGuard _ b.flags) ?_ ?_
  · intro bad
    rw [if_pos bad] at checked
    exact badVersion e (h.rax _ _ rfl) rfl (lowWord _) checked
  · intro present
    rw [if_neg present] at checked
    exact checkFields e (h.rax _ _ rfl) wire rfl r14 checked

private theorem afterMagic (e : ParseEntry c t a m) (h : Body c a m t b n)
    (rip : b.rip = 0x421376#64) (r14 : b.gpr.get .r14 = t.p)
    (enough : 64 ≤ t.len.toNat)
    (al : Bits.zext 8 (b.gpr.get .rax) = Bits.ofBool 8 (decide (t.raw.signature = magic)))
    (saved : Read c n (slot t.sp 17) t.raw.signature) : Exec c (ParsePost c a m t) b n := by
  refine Rule.test i421376 h.code rip fun f df zf => ?_
  refine .branch (t.raw.signature ≠ magic) i421378 h.code rfl (by decide) ?_ ?_ ?_
  · change f.zf = _
    rw [zf]
    change (Bits.zext 8 (b.gpr.get .rax) == 0#8) = _
    rw [al, byteGuard]
  · intro bad
    refine badMagic e (h.flags _ df) rfl saved ?_
    rw [Call.error, Raw.error, if_neg (Nat.not_lt.mpr enough), if_pos bad]
  · intro good
    exact checkVersion e (h.flags _ df) rfl r14 enough (Decidable.not_not.mp good)

theorem parseHeader_correct : ParseCorrect := by
  rintro c a m t _ _ ⟨rfl, rfl, e⟩
  refine prologue e fun b n h rip rsi rdx => ?_
  refine .cmpImm i421340 h.code rip ?_
  refine .branch (64 ≤ t.len.toNat) i421344 h.code rfl (by decide) ?_ ?_ ?_
  · change Cond.aboveOrEqual.holds (compareFlags (b.gpr.get .rdx) 64#64 b.flags) = _
    rw [rdx, lengthGuard]
  · intro enough
    refine checkMagic e (h.flags _ rfl) enough rfl rsi ?_
    exact fun z u after pc p al saved => afterMagic e after pc p enough al saved
  · intro short
    refine truncated e (h.flags _ rfl) rfl rdx ?_
    rw [Call.error, Raw.error, if_pos (Nat.lt_of_not_ge short)]

end X86Verify.Header
