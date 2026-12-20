import X86Verify.Proofs.Header.Load
import X86Verify.Proofs.Header.Compare

/-! SysV stack layout, register saves, the common return sequence, and the inner call
to the byte-comparison helper. All postconditions are about the loaded x86 instructions. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User X86.Insn Machine Code

/-- The bytes below the three saved registers that may be reused for calls and local data. -/
def Local (sp : U64) (la : Nat) : Prop := sp.toNat - 144 ≤ la ∧ la < sp.toNat - 24

structure Saves (c : Context) (a : IntRegs) (t : Call) (m : Contents) : Prop where
  rbp : Read c m (slot t.sp 1) (a.gpr.get .rbp)
  r14 : Read c m (slot t.sp 2) (a.gpr.get .r14)
  rbx : Read c m (slot t.sp 3) (a.gpr.get .rbx)

structure Fixed (a : IntRegs) (t : Call) (b : IntRegs) : Prop where
  rsp : b.gpr.get .rsp = slot t.sp 17
  rbx : b.gpr.get .rbx = t.dst
  r12 : b.gpr.get .r12 = a.gpr.get .r12
  r13 : b.gpr.get .r13 = a.gpr.get .r13
  r15 : b.gpr.get .r15 = a.gpr.get .r15
  df : b.flags.df = a.flags.df

structure Body (c : Context) (a : IntRegs) (m : Contents) (t : Call)
    (b : IntRegs) (m' : Contents) : Prop where
  code : programImage.Loaded c m'
  fixed : Fixed a t b
  saves : Saves c a t m'
  frame : Outside c m m' (Scratch t.sp 18)

variable {c : Context} {a b : IntRegs} {m n n' : Contents} {t : Call} {Q : Post}

theorem stackOutside (e : ParseEntry c t a m) {i : Nat} (bottom : 4 ≤ i) (top : i ≤ 18)
    (n : Contents) (v : U64) : Outside c n (c.store n (slot t.sp i) v) (Local t.sp) := by
  have := e.stack.room
  refine .store fun j bound => ?_
  rw [Local, e.stack.slotNat top]
  omega

theorem localOutside (out : Outside c n n' (Local t.sp)) : Outside c n n' (Scratch t.sp 18) :=
  out.weaken fun la h => by unfold Local at h; unfold Scratch; omega

theorem Saves.keep {allowed : Nat → Prop} (h : Saves c a t n) (e : ParseEntry c t a m)
    (out : Outside c n n' allowed)
    (disjoint : ∀ la, t.sp.toNat - 24 ≤ la → la < t.sp.toNat → ¬ allowed la) :
    Saves c a t n' := by
  have hold {i : Nat} {v : U64} (pos : 0 < i) (bound : i ≤ 3) (old : Read c n (slot t.sp i) v) :
      Read c n' (slot t.sp i) v := by
    have := e.stack.room
    refine out.read old fun j small => ?_
    rw [e.stack.slotNat (by omega)]
    exact disjoint _ (by omega) (by omega)
  exact ⟨hold (by decide) (by decide) h.rbp, hold (by decide) (by decide) h.r14,
    hold (by decide) (by decide) h.rbx⟩

theorem Body.afterLocal (h : Body c a m t b n) (e : ParseEntry c t a m) {b' : IntRegs}
    (out : Outside c n n' (Local t.sp)) (code : programImage.Loaded c n') (fixed : Fixed a t b') :
    Body c a m t b' n' := by
  refine ⟨code, fixed, h.saves.keep e out ?_, h.frame.trans (localOutside out)⟩
  intro la lo _ bad
  exact Nat.not_le_of_lt bad.2 lo

theorem Body.withRegs (h : Body c a m t b n) {b' : IntRegs} (fixed : Fixed a t b') :
    Body c a m t b' n := ⟨h.code, fixed, h.saves, h.frame⟩

theorem prologue (e : ParseEntry c t a m)
    (k : ∀ b n, Body c a m t b n → b.rip = 0x421340#64 → b.gpr.get .rsi = t.p →
      b.gpr.get .rdx = t.len → Exec c Q b n) : Exec c Q a m := by
  obtain ⟨_, s₁⟩ := e.stack.cells 1 (by decide) (by decide)
  have rsp₁ := e.rsp.trans ((slot_next t.sp 0).trans (slot_zero t.sp)).symm
  have code₁ := s₁.loaded e.code (a.gpr.get .rbp)
  have stack₁ := e.stack.put (i := 1) (by decide) (by decide) (a.gpr.get .rbp)
  have out₁ := e.stack.store (i := 1) (x := a.gpr.get .rbp) (by decide) (by decide)
  obtain ⟨_, s₂⟩ := stack₁.cells 2 (by decide) (by decide)
  have code₂ := s₂.loaded code₁ (a.gpr.get .r14)
  have stack₂ := stack₁.put (i := 2) (by decide) (by decide) (a.gpr.get .r14)
  have out₂ := stack₁.store (i := 2) (x := a.gpr.get .r14) (by decide) (by decide)
  obtain ⟨_, s₃⟩ := stack₂.cells 3 (by decide) (by decide)
  have code₃ := s₃.loaded code₂ (a.gpr.get .rbx)
  have out₃ := stack₂.store (i := 3) (x := a.gpr.get .rbx) (by decide) (by decide)
  have saved₁ := (s₁.put (a.gpr.get .rbp)).toRead
  have saved₂ := (s₂.put (a.gpr.get .r14)).toRead
  have saved₃ := (s₃.put (a.gpr.get .rbx)).toRead
  have keep₁ := saved₁.keep (u := a.gpr.get .r14)
    (e.stack.separate (i := 1) (j := 2) (by decide) (by decide) (by decide))
  have saved : Saves c a t _ := ⟨keep₁.keep (u := a.gpr.get .rbx)
      (e.stack.separate (i := 1) (j := 3) (by decide) (by decide) (by decide)),
    saved₂.keep (u := a.gpr.get .rbx) (e.stack.separate (i := 2) (j := 3) (by decide) (by decide) (by decide)), saved₃⟩
  refine .push i421335 e.code e.rip rsp₁ s₁ ?_
  refine .push i421336 code₁ rfl (slot_next t.sp 1).symm s₂ ?_
  refine .push i421338 code₂ rfl (slot_next t.sp 2).symm s₃ ?_
  refine .sumImm .sub i421339 code₃ rfl ?_
  refine .mov i42133d code₃ rfl ?_
  exact k _ _ ⟨code₃, ⟨slot_slot t.sp 3 14, e.rdi, rfl, rfl, rfl, rfl⟩, saved,
    (out₁.trans out₂).trans out₃⟩ rfl e.rsi e.rdx

theorem epilogue (e : ParseEntry c t a m) (code : programImage.Loaded c n)
    (fixed : Fixed a t b) (saved : Saves c a t n) (frame : Outside c m n (ParseWrites t))
    (rip : b.rip = 0x4213ee#64) (k : ∀ z, ParseReturn c a m t z n → Q z n) :
    Exec c Q b n := by
  have off := e.separate
  have ra : Read c n t.sp t.ret := by
    refine frame.read e.stack.ra fun j lt => ?_
    unfold ParseWrites Scratch Region
    unfold OffStack at off
    omega
  have pop₃ : b.gpr.get .rsp + 112#64 = slot t.sp 3 := by
    rw [fixed.rsp]
    exact slotOffset (j := 17) (k := 14) (by decide)
  refine .mov i4213ee code rip ?_
  refine .sumImm .add i4213f1 code rfl ?_
  refine .pop i4213f5 code rfl pop₃ saved.rbx ?_
  refine .pop i4213f6 code rfl (slot_next t.sp 2) saved.r14 ?_
  refine .pop i4213f8 code rfl (slot_next t.sp 1) saved.rbp ?_
  refine .ret i4213f9 code rfl ((slot_next t.sp 0).trans (slot_zero t.sp)) ra e.stack.low (.done ?_)
  exact k _ ⟨rfl, rfl, fixed.rbx, ⟨rfl, rfl, fixed.r12, fixed.r13, rfl, fixed.r15, fixed.df⟩,
    code, frame⟩

theorem outputReturn (e : ParseEntry c t a m) (h : Body c a m t b n) {z}
    (code : programImage.Loaded c n') (out : Outside c n n' (Region t.dst 56))
    (fixed : Fixed a t z) (rip : z.rip = 0x4213ee#64)
    (k : ∀ w, ParseReturn c a m t w n' → Q w n') : Exec c Q z n' := by
  have off := e.separate
  refine epilogue e code fixed (h.saves.keep e out ?_)
    ((h.frame.weaken fun _ h => Or.inl h).trans (out.weaken fun _ h => Or.inr h)) rip k
  intro la lo hi
  unfold OffStack at off
  unfold Region
  omega

/-- From JAE's target through the real CALL, loop and RET. -/
theorem checkMagic (e : ParseEntry c t a m) (h : Body c a m t b n)
    (valid : 64 ≤ t.len.toNat) (rip : b.rip = 0x42135a#64) (rsi : b.gpr.get .rsi = t.p)
    (k : ∀ z w, Body c a m t z w → z.rip = 0x421376#64 → z.gpr.get .r14 = t.p →
      Bits.zext 8 (z.gpr.get .rax) = Bits.ofBool 8 (decide (t.raw.signature = magic)) →
      Read c w (slot t.sp 17) t.raw.signature → Exec c Q z w) : Exec c Q b n := by
  obtain ⟨wire, apart, ro, safe⟩ := e.header valid
  have start := keepWire wire apart h.frame
  obtain ⟨_, tmp₀⟩ := e.stack.cells 17 (by decide) (by decide)
  obtain ⟨_, tmp⟩ := tmp₀.refresh n
  have stack₁ := tmp.put t.raw.signature
  have code₁ := tmp.loaded h.code t.raw.signature
  have out₁ := stackOutside e (i := 17) (by decide) (by decide) n t.raw.signature
  obtain ⟨_, below⟩ := e.stack.cells 18 (by decide) (by decide)
  obtain ⟨_, next⟩ := below.refresh (c.store n (slot t.sp 17) t.raw.signature)
  let n₁ := c.store n (slot t.sp 17) t.raw.signature
  let n₂ := c.store n₁ (slot t.sp 18) 8#64
  have code₂ := next.loaded code₁ 8#64
  have pushed := next.put 8#64
  have out₂ := stackOutside e (i := 18) (by decide) (by decide) n₁ 8#64
  have code₃ := pushed.loaded code₂ 0x421376#64
  have called := pushed.put 0x421376#64
  have out₃ := stackOutside e (i := 18) (by decide) (by decide) n₂ 0x421376#64
  have scratch := (out₁.trans out₂).trans out₃
  have apart₁ := e.stack.separate (i := 17) (j := 18) (by decide) (by decide) (by decide)
  have input := (stack₁.toRead.keep (u := 8#64) apart₁).keep (u := 0x421376#64) apart₁
  have expected := magic_read ro safe (h.frame.trans (localOutside scratch))
  refine .mov i42135a h.code rip ?_
  refine Unaligned.load i42135d h.code rfl ?_ start.signature ?_
  · rw [addr_base, BitVec.add_zero]; exact rsi
  refine .mov i421360 h.code rfl ?_
  refine .store i421363 h.code rfl ?_ tmp (v := t.raw.signature) rfl ?_
  · rw [addr_base, BitVec.add_zero]; exact h.fixed.rsp
  refine .pushImm i421366 code₁ rfl (h.fixed.rsp.trans (slot_next t.sp 17).symm) next ?_
  refine .pop i421368 code₂ rfl rfl pushed.toRead ?_
  refine .movImm i421369 code₂ rfl ?_
  refine .mov i42136e code₂ rfl ?_
  refine .call i421371 code₂ rfl rfl pushed (by decide) ?_
  refine Exec.bind (compareMagic code₃ rfl rfl called.toRead (by decide)
    h.fixed.rsp rfl rfl rfl input expected) ?_
  rintro z w done
  have mem := done.memory
  subst w
  refine k z _ (h.afterLocal e scratch code₃ ?_) done.rip (done.kept.r14.trans rsi) done.al input
  exact ⟨done.rsp.trans (slot_next t.sp 17), done.kept.rbx.trans h.fixed.rbx,
    done.kept.r12.trans h.fixed.r12, done.kept.r13.trans h.fixed.r13,
    done.kept.r15.trans h.fixed.r15, done.kept.df.trans h.fixed.df⟩

end X86Verify.Header
