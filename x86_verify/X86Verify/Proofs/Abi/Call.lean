import X86Verify.Proofs.Abi.Return

/-! Call the scalar checker with the correct Rust ABI and recover the
addresses used for the public result. Only the interior CALL has a premise. -/
namespace X86Verify.Abi
open X86 X86.User Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c : Context} {x : Call} {a b : IntRegs} {m n : Contents} {r : Answer}

/-- At the first result load, the original outgoing argument slots are dead. -/
structure Result (c : Context) (x : Call) (r : Answer) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  live : Live c x a m n
  rip : b.rip = 0x40d653#64
  rsp : b.gpr.get .rsp = slot x.sp 29
  rbx : b.gpr.get .rbx = x.out
  rbp : b.gpr.get .rbp = x.result
  fields : RustResult c n x r

private theorem useCore (valid : x.valid) (storage : Buffers c m x)
    (core : CoreRefines c x r) (h : CorePre c x b n) (live : Live c x a m n)
    (rbx : b.gpr.get .rbx = x.out) (rbp : b.gpr.get .rbp = x.result) :
    Exec c (Run c (Result c x r a m)) b n := by
  refine .done ((core b n h).bind ?_)
  intro t u post
  have next := live.afterCore valid storage post.code post.outside
  obtain ⟨_, ptr⟩ := next.stack.cells 31 (by decide) (by omega)
  obtain ⟨_, len⟩ := next.stack.cells 30 (by decide) (by omega)
  refine .lift ?_
  refine .pop i40d651 post.code post.rip post.rsp ptr.toRead ?_
  refine .pop i40d652 post.code rfl (slot_next _ 30) len.toRead ?_
  exact .done ⟨next, rfl, slot_next _ 29, post.rbx.trans rbx, post.rbp.trans rbp, post.result⟩

/-- Live caller state and the actual Rust arguments at the CALL target. -/
structure AtCore (c : Context) (x : Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  entry : CorePre c x b n
  live : Live c x a m n
  rbx : b.gpr.get .rbx = x.out
  rbp : b.gpr.get .rbp = x.result

/-- On a successful layout check, set up the result pointer, two input
slices, config, and an empty output name slice (aligned dangling pointer 4). -/
theorem callCore (valid : x.valid) (storage : Buffers c m x)
    (h : Checked c x a m b n) (f : Flags) (forward : f.df = false) :
    Exec c (AtCore c x a m) ⟨b.gpr, 0x40d631#64, f⟩ n := by
  have code := h.spills.code
  have room30 : 30 ≤ 32 + x.depth := by omega
  have room31 : 31 ≤ 32 + x.depth := by omega
  have room32 : 32 ≤ 32 + x.depth := by omega
  obtain ⟨_, len⟩ := h.spills.stack.cells 30 (by decide) room30
  have l := h.spills.put (by decide : 6 < 30) room30 0#64
  obtain ⟨_, ptr⟩ := l.stack.cells 31 (by decide) room31
  have p := l.put (by decide : 6 < 31) room31 4#64
  obtain ⟨_, ret⟩ := p.stack.cells 32 (by decide) room32
  have q := p.put (by decide : 6 < 32) room32 0x40d651#64
  have area : addr (b.gpr.set .r9 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .rbp)))) .rsp 8#64 =
      x.result := by
    rw [addr_base]
    change b.gpr.get .rsp + 8#64 = _
    rw [h.rsp, slot_next x.sp 28]
    rfl
  refine .mov i40d631 code rfl ?_
  refine .lea i40d634 code rfl ?_
  refine .mov i40d639 code rfl ?_
  refine .mov i40d63c code rfl ?_
  refine .mov i40d63f code rfl ?_
  refine .mov i40d642 code rfl ?_
  refine .mov i40d645 code rfl ?_
  refine .pushImm i40d648 code rfl (h.rsp.trans (slot_next x.sp 29).symm) len ?_
  refine .pushImm i40d64a l.code rfl (slot_next x.sp 30).symm ptr ?_
  refine .call i40d64c p.code rfl (slot_next x.sp 31).symm ret (by decide) ?_
  refine .done ⟨?_, q.live, h.rbx, area⟩
  refine ⟨valid, storage.restore q.frame, q.stack, q.code, rfl, rfl, (ret.put _).toRead,
    area, h.r13, h.r12, h.r15, h.r14, (word_back _).trans h.rbp, ?_, ?_, forward⟩
  · exact (ptr.put _).toRead.keep (p.stack.separate room31 room32 (by decide))
  · exact ((len.put _).toRead.keep (l.stack.separate room30 room31 (by decide))).keep
      (p.stack.separate room30 room32 (by decide))

theorem invoke (valid : x.valid) (storage : Buffers c m x) (core : CoreRefines c x r)
    (h : Checked c x a m b n) (f : Flags) (forward : f.df = false) :
    Exec c (Run c (Result c x r a m)) ⟨b.gpr, 0x40d631#64, f⟩ n := by
  refine (callCore valid storage h f forward).bind ?_
  intro _ _ cut
  exact useCore valid storage core cut.entry cut.live cut.rbx cut.rbp

open X86.User.WpEnv X86.Insn in
private theorem testForward {Q : Post} {image : Machine.Image} {pc next : U64}
    {bytes : List Byte} {sz : Size} {dst : Gpr}
    (enc : Encoding image pc next
      (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : ∀ f : Flags, f.zf = (readRegAt a.gpr sz dst == 0#sz.bits) → f.df = a.flags.df →
      Exec c Q ⟨a.gpr, next, f⟩ m) : Exec c Q a m := by
  have rule {s : WpEnv} {b : IntRegs} {x : InstrState} {R : Post}
      (finish : ∀ f : Flags, f.zf = (readRegAt b.gpr sz dst == 0#sz.bits) → f.df = b.flags.df →
        R ⟨b.gpr, b.rip, f⟩ x.mem) :
      s.Computes (.arithmetic (.test sz (.reg (.low dst)) (.reg (.low dst)))) b x R := by
    rintro r _ rfl
    rw [← BitVec.and_self (x := readRegAt _ sz dst)] at finish
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, finish _ ?_ ?_⟩ <;> rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, finish _ ?_ ?_⟩⟩ <;> rfl
  refine Exec.compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact rule k

private theorem branchLayout {Q : Post} (h : Checked c x a m b n)
    (fail : ∀ _ : ¬ x.valid, ∀ f, Exec c Q ⟨b.gpr, 0x40d6bd#64, f⟩ n)
    (pass : x.valid → ∀ f : Flags, f.df = false → Exec c Q ⟨b.gpr, 0x40d631#64, f⟩ n) :
    Exec c Q b n := by
  refine testForward i40d629 h.spills.code h.rip ?_
  intro f zero df
  refine .branch (¬ x.valid) i40d62b h.spills.code rfl (by decide) ?_ ?_ ?_
  · change f.zf = _
    rw [zero]
    change (Bits.zext 8 (b.gpr.get .rax) == 0#8) = _
    rw [h.al]
    by_cases valid : x.valid <;> simp [valid]
  · exact fun bad => fail bad f
  · exact fun ok => pass (Decidable.byContradiction ok) f (df.trans h.forward)

/-- No assumption on the Rust body is needed to reach it. -/
theorem reaches (layout : Layout.Correct) (valid : x.valid) :
    Triple c (Pre c x a m) (CorePre c x) := by
  intro u w pre
  refine (enter layout u w pre).bind fun _ _ h => branchLayout h ?_ ?_
  · exact fun bad => (bad valid).elim
  · exact fun ok f df => (callCore ok (pre.storage ok) h f df).mono fun _ _ cut => cut.entry

/-- A failing guard jumps over both the entire Rust call and all output stores. -/
theorem dispatch (h : Checked c x a m b n) (storage : x.valid → Buffers c m x)
    (core : x.valid → CoreRefines c x r)
    (pack : x.valid → Buffers c m x → Triple c (Result c x r a m) (Ready c x r a m)) :
    Exec c (Run c (Ready c x r a m)) b n := by
  refine branchLayout h ?_ ?_
  · intro bad f
    exact (invalidLayout (r := r) (b := ⟨b.gpr, 0x40d6bd#64, f⟩) bad h.spills rfl h.rsp).mono
      fun _ _ post => Run.done post
  · intro yes f df
    exact (invoke yes (storage yes) (core yes) h f df).mono fun _ _ run =>
      run.resume (pack yes (storage yes))

end X86Verify.Abi
