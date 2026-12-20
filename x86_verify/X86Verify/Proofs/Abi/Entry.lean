import X86Verify.Proofs.Abi.Frame
import X86Verify.Proofs.Abi.Code
import X86Verify.Machine.Arithmetic
import X86Verify.Machine.Control

/-! Save the six nonvolatile registers and call the actual layout guard. -/
namespace X86Verify.Abi
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c : Context} {x : Call} {a b : IntRegs} {m n : Contents}
    {k : Nat} {pc next : U64} {bytes : List Byte} {r : Answer}

/-- While pushing the callee-saved registers, only RSP changes. -/
structure Saving (c : Context) (x : Call) (a : IntRegs) (m : Contents) (k : Nat) (pc : U64)
    (b : IntRegs) (n : Contents) : Prop where
  spills : Spills c x a m k n
  rip : b.rip = pc
  rsp : b.gpr.get .rsp = slot x.sp k
  kept : ∀ g : Gpr, g ≠ .rsp → b.gpr.get g = a.gpr.get g
  df : b.flags.df = a.flags.df

private theorem spill (small : k < 6)
    (enc : Encoding programImage pc next (.stack (.push .b64 (.reg (.low (savedReg (k+1)))))) bytes) :
    Triple c (Saving c x a m k pc) (Saving c x a m (k+1) next) := by
  intro b n h
  have fit : k + 1 ≤ 32 + x.depth := by omega
  obtain ⟨_, held⟩ := h.spills.stack.cells (k+1) (by omega) fit
  have reg : savedReg (k+1) ≠ .rsp := by
    unfold savedReg
    split <;> decide
  refine .push enc h.spills.code h.rip (h.rsp.trans (slot_next x.sp k).symm) held ?_
  rw [h.kept _ reg]
  refine .done ⟨h.spills.push small, rfl, rfl, ?_, h.df⟩
  intro g ne
  simp [Table.get_set, ne, h.kept _ ne]

private theorem saveAll :
    Triple c (Pre c x a m) (Saving c x a m 6 0x40d608#64) := by
  intro b n h
  rw [h.regs, h.mem]
  have start : Saving c x a m 0 0x40d5fe#64 a m :=
    ⟨⟨h.code, h.stack, fun i hi le => by omega, .refl⟩, h.rip, by simpa using h.rsp,
      fun _ _ => rfl, rfl⟩
  exact ((spill (k := 0) (by decide) i40d5fe).seq
    ((spill (k := 1) (by decide) i40d5ff).seq
    ((spill (k := 2) (by decide) i40d601).seq
    ((spill (k := 3) (by decide) i40d603).seq
    ((spill (k := 4) (by decide) i40d605).seq
     (spill (k := 5) (by decide) i40d607)))))) a m start

/-- The arguments needed by the checker are kept live across the layout call. -/
structure Checked (c : Context) (x : Call) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  spills : Spills c x a m 6 n
  rip : b.rip = 0x40d629#64
  rsp : b.gpr.get .rsp = slot x.sp 29
  al : Bits.zext 8 (b.gpr.get .rax) = if x.valid then 1#8 else 0#8
  rbx : b.gpr.get .rbx = x.out
  rbp : Bits.zext 32 (b.gpr.get .rbp) = x.memo
  r12 : b.gpr.get .r12 = x.len
  r13 : b.gpr.get .r13 = x.input
  r14 : b.gpr.get .r14 = x.words
  r15 : b.gpr.get .r15 = x.arena
  forward : b.flags.df = false

theorem reserve (sp : U64) : slot sp 6 - 184#64 = slot sp 29 := by
  rw [slot, BitVec.sub_sub]
  rfl

theorem releaseStack (sp : U64) : slot sp 29 + 184#64 = slot sp 6 := by
  rw [← reserve, BitVec.sub_add_cancel]

theorem word_back (v : Word) : Bits.zext 32 (Bits.zext 64 v) = v := by
  simp [Bits.zext]

/-- Use the actual post-CALL registers and memory as the layout guard's
    initial state. This keeps both occurrences of the state synchronized. -/
private theorem checkLayout (layout : Layout.Correct)
    (pre : Layout.Pre c b n (slot x.sp 30) 0x40d629#64 x.input x.len x.arena x.words x.out b n)
    (k : ∀ f t, Layout.Returned b n (slot x.sp 30) 0x40d629#64 x.input x.len x.arena x.words
      x.out f t → Checked c x a m f t) : Exec c (Checked c x a m) b n :=
  (layout c b n _ _ _ _ _ _ _ b n pre).mono k

private theorem enterLayout (layout : Layout.Correct) (base : Pre c x a m a m)
    (p : Saving c x a m 6 0x40d608#64 b n) :
    Exec c (Checked c x a m) b n := by
  have code := p.spills.code
  have input := (p.kept .rdi (by decide)).trans base.rdi
  have len := (p.kept .rsi (by decide)).trans base.rsi
  have arena := (p.kept .rdx (by decide)).trans base.rdx
  have words := (p.kept .rcx (by decide)).trans base.rcx
  have out := (p.kept .r9 (by decide)).trans base.r9
  have memo : Bits.zext 32 (b.gpr.get .r8) = x.memo := by
    rw [p.kept .r8 (by decide), base.r8]
  have room : 30 ≤ 32 + x.depth := by omega
  obtain ⟨_, held⟩ := p.spills.stack.cells 30 (by decide) room
  have sp : b.gpr.get .rsp - 184#64 = slot x.sp 30 + 8#64 := by
    rw [p.rsp, reserve, slot_next x.sp 29]
  refine .sumImm .sub i40d608 code p.rip ?_
  refine .mov i40d60f code rfl ?_
  refine .mov i40d612 code rfl ?_
  refine .mov i40d615 code rfl ?_
  refine .mov i40d618 code rfl ?_
  refine .mov i40d61b code rfl ?_
  refine .mov i40d61e code rfl ?_
  refine .mov i40d621 code rfl ?_
  refine .call i40d624 code rfl sp held (by decide) ?_
  have saved := p.spills.put (by decide : 6 < 30) room 0x40d629#64
  refine checkLayout layout ?_ ?_
  · exact ⟨rfl, rfl, rfl, saved.code, rfl, (held.put _).toRead, by decide,
      input, len, arena, words, out⟩
  intro f t h
  refine ⟨h.mem.symm ▸ saved, h.rip, h.rsp.trans (slot_next x.sp 29), h.al,
    (h.kept .rbx (by decide)).trans out, ?_, (h.kept .r12 (by decide)).trans len,
    (h.kept .r13 (by decide)).trans input, (h.kept .r14 (by decide)).trans words,
    (h.kept .r15 (by decide)).trans arena, h.df.trans (p.df.trans base.forward)⟩
  rw [h.kept .rbp (by decide)]
  exact (word_back _).trans memo

theorem enter (layout : Layout.Correct) :
    Triple c (Pre c x a m) (Checked c x a m) := by
  intro b n h
  have base : Pre c x a m a m := by
    have hb := h.regs
    have hn := h.mem
    subst b n
    exact h
  exact (saveAll b n h).bind fun _ _ step => enterLayout layout base step

end X86Verify.Abi
