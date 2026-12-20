import X86Verify.Proofs.MemoTable.Compare

/-! The complete four-way lookup loop, including all rejection edges. -/
namespace X86Verify.MemoTable.Lookup
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

structure Args (a : IntRegs) (t : Call) (b : IntRegs) : Prop where
  high : High a b
  rsp : b.gpr.get .rsp = slot t.sp 9
  table : b.gpr.get .r14 = t.table
  data : b.gpr.get .rdi = t.ptr
  x : Bits.zext 32 (b.gpr.get .r13) = t.key.x
  y : Bits.zext 32 (b.gpr.get .r12) = t.key.y
  lo : Bits.zext 32 (b.gpr.get .r8) = t.key.lo
  hi : Bits.zext 32 (b.gpr.get .rax) = t.key.hi
  epoch : Bits.zext 32 (b.gpr.get .rbp) = t.key.epoch

structure At (a : IntRegs) (t : Call) (i : Nat) (b : IntRegs) : Prop extends Args a t b where
  index : b.gpr.get .rsi = Bits.ofNat 64 i
  ptr : b.gpr.get .rcx = cursor t.ptr i

def Finish (a : IntRegs) (t : Call) (s : Bucket) (m : Contents) (choice : MemoTable.Choice) : Post :=
  fun b n => n = m ∧ Args a t b ∧
    match choice with
    | .miss _ => b.rip = 0x4237e7#64
    | .hit i => b.rip = 0x423800#64 ∧ b.gpr.get .rsi = Bits.ofNat 64 i.val ∧
        Bits.zext 32 (b.gpr.get .rbx) = (s i).metadata

variable {c : Context} {a b d : IntRegs} {m : Contents} {t : Call} {s : Bucket}
    {index : Nat} {Q : Post}

private theorem At.keep (h : At a t index b) (kept : Preserved b d [.rbx, .rdx]) :
    At a t index d := by
  have hi := h.high.trans (keptHigh kept (by decide))
  refine ⟨⟨hi, (kept .rsp (by decide)).trans h.rsp, (kept .r14 (by decide)).trans h.table,
    (kept .rdi (by decide)).trans h.data, ?_, ?_, ?_, ?_, ?_⟩,
    (kept .rsi (by decide)).trans h.index, (kept .rcx (by decide)).trans h.ptr⟩
  · rw [kept .r13 (by decide), h.x]
  · rw [kept .r12 (by decide), h.y]
  · rw [kept .r8 (by decide), h.lo]
  · rw [kept .rax (by decide), h.hi]
  · rw [kept .rbp (by decide), h.epoch]

private theorem advance (code : programImage.Loaded c m) (rip : b.rip = 0x4237de#64)
    (h : At a t index b)
    (k : ∀ d : IntRegs, d.rip = 0x4237af#64 → At a t (index+1) d → Exec c Q d m) :
    Exec c Q b m := by
  refine incReg i4237de code rip fun _ => ?_
  refine Exec.sumImm .add i4237e1 code rfl ?_
  refine Exec.jmp i4237e5 code rfl (by decide) ?_
  refine k _ rfl ⟨⟨h.high.trans ?_, h.rsp, h.table, h.data, h.x, h.y, h.lo, h.hi, h.epoch⟩, ?_, ?_⟩
  · preserve_high
  · change b.gpr.get .rsi + 1#64 = _
    rw [h.index, index_step]
  · change b.gpr.get .rcx + 20#64 = _
    rw [h.ptr, cursor_step]

/-- The XOR and mask compare exactly the 29 generation bits. -/
private theorem generationEq (x y : Word) :
    (((x ^^^ y) &&& 0x1fffffff#32) == 0#32) =
      ((x &&& 0x1fffffff#32) == (y &&& 0x1fffffff#32)) := by
  have dist (z : Word) : (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases z.getLsbD j <;> simp
  apply Bool.eq_iff_iff.2
  rw [dist, beq_iff_eq, beq_iff_eq, BitVec.xor_eq_zero_iff]

private theorem inspect (i : WayNo) (free : Option WayNo)
    (code : programImage.Loaded c m) (row : Row c m (wayAddr t.ptr i) (s i))
    (rip : b.rip = 0x4237b5#64) (h : At a t i.val b)
    (again : ∀ free' (d : IntRegs), scan s t.key i.val free = scan s t.key (i.val+1) free' →
      d.rip = 0x4237de#64 → At a t i.val d →
      Exec c (Finish a t s m (scan s t.key i.val free)) d m) :
    Exec c (Finish a t s m (scan s t.key i.val free)) b m := by
  refine Exec.load i4237b5 code rip ?_ row.metadata.toRead ?_
  · rw [addr_base, BitVec.add_zero, h.ptr]; rfl
  refine testSign i4237b7 code rfl fun f sf => ?_
  have sign : f.sf = Bits.msb (s i).metadata := sf.trans (congrArg Bits.msb (dword _))
  refine Exec.jcc i4237b9 code rfl (by decide) ?_ ?_
  · intro clear
    change (!f.sf) = true at clear
    rw [sign, Bool.not_eq_true'] at clear
    refine again _ _ (scan_stale i free (by simp [Way.live, clear])) rfl (h.keep ?_)
    intro g ng; cases g <;> simp at ng <;> rfl
  intro occupied
  change (!f.sf) = false at occupied
  rw [sign, Bool.not_eq_false'] at occupied
  refine Exec.mov i4237bb code rfl ?_
  refine aluReg i4237bd code rfl fun _ _ => ?_
  refine aluImm i4237bf code rfl fun f' zf => ?_
  have live : f'.zf = (s i).live t.key := by
    change f'.zf = ((Bits.zext 32 (Bits.zext 64
      (Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 (s i).metadata))) ^^^
       Bits.zext 32 (b.gpr.get .rbp))) &&& 0x1fffffff#32) == 0#32) at zf
    simp only [dword, h.epoch, generationEq] at zf
    simp only [Way.live, occupied, Bool.true_and, Key.generation, zf]
  refine Exec.jcc i4237c5 code rfl (by decide) ?_ ?_
  · intro mismatch
    change (!f'.zf) = true at mismatch
    rw [live, Bool.not_eq_true'] at mismatch
    refine again _ _ (scan_stale i free mismatch) rfl (h.keep ?_)
    intro g ng; cases g <;> simp at ng <;> rfl
  intro current
  change (!f'.zf) = false at current
  rw [live, Bool.not_eq_false'] at current
  refine lookupCmp.run (k := t.key) code rfl h.ptr row h.x h.y h.lo h.hi ?_ ?_
  · intro same _
    rw [scan_hit i free current same]
    refine .done ⟨rfl, ⟨h.high.trans ?_, h.rsp, h.table, h.data, h.x, h.y,
      h.lo, h.hi, h.epoch⟩, rfl, h.index, dword _⟩
    preserve_high
  · intro diff _
    refine again _ _ (scan_skip i free current diff) rfl (h.keep ?_)
    intro g ng; cases g <;> simp at ng <;> rfl

/-- Exactly one iteration is retired for each non-matching way. The equality
test at four exits before dereferencing the cursor beyond the set. -/
theorem loop {b : IntRegs} (code : programImage.Loaded c m) (rows : Rows c m t.ptr s)
    (i : Nat) (bound : i ≤ 4) (free : Option WayNo)
    (rip : b.rip = 0x4237af#64) (h : At a t i b) :
    Exec c (Finish a t s m (scan s t.key i free)) b m := by
  refine Exec.cmpImm i4237af code rip ?_
  refine Exec.branch (i = 4) i4237b3 code rfl (by decide) ?_ ?_ ?_
  · change Cond.equal.holds (compareFlags (b.gpr.get .rsi) 4#64 b.flags) = _
    rw [h.index]
    exact atEnd bound _
  · intro done
    subst i
    rw [scan_done]
    refine .done ⟨rfl, ⟨h.high.trans ?_, h.rsp, h.table, h.data, h.x, h.y, h.lo,
      h.hi, h.epoch⟩, rfl⟩
    preserve_high
  intro more
  have lt : i < 4 := by omega
  let j : WayNo := ⟨i, lt⟩
  refine inspect j free code (rows j) rfl (h.keep (by intro _ _; rfl)) ?_
  intro free' d eq target inv
  change scan s t.key i free = scan s t.key (i+1) free' at eq
  rw [eq]
  refine advance code target inv fun _ pc inv' => ?_
  exact loop code rows (i+1) (by omega) free' pc inv'
termination_by 4 - i

end X86Verify.MemoTable.Lookup
