import X86Verify.Proofs.MemoTable.Compare

/-! The insertion scan tracks both the probe cursor and the earliest free
way. A later matching key still wins over a previously observed vacancy. -/
namespace X86Verify.MemoTable.Insert
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

def spare : Option WayNo → U64
  | none => 4#64
  | some i => Bits.ofNat 64 i.val

theorem spare_lt (i : WayNo) : (spare (some i)).toNat < (4#64).toNat := by
  have := i.isLt
  change BitVec.toNat (Bits.ofNat 64 i.val) < 4
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact this

private theorem choose_spare (i : WayNo) (free : Option WayNo) (f : Flags) :
    (if Cond.equal.holds (compareFlags (spare free) 4#64 f)
      then Bits.ofNat 64 i.val else spare free) = spare (free.or (some i)) := by
  rw [compareEq]
  cases free with
  | none => rfl
  | some j =>
    have ne : spare (some j) ≠ 4#64 := fun eq => by
      have h := spare_lt j
      rw [eq] at h
      exact Nat.lt_irrefl _ h
    simp only [decide_eq_true_eq, ne, if_false]
    rfl

structure Args (a : IntRegs) (t : Call) (v : Bool) (b : IntRegs) : Prop where
  high : High a b
  rsp : b.gpr.get .rsp = slot t.sp 9
  data : b.gpr.get .rbx = t.ptr
  table : b.gpr.get .r13 = t.table
  x : Bits.zext 32 (b.gpr.get .r15) = t.key.x
  y : Bits.zext 32 (b.gpr.get .rbp) = t.key.y
  hash : b.gpr.get .r9 = t.hash
  hi : Bits.zext 32 (b.gpr.get .r14) = t.key.hi
  epoch : Bits.zext 32 (b.gpr.get .r12) = t.key.generation
  fresh : Bits.zext 32 (b.gpr.get .r10) = newMeta t.key v

structure At (a : IntRegs) (t : Call) (v : Bool) (index : Nat) (free : Option WayNo)
    (b : IntRegs) : Prop extends Args a t v b where
  indexReg : b.gpr.get .rax = Bits.ofNat 64 index
  ptr : b.gpr.get .rcx = cursor t.ptr index
  first : b.gpr.get .rsi = spare free

def Finish (a : IntRegs) (t : Call) (v : Bool) (s : Bucket) (m : Contents)
    (choice : MemoTable.Choice) : Post :=
  fun b n => n = m ∧ Args a t v b ∧
    match choice with
    | .hit i => b.rip = 0x42371a#64 ∧ b.gpr.get .rax = Bits.ofNat 64 i.val ∧
        b.gpr.get .rcx = tag t.ptr i ∧ Bits.zext 32 (b.gpr.get .rdx) = (s i).metadata
    | .miss free => b.rip = 0x4236b7#64 ∧ b.gpr.get .rsi = spare free

variable {c : Context} {a b d : IntRegs} {m : Contents} {t : Call} {s : Bucket}
    {v : Bool} {index : Nat} {free : Option WayNo} {Q : Post}

private theorem At.keep {free' : Option WayNo} (h : At a t v index free b)
    (first : d.gpr.get .rsi = spare free') (kept : Preserved b d [.rdx, .rdi, .r8, .rsi]) :
    At a t v index free' d := by
  refine ⟨⟨h.high.trans (keptHigh kept (by decide)), (kept .rsp (by decide)).trans h.rsp,
    (kept .rbx (by decide)).trans h.data, (kept .r13 (by decide)).trans h.table, ?_, ?_,
    (kept .r9 (by decide)).trans h.hash, ?_, ?_, ?_⟩,
    (kept .rax (by decide)).trans h.indexReg, (kept .rcx (by decide)).trans h.ptr, first⟩
  · rw [kept .r15 (by decide), h.x]
  · rw [kept .rbp (by decide), h.y]
  · rw [kept .r14 (by decide), h.hi]
  · rw [kept .r12 (by decide), h.epoch]
  · rw [kept .r10 (by decide), h.fresh]

private theorem advance (code : programImage.Loaded c m) (rip : b.rip = 0x4236ae#64)
    (h : At a t v index free b)
    (k : ∀ d : IntRegs, d.rip = 0x423669#64 → At a t v (index+1) free d → Exec c Q d m) :
    Exec c Q b m := by
  refine incReg i4236ae code rip fun _ => ?_
  refine Exec.sumImm .add i4236b1 code rfl ?_
  refine Exec.jmp i4236b5 code rfl (by decide) ?_
  refine k _ rfl ⟨⟨h.high.trans ?_, h.rsp, h.data, h.table, h.x, h.y, h.hash, h.hi,
    h.epoch, h.fresh⟩, ?_, ?_, h.first⟩
  · preserve_high
  · change b.gpr.get .rax + 1#64 = _
    rw [h.indexReg, index_step]
  · change b.gpr.get .rcx + 20#64 = _
    rw [h.ptr, cursor_step]

private theorem setBit {cond : Cond} {pc next : U64} {bytes : List Byte} {dst : Gpr}
    (bit : Bool) (enc : Encoding programImage pc next (.bitOps (.setcc cond (.reg (.low dst)))) bytes)
    (code : programImage.Loaded c m) (rip : b.rip = pc) (value : cond.holds b.flags = bit)
    (k : Exec c Q ⟨writeRegAt b.gpr dst (Bits.ofBool 8 bit), next, b.flags⟩ m) :
    Exec c Q b m := by
  refine setcc enc code rip ?_
  rwa [value]

/-- SETNE, SETNS and OR implement the conjunction of the occupied bit and
the generation equality, even with arbitrary upper halves of both registers. -/
private theorem liveBytes (w : Way) (k : Key) (x y : U64) :
    ((Bits.zext 8 (Bits.splice x 0 (Bits.ofBool 8
      (decide ((w.metadata &&& 0x1fffffff#32) ≠ k.generation)))) |||
      Bits.zext 8 (Bits.splice y 0 (Bits.ofBool 8 (!Bits.msb w.metadata)))) == 0#8) = w.live k := by
  rw [byteLow, byteLow, Way.live]
  cases msb : Bits.msb w.metadata <;> by_cases eq : (w.metadata &&& 0x1fffffff#32) = k.generation
  · rw [decide_eq_false (fun ne => ne eq)]
    rfl
  · rw [decide_eq_true eq]; rfl
  · rw [decide_eq_false (fun ne => ne eq), beq_iff_eq.mpr eq]
    rfl
  · rw [decide_eq_true eq, beq_eq_false_iff_ne.mpr eq]; rfl

private theorem inspect (i : WayNo) (free : Option WayNo)
    (code : programImage.Loaded c m) (row : Row c m (wayAddr t.ptr i) (s i))
    (rip : b.rip = 0x42366f#64) (h : At a t v i.val free b)
    (again : ∀ free' (d : IntRegs), scan s t.key i.val free = scan s t.key (i.val+1) free' →
      d.rip = 0x4236ae#64 → At a t v i.val free' d →
      Exec c (Finish a t v s m (scan s t.key i.val free)) d m) :
    Exec c (Finish a t v s m (scan s t.key i.val free)) b m := by
  refine Exec.load i42366f code rip ?_ row.metadata.toRead ?_
  · rw [addr_base, BitVec.add_zero, h.ptr]; rfl
  refine testSign i423671 code rfl fun f sf => ?_
  have sign : f.sf = Bits.msb (s i).metadata := sf.trans (congrArg Bits.msb (dword _))
  refine setBit (!Bits.msb (s i).metadata) i423673 code rfl ?_ ?_
  · exact congrArg (!·) sign
  refine Exec.mov i423677 code rfl ?_
  refine aluImm i42367a code rfl fun f' _ => ?_
  refine Exec.cmp i423681 code rfl ?_
  refine setBit (decide (((s i).metadata &&& 0x1fffffff#32) ≠ t.key.generation))
    i423684 code rfl ?_ ?_
  · change Cond.notEqual.holds (compareFlags (Bits.zext 32 (Bits.zext 64
      (Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 (s i).metadata))) &&& 0x1fffffff#32)))
      (Bits.zext 32 (b.gpr.get .r12)) f') = _
    simp only [compareNe, dword, h.epoch]
  refine aluReg i423688 code rfl fun f'' zf => ?_
  have live : f''.zf = (s i).live t.key := zf.trans (liveBytes (s i) t.key _ _)
  refine Exec.jcc i42368b code rfl (by decide) ?_ ?_
  · intro valid
    change f''.zf = true at valid
    rw [live] at valid
    refine insertCmp.run (k := t.key) code rfl h.ptr row h.x h.y
      (congrArg (Bits.zext 32) h.hash) h.hi ?_ ?_
    · intro same _
      rw [scan_hit i free valid same]
      refine .done ⟨rfl, ⟨h.high.trans ?_, h.rsp, h.data, h.table, h.x, h.y, h.hash,
        h.hi, h.epoch, h.fresh⟩, rfl, h.indexReg, h.ptr, dword _⟩
      preserve_high
    · intro diff _
      refine again _ _ (scan_skip i free valid diff) rfl (h.keep h.first ?_)
      intro g ng; cases g <;> simp at ng <;> rfl
  intro stale
  change f''.zf = false at stale
  rw [live] at stale
  refine Exec.cmpImm i42368d code rfl ?_
  refine Exec.cmovValue (size := .b64) (spare (free.or (some i))) i423691 code rfl ?_ ?_
  · change (if Cond.equal.holds (compareFlags (b.gpr.get .rsi) 4#64 f'') then
        b.gpr.get .rax else b.gpr.get .rsi) = _
    rw [h.indexReg, h.first]
    exact choose_spare i free _
  refine Exec.jmp i423695 code rfl (by decide) ?_
  refine again _ _ (scan_stale i free stale) rfl (h.keep rfl ?_)
  intro g ng; cases g <;> simp at ng <;> rfl

theorem loop {b : IntRegs} (code : programImage.Loaded c m) (rows : Rows c m t.ptr s)
    (i : Nat) (bound : i ≤ 4) (free : Option WayNo)
    (rip : b.rip = 0x423669#64) (h : At a t v i free b) :
    Exec c (Finish a t v s m (scan s t.key i free)) b m := by
  refine Exec.cmpImm i423669 code rip ?_
  refine Exec.branch (i = 4) i42366d code rfl (by decide) ?_ ?_ ?_
  · change Cond.equal.holds (compareFlags (b.gpr.get .rax) 4#64 b.flags) = _
    rw [h.indexReg]
    exact atEnd bound _
  · intro done
    subst i
    rw [scan_done]
    refine .done ⟨rfl, ⟨h.high.trans ?_, h.rsp, h.data, h.table, h.x, h.y, h.hash, h.hi,
      h.epoch, h.fresh⟩, rfl, h.first⟩
    preserve_high
  intro more
  have lt : i < 4 := by omega
  let j : WayNo := ⟨i, lt⟩
  refine inspect j free code (rows j) rfl (h.keep h.first (by intro _ _; rfl)) ?_
  intro free' d eq target inv
  change scan s t.key i free = scan s t.key (i+1) free' at eq
  rw [eq]
  refine advance code target inv fun _ pc inv' => ?_
  exact loop code rows (i+1) (by omega) free' pc inv'
termination_by 4 - i

end X86Verify.MemoTable.Insert
