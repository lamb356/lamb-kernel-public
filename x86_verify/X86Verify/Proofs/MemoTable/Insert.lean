import X86Verify.Proofs.MemoTable.Calls
import X86Verify.Proofs.MemoTable.InsertWrite

/-! Rust entry to return for insert_defeq. The seventh argument is a byte on
the caller's stack. It is loaded only after the bounds-checked arena read. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

namespace Insert
variable {c : Context} {a b : IntRegs} {m n : Contents} {t : Call} {s : State} {v : Bool}

/-- The occupied bit, the payload and the 29 generation bits do not overlap. -/
private theorem pack (k : Key) (v : Bool) :
    ((Bits.zext 32 (Bits.ofBool 8 v) <<< 30) + k.generation) + 0x80000000#32 =
      newMeta k v := by
  have separated (x : Word) (disjoint : x &&& 0x1fffffff#32 = 0#32) :
      x + k.generation = x ||| k.generation := by
    apply BitVec.add_eq_or_of_and_eq_zero
    rw [Key.generation, BitVec.and_comm k.epoch, ← BitVec.and_assoc, disjoint, BitVec.zero_and]
  rw [BitVec.add_comm _ 0x80000000#32, ← BitVec.add_assoc]
  cases v
  · exact separated 0x80000000#32 (by decide)
  · exact separated 0xc0000000#32 (by decide)

private theorem fresh (k : Key) (v : Bool) (e : Word) (epoch : e = k.epoch) :
    (let flag := Bits.zext 64 (Bits.zext 32 (Bits.ofBool 8 v))
     let rax := Bits.zext 64 (Bits.zext 32 flag <<< 30)
     let r12 := Bits.zext 64 (e &&& 0x1fffffff#32)
     let r10 := Bits.zext 64 (Bits.zext 32 (rax + (r12 <<< 0) + 0#64))
     Bits.zext 32 (Bits.zext 64 (Bits.zext 32 r10 + 0x80000000#32))) = newMeta k v := by
  have low (x y : Word) :
      Bits.zext 32 (Bits.zext 64 x + Bits.zext 64 y) = x + y := by
    change BitVec.setWidth 32 (Bits.zext 64 x + Bits.zext 64 y) = _
    rw [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64)]
    simp [Bits.zext]
  dsimp only
  simp only [BitVec.shiftLeft_zero, BitVec.add_zero, dword, low, epoch]
  exact pack k v

private theorem start (h : Body c a m t s n) (active : t.active)
    (rip : b.rip = 0x423664#64) (args : Args a t v b)
    (ptr : b.gpr.get .rcx = cursor t.ptr 0) :
    Exec c (Returned c a m t (result (.insert v) t s)) b n := by
  rw [result, if_pos active.1, if_pos active.2]
  obtain ⟨_, cell⟩ := h.stack.cells 10 (by decide) (by decide)
  have after := h.putSlot (i := 10) (by decide) (by decide) 4#64
  refine Exec.pushImm i423664 h.code rip (args.rsp.trans (slot_next _ 9).symm) cell ?_
  refine Exec.pop i423666 after.code rfl rfl (cell.put 4#64).toRead ?_
  refine Exec.xorSelf32 i423667 after.code rfl fun _ => ?_
  let z := c.store n (slot t.sp 10) 4#64
  refine Exec.bind (P := Finish a t v s.ways z (scan s.ways t.key 0 none)) ?_ ?_
  · refine loop after.code (after.heap.rows active) 0 (by decide) none rfl
      ⟨⟨args.high.trans ?_, slot_next _ 9, args.data, args.table, args.x, args.y, args.hash,
        args.hi, args.epoch, args.fresh⟩, rfl, ptr, rfl⟩
    preserve_high
  · intro d y done
    have eq := done.1
    subst y
    exact finish after active _ rfl done

structure Fixed (a : IntRegs) (t : Call) (b : IntRegs) : Prop where
  high : High a b
  rsp : b.gpr.get .rsp = slot t.sp 9
  table : b.gpr.get .r13 = t.table
  x : Bits.zext 32 (b.gpr.get .r15) = t.key.x
  y : Bits.zext 32 (b.gpr.get .rbp) = t.key.y
  epoch : Bits.zext 32 (b.gpr.get .r12) = t.key.epoch

/-- Prepare the metadata word and probe cursor for a given arena pointer.
The stored hash and Boolean argument are read from their distinct ABI slots. -/
private theorem loadFields {p sp : U64} (k : Key) (code : programImage.Loaded c n)
    (hash : Read c n (slot sp 9) k.hash) (ptr : Read c n (slot sp 7) p)
    (value : Read c n (sp + 8#64) (Bits.ofBool 8 v))
    (rip : b.rip = 0x423636#64) (rsp : b.gpr.get .rsp = slot sp 9)
    (epoch : Bits.zext 32 (b.gpr.get .r12) = k.epoch) :
    Exec c (fun d z => z = n ∧ d.rip = 0x423664#64 ∧
      Preserved b d [.r9, .r14, .r12, .rax, .r10, .rbx, .rcx] ∧
      d.gpr.get .rbx = p ∧ d.gpr.get .r9 = k.hash ∧ Bits.zext 32 (d.gpr.get .r14) = k.hi ∧
      Bits.zext 32 (d.gpr.get .r12) = k.generation ∧
      Bits.zext 32 (d.gpr.get .r10) = newMeta k v ∧ d.gpr.get .rcx = cursor p 0) b n := by
  refine Exec.load i423636 code rip (by rw [addr_base, BitVec.add_zero, rsp]) hash ?_
  refine Exec.mov i42363a code rfl ?_
  refine Exec.shift64 .right i42363d code rfl fun _ => ?_
  refine aluImm i423641 code rfl fun _ _ => ?_
  refine Exec.movzxLoad i423648 code rfl ?_ value ?_
  · rw [addr_base]; exact (congrArg (· + 80#64) rsp).trans (boolSlot _)
  refine shift32 .left i42364d code rfl fun _ => ?_
  refine Exec.lea i423650 code rfl ?_
  refine Exec.sumImm .add i423654 code rfl ?_
  refine Exec.load i42365b code rfl ?_ ptr ?_
  · rw [addr_base]; exact (congrArg (· + 16#64) rsp).trans (resultSlot _)
  refine Exec.lea i423660 code rfl ?_
  refine .done ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, fresh k v _ epoch, ?_⟩
  · intro g ng
    cases g <;> simp at ng <;> rfl
  · exact (dword _).trans (congrArg (· &&& 0x1fffffff#32) epoch)
  · rw [cursor_zero]
    change p + 0#64 + 16#64 = p + 16#64
    rw [BitVec.add_zero]

private theorem prepare (h : Body c a m t s n) (active : t.active)
    (hash : Read c n (slot t.sp 9) t.hash) (ptr : Read c n (slot t.sp 7) t.ptr)
    (value : Read c m (t.sp + 8#64) (Bits.ofBool 8 v))
    (rip : b.rip = 0x423636#64) (regs : Fixed a t b) :
    Exec c (Returned c a m t (result (.insert v) t s)) b n := by
  refine (loadFields t.key h.code hash ptr (h.value value) rip regs.rsp regs.epoch).bind ?_
  rintro d _ ⟨rfl, pc, kept, data, saved, top, epoch, packed, pos⟩
  refine start h active pc
    ⟨regs.high.trans (keptHigh kept (by decide)), (kept .rsp (by decide)).trans regs.rsp,
      data, (kept .r13 (by decide)).trans regs.table, ?_, ?_, saved, top, epoch, packed⟩ pos
  · rw [kept .r15 (by decide), regs.x]
  · rw [kept .rbp (by decide), regs.y]

private theorem checked (h : Body c a m t s n) (enabled : t.enabled)
    (hash : Read c n (slot t.sp 9) t.hash) (value : Read c m (t.sp + 8#64) (Bits.ofBool 8 v))
    (rip : b.rip = 0x423627#64) (regs : Fixed a t b)
    (out : b.gpr.get .r14 = slot t.sp 8) (buffer : ReadBack c n t) :
    Exec c (Returned c a m t (result (.insert v) t s)) b n := by
  unfold ReadBack at buffer
  by_cases fit : t.fits
  · rw [if_pos fit] at buffer
    refine cmpMemImm i423627 h.code rip (by rw [addr_base, BitVec.add_zero, out])
      buffer.1.toRead ?_
    refine Exec.branch (0#8 ≠ 1#8) i42362b h.code rfl (by decide) (compareNe _ _ _) ?_ ?_
    · intro _
      refine prepare h ⟨enabled, fit⟩ hash buffer.2.toRead value rfl
        ⟨regs.high.trans ?_, regs.rsp, regs.table, regs.x, regs.y, regs.epoch⟩
      preserve_high
    · exact fun bad => False.elim (bad (by decide))
  · rw [if_neg fit] at buffer
    rw [result, if_pos enabled, if_neg fit]
    refine cmpMemImm i423627 h.code rip (by rw [addr_base, BitVec.add_zero, out])
      buffer.1.toRead ?_
    refine Exec.branch (1#8 ≠ 1#8) i42362b h.code rfl (by decide) (compareNe _ _ _)
      (fun bad => False.elim (bad rfl)) ?_
    intro _
    refine Exec.load i42362d h.code rfl ?_ buffer.2.toRead ?_
    · rw [addr_base]; exact (congrArg (· + 9#64) regs.rsp).trans (errorSlot _)
    refine Exec.jmp i423631 h.code rfl (by decide) ?_
    refine release insertReturn h rfl regs.rsp (regs.high.trans ?_)
      ⟨byteLow _ 0#8, by intro _ bad; cases bad⟩
    preserve_high

private theorem readSet (h : Body c a m t s n) (enabled : t.enabled)
    (hash : Read c n (slot t.sp 9) t.hash) (value : Read c m (t.sp + 8#64) (Bits.ofBool 8 v))
    (rip : b.rip = 0x423615#64) (regs : Fixed a t b) (arena : b.gpr.get .rbx = t.arena)
    (off : b.gpr.get .rax = Bits.zext 64 t.off) :
    Exec c (Returned c a m t (result (.insert v) t s)) b n := by
  have out : addr b.gpr .rsp 8#64 = slot t.sp 8 := by
    rw [addr_base, regs.rsp]
    exact slot_next t.sp 8
  have offset : Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .rax))) = t.off := by
    rw [off, dword, dword]
  refine Exec.lea i423615 h.code rip ?_
  refine Exec.mov i42361a h.code rfl ?_
  refine Exec.mov i42361d h.code rfl ?_
  refine Exec.mov i423620 h.code rfl ?_
  refine h.callRead i423622 rfl (by decide) rfl regs.rsp out arena offset hash ?_
  intro d z after read pc rsp buffer kept
  refine checked after enabled read value pc
    ⟨regs.high.trans (High.trans ?_ (keptHigh kept (by decide))), rsp,
      (kept .r13 (by decide)).trans regs.table, ?_, ?_, ?_⟩
    ((kept .r14 (by decide)).trans out) buffer
  · preserve_high
  · exact (congrArg (Bits.zext 32) (kept .r15 (by decide))).trans regs.x
  · exact (congrArg (Bits.zext 32) (kept .rbp (by decide))).trans regs.y
  · exact (congrArg (Bits.zext 32) (kept .r12 (by decide))).trans regs.epoch

private theorem enabledPath (h : Body c a m t s n) (enabled : t.enabled)
    (value : Read c m (t.sp + 8#64) (Bits.ofBool 8 v))
    (rip : b.rip = 0x4235e7#64) (high : High a b) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (rdi : b.gpr.get .rdi = t.table) (rsi : b.gpr.get .rsi = t.arena)
    (x : Bits.zext 32 (b.gpr.get .rdx) = t.lhs) (y : Bits.zext 32 (b.gpr.get .rcx) = t.rhs)
    (hash : b.gpr.get .r8 = t.hash) (epoch : Bits.zext 32 (b.gpr.get .r9) = t.epoch) :
    Exec c (Returned c a m t (result (.insert v) t s)) b n := by
  refine Exec.mov i4235e7 h.code rip ?_
  refine Exec.mov i4235ea h.code rfl ?_
  refine Exec.mov i4235ed h.code rfl ?_
  refine Exec.mov i4235ef h.code rfl ?_
  refine Exec.mov i4235f2 h.code rfl ?_
  refine Exec.cmp i4235f5 h.code rfl ?_
  refine Exec.mov i4235f7 h.code rfl ?_
  refine Exec.cmovValue (size := .b32) t.key.x i4235fa h.code rfl (selectX t b.flags x y) ?_
  refine Exec.cmovValue (size := .b32) t.key.y i4235fe h.code rfl (selectYCopy t b.flags x y) ?_
  refine Exec.mov i423601 h.code rfl ?_
  refine Exec.mov i423604 h.code rfl ?_
  refine Exec.mov i423606 h.code rfl ?_
  refine Exec.mov i423609 h.code rfl ?_
  refine h.storeHash i42360c rfl rsp hash ?_
  intro _ saved read
  refine saved.callSet i423610 rfl (by decide) rfl rsp rdi
    ((dword _).trans (dword t.key.x)) ((dword _).trans (dword t.key.y)) hash
    ((dword _).trans ((dword _).trans epoch)) read ?_
  intro d z after read' pc rsp' off kept
  refine readSet after enabled read' value pc
    ⟨high.trans (High.trans ?_ (keptHigh kept (by decide))), rsp',
      (kept .r13 (by decide)).trans rdi, ?_, ?_, ?_⟩ ((kept .rbx (by decide)).trans rsi) off
  · preserve_high
  · exact (congrArg (Bits.zext 32) (kept .r15 (by decide))).trans (dword _)
  · exact (congrArg (Bits.zext 32) (kept .rbp (by decide))).trans (dword _)
  · exact (congrArg (Bits.zext 32) (kept .r12 (by decide))).trans ((dword _).trans epoch)

theorem run (e : Pre (.insert v) c a m t s a m) :
    Exec c (Returned c a m t (result (.insert v) t s)) a m := by
  refine Exec.movImm i4235cd e.code e.rip ?_
  refine cmpMemImm i4235cf e.code rfl ?_ e.heap.power ?_
  · rw [addr_base]; exact congrArg (· + 28#64) e.rdi
  refine Exec.branch (t.power.toNat < 2) i4235d3 e.code rfl (by decide)
    (below_compare _ _ _) ?_ ?_
  · intro tooSmall
    rw [result, if_neg (show ¬t.enabled from Nat.not_le_of_lt tooSmall)]
    refine Exec.ret i423719 e.code rfl e.rsp e.stack.ra e.stack.low ?_
    refine .done ⟨rfl, rfl, ⟨byteLow _ 0xff#8, by intro _ bad; cases bad⟩,
      ?_, e.code, .refl, e.heap⟩
    intro g ng
    cases g <;> simp at ng <;> rfl
  intro enabled
  refine Exec.bind (P := fun d z => d.rip = 0x4235e7#64 ∧ d.gpr.get .rsp = slot t.sp 9 ∧
      Preserved a d [.rax, .rsp] ∧ Body c a m t s z) ?_ ?_
  · refine save insertSave e rfl e.rsp ?_
    intro g ng
    cases g <;> simp at ng <;> rfl
  rintro b n ⟨rip, rsp, kept, h⟩
  refine enabledPath h (Nat.le_of_not_lt enabled) (e.value v rfl) rip (keptHigh kept (by decide))
    rsp ((kept .rdi (by decide)).trans e.rdi) ((kept .rsi (by decide)).trans e.rsi)
    ?_ ?_ ((kept .r8 (by decide)).trans e.r8) ?_
  · rw [kept .rdx (by decide), e.rdx]
  · rw [kept .rcx (by decide), e.rcx]
  · rw [kept .r9 (by decide), e.r9]

end Insert

theorem insert_defeq (v : Bool) : CorrectFor (.insert v) := by
  intro c a m t s b n input
  have eb := input.before
  have en := input.mem
  subst b n
  exact Insert.run input

end X86Verify.MemoTable
