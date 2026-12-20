import X86Verify.Proofs.MemoTable.Stack
import X86Verify.Proofs.MemoTable.Victim
import X86Verify.Proofs.MemoTable.InsertLoop
import X86Verify.Proofs.MemoTable.Editing

/-! Insertion after the four-way probe. A hit overwrites one word, a miss
overwrites five words, and only eviction calls the victim selector. Both paths
finish with a call to the same tree update procedure and the same epilogue. -/
namespace X86Verify.MemoTable.Insert
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

variable {c : Context} {a b : IntRegs} {m n : Contents} {t : Call} {s : State} {v : Bool}

private theorem commit (h : Body c a m t s n) (active : t.active) (i : WayNo)
    (rip : b.rip = 0x423704#64) (high : High a b) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (data : b.gpr.get .rdi = t.ptr) (index : b.gpr.get .rsi = Bits.ofNat 64 i.val) :
    Exec c (Returned c a m t ⟨{ s with ways := touch s.ways i }, 0xff#8, none⟩) b n := by
  refine h.touchCall active i i423704 rfl (by decide) rip rsp data index ?_
  intro d z after pc sp kept
  refine Exec.movImm i423709 after.code pc ?_
  refine release insertReturn after rfl sp ((high.trans (keptHigh kept (by decide))).trans ?_)
    ⟨byteLow _ 0xff#8, by intro _ bad; cases bad⟩
  preserve_high

private theorem hit (h : Body c a m t s n) (active : t.active) (i : WayNo)
    (rip : b.rip = 0x42371a#64) (args : Args a t v b)
    (index : b.gpr.get .rax = Bits.ofNat 64 i.val) (ptr : b.gpr.get .rcx = tag t.ptr i)
    (metadata : Bits.zext 32 (b.gpr.get .rdx) = (s.ways i).metadata) :
    Exec c (Returned c a m t (insert s t.key v (.hit i))) b n := by
  let fresh := writeMeta (s.ways i).metadata t.key v
  have rows := h.heap.rows active
  have after := h.newRows active (rows.putTag (h.layout.ptrLow active) h.code i fresh)
  refine aluImm i42371a h.code rip fun _ _ => ?_
  refine aluReg i423720 h.code rfl fun _ _ => ?_
  refine Exec.store (sz := .b32) (v := fresh) i423723 h.code rfl ?_ (rows i).metadata ?_ ?_
  · rw [addr_base, BitVec.add_zero]
    exact ptr
  · change Bits.zext 32 (Bits.zext 64
      (Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .rdx) &&& 0x20000000#32)) |||
        Bits.zext 32 (b.gpr.get .r10))) = _
    rw [dword, dword, metadata, args.fresh]
    rfl
  refine Exec.mov i423725 after.code rfl ?_
  refine Exec.mov i423728 after.code rfl ?_
  refine Exec.jmp i42372b after.code rfl (by decide) ?_
  refine commit after active i rfl (args.high.trans ?_) args.rsp args.data index
  preserve_high

private structure FillRegs (a : IntRegs) (t : Call) (v : Bool) (i : WayNo)
    (b : IntRegs) : Prop where
  high : High a b
  rsp : b.gpr.get .rsp = slot t.sp 9
  data : b.gpr.get .rbx = t.ptr
  x : Bits.zext 32 (b.gpr.get .r15) = t.key.x
  y : Bits.zext 32 (b.gpr.get .rbp) = t.key.y
  hash : b.gpr.get .r9 = t.hash
  hi : Bits.zext 32 (b.gpr.get .r14) = t.key.hi
  fresh : Bits.zext 32 (b.gpr.get .r10) = newMeta t.key v
  index : b.gpr.get .rsi = Bits.ofNat 64 i.val

private theorem stride (i : WayNo) (x y p : U64)
    (data : x = p) (idx : y = Bits.ofNat 64 i.val) :
    x + ((y * 20#64) <<< 0) = wayAddr p i := by
  rw [BitVec.shiftLeft_zero, data, idx, BitVec.mul_comm, wayAddr]
  unfold Bits.ofNat
  rw [BitVec.ofNat_mul]

private theorem write (h : Body c a m t s n) (active : t.active) (i : WayNo)
    (rip : b.rip = 0x4236db#64) (args : FillRegs a t v i b) :
    Exec c (Returned c a m t
      ⟨{ s with ways := touch (fill s.ways i t.key v) i }, 0xff#8, none⟩) b n := by
  have low := h.layout.ptrLow active
  have rows := h.heap.rows active
  have e := Editing.start i h.code rows low
  have ex := e.putX t.key.x
  have ey := ex.putY t.key.y
  have el := ey.putLo t.key.lo
  have eh := el.putHi t.key.hi
  let fresh := writeMeta (s.ways i).metadata t.key v
  have em := eh.putMeta fresh
  have after := h.newRows active (Editing.finish i em rows low)
  have whereAt := stride i _ _ _ args.data args.index
  have address (d : U64) := congrArg (· + d) whereAt
  refine imulImm i4236db h.code rip fun _ => ?_
  refine Exec.movImm i4236df h.code rfl ?_
  refine andLoad i4236e4 h.code rfl (address 16#64) e.row.metadata.toRead fun _ => ?_
  refine Exec.store (sz := .b32) (v := t.key.x) i4236e8 e.code rfl
    ((address 0#64).trans (BitVec.add_zero _)) e.row.x args.x ?_
  refine Exec.store (sz := .b32) (v := t.key.y) i4236ec ex.code rfl (address 4#64) ex.row.y args.y ?_
  refine Exec.store (sz := .b32) (v := t.key.lo) i4236f0 ey.code rfl (address 8#64) ey.row.lo
    (congrArg (Bits.zext 32) args.hash) ?_
  refine Exec.store (sz := .b32) (v := t.key.hi) i4236f5 el.code rfl (address 12#64) el.row.hi args.hi ?_
  refine aluReg i4236fa eh.code rfl fun _ _ => ?_
  refine Exec.store (sz := .b32) (v := fresh) i4236fd eh.code rfl (address 16#64) eh.row.metadata ?_ ?_
  · change Bits.zext 32 (Bits.zext 64
      (Bits.zext 32 (Bits.zext 64 (0x20000000#32 &&& (s.ways i).metadata)) |||
        Bits.zext 32 (b.gpr.get .r10))) = _
    rw [dword, dword, BitVec.and_comm, args.fresh]
    rfl
  refine Exec.mov i423701 after.code rfl ?_
  refine commit after active i rfl (args.high.trans ?_) args.rsp args.data args.index
  preserve_high

private theorem evict (h : Body c a m t s n) (active : t.active)
    (full : scan s.ways t.key 0 none = .miss none)
    (rip : b.rip = 0x4236bd#64) (args : Args a t v b) :
    Exec c (Returned c a m t (insert s t.key v (.miss none))) b n := by
  refine h.increment active .evictions i4236bd rip (by rw [addr_base, args.table]; rfl) ?_
  intro _ _ counted
  refine Exec.mov i4236c1 counted.code rfl ?_
  refine Exec.mov i4236c4 counted.code rfl ?_
  refine Exec.mov i4236c7 counted.code rfl ?_
  refine Exec.mov i4236ca counted.code rfl ?_
  refine Victim.call counted active (fun i => (scan_full 0 none full).2 i (Nat.zero_le _))
    rfl args.rsp args.data ((dword _).trans args.epoch) ?_
  intro d z after pc sp index kept
  refine Exec.mov i4236d2 after.code pc ?_
  refine Exec.mov i4236d5 after.code rfl ?_
  refine Exec.mov i4236d8 after.code rfl ?_
  refine write (v := v) after active (victim s.ways) rfl
    ⟨args.high.trans (High.trans ?_ ((keptHigh kept (by decide)).trans ?_)), sp,
      (kept .rbx (by decide)).trans args.data, ?_, ?_,
      (kept .r12 (by decide)).trans args.hash, ?_, ?_, index⟩
  · preserve_high
  · preserve_high
  · exact (congrArg (Bits.zext 32) (kept .r15 (by decide))).trans args.x
  · exact (congrArg (Bits.zext 32) (kept .rbp (by decide))).trans args.y
  · exact (congrArg (Bits.zext 32) (kept .r14 (by decide))).trans args.hi
  · exact (dword _).trans ((congrArg (Bits.zext 32) (kept .r13 (by decide))).trans
      ((dword _).trans args.fresh))

private theorem miss (h : Body c a m t s n) (active : t.active) (free : Option WayNo)
    (found : scan s.ways t.key 0 none = .miss free) (rip : b.rip = 0x4236b7#64)
    (args : Args a t v b) (first : b.gpr.get .rsi = spare free) :
    Exec c (Returned c a m t (insert s t.key v (.miss free))) b n := by
  refine Exec.cmpImm i4236b7 h.code rip ?_
  refine Exec.branch ((spare free).toNat < (4#64).toNat)
    i4236bb h.code rfl (by decide) ?_ ?_ ?_
  · change Cond.below.holds (compareFlags (b.gpr.get .rsi) 4#64 b.flags) = _
    rw [first, below_compare]
  · intro available
    cases free with
    | none => exact False.elim (Nat.lt_irrefl _ available)
    | some i =>
      refine write h active i rfl ⟨args.high.trans ?_, args.rsp, args.data, args.x, args.y,
        args.hash, args.hi, args.fresh, first⟩
      preserve_high
  · intro full
    cases free with
    | none =>
      refine evict h active found rfl ⟨args.high.trans ?_, args.rsp, args.data, args.table,
        args.x, args.y, args.hash, args.hi, args.epoch, args.fresh⟩
      preserve_high
    | some i => exact False.elim (full (spare_lt i))

theorem finish (h : Body c a m t s n) (active : t.active) (choice : MemoTable.Choice)
    (found : scan s.ways t.key 0 none = choice) (outcome : Finish a t v s.ways n choice b n) :
    Exec c (Returned c a m t (insert s t.key v choice)) b n := by
  cases choice with
  | hit i =>
    obtain ⟨_, args, pc, index, ptr, metadata⟩ := outcome
    exact hit h active i pc args index ptr metadata
  | miss free =>
    obtain ⟨_, args, pc, first⟩ := outcome
    exact miss h active free found pc args first

end X86Verify.MemoTable.Insert
