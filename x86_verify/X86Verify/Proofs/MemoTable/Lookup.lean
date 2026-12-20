import X86Verify.Proofs.MemoTable.Stack
import X86Verify.Proofs.MemoTable.Calls
import X86Verify.Proofs.MemoTable.Touch
import X86Verify.Proofs.MemoTable.LookupLoop

/-! From the Rust lookup ABI to the caller, including disabled tables, arena
errors, all four hits and the exhausted search. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

namespace Lookup
variable {c : Context} {a b : IntRegs} {m n : Contents} {t : Call} {s : State}

/-- The result bit survives the byte-sized AND, the subsequent 32-bit MOV
to ECX and, at the return site, the 32-bit MOV to EDX. -/
private theorem aux (x : Word) :
    Bits.zext 8 (Bits.zext 64 (x >>> 30)) &&& 1#8 = Bits.ofBool 8 (Bits.bit x 30) := by
  rw [byteOfWord, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  have bit : (Bits.zext 8 (x >>> 30)).getLsbD 0 = Bits.bit x 30 := by
    simp [Bits.zext, Bits.bit]
  rw [bit]
  cases Bits.bit x 30 <;> rfl

private theorem hit (h : Body c a m t s n) (active : t.active) (i : WayNo)
    (rip : b.rip = 0x423800#64) (args : Args a t b)
    (index : b.gpr.get .rsi = Bits.ofNat 64 i.val)
    (metadata : Bits.zext 32 (b.gpr.get .rbx) = (s.ways i).metadata) :
    Exec c (Returned c a m t (lookup s (.hit i))) b n := by
  refine h.touchCall active i i423800 rfl (by decide) rip args.rsp args.data index ?_
  intro d z touched pc rsp kept
  have table := (kept .r14 (by decide)).trans args.table
  have saved : Bits.zext 32 (d.gpr.get .rbx) = (s.ways i).metadata := by
    rw [kept .rbx (by decide), metadata]
  have high := args.high.trans (keptHigh kept (by decide))
  refine touched.increment active .hits i423805 pc (by
    rw [addr_base, BitVec.add_zero, table]; rfl) ?_
  intro _ _ counted
  refine shift32 .right i423808 counted.code rfl fun _ => ?_
  refine aluImm i42380b counted.code rfl fun _ _ => ?_
  refine Exec.xorSelf32 i42380e counted.code rfl fun _ => ?_
  refine Exec.mov i423810 counted.code rfl ?_
  refine Exec.jmp i423812 counted.code rfl (by decide) ?_
  refine releaseLookup counted rfl rsp (high.trans ?_) rfl ?_
  · preserve_high
  · intro x e
    have eq : (s.ways i).value = x := Option.some.inj e
    subst x
    let word := Bits.zext 64 (Bits.zext 32 (d.gpr.get .rbx) >>> 30)
    let byte := Bits.zext 8 word &&& 1#8
    change Bits.zext 8 (Bits.zext 64 (Bits.zext 32 (Bits.splice word 0 byte))) = _
    rw [lowByteMov, byteLow]
    unfold byte word
    rw [saved]
    exact aux _

private theorem miss (h : Body c a m t s n) (active : t.active) (free : Option WayNo)
    (rip : b.rip = 0x4237e7#64) (args : Args a t b) :
    Exec c (Returned c a m t (lookup s (.miss free))) b n := by
  refine h.increment active .misses i4237e7 rip (by rw [addr_base, args.table]; rfl) ?_
  intro _ _ counted
  refine Exec.xorSelf32 i4237eb counted.code rfl fun _ => ?_
  refine Exec.movImm i4237ed counted.code rfl ?_
  refine releaseLookup counted rfl args.rsp (args.high.trans ?_) rfl ?_
  · preserve_high
  · intro d e
    exact (byteLow _ 2#8).trans (Option.some.inj e)

private theorem finish (h : Body c a m t s n) (active : t.active) (choice : MemoTable.Choice)
    (outcome : Finish a t s.ways n choice b n) :
    Exec c (Returned c a m t (lookup s choice)) b n := by
  cases choice with
  | hit i => exact hit h active i outcome.2.2.1 outcome.2.1 outcome.2.2.2.1 outcome.2.2.2.2
  | miss free => exact miss h active free outcome.2.2 outcome.2.1

structure Fixed (a : IntRegs) (t : Call) (b : IntRegs) : Prop where
  high : High a b
  rsp : b.gpr.get .rsp = slot t.sp 9
  table : b.gpr.get .r14 = t.table
  x : Bits.zext 32 (b.gpr.get .r13) = t.key.x
  y : Bits.zext 32 (b.gpr.get .r12) = t.key.y
  epoch : Bits.zext 32 (b.gpr.get .rbp) = t.key.epoch

/-- Keep the proof of these loads parametric in the pointer. This prevents
definitional equality on register writes from reducing the hash expression. -/
private theorem loadFields {hash p sp : U64} (code : programImage.Loaded c n)
    (saved : Read c n (slot sp 9) hash) (ptr : Read c n (slot sp 7) p)
    (rip : b.rip = 0x423799#64) (rsp : b.gpr.get .rsp = slot sp 9) :
    Exec c (fun d z => z = n ∧ d.rip = 0x4237af#64 ∧
      Preserved b d [.r8, .rax, .rdi, .rcx, .rsi] ∧
      d.gpr.get .rdi = p ∧ d.gpr.get .r8 = hash ∧ d.gpr.get .rax = hash >>> 32 ∧
      d.gpr.get .rsi = 0#64 ∧ d.gpr.get .rcx = cursor p 0) b n := by
  refine Exec.load i423799 code rip (by rw [addr_base, BitVec.add_zero, rsp]) saved ?_
  refine Exec.mov i42379d code rfl ?_
  refine Exec.shift64 .right i4237a0 code rfl fun _ => ?_
  refine Exec.load i4237a4 code rfl ?_ ptr ?_
  · rw [addr_base]; exact (congrArg (· + 16#64) rsp).trans (resultSlot _)
  refine Exec.lea i4237a9 code rfl ?_
  refine Exec.xorSelf32 i4237ad code rfl fun _ => ?_
  refine .done ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro g ng
    cases g <;> simp at ng <;> rfl
  · rw [cursor_zero]
    change p + 0#64 + 16#64 = p + 16#64
    rw [BitVec.add_zero]

private theorem startLoop (h : Body c a m t s n) (active : t.active)
    (hash : Read c n (slot t.sp 9) t.hash) (ptr : Read c n (slot t.sp 7) t.ptr)
    (rip : b.rip = 0x423799#64) (regs : Fixed a t b) :
    Exec c (Returned c a m t (result .lookup t s)) b n := by
  rw [result, if_pos active.1, if_pos active.2]
  refine (loadFields h.code hash ptr rip regs.rsp).bind ?_
  rintro d _ ⟨rfl, pc, kept, data, saved, top, index, pos⟩
  have inv : At a t 0 d := by
    refine ⟨⟨regs.high.trans (keptHigh kept (by decide)), (kept .rsp (by decide)).trans regs.rsp,
      (kept .r14 (by decide)).trans regs.table, data, ?_, ?_, congrArg (Bits.zext 32) saved,
      congrArg (Bits.zext 32) top, ?_⟩, index, pos⟩
    · rw [kept .r13 (by decide), regs.x]
    · rw [kept .r12 (by decide), regs.y]
    · rw [kept .rbp (by decide), regs.epoch]
  refine (loop h.code (h.heap.rows active) 0 (by decide) none pc inv).bind ?_
  intro d' z done
  have eq := done.1
  subst z
  exact finish h active _ done

private theorem checked (h : Body c a m t s n) (enabled : t.enabled)
    (hash : Read c n (slot t.sp 9) t.hash) (rip : b.rip = 0x42378b#64)
    (regs : Fixed a t b) (out : b.gpr.get .r15 = slot t.sp 8) (buffer : ReadBack c n t) :
    Exec c (Returned c a m t (result .lookup t s)) b n := by
  unfold ReadBack at buffer
  by_cases fit : t.fits
  · rw [if_pos fit] at buffer
    refine cmpMemImm i42378b h.code rip (by rw [addr_base, BitVec.add_zero, out])
      buffer.1.toRead ?_
    refine Exec.branch (0#8 ≠ 1#8) i42378f h.code rfl (by decide) (compareNe _ _ _) ?_ ?_
    · intro _
      refine startLoop h ⟨enabled, fit⟩ hash buffer.2.toRead rfl
        ⟨regs.high.trans ?_, regs.rsp, regs.table, regs.x, regs.y, regs.epoch⟩
      preserve_high
    · exact fun bad => False.elim (bad (by decide))
  · rw [if_neg fit] at buffer
    rw [result, if_pos enabled, if_neg fit]
    refine cmpMemImm i42378b h.code rip (by rw [addr_base, BitVec.add_zero, out])
      buffer.1.toRead ?_
    refine Exec.branch (1#8 ≠ 1#8) i42378f h.code rfl (by decide) (compareNe _ _ _)
      (fun bad => False.elim (bad rfl)) ?_
    intro _
    refine Exec.load i423791 h.code rfl ?_ buffer.2.toRead ?_
    · rw [addr_base]; exact (congrArg (· + 9#64) regs.rsp).trans (errorSlot _)
    refine Exec.movImm i423795 h.code rfl ?_
    refine Exec.jmp i423797 h.code rfl (by decide) ?_
    refine releaseLookup h rfl regs.rsp (regs.high.trans ?_) (byteLow _ 1#8) ?_
    · preserve_high
    · intro d e; exact (byteLow _ 0#8).trans (Option.some.inj e)

private theorem readSet (h : Body c a m t s n) (enabled : t.enabled)
    (hash : Read c n (slot t.sp 9) t.hash) (rip : b.rip = 0x423779#64)
    (regs : Fixed a t b) (arena : b.gpr.get .rbx = t.arena)
    (off : b.gpr.get .rax = Bits.zext 64 t.off) :
    Exec c (Returned c a m t (result .lookup t s)) b n := by
  have out : addr b.gpr .rsp 8#64 = slot t.sp 8 := by
    rw [addr_base, regs.rsp]
    exact slot_next t.sp 8
  have offset : Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (b.gpr.get .rax))) = t.off := by
    rw [off, dword, dword]
  refine Exec.lea i423779 h.code rip ?_
  refine Exec.mov i42377e h.code rfl ?_
  refine Exec.mov i423781 h.code rfl ?_
  refine Exec.mov i423784 h.code rfl ?_
  refine h.callRead i423786 rfl (by decide) rfl regs.rsp out arena offset hash ?_
  intro d z after read pc rsp buffer kept
  refine checked after enabled read pc
    ⟨regs.high.trans (High.trans ?_ (keptHigh kept (by decide))), rsp,
      (kept .r14 (by decide)).trans regs.table, ?_, ?_, ?_⟩
    ((kept .r15 (by decide)).trans out) buffer
  · preserve_high
  · exact (congrArg (Bits.zext 32) (kept .r13 (by decide))).trans regs.x
  · exact (congrArg (Bits.zext 32) (kept .r12 (by decide))).trans regs.y
  · exact (congrArg (Bits.zext 32) (kept .rbp (by decide))).trans regs.epoch

private theorem enabledPath (h : Body c a m t s n) (enabled : t.enabled)
    (rip : b.rip = 0x42374d#64) (high : High a b) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (rdi : b.gpr.get .rdi = t.table) (rsi : b.gpr.get .rsi = t.arena)
    (x : Bits.zext 32 (b.gpr.get .rdx) = t.lhs) (y : Bits.zext 32 (b.gpr.get .r12) = t.rhs)
    (hash : b.gpr.get .r8 = t.hash) (epoch : Bits.zext 32 (b.gpr.get .r9) = t.epoch) :
    Exec c (Returned c a m t (result .lookup t s)) b n := by
  refine Exec.mov i42374d h.code rip ?_
  refine Exec.mov i423750 h.code rfl ?_
  refine Exec.mov i423753 h.code rfl ?_
  refine Exec.cmp i423756 h.code rfl ?_
  refine Exec.mov i423759 h.code rfl ?_
  refine Exec.cmovValue (size := .b32) t.key.x i42375c h.code rfl (selectX t b.flags x y) ?_
  refine Exec.cmovValue (size := .b32) t.key.y i423760 h.code rfl (selectY t b.flags x y) ?_
  refine Exec.mov i423764 h.code rfl ?_
  refine Exec.mov i423767 h.code rfl ?_
  refine Exec.mov i42376a h.code rfl ?_
  refine h.storeHash i42376d rfl rsp hash ?_
  intro _ saved read
  refine Exec.mov i423771 saved.code rfl ?_
  refine saved.callSet i423774 rfl (by decide) rfl rsp rdi
    ((dword _).trans (dword t.key.x)) ((dword _).trans (dword t.key.y)) hash
    ((dword _).trans epoch) read ?_
  intro d z after read' pc rsp' off kept
  refine readSet after enabled read' pc
    ⟨high.trans (High.trans ?_ (keptHigh kept (by decide))), rsp',
      (kept .r14 (by decide)).trans rdi, ?_, ?_, ?_⟩ ((kept .rbx (by decide)).trans rsi) off
  · preserve_high
  · exact (congrArg (Bits.zext 32) (kept .r13 (by decide))).trans (dword _)
  · exact (congrArg (Bits.zext 32) (kept .r12 (by decide))).trans (dword _)
  · exact (congrArg (Bits.zext 32) (kept .rbp (by decide))).trans ((dword _).trans epoch)

theorem run (e : Pre .lookup c a m t s a m) :
    Exec c (Returned c a m t (result .lookup t s)) a m := by
  refine (save lookupSave e e.rip e.rsp (fun _ _ => rfl)).bind ?_
  rintro b n ⟨rip, rsp, kept, h⟩
  have high := keptHigh kept (by decide)
  have table := (kept .rdi (by decide)).trans e.rdi
  have x : Bits.zext 32 (b.gpr.get .rdx) = t.lhs := by rw [kept .rdx (by decide), e.rdx]
  have y : Bits.zext 32 (b.gpr.get .rcx) = t.rhs := by rw [kept .rcx (by decide), e.rcx]
  have epoch : Bits.zext 32 (b.gpr.get .r9) = t.epoch := by rw [kept .r9 (by decide), e.r9]
  refine Exec.mov i42373b h.code rip ?_
  refine Exec.movImm i42373e h.code rfl ?_
  refine cmpMemImm i423740 h.code rfl ?_ h.heap.power ?_
  · rw [addr_base]; exact congrArg (· + 28#64) table
  refine Exec.branch t.enabled i423744 h.code rfl (by decide) ?_ ?_ ?_
  · change (! (compareFlags t.power 2#32 b.flags).cf) = decide t.enabled
    apply Bool.eq_iff_iff.2
    rw [compareFlags, borrow_sub, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact Nat.not_lt
  · intro enabled
    refine enabledPath h enabled rfl (high.trans ?_) rsp table
      ((kept .rsi (by decide)).trans e.rsi) x ((dword _).trans y)
      ((kept .r8 (by decide)).trans e.r8) epoch
    preserve_high
  intro disabled
  rw [result, if_neg disabled]
  refine Exec.xorSelf32 i423746 h.code rfl fun _ => ?_
  refine Exec.jmp i423748 h.code rfl (by decide) ?_
  refine releaseLookup h rfl rsp (high.trans ?_) rfl ?_
  · preserve_high
  · intro d hd; exact (byteLow _ 2#8).trans (Option.some.inj hd)

end Lookup

theorem lookup_defeq : CorrectFor .lookup := by
  intro c a m t s b n input
  have eb := input.before
  have en := input.mem
  subst b n
  exact Lookup.run input

end X86Verify.MemoTable
