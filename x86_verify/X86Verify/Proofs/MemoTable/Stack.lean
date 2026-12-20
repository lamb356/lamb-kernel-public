import X86Verify.Proofs.MemoTable.Body
import X86Verify.Proofs.MemoTable.ProbeRules
import X86Verify.Proofs.MemoTable.LookupCode
import X86Verify.Proofs.MemoTable.InsertCode

/-! Common SysV prologues and epilogues. Each instance carries its own pinned
instruction boundaries and bytes. Every saved register is read back from memory. -/
namespace X86Verify.MemoTable
open X86 X86.User Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

structure SavePins (start stop : U64) where
  p1 : U64
  p2 : U64
  p3 : U64
  p4 : U64
  p5 : U64
  p6 : U64
  rbp : Encoding programImage start p1 (.stack (.push .b64 (.reg (.low .rbp)))) [0x55]
  r15 : Encoding programImage p1 p2 (.stack (.push .b64 (.reg (.low .r15)))) [0x41, 0x57]
  r14 : Encoding programImage p2 p3 (.stack (.push .b64 (.reg (.low .r14)))) [0x41, 0x56]
  r13 : Encoding programImage p3 p4 (.stack (.push .b64 (.reg (.low .r13)))) [0x41, 0x55]
  r12 : Encoding programImage p4 p5 (.stack (.push .b64 (.reg (.low .r12)))) [0x41, 0x54]
  rbx : Encoding programImage p5 p6 (.stack (.push .b64 (.reg (.low .rbx)))) [0x53]
  sub : Encoding programImage p6 stop
    (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low .rsp) (.imm 24#64))) .set))
    [0x48, 0x83, 0xec, 0x18]

def lookupSave : SavePins 0x42372d#64 0x42373b#64 :=
  ⟨_, _, _, _, _, _, i42372d, i42372e, i423730, i423732, i423734, i423736, i423737⟩

def insertSave : SavePins 0x4235d9#64 0x4235e7#64 :=
  ⟨_, _, _, _, _, _, i4235d9, i4235da, i4235dc, i4235de, i4235e0, i4235e2, i4235e3⟩

structure ReturnPins (start : U64) where
  p1 : U64
  p2 : U64
  p3 : U64
  p4 : U64
  p5 : U64
  p6 : U64
  p7 : U64
  stop : U64
  add : Encoding programImage start p1
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rsp) (.imm 24#64))) .set))
    [0x48, 0x83, 0xc4, 0x18]
  rbx : Encoding programImage p1 p2 (.stack (.pop .b64 (.reg (.low .rbx)))) [0x5b]
  r12 : Encoding programImage p2 p3 (.stack (.pop .b64 (.reg (.low .r12)))) [0x41, 0x5c]
  r13 : Encoding programImage p3 p4 (.stack (.pop .b64 (.reg (.low .r13)))) [0x41, 0x5d]
  r14 : Encoding programImage p4 p5 (.stack (.pop .b64 (.reg (.low .r14)))) [0x41, 0x5e]
  r15 : Encoding programImage p5 p6 (.stack (.pop .b64 (.reg (.low .r15)))) [0x41, 0x5f]
  rbp : Encoding programImage p6 p7 (.stack (.pop .b64 (.reg (.low .rbp)))) [0x5d]
  ret : Encoding programImage p7 stop (.branch (.ret .b64 0#16)) [0xc3]

def lookupReturn : ReturnPins 0x4237f1#64 :=
  ⟨_, _, _, _, _, _, _, _, i4237f1, i4237f5, i4237f6, i4237f8, i4237fa, i4237fc, i4237fe,
    i4237ff⟩

def insertReturn : ReturnPins 0x42370b#64 :=
  ⟨_, _, _, _, _, _, _, _, i42370b, i42370f, i423710, i423712, i423714, i423716, i423718,
    i423719⟩

variable {c : Context} {a b : IntRegs} {m n : Contents} {t : Call} {s : State}
    {start stop : U64} {op : Operation} {Q : Post}

private structure Saving (c : Context) (a : IntRegs) (m : Contents) (t : Call)
    (i : Nat) (n : Contents) : Prop where
  code : programImage.Loaded c n
  stack : Stack c n t.sp t.ret 12
  slots : SavedSlots c a t n i
  frame : Outside c m n (Scratch t.sp 12)

private theorem Saving.push {i : Nat} {bytes : List Byte} (h : Saving c a m t i n)
    (enc : Encoding programImage start stop
      (.stack (.push .b64 (.reg (.low (savedReg (i+1)))))) bytes)
    (rip : b.rip = start) (rsp : b.gpr.get .rsp = slot t.sp i)
    (same : b.gpr.get (savedReg (i+1)) = a.gpr.get (savedReg (i+1))) (le : i + 1 ≤ 12)
    (k : ∀ z, Saving c a m t (i+1) z →
      Exec c Q ⟨b.gpr.set .rsp (slot t.sp (i+1)), stop, b.flags⟩ z) :
    Exec c Q b n := by
  obtain ⟨_, cell⟩ := h.stack.cells (i+1) (by omega) le
  refine Exec.push enc h.code rip (rsp.trans (slot_next _ _).symm) cell ?_
  rw [same]
  refine k _ ⟨cell.loaded h.code _, h.stack.put (by omega) le _, ?_,
    h.frame.trans (h.stack.store (by omega) le)⟩
  intro j pos limit
  by_cases here : j = i + 1
  · subst j; exact (cell.put _).toRead
  · exact (h.slots j pos (by omega)).keep (h.stack.separate (by omega) le here)

private theorem reserve (sp : U64) : slot sp 6 - 24#64 = slot sp 9 := by
  rw [slot, slot, BitVec.sub_sub]
  rfl

theorem releaseLocals (sp : U64) : slot sp 9 + 24#64 = slot sp 6 := by
  rw [← reserve, BitVec.sub_add_cancel]

theorem save (pins : SavePins start stop) (input : Pre op c a m t s a m)
    (rip : b.rip = start) (rsp : b.gpr.get .rsp = t.sp) (unchanged : Preserved a b [.rax]) :
    Exec c (fun d z => d.rip = stop ∧ d.gpr.get .rsp = slot t.sp 9 ∧
      Preserved a d [.rax, .rsp] ∧ Body c a m t s z) b m := by
  have init : Saving c a m t 0 m := ⟨input.code, input.stack, fun _ h l => by omega, .refl⟩
  refine init.push pins.rbp rip (by rw [slot_zero, rsp]) (unchanged .rbp (by decide))
    (by decide) ?_
  intro _ one
  refine one.push pins.r15 rfl rfl (unchanged .r15 (by decide)) (by decide) ?_
  intro _ two
  refine two.push pins.r14 rfl rfl (unchanged .r14 (by decide)) (by decide) ?_
  intro _ three
  refine three.push pins.r13 rfl rfl (unchanged .r13 (by decide)) (by decide) ?_
  intro _ four
  refine four.push pins.r12 rfl rfl (unchanged .r12 (by decide)) (by decide) ?_
  intro _ five
  refine five.push pins.rbx rfl rfl (unchanged .rbx (by decide)) (by decide) ?_
  intro _ six
  refine Exec.sumImm .sub pins.sub six.code rfl ?_
  refine .done ⟨rfl, reserve _, ?_, input.layout, six.code, six.stack, six.slots,
    input.heap.scratch input.layout six.frame, six.frame.weaken fun _ => Or.inl⟩
  intro g ng
  have kept := unchanged g
  cases g <;> first | exact kept (by decide) | simp at ng

theorem release {r : Result} (pins : ReturnPins start) (h : Body c a m t r.state n)
    (rip : b.rip = start) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (hi : High a b) (values : r.regs b) :
    Exec c (Returned c a m t r) b n := by
  refine Exec.sumImm .add pins.add h.code rip ?_
  refine Exec.pop pins.rbx h.code rfl ?_ (h.saved 6 (by decide) (by decide)) ?_
  · change b.gpr.get .rsp + 24#64 = _
    rw [rsp, releaseLocals]
  refine Exec.pop pins.r12 h.code rfl (slot_next t.sp 5) (h.saved 5 (by decide) (by decide)) ?_
  refine Exec.pop pins.r13 h.code rfl (slot_next t.sp 4) (h.saved 4 (by decide) (by decide)) ?_
  refine Exec.pop pins.r14 h.code rfl (slot_next t.sp 3) (h.saved 3 (by decide) (by decide)) ?_
  refine Exec.pop pins.r15 h.code rfl (slot_next t.sp 2) (h.saved 2 (by decide) (by decide)) ?_
  refine Exec.pop pins.rbp h.code rfl (slot_next t.sp 1) (h.saved 1 (by decide) (by decide)) ?_
  refine Exec.ret pins.ret h.code rfl (by
    change slot t.sp 1 + 8#64 = t.sp
    simpa using slot_next t.sp 0)
    h.stack.ra h.stack.low ?_
  refine .done ⟨rfl, rfl, ⟨values.1, values.2⟩, ?_, h.code, h.frame, h.heap⟩
  intro g ng
  have preserved := hi g
  cases g <;> first | rfl | exact preserved (by decide) | simp at ng

/-- The lookup epilogue transfers CL to the returned DL before restoring the stack. -/
theorem releaseLookup {r : Result} (h : Body c a m t r.state n)
    (rip : b.rip = 0x4237ef#64) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (hi : High a b) (al : Bits.zext 8 (b.gpr.get .rax) = r.al)
    (cl : ∀ d, r.dl = some d → Bits.zext 8 (b.gpr.get .rcx) = d) :
    Exec c (Returned c a m t r) b n := by
  refine Exec.mov i4237ef h.code rip ?_
  refine release lookupReturn h rfl rsp (hi.trans ?_) ⟨al, fun d hd => ?_⟩
  · preserve_high
  · exact (lowByteMov _).trans (cl d hd)

end X86Verify.MemoTable
