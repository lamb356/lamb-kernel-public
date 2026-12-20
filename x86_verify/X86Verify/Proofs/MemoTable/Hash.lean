import X86Verify.Proofs.MemoTable.Basic
import X86Verify.Proofs.MemoTable.HashCode
import X86Verify.Proofs.MemoTable.Scalar

/-! The executable set-index calculation and its out-of-line SplitMix finalizer. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.User.WpEnv X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

variable {c : Context} {m : Contents} {a : IntRegs} {sp ret p : U64} {k : Key}

private theorem mix_eq (z : U64) :
    (let a := 0xbf58476d1ce4e5b9#64 * ((z >>> 30) ^^^ z)
     let b := 0x94d049bb133111eb#64 * ((a >>> 27) ^^^ a)
     (b >>> 31) ^^^ b) = splitmix64 z := by
  unfold splitmix64
  simp only [BitVec.xor_comm, BitVec.mul_comm]

private theorem mix_run (code : programImage.Loaded c m) (rip : a.rip = 0x4247b2#64)
    (rsp : a.gpr.get .rsp = sp) (ra : Read c m sp ret) (low : ret.toNat < 2 ^ 47) :
    Exec c (fun b n => n = m ∧ b.rip = ret ∧ b.gpr.get .rsp = sp + 8#64 ∧
      b.gpr.get .rax = splitmix64 (a.gpr.get .rdi) ∧ Preserved a b [.rax, .rcx, .rsp]) a m := by
  refine Exec.mov i4247b2 code rip ?_
  refine Exec.shift64 .right i4247b5 code rfl fun _ => ?_
  refine sets (Sets.alu .xor) i4247b9 code rfl fun _ => ?_
  refine Exec.movImm i4247bc code rfl ?_
  refine sets Sets.imul i4247c6 code rfl fun _ => ?_
  refine Exec.mov i4247ca code rfl ?_
  refine Exec.shift64 .right i4247cd code rfl fun _ => ?_
  refine sets (Sets.alu .xor) i4247d1 code rfl fun _ => ?_
  refine Exec.movImm i4247d4 code rfl ?_
  refine sets Sets.imul i4247de code rfl fun _ => ?_
  refine Exec.mov i4247e2 code rfl ?_
  refine Exec.shift64 .right i4247e5 code rfl fun _ => ?_
  refine sets (Sets.alu .xor) i4247e9 code rfl fun _ => ?_
  refine Exec.ret i4247ec code rfl rsp ra low ?_
  refine .done ⟨rfl, rfl, rfl, mix_eq _, ?_⟩
  intro g ng
  cases g <;> simp at ng <;> rfl

private theorem high32 (x : U64) :
    x <<< 32 = Bits.zext 64 (Bits.zext 32 x) <<< 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have lo : i - 32 < 32 := by omega
  have lo' : i - 32 < 64 := by omega
  simp only [Bits.zext, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, lo, lo',
    decide_true, Bool.true_and]

private theorem seed_eq (x y hash epoch : U64) :
    ((0xbf58476d1ce4e5b9#64 * Bits.zext 64 (Bits.zext 32 epoch)) ^^^
      ((0x9e3779b97f4a7c15#64 * hash) ^^^ (Bits.zext 64 (Bits.zext 32 y) ||| (x <<< 32)))) =
    Key.seed ⟨Bits.zext 32 x, Bits.zext 32 y, hash, Bits.zext 32 epoch⟩ := by
  rw [high32 x]
  simp only [Key.seed, BitVec.or_comm, BitVec.xor_comm, BitVec.mul_comm]

private theorem seed_run (code : programImage.Loaded c m) (rip : a.rip = 0x423907#64)
    (rdi : a.gpr.get .rdi = p) (rsi : Bits.zext 32 (a.gpr.get .rsi) = k.x)
    (rdx : Bits.zext 32 (a.gpr.get .rdx) = k.y) (rcx : a.gpr.get .rcx = k.hash)
    (r8 : Bits.zext 32 (a.gpr.get .r8) = k.epoch) :
    Exec c (fun b n => n = m ∧ b.rip = 0x423938#64 ∧ b.gpr.get .rbx = p ∧
      b.gpr.get .rdi = k.seed ∧ Preserved a b [.rax, .rbx, .rdx, .rsi, .rdi]) a m := by
  refine Exec.mov i423907 code rip ?_
  refine Exec.shift64 .left i42390a code rfl fun _ => ?_
  refine Exec.mov i42390e code rfl ?_
  refine sets (Sets.alu .or) i423910 code rfl fun _ => ?_
  refine Exec.movImm i423913 code rfl ?_
  refine sets Sets.imul i42391d code rfl fun _ => ?_
  refine sets (Sets.alu .xor) i423921 code rfl fun _ => ?_
  refine Exec.mov i423924 code rfl ?_
  refine Exec.movImm i423927 code rfl ?_
  refine sets Sets.imul i423931 code rfl fun _ => ?_
  refine sets (Sets.alu .xor) i423935 code rfl fun _ => ?_
  refine .done ⟨rfl, rfl, rdi, ?_, ?_⟩
  · have eq := seed_eq (a.gpr.get .rsi) (a.gpr.get .rdx) (a.gpr.get .rcx) (a.gpr.get .r8)
    exact eq.trans (congrArg Key.seed (by rw [rsi, rdx, rcx, r8]))
  · intro g ng
    cases g <;> simp at ng <;> rfl

private theorem scale_eq (z : U64) (mask base : Word) :
    Bits.zext 64 (Bits.zext 32 (Bits.zext 64
      (Bits.zext 32 (Bits.zext 64 (Bits.zext 32 z &&& mask)) * 20#32)) + base) =
    Bits.zext 64 (base + (Bits.zext 32 z &&& mask) * 20#32) := by
  simp [Bits.zext, BitVec.add_comm]

/-- The two scratch slots are saved RBX and the return address of splitmix64.
The full RAX, untouched registers and physical memory frame are part of the result. -/
theorem set_base (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64)
    (base mask : Word) (k : Key) :
    Triple c (SetBasePre c a m p sp ret base mask k) (SetBasePost c a m p sp ret base mask k) := by
  rintro b n e
  have ea := e.before
  have em := e.mem
  subst a m
  have h := e.stack
  obtain ⟨_, top⟩ := h.cells 1 (by decide) (by decide)
  obtain ⟨_, nxt⟩ := h.cells 2 (by decide) (by decide)
  have apart := h.separate (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have room := h.room
  have old := top.put (b.gpr.get .rbx)
  have code1 := top.loaded e.code (b.gpr.get .rbx)
  have newSlot := nxt.keep (u := b.gpr.get .rbx) apart.symm
  have code2 := newSlot.loaded code1 0x42393d#64
  have old2 := old.keep (u := 0x42393d#64) apart
  have outside := (h.store (i := 1) (x := b.gpr.get .rbx) (by decide) (by decide)).trans
    (Outside.store (p := slot sp 2) (v := 0x42393d#64) (by
      intro j lt
      rw [Scratch, h.slotNat (i := 2) (by decide)]
      omega))
  have low := e.low
  have sep := e.apart
  have start := outside.read e.start (by
    intro j lt
    rw [Scratch, addNat p 24 (by omega)]
    omega)
  have sets := outside.read e.sets (by
    intro j lt
    rw [Scratch, addNat p 32 (by omega)]
    omega)
  have ra := outside.read h.ra (by intro j _; unfold Scratch; omega)
  have first : slot sp 1 + 8#64 = sp := by simpa using slot_next sp 0
  have second : slot sp 2 + 8#64 = slot sp 1 := slot_next sp 1
  refine Exec.push i423906 e.code e.rip (e.rsp.trans first.symm) top ?_
  refine (seed_run (a := ⟨b.gpr.set .rsp (slot sp 1), 0x423907#64, b.flags⟩)
    (k := k) code1 rfl e.rdi e.rsi e.rdx e.rcx e.r8).bind ?_
  rintro s _ ⟨rfl, pc, rbx, seed, keep⟩
  have rsp : s.gpr.get .rsp = slot sp 1 := keep .rsp (by decide)
  refine Exec.call i423938 code1 pc (rsp.trans second.symm) newSlot (by decide) ?_
  refine (mix_run (a := ⟨s.gpr.set .rsp (slot sp 2), 0x4247b2#64, s.flags⟩)
    code2 rfl rfl (newSlot.put 0x42393d#64).toRead (by decide)).bind ?_
  rintro t _ ⟨rfl, pc', rsp', hash, keep'⟩
  have hb : t.gpr.get .rbx = p := (keep' .rbx (by decide)).trans rbx
  have hz : t.gpr.get .rax = splitmix64 k.seed :=
    hash.trans (congrArg splitmix64 seed)
  refine andLoad i42393d code2 pc' (by rw [addr_base, hb]) sets fun _ => ?_
  refine imulImm i423940 code2 rfl fun _ => ?_
  refine Exec.sumLoad .add i423943 code2 rfl ?_ start ?_
  · rw [addr_base]
    exact congrArg (· + 24#64) hb
  refine Exec.pop i423946 code2 rfl (rsp'.trans second) old2.toRead ?_
  refine Exec.ret i423947 code2 rfl first ra h.low ?_
  refine .done ⟨rfl, rfl, ?_, ?_, code2, outside, start, sets⟩
  · exact (scale_eq (t.gpr.get .rax) mask base).trans (by rw [hz]; rfl)
  · intro g ng
    have before := keep g
    have after := keep' g
    cases g <;> first | rfl | exact (after (by decide)).trans (before (by decide)) | simp at ng

theorem setBaseCorrect : SetBaseCorrect := set_base

end X86Verify.MemoTable
