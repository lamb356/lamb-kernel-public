import X86Verify.Proofs.MemoTable.Body
import X86Verify.Proofs.MemoTable.ProbeRules
import X86Verify.Proofs.MemoTable.PLRUCode

/-! The four leaves of the release binary's PLRU touch helper. Each updates the
root and the selected child, then returns via the caller's actual stack slot. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

theorem tag_zero (p : U64) : tag p 0 = p + 16#64 := by
  change p + 0#64 + 16#64 = _
  rw [BitVec.add_zero]

theorem tag_one (p : U64) : tag p 1 = p + 36#64 := by
  change p + 20#64 + 16#64 = _
  rw [BitVec.add_assoc]
  rfl

theorem tag_two (p : U64) : tag p 2 = p + 56#64 := by
  change p + 40#64 + 16#64 = _
  rw [BitVec.add_assoc]
  rfl

theorem index_eq (i j : WayNo) :
    decide (Bits.ofNat 64 i.val = Bits.ofNat 64 j.val) = decide (i = j) := by
  have li := i.isLt
  have lj := j.isLt
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨Fin.ext, congrArg Fin.val⟩

namespace Touch

def Done (c : Context) (a : IntRegs) (m : Contents) (p sp ret : U64) (ways : Bucket) : Post :=
  fun b n => b.rip = ret ∧ b.gpr.get .rsp = sp + 8#64 ∧ Preserved a b [.rax, .rsp] ∧
    Changed c m n p ways

variable {c : Context} {a b : IntRegs} {m : Contents} {p sp ret : U64} {s : Bucket}

/-- Factor out the two stores and RET common to all leaves. -/
private theorem finish {pc mid last stop disp : U64} {bs bs' : List Byte}
    {op : AluOp} {mask : Byte} (root : Bool) (child : WayNo) (bit : Bool)
    (store : Encoding programImage pc mid
      (.move (.mov .b32 (.mem (operand .rdi 16#64) (.reg (.low .rax))))) bs)
    (update : Encoding programImage mid last (.arithmetic (.alu op .b8
      (.inPlace (.mem .unlocked (operand .rdi disp) (.imm mask))) .set)) bs')
    (done : Encoding programImage last stop (.branch (.ret .b64 0#16)) [0xc3])
    (whereAt : p + disp = tag p child + 3#64)
    (modify : ∀ v : Byte, op.apply v mask = flagByte v bit)
    (code : programImage.Loaded c m) (low : p.toNat + 80 ≤ 2 ^ 47) (rows : Rows c m p s)
    (ra : Read c m sp ret) (retLow : ret.toNat < 2 ^ 47) (sep : Separate sp 64 p 640)
    (rip : b.rip = pc) (rsp : b.gpr.get .rsp = sp) (data : b.gpr.get .rdi = p)
    (saved : Preserved a b [.rax]) (value : Bits.zext 32 (b.gpr.get .rax) = flagWord (s 0).metadata root) :
    Exec c (Done c a m p sp ret (mark (mark s 0 root) child bit)) b m := by
  have first : Changed c m (c.store m (tag p 0) (flagWord (s 0).metadata root)) p (mark s 0 root) :=
    rows.putTag low code 0 _
  have held := first.rows.highByte low child
  have second := first.rows.markHigh low first.code child bit
  have changed := first.trans second
  have returnAddr := changed.frame.read ra (by
    unfold Separate at sep
    intro j small; unfold Region; omega)
  refine Exec.store (p := tag p 0) store code rip (by rw [addr_base, data, tag_zero])
    (rows 0).metadata value ?_
  refine Rmw.byte update first.code rfl ?_ held fun _ => ?_
  · change addr b.gpr .rdi disp = _
    rw [addr_base, data, whereAt]
  rw [modify]
  refine Exec.ret done changed.code rfl rsp returnAddr retLow ?_
  refine .done ⟨rfl, rfl, ?_, changed⟩
  intro g ng
  have keep := saved g
  cases g <;> simp at ng <;> exact keep (by decide)

private theorem rootOr (x : Word) :
    Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 x) ||| 0x20000000#32)) =
      flagWord x true := by rw [dword, dword]; rfl

private theorem rootAnd (x : Word) :
    Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 x) &&& 0xdfffffff#32)) =
      flagWord x false := by rw [dword, dword]; rfl

theorem run (i : WayNo) (code : programImage.Loaded c m) (low : p.toNat + 80 ≤ 2 ^ 47)
    (rows : Rows c m p s) (ra : Read c m sp ret) (retLow : ret.toNat < 2 ^ 47)
    (sep : Separate sp 64 p 640) (rip : a.rip = 0x4247ed#64)
    (rsp : a.gpr.get .rsp = sp) (data : a.gpr.get .rdi = p)
    (way : a.gpr.get .rsi = Bits.ofNat 64 i.val) :
    Exec c (Done c a m p sp ret (touch s i)) a m := by
  refine Exec.load i4247ed code rip ?_ (rows 0).metadata.toRead ?_
  · change addr a.gpr .rdi 16#64 = tag p 0
    rw [addr_base, data, tag_zero]
  refine Exec.testSelf i4247f0 code rfl fun f zero => ?_
  refine Exec.branch (i = 0) i4247f3 code rfl (by decide) ?_ ?_ ?_
  · change f.zf = _
    change f.zf = (a.gpr.get .rsi == 0#64) at zero
    rw [zero, way, Bool.beq_eq_decide_eq]
    exact index_eq i 0
  · intro eq
    subst i
    refine aluImm i42481b code rfl fun _ _ => ?_
    refine finish true 1 true i424820 i424823 i424827 ?_ (fun _ => rfl)
      code low rows ra retLow sep rfl rsp data ?_ (rootOr _)
    · rw [tag_one, BitVec.add_assoc]; rfl
    · intro g ng; cases g <;> simp at ng <;> rfl
  intro notZero
  refine Exec.cmpImm i4247f5 code rfl ?_
  refine Exec.branch (i = 1) i4247f9 code rfl (by decide) ?_ ?_ ?_
  · change Cond.equal.holds (compareFlags (a.gpr.get .rsi) 1#64 f) = _
    rw [compareEq, way]
    exact index_eq i 1
  · intro eq
    subst i
    refine aluImm i42480e code rfl fun _ _ => ?_
    refine finish true 1 false i424813 i424816 i42481a ?_ (fun _ => rfl)
      code low rows ra retLow sep rfl rsp data ?_ (rootOr _)
    · rw [tag_one, BitVec.add_assoc]; rfl
    · intro g ng; cases g <;> simp at ng <;> rfl
  intro notOne
  refine aluImm i4247fb code rfl fun f' _ => ?_
  refine Exec.cmpImm i424800 code rfl ?_
  refine Exec.branch (i ≠ 2) i424804 code rfl (by decide) ?_ ?_ ?_
  · change Cond.notEqual.holds (compareFlags (a.gpr.get .rsi) 2#64 f') = _
    rw [compareNe, way, decide_not, decide_not]
    exact congrArg (!·) (index_eq i 2)
  · intro notTwo
    have three : i = 3 :=
      (by decide : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → j ≠ 2 → j = 3) i notZero notOne notTwo
    subst i
    refine finish false 2 false i424828 i42482b i42482f ?_ (fun _ => rfl)
      code low rows ra retLow sep rfl rsp data ?_ (rootAnd _)
    · rw [tag_two, BitVec.add_assoc]; rfl
    · intro g ng; cases g <;> simp at ng <;> rfl
  intro two
  have eq := Decidable.of_not_not two
  subst i
  refine finish false 2 true i424806 i424809 i42480d ?_ (fun _ => rfl)
    code low rows ra retLow sep rfl rsp data ?_ (rootAnd _)
  · rw [tag_two, BitVec.add_assoc]; rfl
  · intro g ng; cases g <;> simp at ng <;> rfl

end Touch

variable {c : Context} {a b : IntRegs} {m n : Contents} {t : Call} {s : State} {Q : Post}

theorem Body.touchCall {pc next offset : U64} {bs : List Byte}
    (h : Body c a m t s n) (active : t.active) (i : WayNo)
    (enc : Encoding programImage pc next (.branch (.call .b64 offset)) bs)
    (dest : next + offset = 0x4247ed#64) (low : next.toNat < 2 ^ 47)
    (rip : b.rip = pc) (rsp : b.gpr.get .rsp = slot t.sp 9)
    (data : b.gpr.get .rdi = t.ptr) (way : b.gpr.get .rsi = Bits.ofNat 64 i.val)
    (k : ∀ (d : IntRegs) z, Body c a m t { s with ways := touch s.ways i } z →
      d.rip = next → d.gpr.get .rsp = slot t.sp 9 → Preserved b d [.rax, .rsp] →
      Exec c Q d z) : Exec c Q b n := by
  refine h.call 0 (by decide) enc rip rsp (by rw [dest]; decide) low ?_
  intro z h' stack _
  have sep := (h.layout.rowStack active).returnAddress h.stack
  refine (Touch.run (a := ⟨b.gpr.set .rsp (slot t.sp 10), next + offset, b.flags⟩)
    i h'.code (h.layout.ptrLow active) (h'.heap.rows active)
    stack.ra stack.low sep dest rfl data way).bind ?_
  rintro d y ⟨pc', rsp', kept, changed⟩
  refine k _ _ (h'.newRows active changed) pc' (rsp'.trans (slot_next t.sp 9)) ?_
  intro g ng
  have eq := kept g ng
  cases g <;> simp at ng <;> exact eq

end X86Verify.MemoTable
