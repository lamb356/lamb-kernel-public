import X86Verify.Proofs.Header.Memory
import X86Verify.Proofs.Header.Rules
import X86Verify.Proofs.Header.ParseCode

/-! Concrete bytewise early-exit loop at 0x424943. The induction invariant is equality
of the remaining suffixes. A mismatch returns zero without reading later bytes. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User X86.Insn Machine Code

theorem lowByte (x : U64) (b : Byte) : Bits.zext 8 (regValue x b) = b := by
  change Bits.zext 8 (Bits.splice x 0 b) = b
  simp [Bits.zext, Bits.splice, Bits.slice, ← BitVec.xor_assoc]

theorem lowWord (b : Word) : Bits.zext 32 (Bits.zext 64 b) = b := by
  simp [Bits.zext]

theorem byteBytes (b : Byte) : b.toBytes = [b] := by
  change [Bits.zext 8 (b >>> 0)] = [b]
  simp [Bits.zext]

theorem cmpZero {n : Nat} (x y : Bits n) (f : Flags) :
    (compareFlags x y f).zf = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [compareFlags, zero_sub, decide_eq_true_eq, Bits.toNat, BitVec.toNat_inj]

variable {c : Context} {m : Contents} {a b : IntRegs} {p q sp ret : U64}

private theorem headByte {i : Nat} {x xs}
    (low : p.toNat + 8 ≤ 2 ^ 47) (lt : i < 8)
    (h : PointsTo c.space c.fp m .read (p.toNat + i) (x :: xs)) :
    Read c m (p + BitVec.ofNat 64 i) x := by
  have eq := addNat (q := p) (d := i) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [byteBytes, eq]
  exact h.take 1

private theorem indexed {regs : Table Gpr U64} {g : Gpr} {i : Nat}
    (base : regs.get g = p) (index : regs.get .rcx = BitVec.ofNat 64 i) :
    addr regs g 0#64 (some ⟨.rcx, .x1⟩) = p + BitVec.ofNat 64 i := by
  simp [addr, Scale.shift, base, index]

private structure Comparing (a : IntRegs) (p q sp : U64) (i : Nat) (b : IntRegs) : Prop where
  rip : b.rip = 0x42494a#64
  rsp : b.gpr.get .rsp = sp
  rdi : b.gpr.get .rdi = p
  rdx : b.gpr.get .rdx = q
  rsi : b.gpr.get .rsi = 8#64
  rcx : b.gpr.get .rcx = BitVec.ofNat 64 i
  kept : Kept a b

structure Compared (a : IntRegs) (m : Contents) (sp ret : U64) (ok : Bool)
    (b : IntRegs) (m' : Contents) : Prop where
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = sp + 8#64
  al : Bits.zext 8 (b.gpr.get .rax) = Bits.ofBool 8 ok
  kept : Kept a b
  memory : m' = m

private theorem compareReturn {ok : Bool} (code : programImage.Loaded c m)
    (ra : Read c m sp ret) (low : ret.toNat < 2 ^ 47) (rip : b.rip = 0x424960#64)
    (rsp : b.gpr.get .rsp = sp)
    (al : Bits.zext 8 (b.gpr.get .rax) = Bits.ofBool 8 ok) (kept : Kept a b) :
    Exec c (Compared a m sp ret ok) b m := by
  refine .ret i424960 code rip rsp ra low (.done ?_)
  exact ⟨rfl, rfl, al,
    ⟨kept.rbx, kept.rbp, kept.r12, kept.r13, kept.r14, kept.r15, kept.df⟩, rfl⟩

private theorem compareIndex {i : Nat} (h : Comparing a p q sp i b) (bound : i ≤ 8) :
    (compareFlags (readRegAt b.gpr .b64 .rsi) (readRegAt b.gpr .b64 .rcx) b.flags).zf =
      decide (i = 8) := by
  change (compareFlags (b.gpr.get .rsi) (b.gpr.get .rcx) _).zf = _
  rw [h.rsi, h.rcx, cmpZero]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

private theorem nextIndex {i : Nat} (h : Comparing a p q sp i b) :
    addr b.gpr .rcx 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [addr_base, h.rcx, BitVec.ofNat_add]

set_option maxHeartbeats 600000 in
private theorem compareLoop (code : programImage.Loaded c m)
    (ra : Read c m sp ret) (low : ret.toNat < 2 ^ 47)
    (lp : p.toNat + 8 ≤ 2 ^ 47) (lq : q.toNat + 8 ≤ 2 ^ 47) (xs ys : List Byte)
    {i : Nat} (h : Comparing a p q sp i b) (nx : i + xs.length = 8)
    (ny : i + ys.length = 8)
    (left : PointsTo c.space c.fp m .read (p.toNat + i) xs)
    (right : PointsTo c.space c.fp m .read (q.toNat + i) ys) :
    Exec c (Compared a m sp ret (decide (xs = ys))) b m := by
  induction xs generalizing ys i b with
  | nil =>
    have endIndex : i = 8 := by simpa using nx
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    refine .cmp i42494a code h.rip ?_
    refine Rule.sete i42494d code rfl ?_
    refine .branch (i = 8) i424950 code rfl (by decide)
      (compareIndex h (by omega)) (fun _ => ?_) (fun skipped => False.elim (skipped endIndex))
    refine compareReturn code ra low rfl h.rsp ?_
      ⟨h.kept.rbx, h.kept.rbp, h.kept.r12, h.kept.r13, h.kept.r14, h.kept.r15, h.kept.df⟩
    exact (lowByte _ _).trans (congrArg (Bits.ofBool 8)
      ((compareIndex h (by omega)).trans (decide_eq_true endIndex)))
  | cons x xs ih =>
    cases ys with
    | nil => simp at nx ny; omega
    | cons y ys =>
      rw [List.length_cons] at nx ny
      have inside : i < 8 := by omega
      have rx := headByte lp inside left
      have ry := headByte lq inside right
      have test := compareIndex h (by omega)
      refine .cmp i42494a code h.rip ?_
      refine Rule.sete i42494d code rfl ?_
      refine .branch (i = 8) i424950 code rfl (by decide) test
        (fun e => False.elim (by omega)) (fun ne => ?_)
      refine .load i424952 code rfl ?_ rx ?_
      · apply indexed
        · exact h.rdi
        · exact h.rcx
      refine .cmpLoad i424956 code rfl ?_ ry ?_
      · apply indexed
        · exact h.rdx
        · exact h.rcx
      refine .lea i42495a code rfl ?_
      refine .branch (x = y) i42495e code rfl (by decide) ?_ ?_ ?_
      · exact (cmpZero (Bits.zext 8 (regValue (b.gpr.get .r8) x)) y _).trans
          (by rw [lowByte])
      · intro same
        simp only [List.cons.injEq, same, true_and]
        refine ih ys (i := i + 1)
          ⟨rfl, h.rsp, h.rdi, h.rdx, h.rsi, ?_,
            ⟨h.kept.rbx, h.kept.rbp, h.kept.r12, h.kept.r13, h.kept.r14, h.kept.r15, h.kept.df⟩⟩
          (by omega) (by omega) ?_ ?_
        · exact nextIndex h
        · rw [← Nat.add_assoc]; exact left.tail
        · rw [← Nat.add_assoc]; exact right.tail
      · intro diff
        simp only [List.cons.injEq, diff, false_and, decide_false]
        refine compareReturn code ra low rfl h.rsp ?_
          ⟨h.kept.rbx, h.kept.rbp, h.kept.r12, h.kept.r13, h.kept.r14, h.kept.r15, h.kept.df⟩
        exact (lowByte _ _).trans (congrArg (Bits.ofBool 8) (test.trans (decide_eq_false ne)))

theorem compareMagic {v : U64} (code : programImage.Loaded c m)
    (rip : a.rip = 0x424943#64) (rsp : a.gpr.get .rsp = sp)
    (ra : Read c m sp ret) (low : ret.toNat < 2 ^ 47)
    (rdi : a.gpr.get .rdi = p) (rdx : a.gpr.get .rdx = 0x42afdf#64)
    (rsi : a.gpr.get .rsi = 8#64) (rcx : a.gpr.get .rcx = 8#64)
    (input : Read c m p v) (expected : PointsTo c.space c.fp m .read 0x42afdf magic.toBytes) :
    Exec c (Compared a m sp ret (decide (v = magic))) a m := by
  have same : decide (v.toBytes = magic.toBytes) = decide (v = magic) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg (Bits.ofBytes 64) e
      rwa [WpEnv.ofBytes_toBytes, WpEnv.ofBytes_toBytes] at this
    · rintro rfl
      rfl
  have good : p.toNat + 8 ≤ 2 ^ 47 := by
    have := input.low
    have := input.aligned64
    omega
  rw [← same]
  refine .cmp i424943 code rip ?_
  refine .jcc i424946 code rfl (by decide) (fun jumped => False.elim ?_) (fun _ => ?_)
  · change (!(compareFlags (a.gpr.get .rsi) (a.gpr.get .rcx) a.flags).zf) = true at jumped
    rw [rsi, rcx, cmpZero] at jumped
    contradiction
  refine Rule.zero32 i424948 code rfl fun _ df => ?_
  exact compareLoop (q := 0x42afdf#64) code ra low good (by decide) v.toBytes magic.toBytes
    (i := 0) ⟨rfl, rsp, rdi, rdx, rsi, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, df⟩⟩
    rfl rfl input.read expected

end X86Verify.Header
