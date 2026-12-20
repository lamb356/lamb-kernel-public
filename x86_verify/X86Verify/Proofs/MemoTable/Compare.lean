import X86Verify.Proofs.MemoTable.Basic
import X86Verify.Proofs.MemoTable.ProbeRules
import X86Verify.Proofs.MemoTable.LookupCode
import X86Verify.Proofs.MemoTable.InsertCode

/-! The two probes use different register allocations but the same sequence
of four full-word comparisons. Both take the next way at the first mismatch. -/
namespace X86Verify.MemoTable
open X86 X86.User X86.Insn Machine Code

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false

def cursor (p : U64) (i : Nat) : U64 := p + Bits.ofNat 64 (20 * i) + 16#64

theorem cursor_zero (p : U64) : cursor p 0 = p + 16#64 := by
  change p + 0#64 + _ = _
  rw [BitVec.add_zero]

theorem cursor_step (p : U64) (i : Nat) :
    cursor p i + 20#64 = cursor p (i+1) := by
  unfold cursor Bits.ofNat
  rw [Nat.mul_succ, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]
  rw [BitVec.add_comm 16#64 20#64]

theorem index_step (i : Nat) : Bits.ofNat 64 i + 1#64 = Bits.ofNat 64 (i+1) :=
  (BitVec.ofNat_add ..).symm

theorem atEnd {i : Nat} (bound : i ≤ 4) (f : Flags) :
    Cond.equal.holds (compareFlags (Bits.ofNat 64 i) 4#64 f) = decide (i = 4) := by
  apply Bool.eq_iff_iff.2
  rw [compareEq, decide_eq_true_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat]

theorem scan_done (s : Bucket) (k : Key) (free : Option WayNo) :
    scan s k 4 free = .miss free := by
  rw [scan]
  rfl

theorem scan_hit {s : Bucket} {k : Key} (i : WayNo) (free : Option WayNo)
    (live : (s i).live k = true) (same : (s i).same k = true) :
    scan s k i.val free = .hit i := by
  rw [scan, dif_pos i.isLt]
  simp only [live, same, if_true]

theorem scan_skip {s : Bucket} {k : Key} (i : WayNo) (free : Option WayNo)
    (live : (s i).live k = true) (diff : (s i).same k = false) :
    scan s k i.val free = scan s k (i.val + 1) free := by
  rw [scan, dif_pos i.isLt]
  simp only [live, diff, if_true, Bool.false_eq_true, if_false]

theorem scan_stale {s : Bucket} {k : Key} (i : WayNo) (free : Option WayNo)
    (stale : (s i).live k = false) :
    scan s k i.val free = scan s k (i.val + 1) (free.or (some i)) := by
  rw [scan, dif_pos i.isLt]
  simp only [stale, Bool.false_eq_true, if_false]

/-- A full-set result implies that every epoch matches. The machine's victim
helper checks all four epoch fields a second time before consulting PLRU. -/
theorem scan_full {s : Bucket} {k : Key} (i : Nat) (free : Option WayNo)
    (full : scan s k i free = .miss none) :
    free = none ∧ ∀ j : WayNo, i ≤ j.val → (s j).live k = true := by
  by_cases lt : i < 4
  · let j : WayNo := ⟨i, lt⟩
    cases live : (s j).live k with
    | false =>
      have failed := (scan_stale j free live).symm.trans full
      have empty := (scan_full (i + 1) (free.or (some j)) failed).1
      cases free <;> cases empty
    | true =>
      cases same : (s j).same k with
      | true => cases (scan_hit j free live same).symm.trans full
      | false =>
        have rest := (scan_skip j free live same).symm.trans full
        obtain ⟨init, all⟩ := scan_full (i+1) free rest
        refine ⟨init, fun l ge => ?_⟩
        by_cases eq : i = l.val
        · have e : j = l := Fin.ext eq
          exact e ▸ live
        · exact all l (by omega)
  · rw [scan, dif_neg lt] at full
    cases full
    exact ⟨rfl, fun j ge => by have := j.isLt; omega⟩
termination_by 4 - i

def ReadBranch (pc fall target disp : U64) (src : Gpr) (cond : Cond) : Prop :=
  ∃ mid delta bs bs',
    Encoding programImage pc mid
      (.arithmetic (.cmp .b32 (.mem (operand .rcx disp) (.reg (.low src))))) bs ∧
    Encoding programImage mid fall (.branch (.jcc cond .b64 delta)) bs' ∧
    fall + delta = target ∧ target.toNat < 2 ^ 47

def CompareCode (pc miss hit : U64) (rx ry rl rh : Gpr) : Prop :=
  ∃ p1 p2 p3,
    ReadBranch pc p1 miss 0xfffffffffffffff0#64 rx .notEqual ∧
    ReadBranch p1 p2 miss 0xfffffffffffffff4#64 ry .notEqual ∧
    ReadBranch p2 p3 miss 0xfffffffffffffff8#64 rl .notEqual ∧
    ReadBranch p3 miss hit 0xfffffffffffffffc#64 rh .equal

theorem lookupCmp :
    CompareCode 0x4237c7#64 0x4237de#64 0x423800#64 .r13 .r12 .r8 .rax :=
  ⟨_, _, _, ⟨_, _, _, _, i4237c7, i4237cb, rfl, by decide⟩,
    ⟨_, _, _, _, i4237cd, i4237d1, rfl, by decide⟩,
    ⟨_, _, _, _, i4237d3, i4237d7, rfl, by decide⟩,
    ⟨_, _, _, _, i4237d9, i4237dc, rfl, by decide⟩⟩

theorem insertCmp :
    CompareCode 0x423697#64 0x4236ae#64 0x42371a#64 .r15 .rbp .r9 .r14 :=
  ⟨_, _, _, ⟨_, _, _, _, i423697, i42369b, rfl, by decide⟩,
    ⟨_, _, _, _, i42369d, i4236a0, rfl, by decide⟩,
    ⟨_, _, _, _, i4236a2, i4236a6, rfl, by decide⟩,
    ⟨_, _, _, _, i4236a8, i4236ac, rfl, by decide⟩⟩

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {w : Way} {k : Key}
    {p pc fall target disp hit miss : U64} {src rx ry rl rh : Gpr} {cond : Cond}

theorem ReadBranch.run {x y : Word} (e : ReadBranch pc fall target disp src cond)
    (test : Prop) [Decidable test] (code : programImage.Loaded c m) (rip : a.rip = pc)
    (loc : addr a.gpr .rcx disp = p) (read : Read c m p x)
    (arg : Bits.zext 32 (a.gpr.get src) = y)
    (model : ∀ f, cond.holds (compareFlags x y f) = decide test)
    (yes : test → ∀ f, Exec c Q ⟨a.gpr, target, f⟩ m)
    (no : ¬test → ∀ f, Exec c Q ⟨a.gpr, fall, f⟩ m) : Exec c Q a m := by
  obtain ⟨_, _, _, _, cmp, jcc, rfl, low⟩ := e
  refine Exec.cmpMem cmp code rip loc read ?_
  refine Exec.branch test jcc code rfl low ?_ (fun h => yes h _) (fun h => no h _)
  change cond.holds (compareFlags x (Bits.zext 32 (a.gpr.get src)) a.flags) = _
  rw [arg]
  exact model _

theorem CompareCode.run (e : CompareCode pc miss hit rx ry rl rh)
    (code : programImage.Loaded c m) (rip : a.rip = pc)
    (ptr : a.gpr.get .rcx = p + 16#64) (row : Row c m p w)
    (x : Bits.zext 32 (a.gpr.get rx) = k.x) (y : Bits.zext 32 (a.gpr.get ry) = k.y)
    (lo : Bits.zext 32 (a.gpr.get rl) = k.lo) (hi : Bits.zext 32 (a.gpr.get rh) = k.hi)
    (found : w.same k = true → ∀ f, Exec c Q ⟨a.gpr, hit, f⟩ m)
    (skip : w.same k = false → ∀ f, Exec c Q ⟨a.gpr, miss, f⟩ m) : Exec c Q a m := by
  obtain ⟨_, _, _, first, second, third, last⟩ := e
  refine first.run (w.x ≠ k.x) code rip ?_ row.x.toRead x (compareNe _ _) ?_ ?_
  · rw [addr_base, ptr, BitVec.add_assoc]
    exact BitVec.add_zero _
  · intro ne; exact skip (by simp [Way.same, ne])
  intro matchX f
  have hx := Decidable.of_not_not matchX
  refine second.run (w.y ≠ k.y) code rfl ?_ row.y.toRead y (compareNe _ _) ?_ ?_
  · change addr a.gpr _ _ = _
    rw [addr_base, ptr, BitVec.add_assoc]
    rfl
  · intro ne; exact skip (by simp [Way.same, ne])
  intro matchY f
  have hy := Decidable.of_not_not matchY
  refine third.run (w.lo ≠ k.lo) code rfl ?_ row.lo.toRead lo (compareNe _ _) ?_ ?_
  · change addr a.gpr _ _ = _
    rw [addr_base, ptr, BitVec.add_assoc]
    rfl
  · intro ne; exact skip (by simp [Way.same, ne])
  intro matchLo f
  have hl := Decidable.of_not_not matchLo
  refine last.run (w.hi = k.hi) code rfl ?_ row.hi.toRead hi (compareEq _ _) ?_ ?_
  · change addr a.gpr _ _ = _
    rw [addr_base, ptr, BitVec.add_assoc]
    rfl
  · intro eq; exact found (by simp [Way.same, hx, hy, hl, eq])
  · intro ne; exact skip (by simp [Way.same, ne])

end X86Verify.MemoTable
