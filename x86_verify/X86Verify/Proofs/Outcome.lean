import X86Verify.Proofs.Outcome.Code
import X86Verify.Proofs.Outcome.Rules
import X86Verify.Specs.Repeat

/-! CheckOutcome::error. The copy ends at offset 72 and the fill ends at
offset 152. Neither touches any public field of the Rust result. The AND
at offset 156 initializes two fields with one unaligned store. -/
namespace X86Verify.Outcome
open X86 X86.User Machine Code

set_option pp.maxSteps 300
set_option pp.deepTerms false
set_option maxRecDepth 4096

variable {c : Context} {x : Abi.Call} {e : Fin 23} {src : U64}
    {a b : IntRegs} {m n : Contents}

/-- The state after copying the 56-byte payload. The AND covering peak
and declaration count is still represented by its full eight bytes. -/
private structure Copied (c : Context) (x : Abi.Call) (e : Fin 23) (a : IntRegs) (m : Contents)
    (b : IntRegs) (n : Contents) : Prop where
  rip : b.rip = 0x41d614#64
  kept : Header.Kept a b
  rsp : b.gpr.get .rsp = slot x.sp 84
  rax : b.gpr.get .rax = 0#64
  r8 : Bits.zext 32 (b.gpr.get .r8) = x.memo
  r9 : b.gpr.get .r9 = x.result
  code : programImage.Loaded c n
  outside : Outside c m n (writes x)
  accepted : Field c x n 172 0#8
  budget : Field c x n 152 x.budget
  counts : Field c x n 156 0#64
  error : Field c x n 174 (Bits.ofNat 8 e.val)

set_option maxHeartbeats 800000 in
private theorem copy (zero : Zero.Correct) (move : Repeat.MoveCorrect)
    (pre : Entry c x e src a m) : Run c (Copied c x e a m) a m := by
  refine block (.mov i41d5e3 pre.code pre.rip ?_)
  refine Header.Rule.zero32 i41d5e6 pre.code rfl ?_
  intro f df
  refine pre.store 172 i41d5e8 pre.code rfl pre.rdi 0#8 rfl (by decide) (by decide) ?_
  intro _ ok accepted
  refine pre.store 152 i41d5ee ok.code rfl pre.rdi x.budget pre.rcx (by decide) (by decide) ?_
  intro _ limit budget
  refine .done (pre.zero zero 156 i41d5f4 limit.code rfl pre.rdi (.inr rfl)
    (by decide) (by decide) ?_)
  intro _ g dg pair counts
  refine pre.zero zero 72 i41d5fc pair.code rfl pre.rdi (.inr rfl) (by decide) (by decide) ?_
  intro _ h dh gap _
  refine block (pre.store 174 i41d601 gap.code rfl pre.rdi (Bits.ofNat 8 e.val) pre.rsi
    (by decide) (by decide) ?_)
  intro _ tag error
  refine .sumImm .add i41d608 tag.code rfl ?_
  refine pre.count i41d60c i41d60e tag.code rfl pre.rsp ?_
  intro o push
  refine .mov i41d60f push.code rfl ?_
  have forward : h.df = a.flags.df := dh.trans (dg.trans df)
  refine .done ((move c _ o src (x.result + 16#64) push.code ?_ ?_ ?_ ?_ ?_
    pre.source (pre.output.slice (by decide)) ?_).bind ?_)
  · rfl
  · exact forward.trans pre.forward
  · rfl
  · exact pre.rdx
  · exact congrArg (· + 16#64) pre.rdi
  · rw [pre.output.offset (by decide)]
    exact Nat.le_trans pre.below (Nat.le_add_right ..)
  intro _ _ moved
  have payload := Change.region pre.output (d := 16) (size := 56) (by decide) moved.code moved.frame
  have afterTag := push.seq payload
  have afterPair := gap.seq (tag.seq afterTag)
  have afterLimit := pair.seq afterPair
  have afterOk := limit.seq afterLimit
  have fixed := moved.kept
  refine .done ⟨moved.rip, ⟨fixed.rbx, fixed.rbp, fixed.r12, fixed.r13, fixed.r14, fixed.r15,
    fixed.df.trans forward⟩, moved.rsp, moved.rax, (congrArg (Bits.zext 32) moved.r8).trans pre.r8,
    moved.r9.trans pre.rdi, moved.code, (ok.seq afterOk).frame, accepted.keep afterOk ?_,
    budget.keep afterLimit ?_, counts.keep afterPair ?_, error.keep afterTag ?_⟩
  all_goals unfold window; decide

private theorem ret (pre : Entry c x e src a m) (code : programImage.Loaded c n)
    (rip : b.rip = 0x41d641#64) (rsp : b.gpr.get .rsp = slot x.sp 84) (kept : Header.Kept a b)
    (outside : Outside c m n (writes x)) (result : Abi.RustResult c n x (answer e)) :
    Run c (Returned c x e a m) b n := by
  have ra := outside.read pre.stack.ra (by
    intro i hi
    have above := pre.above
    have below := pre.below
    unfold writes Scratch Region
    omega)
  refine .lift (.mov i41d641 code rip ?_)
  refine .ret i41d644 code rfl rsp ra pre.stack.low ?_
  exact .done ⟨result, code,
    ⟨kept.rbx, kept.rbp, kept.r12, kept.r13, kept.r14, kept.r15, kept.df⟩,
    rfl, slot_next x.sp 83, outside⟩

set_option maxHeartbeats 800000 in
private theorem fill (zero : Zero.Correct) (store : Repeat.StoreCorrect)
    (pre : Entry c x e src a m) (copied : Copied c x e a m b n) :
    Run c (Returned c x e a m) b n := by
  refine pre.zero zero 0 i41d614 copied.code copied.rip copied.r9 (.inl rfl)
    (by decide) (by decide) ?_
  intro _ f df first _
  refine pre.zero zero 8 i41d618 first.code rfl copied.r9 (.inl rfl) (by decide) (by decide) ?_
  intro _ g dg second _
  refine block (pre.store 173 i41d61d second.code rfl copied.r9 0#8
    (congrArg (Bits.zext 8) copied.rax) (by decide) (by decide) ?_)
  intro _ flag sorryFlag
  refine pre.store 164 i41d624 flag.code rfl copied.r9 x.memo copied.r8 (by decide) (by decide) ?_
  intro _ power memo
  refine .done (pre.zero zero 168 i41d62b power.code rfl copied.r9 (.inl rfl)
    (by decide) (by decide) ?_)
  intro _ h dh ax axioms
  refine block (.mov i41d633 ax.code rfl ?_)
  refine .sumImm .add i41d636 ax.code rfl ?_
  refine pre.count i41d63a i41d63c ax.code rfl copied.rsp ?_
  intro o push
  refine Header.Rule.zero32 i41d63d push.code rfl ?_
  intro t dt
  have prev := copied.kept
  have forward : t.df = a.flags.df := dt.trans (dh.trans (dg.trans (df.trans prev.df)))
  refine .done ((store c _ o (x.result + 80#64) push.code ?_ ?_ ?_ ?_ ?_
    (pre.output.slice (by decide))).bind ?_)
  · rfl
  · exact forward.trans pre.forward
  · rfl
  · rfl
  · exact congrArg (· + 80#64) copied.r9
  intro _ _ filled
  have cleared := Change.region pre.output (d := 80) (size := 72) (by decide) filled.code filled.frame
  have afterAx := push.seq cleared
  have afterPower := ax.seq afterAx
  have afterFlag := power.seq afterPower
  have all := first.seq (second.seq (flag.seq afterFlag))
  have fixed := filled.kept
  refine ret pre filled.code filled.rip filled.rsp
    ⟨fixed.rbx.trans prev.rbx, fixed.rbp.trans prev.rbp, fixed.r12.trans prev.r12,
      fixed.r13.trans prev.r13, fixed.r14.trans prev.r14, fixed.r15.trans prev.r15,
      fixed.df.trans forward⟩ (copied.outside.trans all.frame) ?_
  obtain ⟨peak, decls⟩ := (copied.counts.keep all (by unfold window; decide)).splitZero
  refine ⟨(copied.budget.keep all ?_).read pre.output pre.aligned (by decide) (by decide),
    peak.read pre.output pre.aligned (by decide) (by decide),
    decls.read pre.output pre.aligned (by decide) (by decide),
    (memo.keep afterPower ?_).read pre.output pre.aligned (by decide) (by decide),
    (axioms.keep afterAx ?_).read pre.output pre.aligned (by decide) (by decide),
    (copied.accepted.keep all ?_).read pre.output pre.aligned (by decide) (by decide),
    (sorryFlag.keep afterFlag ?_).read pre.output pre.aligned (by decide) (by decide),
    (copied.error.keep all ?_).read pre.output pre.aligned (by decide) (by decide)⟩
  all_goals unfold window; decide

theorem correct : Zero.Correct → Repeat.Correct → Outcome.Correct := by
  intro zero rep c x e src a m pre
  exact (copy zero rep.1 pre).bind fun _ _ h => fill zero rep.2 pre h

end X86Verify.Outcome
