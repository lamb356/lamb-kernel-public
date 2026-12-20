import X86Verify.Proofs.Header.ReadPieces
import X86Verify.Proofs.Header.Translation
import X86Verify.Machine.Scalar

/-! A scalar MOV from any alignment of the caller's byte slice. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Unaligned
open X86 X86.User X86.User.WpEnv X86.Insn Machine
variable {s : WpEnv} {x : InstrState} {r : Regs} {p : U64} {base dst : Gpr} {d : U64}
  {sz : Size} {v : Bits sz.bits}

private theorem loadBytes {Q : Bits sz.bits → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restart : s.Restarts x)
    (addressEq : addr r.gpr base d = p)
    (low : p.toNat + sz.bits / 8 ≤ 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (k : ∀ y, Extends x y → Q v r y) :
    s.Runs (readMem sz (operand base d)) r x Q := by
  have scalar : Machine.Scalar sz.bits := by unfold Machine.Scalar; cases sz <;> decide
  have span : Span p (sz.bits / 8) := ⟨low, by unfold Machine.Scalar at scalar; omega⟩
  have small : sz.bits / 8 ≤ 8 := by unfold Machine.Scalar at scalar; omega
  have flat : Segmentation.longModeBase r (operand base d).seg = 0#64 := by
    simp only [operand, Decode.DecodeM.usualSeg]
    split <;> rfl
  have mapped : Mapped s.space .read p (sz.bits / 8) := by
    intro i lt
    obtain ⟨a, found, _⟩ := held.at (k := i) (by rw [bytes_size]; exact lt)
    exact ⟨a, found⟩
  refine .bind (.bind (.done Machine.address ?_))
  rw [addressEq]
  refine .bind (.done (o.linearAligned (.flat flat span) span) ?_)
  refine .bind (.done (o.programAccess _) (.lift ?_))
  refine (locate plain restart low (by unfold Machine.Scalar at scalar; omega) small mapped).wp ?_
  rintro _ y xy rfl
  refine .bind (.done rfl (.lift (Tearing.load _ scalar ?_ (k y xy))))
  rw [xy.memory]
  exact held

theorem load {a : IntRegs} {c : Context} {m : Contents} {Q : Post}
    {pc next : U64} {image bytes} (enc : Encoding image pc next
      (.move (.mov sz (.reg (.low dst) (.mem (operand base d))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (addressEq : addr a.gpr base d = p) (word : FieldRead c m p v)
    (k : Exec c Q ⟨writeRegAt a.gpr dst v, next, a.flags⟩ m) :
    Exec c Q a m := by
  refine .effect enc code rip (fun b => { b with gpr := writeRegAt b.gpr dst v }) m k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind ?_))
  exact loadBytes o plain restart (eq ▸ addressEq) word.low word.read fun _ xy =>
    ⟨xy.saved, rfl, xy.memory⟩

end X86Verify.Header.Unaligned
