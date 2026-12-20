import X86Verify.Proofs.Header.StringOperands

/-! MOVSB has one store request per one-byte batch. The load can appear in the
operand calculation or as the first request of the transfer itself. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.StringCopy
open X86 X86.User X86.User.WpEnv X86.Insn Machine

variable {s : WpEnv} {r : Regs} {x : InstrState} {src dst : PAddr} {v : Byte}

private theorem onePiece (cpu : CpuModel) (a : PAddr) (store : Bool) :
    Physical.split cpu .ordinary store ⟨0, [a]⟩ = .ret [⟨0, [a]⟩] := by
  rw [Physical.split]
  dsimp only
  rw [show ([a] : Loc).headD 0 = a from rfl, show ([a] : Loc).length = 1 from rfl, single]
  rfl

private def put (a : PAddr) : MovePart := ⟨0, true, ⟨0, [a]⟩⟩

private def get (a : PAddr) : MovePart := ⟨0, false, ⟨0, [a]⟩⟩

private theorem scheduleKnown (cpu : CpuModel) (v : Byte) (d : PAddr) :
    Physical.schedule cpu .ordinary .inOrder [(⟨.value v, [d]⟩ : DataMove 8)] = .ret [put d] := by
  simp only [Physical.schedule, List.zipIdx_cons, List.zipIdx_nil, Prog.mapM,
    Physical.parts, Physical.sourcePieces, onePiece]
  rfl

private theorem scheduleMemory (cpu : CpuModel) (a d : PAddr) :
    Physical.schedule cpu .ordinary .inOrder [(⟨.memory [a], [d]⟩ : DataMove 8)] =
      .ret [get a, put d] := by
  simp only [Physical.schedule, List.zipIdx_cons, List.zipIdx_nil, Prog.mapM,
    Physical.parts, Physical.sourcePieces, onePiece]
  rfl

private theorem writeByte {Q} (h : Accesses s r x src dst v)
    (k : Q () (x.write [(dst, v)])) :
    s.Wp (Physical.perform .string [v] [put dst]) x Q := by
  have bytes : Loc.place [dst] (v >>> (8 * 0)) = [(dst, v)] := by
    change [(dst, Bits.zext 8 ((v >>> 0) >>> 0))] = _
    simp [Bits.zext]
  rw [put, Physical.perform, Physical.storePiece]
  change s.Wp ((Prog.request (.store .string (Loc.place [dst] (v >>> (8 * 0))))).bind
    fun _ => .ret ()) x Q
  rw [bytes]
  exact ⟨List.forall_mem_singleton.mpr ⟨_, h.target.found⟩,
    List.forall_mem_singleton.mpr h.writable, k⟩

private theorem writeLoaded {Q} (h : Accesses s r x src dst v)
    (k : Q () r (x.write [(dst, v)])) :
    s.Runs (Sem.transfer .ordinary .string .inOrder [(⟨.value v, [dst]⟩ : DataMove 8)]) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.transfer, scheduleKnown]
  exact writeByte h k

private theorem writeDirect {Q} (h : Accesses s r x src dst v)
    (k : Q () r (x.write [(dst, v)])) :
    s.Runs (Sem.transfer .ordinary .string .inOrder [(⟨.memory [src], [dst]⟩ : DataMove 8)]) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.transfer, scheduleMemory]
  refine ⟨trivial, Or.inl ⟨List.forall_mem_singleton.mpr ⟨_, h.source.found⟩,
    fun seen same => ?_⟩⟩
  change s.Wp (Physical.perform .string
    [0#8 ||| Bits.zext 8 (seen.read 8 [src]) <<< 0] [put dst]) x (fun _ => Q () r)
  rw [readByte h .refl same]
  exact writeByte h k

private theorem storeLoaded {Q} (h : Accesses s r x src dst v)
    (k : Q 1 r (x.write [(dst, v)])) :
    s.Runs (byteMove.storeAll plan [⟨.value v, [dst]⟩]) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  exact writeLoaded h k

private theorem storeDirect {Q} (h : Accesses s r x src dst v)
    (k : Q 1 r (x.write [(dst, v)])) :
    s.Runs (byteMove.storeAll plan [⟨.memory [src], [dst]⟩]) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  exact writeDirect h k

private theorem reorder {P : Bool → Regs → InstrState → Prop}
    (k : ∀ b, P b r x) : s.Runs (Sem.shows .accessesReorder) r x P :=
  ⟨trivial, fun b _ => k b⟩

attribute [local irreducible] StringInstr.copyLoaded

theorem elements {Q} (h : Accesses s r x src dst v)
    (k : ∀ y, Extends x y → Q 1 r (y.write [(dst, v)])) :
    s.Runs (byteMove.elements plan) r x Q := by
  refine Runs.bind (m := Sem.shows .accessesReorder) (reorder ?_)
  intro ahead
  cases ahead
  · refine Runs.bind (m := StringInstr.batch plan (byteMove.copy .ds))
      (g := byteMove.storeAll plan) ?_
    exact (directBatch h).run fun y xy => storeDirect (h.grow xy) (k y xy)
  · refine Runs.bind (m := byteMove.copyLoaded plan .ds) (g := byteMove.storeAll plan) ?_
    exact (loadedBatch h).run fun y xy => storeLoaded (h.grow xy) (k y xy)

end X86Verify.Header.StringCopy
