import X86Verify.Proofs.Header.StringOperands

/-! One STOSB batch. Its only detached operand is the destination. A
successful translation produces one physical byte and the ordinary
store request writes AL. A translation fault can restart the instruction. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Repeat.Fill
open X86 X86.User X86.User.WpEnv X86.Insn Machine Header

def byteStore : StringInstr := ⟨.stos .counted, .b8, .b64⟩

structure Target (s : WpEnv) (r : Regs) (x : InstrState) (old : Byte) : Prop where
  low : (r.gpr.get .rdi).toNat < 2 ^ 47
  held : PointsTo s.space s.footprint x.mem .write (r.gpr.get .rdi).toNat [old]
  al : Bits.zext 8 (r.gpr.get .rax) = 0#8
  forward : r.flags.df = false
  ordinary : Ordinary s.config r
  plain : Plain x.saved.user
  restart : s.Restarts x
  profile : ByteProfile s.config.cfg.profile

def written (s : WpEnv) (r : Regs) (x : InstrState) : InstrState :=
  { x with mem := s.space.store x.mem (r.gpr.get .rdi).toNat [0#8] }

variable {s : WpEnv} {r : Regs} {x : InstrState} {old : Byte}

/-- With no other elements to interleave, detaching the first operand and
then executing its tree needs only an ordinary WP for that operand. -/
private theorem singleton {α : Type} {f : Nat → Sem α} {Q}
    (h : s.Runs (f 0) r x fun a _ y => Q [a] r y) :
    s.Runs (StringInstr.batch StringCopy.plan f) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine .bind (.bind (.lift ?_))
  exact Wp.bind (Wp.bind h)

private theorem fill {d : PAddr} {Q} (h : Target s r x old)
    (found : s.space.lookup .write (r.gpr.get .rdi).toNat = some d)
    (k : Q [⟨.value 0#8, [d]⟩] r x) :
    s.Runs (StringInstr.batch StringCopy.plan byteStore.fill) r x Q := by
  have al : readGpr .b8 .rax s.env r = .ret (0#8, r) := by
    change Prog.ret (Bits.zext 8 (r.gpr.get .rax), r) = _
    rw [h.al]
  have ptr : byteStore.pointer .rdi 0 s.env r = .ret (r.gpr.get .rdi, r) := by
    change Prog.ret (r.gpr.get .rdi + negateIf r.flags.df 0#64, r) = _
    rw [h.forward]
    simp [negateIf]
    rfl
  refine singleton (.bind (.done al (.bind (.bind (.done ptr ?_)))))
  refine locateWithin (p := r.gpr.get .rdi) (n := 1) h.ordinary h.plain h.restart rfl h.held
    rfl (by decide) (by omega) h.low ?_
  intro loc eq _ _
  rw [eq, List.length_cons, AddressSpace.loc_succ found]
  exact k

private def put (d : PAddr) : MovePart := ⟨0, true, ⟨0, [d]⟩⟩

private theorem schedule (cpu : CpuModel) (d : PAddr) :
    Physical.schedule cpu .ordinary .inOrder [(⟨.value 0#8, [d]⟩ : DataMove 8)] =
      .ret [put d] := by
  have piece : Physical.split cpu .ordinary true ⟨0, [d]⟩ = .ret [⟨0, [d]⟩] := by
    rw [Physical.split]
    dsimp only
    rw [show ([d] : Loc).headD 0 = d from rfl, show ([d] : Loc).length = 1 from rfl,
      StringCopy.single]
    rfl
  simp only [Physical.schedule, List.zipIdx_cons, List.zipIdx_nil, Prog.mapM,
    Physical.parts, Physical.sourcePieces, piece]
  rfl

private theorem transfer {d : PAddr} {Q}
    (found : s.space.lookup .write (r.gpr.get .rdi).toNat = some d)
    (writable : s.footprint.writable d) (k : Q 1 r (x.write [(d, 0#8)])) :
    s.Runs (byteStore.storeAll StringCopy.plan [⟨.value 0#8, [d]⟩]) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  refine .bind (.done rfl (.lift ?_))
  change s.Wp (Physical.transfer s.env.cpu .ordinary .string .inOrder
    [(⟨.value 0#8, [d]⟩ : DataMove 8)]) x (fun _ => Q 1 r)
  rw [Physical.transfer, schedule]
  exact ⟨List.forall_mem_singleton.mpr ⟨_, found⟩, List.forall_mem_singleton.mpr writable, k⟩

attribute [local irreducible] WpEnv.Runs in
theorem elements {Q} (h : Target s r x old) (k : Q 1 r (written s r x)) :
    s.Runs (byteStore.elements StringCopy.plan) r x Q := by
  obtain ⟨d, found, _, rights⟩ := h.held.head
  refine Runs.bind (m := StringInstr.batch StringCopy.plan byteStore.fill) (fill h found ?_)
  refine transfer found rights.2 ?_
  rw [written, AddressSpace.store_cons found] at k
  exact k

end X86Verify.Repeat.Fill
