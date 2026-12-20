import X86Verify.Proofs.Header.Batch
import X86Verify.Proofs.Header.Compare

/-! Lift the one-byte REP calculation through Rattle's fetch, dispatch and
single-step checks. The PC stays put precisely while bytes remain. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.StringCopy
open X86 X86.User X86.Insn Machine Code

def advance (a : IntRegs) (next : U64) (n : Nat) : IntRegs :=
  { a with
    gpr := ((a.gpr.set .rsi (a.gpr.get .rsi + 1#64)).set .rdi (a.gpr.get .rdi + 1#64)).set
      .rcx (Bits.ofNat 64 n)
    rip := if n = 0 then next else a.rip }

private theorem effect (r : Regs) (size n : Nat) (rf : Bool) :
    intRegs (result { r with user := fetched r.user size } r n rf).user =
      advance (intRegs r.user) (r.rip + Bits.ofNat 64 size) n := by
  rfl

private theorem clear {h : UserConfig} {r : Regs} (o : Ordinary h r) :
    r.interruptShadow = .none := by
  change r.hidden.interruptShadow = _
  rw [o.hidden]
  rfl

variable {c : Context} {a : IntRegs} {m : Contents} {n : Nat} {P : Post}
  {p q : U64} {v old : Byte}

/-- One complete fetched REP MOVSB cycle at any certified PC, with positive RCX.
The continuation sees one byte written and the two pointers advanced. -/
theorem fetchedByte {pc next : U64} {bytes : List Byte}
    (enc : Encoding programImage pc next (.string byteMove) bytes)
    (code : programImage.Loaded c m) (rip : a.rip = pc)
    (dir : a.flags.df = false) (count : (a.gpr.get .rcx).toNat = n + 1)
    (rsi : a.gpr.get .rsi = p) (rdi : a.gpr.get .rdi = q)
    (source : Read c m p v) (target : Cell c m q old)
    (k : P (advance a next n) (c.store m q v)) : CopyStep c a m P := by
  have input := source.read
  have output := target.write
  rw [byteBytes] at input output
  obtain ⟨src, srcAt, value, stable⟩ := input.head
  obtain ⟨dst, dstAt, _, canWrite⟩ := output.head
  intro h cpu r fault s cmov prof o eq restarts
  subst a
  change r.rip = pc at rip
  subst pc
  change r.gpr.get .rsi = p at rsi
  change r.gpr.get .rdi = q at rdi
  subst p q
  let work : Regs := { r with user := fetched r.user bytes.length }
  let x : InstrState := ⟨r, m, false⟩
  have access : Accesses s work x src dst v :=
    ⟨⟨source.low, srcAt⟩, ⟨target.low, dstAt⟩, stable, canWrite.2, value, dir,
      o.fetched _, o.user, restarts, prof⟩
  rw [o.system.cycle]
  refine WpEnv.Wp.cycle (s := s) (subset := fun _ _ _ => true) rfl rfl o rfl enc.low
    (code.code enc) (enc.decode cpu cmov) restarts ?_
  refine repeated access (clear o) (clear access.ordinary) count ?_
  intro rf y last grows
  refine ⟨o.user.noStep, grows.saved, ⟨{ o.user with }, o.system, o.hidden⟩, rfl, ?_, ?_⟩
  · by_cases endCopy : n = 0
    · exact Or.inl (last endCopy)
    · right
      exact if_neg endCopy
  · change P (intRegs (result { r with user := fetched r.user bytes.length } r n rf).user)
      (y.mem.write [(dst, v)])
    rw [effect, enc.after, grows.memory]
    rw [Context.store, byteBytes, AddressSpace.store_cons dstAt] at k
    exact k

theorem cycle (code : programImage.Loaded c m) (rip : a.rip = 0x4214d2#64)
    (dir : a.flags.df = false) (count : (a.gpr.get .rcx).toNat = n + 1)
    (rsi : a.gpr.get .rsi = p) (rdi : a.gpr.get .rdi = q)
    (source : Read c m p v) (target : Cell c m q old)
    (k : CopyExec c P (advance a 0x4214d4#64 n) (c.store m q v)) :
    CopyExec c P a m := by
  refine .copy rip (CopyExec c P) ?_ (fun _ _ exec => exec)
  exact fetchedByte i4214d2 code rip dir count rsi rdi source target k

end X86Verify.Header.StringCopy
