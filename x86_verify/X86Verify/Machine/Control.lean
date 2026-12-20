import X86Verify.Machine.Memory

/-!
Rules for ordinary 64-bit control transfer and the integer stack. Even for a direct CALL
we must account for CET, the processor's choice of when to check the target, the stack
write (including recoverable page faults), and the final jump.
-/
namespace X86Verify.Machine
open X86 X86.User X86.User.WpEnv X86.Insn

variable {s : WpEnv} {r : Regs} {x : InstrState} {sp v : U64}

private theorem noShadow (o : Ordinary s.config r) : r.shadowActive = false := by
  simp [Regs.shadowActive, Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]

private theorem pushValue {Q : Unit → Regs → InstrState → Prop} {old}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restart : s.Restarts x)
    (rsp : r.gpr.get .rsp = sp + 8#64)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (slot : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q () { r with gpr := r.gpr.set .rsp sp }
      { x with mem := s.space.store x.mem sp.toNat v.toBytes }) :
    s.Runs (Sem.pushValue v) r x Q := by
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  refine .bind (.bind (.done (stackOffset o) ?_))
  refine .mono (.storeSlot plain restart aligned low o slot size ?_) fun _ _ _ => .bind
  exact .done (moveStack o) k

private theorem popReturn {Q : U64 → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restart : s.Restarts x)
    (rsp : r.gpr.get .rsp = sp) (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (slot : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q v { r with gpr := r.gpr.set .rsp (sp + 8#64) } x) :
    s.Runs (Insn.popReturn .b64) r x Q := by
  subst sp
  refine .bind (.done rfl ?_)
  rw [noShadow o]
  refine .bind (.done (stackOffset o) (.bind ?_))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restart aligned low o slot ?_) fun _ _ _ => .bind
  exact .bind (.done (moveStack o) k)

private theorem callGuard {Q : Unit → Regs → InstrState → Prop} {target : U64}
    (o : Ordinary s.config r) (low : target.toNat < 2 ^ 47) (k : Q () r x) :
    s.Runs (Sem.unlessShown .badCallPushes (Sem.beforeFault (Sem.checkTarget target)
      (Sem.whenShown .badCallChecksStack (Sem.void (Sem.stackSlot 64 1))))) r x Q := by
  have ok : Sem.checkTarget target s.env r = .ret ((), r) :=
    bind_done (o.linearCode (canonical_low low)) rfl
  refine .bind ⟨trivial, fun _ _ => .when (fun _ => ?_) fun _ => k⟩
  exact .bind (.done (attempt_done (bind_done ok rfl)) k)

private theorem callTo {Q : Unit → Regs → InstrState → Prop} {old} {target : U64} {shadow}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restart : s.Restarts x)
    (rsp : r.gpr.get .rsp = sp + 8#64)
    (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
    (slot : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (valid : target.toNat < 2 ^ 47)
    (k : Q () { r with gpr := r.gpr.set .rsp sp, rip := target }
      { x with mem := s.space.store x.mem sp.toNat r.rip.toBytes }) :
    s.Runs (Insn.callTo .b64 target shadow) r x Q := by
  refine .bind (.bind (.done rfl ?_))
  rw [noShadow o, Bool.and_false]
  refine .bind (callGuard o valid ?_)
  refine pushValue o plain restart rsp aligned low slot size ?_
  have after : Ordinary s.config { r with gpr := r.gpr.set .rsp sp } :=
    ⟨{ o.user with }, o.system, o.hidden⟩
  refine .bind (.done (bind_done rfl (when_false ?_)) (.jump after valid k))
  rw [after.long, Bool.not_true, Bool.and_false]

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Image}
  {pc next offset : U64} {bytes : List Byte} {g : Gpr} {old : U64}

namespace Exec

theorem jcc {cond}
    (enc : Encoding image pc next (.branch (.jcc cond .b64 offset)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (low : (next + offset).toNat < 2 ^ 47)
    (taken : cond.holds a.flags = true → Exec c Q { a with rip := next + offset } m)
    (skipped : cond.holds a.flags = false → Exec c Q { a with rip := next } m) :
    Exec c Q a m := by
  refine compute enc code rip ?_
  intro _ _ _ _ _ _ _
  exact .jcc low taken skipped

theorem jmp (enc : Encoding image pc next (.branch (.jmp .b64 offset)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (low : (next + offset).toNat < 2 ^ 47)
    (k : Exec c Q { a with rip := next + offset } m) : Exec c Q a m := by
  refine compute enc code rip ?_
  rintro _ _ _ _ _ _ _ r o eq
  have target : r.rip = next := congrArg IntRegs.rip eq
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine .jump (target := r.rip + offset) o (target ▸ low) ?_
  exact ⟨rfl, _, rfl, (show Exec c Q { intRegs r.user with rip := r.rip + offset } m by
    rw [eq, target]; exact k)⟩

theorem push (enc : Encoding image pc next (.stack (.push .b64 (.reg (.low g)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (rsp : a.gpr.get .rsp = sp + 8#64)
    (slot : Cell c m sp old)
    (k : Exec c Q ⟨a.gpr.set .rsp sp, next, a.flags⟩ (c.store m sp (a.gpr.get g))) :
    Exec c Q a m := by
  refine compute enc code rip ?_
  intro _ _ _ _ _ plain restart
  exact .push plain restart slot.aligned64 slot.low rsp slot.write rfl k

theorem pushImm (enc : Encoding image pc next (.stack (.push .b64 (.imm v))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (rsp : a.gpr.get .rsp = sp + 8#64)
    (slot : Cell c m sp old)
    (k : Exec c Q ⟨a.gpr.set .rsp sp, next, a.flags⟩ (c.store m sp v)) :
    Exec c Q a m := by
  refine compute enc code rip ?_
  intro _ _ _ _ _ plain restart r o eq
  have regs : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have flags : r.flags = a.flags := congrArg IntRegs.flags eq
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine pushValue o plain restart (regs ▸ rsp) slot.aligned64 slot.low slot.write rfl
    ⟨rfl, ⟨r.gpr.set .rsp sp, r.rip, r.flags⟩, rfl, ?_⟩
  change Exec c Q ⟨r.gpr.set .rsp sp, r.rip, r.flags⟩ (c.store m sp v)
  rwa [regs, flags, show r.rip = next from congrArg IntRegs.rip eq]

theorem pop (enc : Encoding image pc next (.stack (.pop .b64 (.reg (.low g)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (rsp : a.gpr.get .rsp = sp)
    (slot : Read c m sp v)
    (k : Exec c Q ⟨(a.gpr.set .rsp (sp + 8#64)).set g v, next, a.flags⟩ m) :
    Exec c Q a m := by
  refine compute enc code rip ?_
  intro _ _ _ _ _ plain restart
  exact .pop plain restart slot.aligned64 slot.low rsp slot.read k

theorem ret (enc : Encoding image pc next (.branch (.ret .b64 0#16)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (rsp : a.gpr.get .rsp = sp)
    (slot : Read c m sp v) (low : v.toNat < 2 ^ 47)
    (k : Exec c Q ⟨a.gpr.set .rsp (sp + 8#64), v, a.flags⟩ m) :
    Exec c Q a m := by
  refine compute enc code rip ?_
  intro _ _ _ _ s plain restart r o eq
  have regs : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have flags : r.flags = a.flags := congrArg IntRegs.flags eq
  refine .bind (.done rfl ?_)
  refine .bind (popReturn o plain restart (regs ▸ rsp) slot.aligned64 slot.low slot.read ?_)
  have after : Ordinary s.config { r with gpr := r.gpr.set .rsp (sp + 8#64) } :=
    ⟨{ o.user with }, o.system, o.hidden⟩
  refine .bind (.jump after low (.done (moveStack (after.setRip v)) ?_))
  refine ⟨rfl, ⟨(r.gpr.set .rsp (sp + 8#64)).set .rsp (sp + 8#64 + 0#64), v, r.flags⟩, rfl, ?_⟩
  change Exec c Q ⟨(r.gpr.set .rsp (sp + 8#64)).set .rsp
    (sp + 8#64 + 0#64), v, r.flags⟩ m
  have twice (t : Table Gpr U64) (p : U64) :
      (t.set .rsp p).set .rsp p = t.set .rsp p := by
    apply Table.ext
    intro g
    by_cases h : g = .rsp <;> simp [Table.get_set, h]
  rwa [BitVec.add_zero, twice, regs, flags]

theorem call (enc : Encoding image pc next (.branch (.call .b64 offset)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (rsp : a.gpr.get .rsp = sp + 8#64)
    (slot : Cell c m sp old) (low : (next + offset).toNat < 2 ^ 47)
    (k : Exec c Q ⟨a.gpr.set .rsp sp, next + offset, a.flags⟩ (c.store m sp next)) :
    Exec c Q a m := by
  refine compute enc code rip ?_
  intro _ _ _ _ _ plain restart r o eq
  have regs : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have flags : r.flags = a.flags := congrArg IntRegs.flags eq
  have target : r.rip = next := congrArg IntRegs.rip eq
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine callTo (target := r.rip + offset) o plain restart (regs ▸ rsp) slot.aligned64
    slot.low slot.write rfl (target ▸ low) ⟨rfl, ⟨r.gpr.set .rsp sp, r.rip + offset, r.flags⟩, rfl, ?_⟩
  change Exec c Q ⟨r.gpr.set .rsp sp, r.rip + offset, r.flags⟩ (c.store m sp r.rip)
  rwa [regs, flags, target]


/-- Use a condition established in the source arithmetic when splitting control flow. -/
theorem branch {cond} (test : Prop) [Decidable test]
    (enc : Encoding image pc next (.branch (.jcc cond .b64 offset)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc) (low : (next + offset).toNat < 2 ^ 47)
    (holds : cond.holds a.flags = decide test)
    (taken : test → Exec c Q { a with rip := next + offset } m)
    (skipped : ¬ test → Exec c Q { a with rip := next } m) : Exec c Q a m :=
  .jcc enc code rip low (fun yes => taken (of_decide_eq_true (holds.symm.trans yes)))
    (fun no => skipped (of_decide_eq_false (holds.symm.trans no)))

end Exec
end X86Verify.Machine
