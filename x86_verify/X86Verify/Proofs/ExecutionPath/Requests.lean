import X86Verify.Proofs.ExecutionPath.Memory
import X86Verify.Specs.Path

/-!
One thread and a fixed address space. The witness uses only Rattle user answers
and memory propagation. It never enters the kernel or asks a world for input.
-/
namespace X86Verify.Machine.ExecutionPath
open X86 X86.User

/-- An actual Rattle reply from the running instruction. The next request
starts with all writes propagated and the delayed bit still clear. -/
def Answer (c : Context) (h : UserConfig) (r : Regs) (m : Contents)
    (q : Req) (k : q.Ans → Prog Regs) (v : q.Ans) (r' : Regs) (n : Contents) : Prop :=
  ∃ after, UserAnswer h kernel
    (machine c (.running r false (.ask q k)) (.initial m)) 0 r q v r' after ∧
    Drains h.cfg.profile after n

variable {c : Context} {h : UserConfig} {r : Regs} {m : Contents}

private theorem answer {q : Req} (k : q.Ans → Prog Regs)
    {P : q.Ans → InstrState → Prop} (model : Req.Modelled c.space r q)
    (wp : ReqWp h c.space c.fp ⟨r, m, false⟩ q P) :
    ∃ v r' n, Answer c h r m q k v r' n ∧ P v ⟨r', n, false⟩ := by
  have same : c.fp.Same m m := fun _ _ => rfl
  cases q with
  | any bound =>
    exact ⟨0, r, m, ⟨_, .any (Nat.zero_le _), .inl rfl⟩, wp _ (Nat.zero_le _)⟩
  | choice d =>
    have ok := Policy.admits_pick (h.cfg.profile d) false
    exact ⟨_, r, m, ⟨_, .choice ok, .inl rfl⟩, wp _ ok⟩
  | translate la acc =>
    exact ⟨c.space.translate la acc, r, m, ⟨_, .translate, .inl rfl⟩, wp.1⟩
  | fetch loc =>
    obtain ⟨after, served, drains⟩ := serveFetch h.cfg.profile m loc
    exact ⟨_, r, m, ⟨after, .fetch served, drains⟩, wp.2⟩
  | load loc =>
    obtain ⟨after, served, drains⟩ := serveLoad h.cfg.profile m loc
    refine ⟨m.read _ loc, r, m, ⟨after, .exact served, drains⟩, ?_⟩
    obtain ⟨_, read⟩ | any := wp
    · exact read m same
    · exact any _
  | store kind bytes =>
    obtain ⟨after, served, drains⟩ := serveStore h.cfg.profile m kind bytes
    exact ⟨(), r, m.write bytes, ⟨after, .store served, drains⟩, wp.2⟩
  | rmw who loc g =>
    obtain ⟨after, served, drains⟩ := serveRmw h.cfg.profile m who loc g
    exact ⟨m.read _ loc, r, _, ⟨after, .update served, drains⟩, wp.2 m same⟩
  | fence f =>
    obtain ⟨after, served, drains⟩ := serveFence h.cfg.profile m f
    exact ⟨(), r, m, ⟨after, .fence served, drains⟩, wp⟩
  | persist g => exact ⟨(), g r, m, ⟨_, .persist, .inl rfl⟩, wp⟩
  | changeTlb _ => exact ⟨(), r, m, ⟨_, .changeTlb, .inl rfl⟩, wp ()⟩
  | platform request =>
    cases request with
    | readMsr index =>
      have ok : h.admitsMsr index ((h.fixedMsr index).map (·.value)) := by
        unfold UserConfig.admitsMsr
        cases h.fixedMsr index <;> simp
      exact ⟨_, r, m, ⟨_, .readMsr ok, .inl rfl⟩, wp _ ok⟩
    | random | clock => exact False.elim wp
    | _ => exact False.elim model
  | readApic | writeApic | translatePhysical | virt => exact False.elim model

/-- A finite path down a Rattle instruction tree. It can only finish at
`ret`. No delayed translation, fault, stop or other exit is a constructor. -/
inductive Requests (c : Context) (h : UserConfig) :
    Prog Regs → Regs → Contents → Regs → Regs → Contents → Prop where
  | ret {r m result} : Requests c h (.ret result) r m result r m
  | ask {q : Req} {k : q.Ans → Prog Regs} {r m v r' n result saved final}
      (model : Req.Modelled c.space r q)
      (rights : ReqWp h c.space c.fp ⟨r, m, false⟩ q fun _ _ => True)
      (reply : Answer c h r m q k v r' n)
      (rest : Requests c h (k v) r' n result saved final) :
      Requests c h (.ask q k) r m result saved final

/-- Only the extra delayed page-fault branch of the WP may use this handler. -/
def fault (_ : Exception) (x : InstrState) : Prop := x.delayed = true

theorem requests_of_wp {t : Prog Regs} {P : Regs → InstrState → Prop}
    (wp : User.Wp h c.space c.fp P fault t ⟨r, m, false⟩) :
    ∃ result saved n, Requests c h t r m result saved n ∧ P result ⟨saved, n, false⟩ := by
  induction t generalizing r m with
  | ret result => exact ⟨result, r, m, .ret, wp⟩
  | exit reason =>
    cases reason with
    | raise _ => exact Bool.noConfusion (show false = true from wp)
    | _ => exact False.elim wp
  | ask q k ih =>
    obtain ⟨v, r', n, reply, next⟩ := answer (c := c) (h := h) k wp.1 wp.2
    obtain ⟨result, saved, final, rest, post⟩ := ih v next
    exact ⟨result, saved, final, .ask wp.1 (wp.2.mono fun _ _ _ => trivial) reply rest, post⟩

end X86Verify.Machine.ExecutionPath
