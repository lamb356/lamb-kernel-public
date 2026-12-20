import X86Verify.Proofs.Header.Probe
import X86.Proofs.Monad

/-! Composition of probes through the model's exception handlers, detached operands and
concurrent address calculations. The single-byte copy is allowed either evaluation order. -/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User X86.User.WpEnv

variable {α β : Type} {s : WpEnv} {x y : InstrState} {r : Regs}

namespace Probe

theorem mono {t : Prog α} {P Q} (h : Probe s P t x) (f : ∀ a, P a → Q a) :
    Probe s Q t x := by
  rw [← Prog.bind_done t]
  exact h.bind fun a ha => f a ha

theorem handle {t : Prog α} {P Q} {f : Sum Exception α → Prog β}
    (h : Probe { s with onFault := fun e z => Probe s Q (f (.inl e)) z } P t x)
    (k : ∀ a, P a → Probe s Q (f (.inr a)) x) :
    Probe s Q ((Prog.attempt t).bind f) x := by
  induction t generalizing x with
  | ret a => exact k a h
  | exit e =>
    cases e
    case raise => exact h _ .refl
    all_goals exact h
  | ask q g ih =>
    refine ⟨h.1, fun z xz => (h.2 z xz).mono fun a y pair => ⟨pair.1, ih a pair.2 ?_⟩⟩
    exact fun v pv => (k v pv).grow (xz.trans pair.1)

theorem par {t : Prog α} {u : Prog β} {a b} (d : Choice) (left : Probe s (· = a) t x)
    (right : Probe s (· = b) u x) : Probe s (· = (a, b)) (Prog.par d t u) x := by
  refine bind (shows d) fun order _ => ?_
  cases order
  · refine bind left fun v hv => ?_
    refine bind right fun w hw => ?_
    exact Prod.ext hv hw
  · exact (interleave left right).mono fun _ both => Prod.ext both.1 both.2

end Probe

/-- A computation supplying a particular result, leaving registers, saved state and
contents unchanged. Faults on translated pages remain possible. -/
def Exact (s : WpEnv) (m : Sem α) (r : Regs) (x : InstrState) (v : α) :=
  Probe s (· = (v, r)) (m s.env r) x

namespace Exact
variable {m : Sem α} {a : α} {b : β}

theorem done (e : m s.env r = .ret (a, r)) : Exact s m r x a := by
  rw [Exact, e]
  rfl

theorem bind {f : α → Sem β} (h : Exact s m r x a) (k : Exact s (f a) r x b) :
    Exact s (m >>= f) r x b := by
  refine Probe.bind (show Probe s (· = (a, r)) (m s.env r) x from h) ?_
  rintro _ rfl
  exact k

theorem run {Q} (h : Exact s m r x a)
    (k : ∀ y, Extends x y → Q a r y) : s.Runs m r x Q := by
  unfold Exact at h
  exact h.wp fun _ y xy eq => by cases eq; exact k y xy

theorem detached (h : Exact s m r x a) :
    Probe s (· = a) ((m s.env r).bind fun z => .ret z.1) x := by
  unfold Exact at h
  refine h.bind ?_
  rintro _ rfl
  exact rfl

theorem par {n : Sem β} (h : Exact s m r x a) (k : Exact s n r x b) :
    Exact s (Sem.par m n) r x (a, b) := by
  refine .bind (.done rfl) ?_
  refine .bind (.done rfl) ?_
  refine Probe.bind (Probe.par .accessesReorder h.detached k.detached) ?_
  rintro _ rfl
  exact rfl

theorem attempt {f : Sum Exception α → Sem β}
    (permitted : ∀ fault, let env := { s with onFault := fault }
      env.Restarts x → Exact env m r x a)
    (ok : Exact s (f (.inr a)) r x b)
    (faulted : ∀ la acc cause, (s.space.lookup acc.kind la.toNat).isSome = true →
      Exact s (f (.inl (.pageFault la acc cause))) r { x with delayed := true } b) :
    Exact s (Sem.attempt m >>= f) r x b := by
  let t := (m s.env r).bind fun z => .ret z.1
  let recover := fun e y => Probe s (· = (b, r)) (f (.inl e) s.env r) y
  have start := permitted recover (fun la acc cause grant => faulted la acc cause grant)
  change Probe s (· = (b, r)) (((Prog.attempt t).bind fun v => .ret (v, r)).bind
    fun v => f v.1 s.env v.2) x
  rw [Prog.bind_assoc]
  change Probe s (· = (b, r)) ((Prog.attempt t).bind fun v => f v s.env r) x
  refine Probe.handle (P := (· = a)) start.detached ?_
  rintro _ rfl
  exact ok

theorem raised {e : Exception} (fault : ∀ y, Extends x y → s.onFault e y) :
    Exact s (Sem.raise e) r x a := fault

theorem choiceNever {d : Choice} (off : s.config.cfg.profile d = .never) :
    Exact s (Sem.shows d) r x false := by
  refine ⟨trivial, fun z _ shown allowed => ⟨.refl, ?_⟩⟩
  cases shown
  · exact rfl
  · rw [off] at allowed
    contradiction

theorem neverIf {d : Choice} (cond : Bool) (off : s.config.cfg.profile d = .never) :
    Exact s (Sem.showsIf d cond) r x false := by
  cases cond
  · exact rfl
  · exact choiceNever off

theorem ignore {m : Sem Unit} {d : Choice} (h : Exact s m r x ()) :
    Exact s (Sem.unlessShown d m) r x () := by
  refine ⟨trivial, fun z xz shown _ => ⟨.refl, ?_⟩⟩
  cases shown
  · exact Probe.grow h xz
  · exact rfl

end Exact

theorem restartAfter (restart : s.Restarts x) (xy : Extends x y) : s.Restarts y := by
  intro la acc cause found
  have eq : { y with delayed := true } = { x with delayed := true } := by
    change InstrState.mk y.saved y.mem true = _
    rw [xy.saved, xy.memory]
  rw [eq]
  exact restart la acc cause found

end X86Verify.Header
