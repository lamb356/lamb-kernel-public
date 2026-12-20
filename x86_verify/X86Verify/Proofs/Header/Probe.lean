import X86Verify.Machine.Access

/-! A read-only subcalculus of Rattle requests. During address translation only the
delayed-page bit can change. A page fault may be reported after another translation
has run. The invariant is closed under the model's actual interleaving operation. -/
namespace X86Verify.Header
open X86 X86.User X86.User.WpEnv

/-- The saved state and physical contents agree. A prior fault remains recorded. -/
structure Extends (x y : InstrState) : Prop where
  saved : y.saved = x.saved
  memory : y.mem = x.mem
  delayed : x.delayed = true → y.delayed = true

variable {x y z : InstrState} {s : WpEnv} {α β γ : Type}

theorem Extends.refl : Extends x x := ⟨rfl, rfl, id⟩

theorem Extends.trans (h : Extends x y) (k : Extends y z) : Extends x z :=
  ⟨k.saved.trans h.saved, k.memory.trans h.memory, k.delayed ∘ h.delayed⟩

/-- Each query must work even after the other operand's translation has run first.
This is stronger than Wp. The elimination lemma below recovers Wp with the exact
postcondition on the returned value. -/
def Probe (s : WpEnv) (P : α → Prop) : Prog α → InstrState → Prop
  | .ret a, _ => P a
  | .exit (.raise e), x => ∀ y, Extends x y → s.onFault e y
  | .exit _, _ => False
  | .ask q k, x => Req.Modelled s.space x.saved q ∧ ∀ z, Extends x z →
      ReqWp s.config s.space s.footprint z q fun a y => Extends z y ∧ Probe s P (k a) y

namespace Probe
variable {P : α → Prop} {R : β → Prop} {t : Prog α} {u : Prog β}

theorem grow (h : Probe s P t x) (xy : Extends x y) : Probe s P t y := by
  cases t with
  | ret => exact h
  | exit e =>
    cases e
    case raise => exact fun z yz => h z (xy.trans yz)
    all_goals exact h
  | ask q k =>
    exact ⟨xy.saved ▸ h.1, fun z yz => h.2 z (xy.trans yz)⟩

theorem wp {Q} (h : Probe s P t x) (k : ∀ a y, Extends x y → P a → Q a y) :
    s.Wp t x Q := by
  induction t generalizing x with
  | ret a => exact k a x .refl h
  | exit e =>
    cases e
    case raise => exact h x .refl
    all_goals exact h
  | ask q f ih =>
    refine ⟨h.1, (h.2 x .refl).mono fun v y pair => ?_⟩
    exact ih v pair.2 fun a z yz pa => k a z (pair.1.trans yz) pa

theorem bind {f : α → Prog β} (h : Probe s P t x) (k : ∀ a, P a → Probe s R (f a) x) :
    Probe s R (t.bind f) x := by
  induction t generalizing x with
  | ret a => exact k a h
  | exit e => cases e <;> exact h
  | ask q g ih =>
    refine ⟨h.1, fun z xz => (h.2 z xz).mono fun a y pair => ⟨pair.1, ih a pair.2 ?_⟩⟩
    exact fun v pv => (k v pv).grow (xz.trans pair.1)

theorem shows (d : Choice) : Probe s (fun _ => True) (Prog.shows d) x :=
  ⟨trivial, fun _ _ _ _ => ⟨.refl, trivial⟩⟩

theorem anyBool : Probe s (fun _ => True) Prog.anyBool x :=
  ⟨trivial, fun _ _ _ _ => ⟨.refl, trivial⟩⟩

/-- Any prefix of the other instruction's queries may precede this one. -/
theorem overtake {resume : Prog α → Prog β}
    (h : Probe s P t x)
    (k : ∀ z, Extends x z → ∀ rest, Probe s P rest z → Probe s R (resume rest) z) :
    Probe s R (Prog.overtake resume t) x := by
  induction t generalizing x with
  | ret => exact k x .refl _ h
  | exit e =>
    rw [Prog.overtake]
    refine bind anyBool fun b _ => ?_
    cases b
    · exact k x .refl _ h
    · cases e <;> exact h
  | ask q f ih =>
    rw [Prog.overtake]
    refine bind anyBool fun b _ => ?_
    cases b
    · exact k x .refl _ h
    · refine ⟨h.1, fun z xz => (h.2 z xz).mono fun a y pair => ⟨pair.1, ih a pair.2 ?_⟩⟩
      exact fun w yw => k w ((xz.trans pair.1).trans yw)

theorem interleave (left : Probe s P t x) (right : Probe s R u x) :
    Probe s (fun ab => P ab.1 ∧ R ab.2) (Prog.interleave t u) x := by
  induction t generalizing x u with
  | ret a =>
    rw [Prog.interleave]
    exact bind right fun b hb => ⟨left, hb⟩
  | exit e =>
    rw [Prog.interleave]
    refine overtake right fun z xz _ _ => ?_
    have stopped := left.grow xz
    cases e <;> exact stopped
  | ask q f ih =>
    rw [Prog.interleave]
    refine overtake right fun z xz rest suffix => ?_
    have first := left.grow xz
    refine ⟨first.1, fun w zw => (first.2 w zw).mono fun a y pair => ⟨pair.1, ?_⟩⟩
    exact ih a pair.2 (suffix.grow (zw.trans pair.1))

theorem parTwo {t u : Prog α} {a b : α} (d : Choice)
    (left : Probe s (· = a) t x) (right : Probe s (· = b) u x) :
    Probe s (· = [a, b]) (Prog.parAll d [t, u]) x := by
  have nil : Probe s (· = ([] : List α)) (Prog.interleaveAll []) x := rfl
  have one : Probe s (· = [b]) (Prog.interleaveAll [u]) x := by
    rw [Prog.interleaveAll]
    refine bind (interleave right nil) fun pair eq => ?_
    change pair.1 :: pair.2 = [b]
    rw [eq.1, eq.2]
  rw [Prog.parAll]
  refine bind (shows d) fun choose _ => ?_
  cases choose
  · change Probe s (· = [a, b]) (Prog.mapM (fun t => t) [t, u]) x
    rw [Prog.mapM]
    refine bind left fun v hv => ?_
    subst v
    refine bind (R := (· = [a, b])) (P := (· = [b])) ?_ ?_
    · rw [Prog.mapM]
      refine bind right fun w hw => ?_
      subst w
      exact rfl
    · intro w hw
      subst w
      exact rfl
  · change Probe s (· = [a, b]) (Prog.interleaveAll [t, u]) x
    rw [Prog.interleaveAll]
    refine bind (interleave left one) fun pair eq => ?_
    change pair.1 :: pair.2 = [a, b]
    rw [eq.1, eq.2]

theorem translate {p : U64} {a : PAddr} {kind : AccessKind} (plain : Plain x.saved.user)
    (low : p.toNat < 2 ^ 47) (found : s.space.lookup kind p.toNat = some a)
    (restarts : s.Restarts x) :
    Probe s (· = a) (Physical.translate p ⟨kind, .user, .b64⟩) x := by
  have shadow : Access.isShadow ⟨kind, .user, .b64⟩ = false := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
  rw [Physical.translate, wrap64]
  refine ⟨?_, fun z xz => ⟨?_, fun cause => ?_, fun _ beyond => ?_⟩⟩
  · simp [Req.Modelled, plain.keys, canonical_low low, Access.isUser, shadow]
  · rw [AddressSpace.translate, found]
    exact ⟨.refl, rfl⟩
  · refine ⟨⟨rfl, rfl, fun _ => rfl⟩, fun y zy => ?_⟩
    have eq : y = { x with delayed := true } := by
      have saved := zy.saved.trans xz.saved
      have memory := zy.memory.trans xz.memory
      have delayed := zy.delayed rfl
      calc y = ⟨y.saved, y.mem, y.delayed⟩ := rfl
           _ = { x with delayed := true } := by rw [saved, memory, delayed]
    rw [eq]
    exact restarts p ⟨kind, .user, .b64⟩ cause (by rw [found]; rfl)
  · exact nomatch found.symm.trans beyond.refused

end Probe
end X86Verify.Header
