import LambKernel.Calculus.MetaleanBridge
import LambKernel.Calculus.InductiveRules
import LambKernel.Calculus.QuotientRules

/-!
Set semantics for the calculus. The relative assumption supplies extensional sets
with a cumulative sequence of Grothendieck universes and small copies of the
literal types. Function spaces, impredicative propositions and quotient operations
are constructed below. Inductive blocks require separate, local evidence.
-/

namespace LambKernel.Calculus

/-- A small copy of an external set, used for the two literal types. -/
structure SmallCopy (α V : Type) (Mem : V → V → Prop) (U : V) where
  carrier : V
  encode : α → V
  small : Mem carrier U
  injective : ∀ {x y}, encode x = encode y → x = y
  elements : ∀ v, Mem v carrier ↔ ∃ x, encode x = v

/--
Extensional set operations and transitive, nested universes. One intended
interpretation takes the ambient sets from V_λ for a regular strong limit λ
above a sequence κ₀ < κ₁ < ... of strongly inaccessible cardinals, with
`stage i = V_(κᵢ)` and ordinary ordered pairs. The axioms below specify the
closure properties used in the construction. No typing or conversion judgment,
function-space law or quotient law occurs in this assumption.
-/
structure UniverseTowerBase where
  V : Type
  Mem : V → V → Prop
  ext : ∀ {a b}, (∀ x, Mem x a ↔ Mem x b) → a = b
  star : V
  empty : ∀ x, ¬Mem x star
  power : V → V
  mem_power : ∀ A X, Mem X (power A) ↔ ∀ x, Mem x X → Mem x A
  sep : V → (V → Prop) → V
  mem_sep : ∀ A P x, Mem x (sep A P) ↔ Mem x A ∧ P x
  image : V → (V → V) → V
  mem_image : ∀ A f y, Mem y (image A f) ↔ ∃ x, Mem x A ∧ f x = y
  sUnion : V → V
  mem_sUnion : ∀ A y, Mem y (sUnion A) ↔ ∃ X, Mem X A ∧ Mem y X
  pair : V → V → V
  pair_inj : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y'
  stage : Nat → V
  nested : ∀ n, Mem (stage n) (stage (n + 1))
  transitive : ∀ {n x A}, Mem A (stage n) → Mem x A → Mem x (stage n)
  small_empty : ∀ n, Mem star (stage n)
  small_power : ∀ {n A}, Mem A (stage n) → Mem (power A) (stage n)
  small_union : ∀ {n A}, Mem A (stage n) → Mem (sUnion A) (stage n)
  small_image : ∀ {n A f}, Mem A (stage n) → (∀ x, Mem x A → Mem (f x) (stage n)) →
    Mem (image A f) (stage n)
  small_pair : ∀ {n x y}, Mem x (stage n) → Mem y (stage n) → Mem (pair x y) (stage n)
  naturals : SmallCopy Nat V Mem (stage 0)
  strings : SmallCopy String V Mem (stage 0)

/-- Semantic values inside a universe tower. -/
abbrev Val (T : UniverseTowerBase) : Type := T.V

noncomputable section

namespace UniverseTowerBase

variable (T : UniverseTowerBase)

/-- Sort 0 consists of the subsets of {∅}. Sort (i+1) is stage i. -/
def univ : Nat → T.V
  | 0 => T.power (T.power T.star)
  | i + 1 => T.stage i

theorem univ_in_succ : ∀ i, T.Mem (T.univ i) (T.univ (i + 1))
  | 0 => T.small_power (T.small_power (T.small_empty 0))
  | i + 1 => T.nested i

private theorem raise_stage {u i : Nat} {x : T.V} (hu : u ≤ i + 1)
    (hx : T.Mem x (T.univ u)) : T.Mem x (T.stage i) := by
  induction i with
  | zero =>
    match u with
    | 0 => exact T.transitive (T.univ_in_succ 0) hx
    | 1 => exact hx
    | _ + 2 => omega
  | succ i ih =>
    by_cases h : u = i + 2
    · subst u; exact hx
    · exact T.transitive (T.nested i) (ih (by omega))

theorem sep_in_univ {u : Nat} {A : T.V} (hA : T.Mem A (T.univ u)) (P : T.V → Prop) :
    T.Mem (T.sep A P) (T.univ u) := by
  have sub : ∀ x, T.Mem x (T.sep A P) → T.Mem x A :=
    fun x hx => ((T.mem_sep _ _ _).mp hx).1
  cases u with
  | zero => exact (T.mem_power _ _).mpr fun x hx => (T.mem_power _ _).mp hA x (sub x hx)
  | succ i => exact T.transitive (T.small_power hA) ((T.mem_power A _).mpr sub)

private theorem mem_singleton (x : T.V) : T.Mem x (T.power T.star) ↔ x = T.star := by
  rw [T.mem_power]
  exact ⟨fun h => T.ext fun y => ⟨h y, fun hy => (T.empty y hy).elim⟩,
    fun h _ hy => h ▸ hy⟩

def propOf (P : Prop) : T.V := T.sep (T.power T.star) (fun _ => P)

theorem prop_in_u0 (P : Prop) : T.Mem (T.propOf P) (T.univ 0) :=
  (T.mem_power _ _).mpr fun _ hx => ((T.mem_sep _ _ _).mp hx).1

theorem prop_mem_iff (P : Prop) (x : T.V) : T.Mem x (T.propOf P) ↔ P ∧ x = T.star := by
  rw [propOf, T.mem_sep, T.mem_singleton, and_comm]

theorem proof_eq_star {P x : T.V} (hP : T.Mem P (T.univ 0)) (hx : T.Mem x P) : x = T.star :=
  (T.mem_singleton x).mp ((T.mem_power _ _).mp hP x hx)

theorem prop_irrel (P x y : T.V) (hP : T.Mem P (T.univ 0))
    (hx : T.Mem x P) (hy : T.Mem y P) : x = y :=
  (T.proof_eq_star hP hx).trans (T.proof_eq_star hP hy).symm

theorem prop_ext (P Q : T.V) (hP : T.Mem P (T.univ 0)) (hQ : T.Mem Q (T.univ 0))
    (h : (∃ x, T.Mem x P) ↔ ∃ x, T.Mem x Q) : P = Q := by
  apply T.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := h.mp ⟨x, hx⟩
    rw [T.proof_eq_star hP hx, ← T.proof_eq_star hQ hy]
    exact hy
  · intro hx
    obtain ⟨y, hy⟩ := h.mpr ⟨x, hx⟩
    rw [T.proof_eq_star hQ hx, ← T.proof_eq_star hP hy]
    exact hy

/-! ### Dependent products

The graph omits values equal to ∅ and its lookup defaults to ∅. In particular
a function returning only proofs has graph ∅, also on an empty domain. This
makes the same evaluation function work in every universe, including Prop.
-/

def lam (A : T.V) (f : T.V → T.V) : T.V :=
  T.image (T.sep A (fun x => f x ≠ T.star)) (fun x => T.pair x (f x))

def app (g x : T.V) : T.V := by
  classical
  exact if h : ∃ y, T.Mem (T.pair x y) g then Classical.choose h else T.star

private theorem mem_lam (A : T.V) (f : T.V → T.V) (z : T.V) :
    T.Mem z (T.lam A f) ↔ ∃ x, T.Mem x A ∧ f x ≠ T.star ∧ T.pair x (f x) = z := by
  simp only [lam, T.mem_image, T.mem_sep, and_assoc]

theorem app_lam (A : T.V) (f : T.V → T.V) (x : T.V) (hx : T.Mem x A) :
    T.app (T.lam A f) x = f x := by
  unfold app
  split
  · rename_i h
    obtain ⟨y, _, _, hy⟩ := (T.mem_lam _ _ _).mp (Classical.choose_spec h)
    obtain ⟨rfl, he⟩ := T.pair_inj hy
    exact he.symm
  · rename_i h
    apply Classical.byContradiction
    intro he
    exact h ⟨f x, (T.mem_lam _ _ _).mpr ⟨x, hx, Ne.symm he, rfl⟩⟩

theorem lam_ext (A : T.V) (f g : T.V → T.V) (h : ∀ x, T.Mem x A → f x = g x) :
    T.lam A f = T.lam A g := by
  apply T.ext
  intro z
  rw [T.mem_lam, T.mem_lam]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

private def sigmaSet (A : T.V) (B : T.V → T.V) : T.V :=
  T.sUnion (T.image A (fun x => T.image (B x) (T.pair x)))

/-- Form the product by separation from a powerset of the dependent sum. -/
def pi (A : T.V) (B : T.V → T.V) : T.V :=
  T.sep (T.power (T.sigmaSet A B))
    (fun g => ∃ f, (∀ x, T.Mem x A → T.Mem (f x) (B x)) ∧ T.lam A f = g)

theorem lam_mem_pi (A : T.V) (B f : T.V → T.V)
    (hf : ∀ x, T.Mem x A → T.Mem (f x) (B x)) : T.Mem (T.lam A f) (T.pi A B) := by
  refine (T.mem_sep _ _ _).mpr ⟨(T.mem_power _ _).mpr ?_, f, hf, rfl⟩
  intro z hz
  obtain ⟨x, hx, _, rfl⟩ := (T.mem_lam _ _ _).mp hz
  exact (T.mem_sUnion _ _).mpr ⟨_, (T.mem_image _ _ _).mpr ⟨x, hx, rfl⟩,
    (T.mem_image _ _ _).mpr ⟨_, hf x hx, rfl⟩⟩

theorem mem_pi (A : T.V) (B : T.V → T.V) (g : T.V) :
    T.Mem g (T.pi A B) ↔ ∃ f, (∀ x, T.Mem x A → T.Mem (f x) (B x)) ∧ T.lam A f = g := by
  constructor
  · exact fun h => ((T.mem_sep _ _ _).mp h).2
  · rintro ⟨f, hf, rfl⟩
    exact T.lam_mem_pi _ _ _ hf

theorem app_mem (A : T.V) (B : T.V → T.V) (f x : T.V)
    (hf : T.Mem f (T.pi A B)) (hx : T.Mem x A) : T.Mem (T.app f x) (B x) := by
  obtain ⟨g, hg, rfl⟩ := (T.mem_pi _ _ _).mp hf
  rw [T.app_lam _ _ _ hx]
  exact hg x hx

theorem pi_ext (A : T.V) (B B' : T.V → T.V) (h : ∀ x, T.Mem x A → B x = B' x) :
    T.pi A B = T.pi A B' := by
  apply T.ext
  intro z
  rw [T.mem_pi, T.mem_pi]
  exact exists_congr fun f => and_congr_left' (forall_congr' fun x =>
    imp_congr_right fun hx => by rw [h x hx])

theorem pi_eta (A : T.V) (B : T.V → T.V) (g : T.V) (hg : T.Mem g (T.pi A B)) :
    T.lam A (fun x => T.app g x) = g := by
  obtain ⟨f, _, rfl⟩ := (T.mem_pi _ _ _).mp hg
  exact T.lam_ext _ _ _ (fun x hx => T.app_lam _ _ x hx)

theorem pi_in_univ (u v : Nat) (A : T.V) (B : T.V → T.V)
    (hA : T.Mem A (T.univ u)) (hB : ∀ x, T.Mem x A → T.Mem (B x) (T.univ v)) :
    T.Mem (T.pi A B) (T.univ (imaxNat u v)) := by
  cases v with
  | zero =>
    refine (T.mem_power _ _).mpr ?_
    intro g hg
    obtain ⟨f, hf, rfl⟩ := (T.mem_pi _ _ _).mp hg
    refine (T.mem_singleton _).mpr (T.ext fun z => ⟨?_, fun hz => (T.empty _ hz).elim⟩)
    intro hz
    obtain ⟨x, hx, hne, _⟩ := (T.mem_lam _ _ _).mp hz
    exact (hne (T.proof_eq_star (hB _ hx) (hf _ hx))).elim
  | succ v =>
    have he : imaxNat u (v + 1) = Nat.max u (v + 1) := by simp [imaxNat]
    rw [he]
    have hu : u ≤ Nat.max u (v + 1) := Nat.le_max_left _ _
    have hv : v + 1 ≤ Nat.max u (v + 1) := Nat.le_max_right _ _
    generalize Nat.max u (v + 1) = i at hu hv ⊢
    cases i with
    | zero => omega
    | succ i =>
      have hA' := T.raise_stage (i := i) (by omega) hA
      apply T.sep_in_univ (u := i + 1)
      apply T.small_power
      apply T.small_union
      refine T.small_image hA' (fun x hx => ?_)
      have hB' := T.raise_stage (i := i) (by omega) (hB _ hx)
      exact T.small_image hB' (fun _ hy =>
        T.small_pair (T.transitive hA' hx) (T.transitive hB' hy))

def natSet : T.V := T.naturals.carrier
def natVal : Nat → T.V := T.naturals.encode
theorem natSet_in_u1 : T.Mem T.natSet (T.univ 1) := T.naturals.small
theorem natVal_mem (n : Nat) : T.Mem (T.natVal n) T.natSet :=
  (T.naturals.elements _).mpr ⟨n, rfl⟩

def strSet : T.V := T.strings.carrier
def strVal : String → T.V := T.strings.encode
theorem strSet_in_u1 : T.Mem T.strSet (T.univ 1) := T.strings.small
theorem strVal_mem (s : String) : T.Mem (T.strVal s) T.strSet :=
  (T.strings.elements _).mpr ⟨s, rfl⟩

def eqSet (_A a b : T.V) : T.V := T.propOf (a = b)
theorem eq_mem_iff (A a b p : T.V) : T.Mem p (T.eqSet A a b) ↔ a = b ∧ p = T.star :=
  T.prop_mem_iff _ _

def iffSet (a b : T.V) : T.V := T.propOf ((∃ x, T.Mem x a) ↔ ∃ y, T.Mem y b)
theorem iff_mem_iff (a b p : T.V) (h : T.Mem p (T.iffSet a b)) :
    ((∃ x, T.Mem x a) ↔ ∃ y, T.Mem y b) := ((T.prop_mem_iff _ _).mp h).1

def nonemptySet (A : T.V) : T.V := T.propOf (∃ x, T.Mem x A)
theorem nonempty_mem_iff (A p : T.V) (h : T.Mem p (T.nonemptySet A)) :
    ∃ x, T.Mem x A := ((T.prop_mem_iff _ _).mp h).1

/-! ### Quotients by an arbitrary relation

Two elements are related when every map constant along the supplied relation
agrees on them. This is an equivalence relation containing the generators and,
by construction, every compatible function factors through it. Choosing one
representative per class realizes the quotient as a subset of its domain, so
even the case of a domain in Sort 0 needs no special universe assumption.
-/

def pick (A : T.V) : T.V := by
  classical
  exact if h : ∃ x, T.Mem x A then Classical.choose h else T.star

theorem pick_mem {A : T.V} (h : ∃ x, T.Mem x A) : T.Mem (T.pick A) A := by
  rw [pick, dite_eq_left h]
  exact Classical.choose_spec h

def quotRel (A : T.V) : T.V :=
  T.pi A (fun _ => T.pi A (fun _ => T.univ 0))

def quotCompat (A r B f : T.V) : T.V :=
  T.pi A (fun x => T.pi A (fun y => T.pi (T.app (T.app r x) y)
    (fun _ => T.eqSet B (T.app f x) (T.app f y))))

private def Respects (A r : T.V) (g : T.V → T.V) : Prop :=
  ∀ x y, T.Mem x A → T.Mem y A → (∃ p, T.Mem p (T.app (T.app r x) y)) → g x = g y

private def Related (A r x y : T.V) : Prop :=
  ∀ g, T.Respects A r g → g x = g y

private def rep (A r x : T.V) : T.V :=
  T.pick (T.sep A (T.Related A r x))

private theorem rep_spec {A r x : T.V} (hx : T.Mem x A) :
    T.Mem (T.rep A r x) A ∧ T.Related A r x (T.rep A r x) :=
  (T.mem_sep _ _ _).mp (T.pick_mem ⟨x, (T.mem_sep _ _ _).mpr ⟨hx, fun _ _ => rfl⟩⟩)

private theorem rep_eq {A r x y : T.V} (hxy : T.Related A r x y) :
    T.rep A r x = T.rep A r y := by
  apply congrArg T.pick
  apply T.ext
  intro z
  rw [T.mem_sep, T.mem_sep]
  exact and_congr_right fun _ =>
    ⟨fun hx g hg => (hxy g hg).symm.trans (hx g hg),
     fun hy g hg => (hxy g hg).trans (hy g hg)⟩

private def quotSet (A r : T.V) : T.V :=
  T.sep A (fun x => T.rep A r x = x)

private theorem rep_mem {A r x : T.V} (hx : T.Mem x A) :
    T.Mem (T.rep A r x) (T.quotSet A r) :=
  (T.mem_sep _ _ _).mpr ⟨(T.rep_spec hx).1, (T.rep_eq (T.rep_spec hx).2).symm⟩

def quotFn (u : Nat) : T.V :=
  T.lam (T.univ u) (fun A => T.lam (T.quotRel A) (T.quotSet A))

def quotMkFn (u : Nat) : T.V :=
  T.lam (T.univ u) (fun A => T.lam (T.quotRel A) (fun r => T.lam A (T.rep A r)))

def quotLiftFn (u v : Nat) : T.V :=
  T.lam (T.univ u) (fun A => T.lam (T.quotRel A) (fun r =>
    T.lam (T.univ v) (fun B => T.lam (T.pi A (fun _ => B)) (fun f =>
      T.lam (T.quotCompat A r B f) (fun _ => T.lam (T.quotSet A r) (T.app f))))))

def quotIndFn (u : Nat) : T.V :=
  T.lam (T.univ u) (fun A => T.lam (T.quotRel A) (fun r =>
    T.lam (T.pi (T.quotSet A r) (fun _ => T.univ 0)) (fun B =>
      T.lam (T.pi A (fun x => T.app B (T.app (T.app (T.app (T.quotMkFn u) A) r) x)))
        (fun h => T.lam (T.quotSet A r) (T.app h)))))

private theorem quot_apply {u : Nat} {A r : T.V}
    (hA : T.Mem A (T.univ u)) (hr : T.Mem r (T.quotRel A)) :
    T.app (T.app (T.quotFn u) A) r = T.quotSet A r := by
  rw [quotFn, T.app_lam _ _ _ hA, T.app_lam _ _ _ hr]

private theorem quotMk_apply {u : Nat} {A r x : T.V}
    (hA : T.Mem A (T.univ u)) (hr : T.Mem r (T.quotRel A)) (hx : T.Mem x A) :
    T.app (T.app (T.app (T.quotMkFn u) A) r) x = T.rep A r x := by
  rw [quotMkFn, T.app_lam _ _ _ hA, T.app_lam _ _ _ hr, T.app_lam _ _ _ hx]

theorem quotFn_mem (u : Nat) : T.Mem (T.quotFn u)
    (T.pi (T.univ u) (fun A => T.pi (T.quotRel A) (fun _ => T.univ u))) :=
  T.lam_mem_pi _ _ _ fun _ hA => T.lam_mem_pi _ _ _ fun _ _ => T.sep_in_univ hA _

theorem quotMkFn_mem (u : Nat) : T.Mem (T.quotMkFn u)
    (T.pi (T.univ u) (fun A => T.pi (T.quotRel A) (fun r =>
      T.pi A (fun _ => T.app (T.app (T.quotFn u) A) r)))) := by
  apply T.lam_mem_pi; intro A hA
  apply T.lam_mem_pi; intro r hr
  rw [T.quot_apply hA hr]
  exact T.lam_mem_pi _ _ _ fun _ hx => T.rep_mem hx

theorem quotLiftFn_mem (u v : Nat) : T.Mem (T.quotLiftFn u v)
    (T.pi (T.univ u) (fun A => T.pi (T.quotRel A) (fun r =>
      T.pi (T.univ v) (fun B => T.pi (T.pi A (fun _ => B)) (fun f =>
        T.pi (T.quotCompat A r B f)
          (fun _ => T.pi (T.app (T.app (T.quotFn u) A) r) (fun _ => B))))))) := by
  apply T.lam_mem_pi; intro A hA
  apply T.lam_mem_pi; intro r hr
  rw [T.quot_apply hA hr]
  apply T.lam_mem_pi; intro B _
  apply T.lam_mem_pi; intro f hf
  apply T.lam_mem_pi; intro _ _
  apply T.lam_mem_pi; intro q hq
  exact T.app_mem _ _ _ _ hf ((T.mem_sep _ _ _).mp hq).1

theorem quotIndFn_mem (u : Nat) : T.Mem (T.quotIndFn u)
    (T.pi (T.univ u) (fun A => T.pi (T.quotRel A) (fun r =>
      T.pi (T.pi (T.app (T.app (T.quotFn u) A) r) (fun _ => T.univ 0)) (fun B =>
        T.pi (T.pi A (fun x => T.app B (T.app (T.app (T.app (T.quotMkFn u) A) r) x)))
          (fun _ => T.pi (T.app (T.app (T.quotFn u) A) r) (fun q => T.app B q)))))) := by
  apply T.lam_mem_pi; intro A hA
  apply T.lam_mem_pi; intro r hr
  rw [T.quot_apply hA hr]
  apply T.lam_mem_pi; intro B _
  apply T.lam_mem_pi; intro h hh
  apply T.lam_mem_pi; intro q hq
  obtain ⟨hqA, heq⟩ := (T.mem_sep _ _ _).mp hq
  have hm := T.app_mem _ _ _ _ hh hqA
  rw [T.quotMk_apply hA hr hqA, heq] at hm
  exact hm

/-- The generator equation acts only on elements of the specified domain. -/
theorem quot_sound_eq (u : Nat) (A r a b : T.V)
    (hA : T.Mem A (T.univ u)) (hr : T.Mem r (T.quotRel A))
    (ha : T.Mem a A) (hb : T.Mem b A) (hp : ∃ p, T.Mem p (T.app (T.app r a) b)) :
    T.app (T.app (T.app (T.quotMkFn u) A) r) a =
      T.app (T.app (T.app (T.quotMkFn u) A) r) b := by
  rw [T.quotMk_apply hA hr ha, T.quotMk_apply hA hr hb]
  exact T.rep_eq fun _ hg => hg _ _ ha hb hp

/-- The compatibility argument must witness equality on every generator. -/
theorem quot_compat_eq {A r B f h a b : T.V} (hh : T.Mem h (T.quotCompat A r B f))
    (ha : T.Mem a A) (hb : T.Mem b A) (hp : ∃ p, T.Mem p (T.app (T.app r a) b)) :
    T.app f a = T.app f b := by
  obtain ⟨p, hp⟩ := hp
  have h₁ := T.app_mem _ _ _ _ hh ha
  have h₂ := T.app_mem _ _ _ _ h₁ hb
  have h₃ := T.app_mem _ _ _ _ h₂ hp
  exact ((T.eq_mem_iff _ _ _ _).mp h₃).1

theorem quotLift_app_beta (u v : Nat) (A r B f h a : T.V)
    (hA : T.Mem A (T.univ u)) (hr : T.Mem r (T.quotRel A))
    (hB : T.Mem B (T.univ v)) (hf : T.Mem f (T.pi A (fun _ => B)))
    (hh : T.Mem h (T.quotCompat A r B f)) (ha : T.Mem a A) :
    T.app (T.app (T.app (T.app (T.app (T.app (T.quotLiftFn u v) A) r) B) f) h)
      (T.app (T.app (T.app (T.quotMkFn u) A) r) a) = T.app f a := by
  rw [quotLiftFn, T.app_lam _ _ _ hA, T.app_lam _ _ _ hr, T.app_lam _ _ _ hB,
    T.app_lam _ _ _ hf, T.app_lam _ _ _ hh, T.quotMk_apply hA hr ha,
    T.app_lam _ _ _ (T.rep_mem ha)]
  exact ((T.rep_spec ha).2 (T.app f) (fun _ _ => T.quot_compat_eq hh)).symm

end UniverseTowerBase

end

end LambKernel.Calculus
