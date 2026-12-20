import LambKernel.Calculus.SetModel

/-! The natural numbers in a universe tower support dependent recursion,
including elimination into propositions. Only the injection and image
properties of the small copy of Nat are used to implement recursion. -/
namespace LambKernel.Proofs.NatModel
open LambKernel.Calculus
noncomputable section
variable (T : UniverseTowerBase)

open Classical in
def decode (x : T.V) : Nat :=
  if h : ∃ n, T.natVal n = x then choose h else 0

theorem decode_nat (n : Nat) : decode T (T.natVal n) = n := by
  have h : ∃ k, T.natVal k = T.natVal n := ⟨n, rfl⟩
  rw [decode, dite_eq_left h]
  exact T.naturals.injective (Classical.choose_spec h)

theorem nat_cases {x : T.V} (hx : T.Mem x T.natSet) : ∃ n, T.natVal n = x :=
  (T.naturals.elements _).mp hx

def successor := T.lam T.natSet (fun x => T.natVal (decode T x + 1))

theorem succ_mem : T.Mem (successor T) (T.pi T.natSet fun _ => T.natSet) :=
  T.lam_mem_pi _ _ _ (fun _ _ => T.natVal_mem _)

theorem succ_nat (n : Nat) :
    T.app (successor T) (T.natVal n) = T.natVal (n + 1) := by
  rw [successor, T.app_lam _ _ _ (T.natVal_mem n), decode_nat]

def motives (u : Nat) := T.pi T.natSet (fun _ => T.univ u)
def steps (m : T.V) :=
  T.pi T.natSet fun x => T.pi (T.app m x) fun _ => T.app m (T.app (successor T) x)

/-- The value of the induction hypothesis is the second argument of the step. -/
def fold (z s : T.V) : Nat → T.V
  | 0 => z
  | n + 1 => T.app (T.app s (T.natVal n)) (fold z s n)

theorem fold_mem {m z s : T.V} (hz : T.Mem z (T.app m (T.natVal 0)))
    (hs : T.Mem s (steps T m)) (n : Nat) :
    T.Mem (fold T z s n) (T.app m (T.natVal n)) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    have h := T.app_mem _ _ _ _ hs (T.natVal_mem n)
    rw [← succ_nat T n]
    exact T.app_mem _ _ _ _ h ih

def recursor (u : Nat) := T.lam (motives T u) fun m =>
  T.lam (T.app m (T.natVal 0)) fun z => T.lam (steps T m) fun s =>
    T.lam T.natSet fun x => fold T z s (decode T x)

theorem rec_mem (u : Nat) : T.Mem (recursor T u)
    (T.pi (motives T u) fun m => T.pi (T.app m (T.natVal 0)) fun _ =>
      T.pi (steps T m) fun _ => T.pi T.natSet fun x => T.app m x) := by
  apply T.lam_mem_pi
  intro m _
  apply T.lam_mem_pi
  intro z hz
  apply T.lam_mem_pi
  intro s hs
  apply T.lam_mem_pi
  intro x hx
  obtain ⟨n, rfl⟩ := nat_cases T hx
  rw [decode_nat]
  exact fold_mem T hz hs n

def run (u : Nat) (m z s x : T.V) :=
  T.app (T.app (T.app (T.app (recursor T u) m) z) s) x

theorem run_nat {u : Nat} {m z s : T.V} (hm : T.Mem m (motives T u))
    (hz : T.Mem z (T.app m (T.natVal 0))) (hs : T.Mem s (steps T m)) (n : Nat) :
    run T u m z s (T.natVal n) = fold T z s n := by
  rw [run, recursor, T.app_lam _ _ _ hm, T.app_lam _ _ _ hz,
    T.app_lam _ _ _ hs, T.app_lam _ _ _ (T.natVal_mem n), decode_nat]

theorem run_succ {u : Nat} {m z s x : T.V} (hm : T.Mem m (motives T u))
    (hz : T.Mem z (T.app m (T.natVal 0))) (hs : T.Mem s (steps T m))
    (hx : T.Mem x T.natSet) :
    run T u m z s (T.app (successor T) x) = T.app (T.app s x) (run T u m z s x) := by
  obtain ⟨n, rfl⟩ := nat_cases T hx
  rw [succ_nat, run_nat T hm hz hs, run_nat T hm hz hs, fold]

end
end LambKernel.Proofs.NatModel
