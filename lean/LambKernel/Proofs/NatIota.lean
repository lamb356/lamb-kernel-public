import LambKernel.Proofs.NatBlock
import LambKernel.Calculus.Sharing

/-! The recursor that rebuilds its argument is the identity on every
natural literal. Both reductions use the generated rules, including
the premise that all arguments have the instantiated dependent types. -/
namespace LambKernel.Proofs.NatModel
open LambKernel.Calculus

def motive := KExpr.lam .anon .default N N
def step := KExpr.lam .anon .default N S
def minorTy := arr N (arr (.app motive (.bvar 0)) (.app motive (.app S (.bvar 1))))
def rebuild (x : KExpr) :=
  KExpr.mkApps (.const recName [.succ .zero]) [motive, Z, step, x]

private theorem hN {G} : WellTyped env G N ty :=
  .const (n := natName) (d := typeDecl) (us := []) rfl rfl

private theorem hZ {G} : WellTyped env G Z N :=
  .const (n := natZeroName) (d := zeroDecl) (us := []) rfl rfl

private theorem hS {G} : WellTyped env G S (arr N N) :=
  .const (n := natSuccName) (d := succDecl) (us := []) rfl rfl

private theorem hm {G} : WellTyped env G motive (arr N ty) :=
  .lam hN hN

private theorem happ {G x} (h : WellTyped env G x N) :
    WellTyped env G (.app motive x) ty :=
  .app hm h

private theorem beta {G x} (h : WellTyped env G x N) :
    DefEq env G (.app motive x) N :=
  .beta (n := .anon) (bi := .default) (body := N) h

private theorem hz : WellTyped env [] Z (.app motive Z) :=
  .conv hZ (beta hZ).symm (happ hZ)

private theorem hs : WellTyped env [] step minorTy := by
  have hi : WellTyped env [N] (.bvar 0) N := .bvar (T := N) rfl
  have hj : WellTyped env [.app motive (.bvar 0), N] (.bvar 1) N := .bvar (T := N) rfl
  have hx : WellTyped env [.app motive (.bvar 0), N] (.app S (.bvar 1)) N := .app hS hj
  have hk : WellTyped env [N, N] (.bvar 1) N := .bvar (T := N) rfl
  have hy : WellTyped env [N, N] (.app S (.bvar 1)) N := .app hS hk
  exact .lam hN (.conv hS (.forallCongr (beta hi).symm (beta hy).symm)
    (.forallE (happ hi) (happ hx)))

theorem rebuild_typed {x : KExpr} (h : WellTyped env [] x N) :
    WellTyped env [] (rebuild x) N := by
  have hr := WellTyped.const (E := env) (G := []) (n := recName)
    (us := [.succ .zero]) (d := recDecl) rfl rfl
  have hh : WellTyped env [] (rebuild x) (.app motive (x.lift 0 0)) :=
    .app (.app (.app (.app hr hm) hz) hs) h
  rw [Sharing.lift_zero] at hh
  exact .conv hh (beta h) hN

theorem rebuild_zero : DefEq env [] (rebuild Z) Z := by
  refine DefEq.iota (r := zeroRule) (us := [.succ .zero]) (args := [motive, Z, step])
    (.head _) rfl rfl ?_
  intro p hp
  change p ∈ [(motive, arr N ty), (Z, .app motive Z), (step, minorTy)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hm
  · exact hz
  · exact hs

theorem rebuild_succ {x : KExpr} (h : WellTyped env [] x N) :
    DefEq env [] (rebuild (.app S x)) (.app S (rebuild x)) := by
  have red : DefEq env [] (rebuild (.app S (x.lift 0 0)))
      (.app (.app step (x.lift 0 0)) (rebuild (x.lift 0 0))) := by
    refine DefEq.iota (E := env) (G := []) (r := succRule) (us := [.succ .zero]) (args := [motive, Z, step, x])
      (.tail _ (.head _)) rfl rfl ?_
    intro p hp
    change p ∈ [(motive, arr N ty), (Z, .app motive Z), (step, minorTy), (x, N)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hm
    · exact hz
    · exact hs
    · exact h
  rw [Sharing.lift_zero] at red
  have hb : DefEq env [] (.app step x) S :=
    .beta (n := .anon) (bi := .default) (body := S) h
  exact red.trans (.appCongr hb .refl)

theorem rebuild_literal (n : Nat) : DefEq env [] (rebuild (.litNat n)) (.litNat n) := by
  induction n with
  | zero =>
    have hz : DefEq env [] Z (.litNat 0) := .natZero declared
    exact (DefEq.appCongr .refl hz.symm).trans (rebuild_zero.trans hz)
  | succ n ih =>
    have hs : DefEq env [] (.app S (.litNat n)) (.litNat (n+1)) := .natSucc declared
    have hh := rebuild_succ (x := .litNat n) (.litNat declared)
    exact (DefEq.appCongr .refl hs.symm).trans (hh.trans ((DefEq.appCongr .refl ih).trans hs))

end LambKernel.Proofs.NatModel
