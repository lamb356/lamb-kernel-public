import LambKernel.Kernel.CheckInduct

/-! A concrete instance of the generator with a recursive constructor.
We keep the motive universe arbitrary, including the impredicative case. -/
namespace LambKernel.Proofs.NatModel
open LambKernel.Kernel LambKernel.Calculus

def N := KExpr.const natName []
def Z := KExpr.const natZeroName []
def S := KExpr.const natSuccName []
def ty := KExpr.sort (.succ .zero)
def arr (a b : KExpr) := KExpr.forallE .anon .default a b
def parsedInd : ParsedIndInfo :=
  { name := natName, ty := ty, indices := [], sortLevel := .succ .zero, isProp := false,
    rawCtors := [(natZeroName, N), (natSuccName, arr N N)] }
def parsedZero : ParsedCtorInfo :=
  { indIdx := 0, name := natZeroName, ty := N, fields := [], recFields := [],
    retIndices := [], nonPropNonIdx := false, fieldIsProp := [] }
def parsedSucc : ParsedCtorInfo :=
  { indIdx := 0, name := natSuccName, ty := arr N N, fields := [⟨.anon, .default, N⟩],
    recFields := [⟨0, [], 0, []⟩], retIndices := [], nonPropNonIdx := true,
    fieldIsProp := [false] }
def generatedSpec := (buildIndSpec [] [] false [parsedInd] [parsedZero, parsedSucc] false).1

def recName := KName.str natName "rec"
def levelName := KName.str .anon "u_1"
def motiveTy := arr N (.sort (.param levelName))
def zeroTy := KExpr.app (.bvar 0) Z
/-- In the recursor the motive is under the zero case. The rules instead
substitute in application order, so the motive occupies slot zero. -/
def stepTy (i : Nat) := arr N (arr (.app (.bvar (i+1)) (.bvar 0))
  (.app (.bvar (i+2)) (.app S (.bvar 1))))
def recTy := KExpr.forallE .anon .implicit motiveTy (arr zeroTy
  (arr (stepTy 1) (arr N (.app (.bvar 3) (.bvar 0)))))
def recHead := KExpr.mkApps (.const recName [.param levelName]) [.bvar 0, .bvar 1, .bvar 2]

def zeroRule : KRecRule :=
  { recName, ctorName := natZeroName, lparams := [levelName], argTys := [motiveTy, zeroTy, stepTy 0],
    lhs := .app recHead Z, rhs := .bvar 1 }
def succRule : KRecRule :=
  { recName, ctorName := natSuccName, lparams := [levelName],
    argTys := [motiveTy, zeroTy, stepTy 0, N], numFields := 1,
    lhs := .app recHead (.app S (.bvar 3)),
    rhs := .app (.app (.bvar 2) (.bvar 3)) (.app recHead (.bvar 3)) }

def ind : KIndTypeSpec :=
  { name := natName, ty, level := .succ .zero,
    ctors := [⟨natZeroName, N⟩, ⟨natSuccName, arr N N⟩], recName, recLParams := [levelName],
    recTy, isProp := false, allowsLargeElim := true, isKLike := false }
def spec : KIndSpec :=
  { lparams := [], numParams := 0, types := [ind], recRules := [zeroRule, succRule],
    projRules := [], etaRules := [] }
def env := KEnv.empty.addInduct spec

set_option maxRecDepth 2048 in
theorem generated : generatedSpec = spec := by rfl

def typeDecl := KDecl.indDecl natName [] ty
def zeroDecl := KDecl.ctorDecl natZeroName natName [] N
def succDecl := KDecl.ctorDecl natSuccName natName [] (arr N N)
def recDecl := KDecl.recDecl recName natName [levelName] recTy

theorem declared : HasNatInd env :=
  ⟨⟨[], ty, rfl⟩, ⟨[], N, rfl⟩, ⟨[], arr N N, rfl⟩⟩

theorem wellFormed : EnvWF env := by
  apply EnvWF.consInduct EnvWF.nil
  refine ⟨by decide, by decide, fun _ _ => rfl, by decide, ?_, ?_,
    (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro t ht
    obtain rfl : t = ind := List.mem_singleton.mp ht
    refine ⟨rfl, ⟨_, WellTyped.sort⟩, by decide, by decide, ?_⟩
    have pos : KStrictlyPos [natName] N :=
      strictly_positive_target (n := natName) (us := []) (args := []) (.head _)
    intro c hc
    change c ∈ [⟨natZeroName, N⟩, ⟨natSuccName, arr N N⟩] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨rfl, pos⟩
    · exact ⟨rfl, ⟨Or.inr ⟨natName, [], .head _, rfl⟩, pos⟩⟩
  · intro r hr
    change r ∈ [zeroRule, succRule] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨⟨ind, .head _, rfl, rfl, ⟨⟨natZeroName, N⟩, .head _, rfl⟩,
        by decide⟩, by decide, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨⟨ind, .head _, rfl, rfl, ⟨⟨natSuccName, arr N N⟩, .tail _ (.head _), rfl⟩,
        by decide⟩, by decide, by decide⟩, rfl, rfl⟩

end LambKernel.Proofs.NatModel
