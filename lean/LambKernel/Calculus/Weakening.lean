import LambKernel.Calculus.MetaleanBridge

/-!
Weakening at the oldest end of a de Bruijn context. Appending a list
preserves every previously successful lookup, even under fresh binders.
This justifies checking closed subproblems once in the empty context.
-/
namespace LambKernel.Calculus

mutual

theorem wellTyped_append {E : KEnv} (tail : KCtx) :
    forall {G e T}, WellTyped E G e T → WellTyped E (G ++ tail) e T
  | _, _, _, .sort => .sort
  | _, _, _, .bvar h =>
    .bvar ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h)
  | _, _, _, .const hL hLen => .const hL hLen
  | _, _, _, .app hf ha => .app (wellTyped_append tail hf) (wellTyped_append tail ha)
  | _, _, _, .lam hA hb => .lam (wellTyped_append tail hA) (wellTyped_append tail hb)
  | _, _, _, .forallE hA hB => .forallE (wellTyped_append tail hA) (wellTyped_append tail hB)
  | _, _, _, .letE hA hv hu hb =>
    .letE (wellTyped_append tail hA) (wellTyped_append tail hv) hu
      (wellTyped_append tail hb)
  | _, _, _, .litNat hN => .litNat hN
  | _, _, _, .litStr hS => .litStr hS
  | _, _, _, .proj hp htn hi hlu hlp hind hft hs =>
    .proj hp htn hi hlu hlp hind hft (wellTyped_append tail hs)
  | _, _, _, .conv he hde ht =>
    .conv (wellTyped_append tail he) (defEq_append tail hde) (wellTyped_append tail ht)

theorem defEq_append {E : KEnv} (tail : KCtx) :
    forall {G e1 e2}, DefEq E G e1 e2 → DefEq E (G ++ tail) e1 e2
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (defEq_append tail h)
  | _, _, _, .trans h1 h2 => .trans (defEq_append tail h1) (defEq_append tail h2)
  | _, _, _, .sortCongr h => .sortCongr h
  | _, _, _, .constCongr hl hp => .constCongr hl hp
  | _, _, _, .appCongr hf ha => .appCongr (defEq_append tail hf) (defEq_append tail ha)
  | _, _, _, .lamCongr hA hb => .lamCongr (defEq_append tail hA) (defEq_append tail hb)
  | _, _, _, .forallCongr hA hb => .forallCongr (defEq_append tail hA) (defEq_append tail hb)
  | _, _, _, .letCongr hA hv hvt hb =>
    .letCongr (defEq_append tail hA) (defEq_append tail hv) (wellTyped_append tail hvt) (defEq_append tail hb)
  | _, _, _, .projCongr hs => .projCongr (defEq_append tail hs)
  | _, _, _, .beta ha => .beta (wellTyped_append tail ha)
  | _, _, _, .zeta => .zeta
  | _, _, _, .delta hu hl hc => .delta hu hl hc
  | _, _, _, .iota hr hlu hla ht =>
    .iota hr hlu hla (fun q hq => wellTyped_append tail (ht q hq))
  | _, _, _, .quotLift hq ha he hA hr hB hf hh =>
    .quotLift hq (wellTyped_append tail ha) he
      (wellTyped_append tail hA) (wellTyped_append tail hr) (wellTyped_append tail hB)
      (wellTyped_append tail hf) (wellTyped_append tail hh)
  | _, _, _, .projReduce hp hlu hlp hlf hg hla ht =>
    .projReduce hp hlu hlp hlf hg hla (fun q hq => wellTyped_append tail (ht q hq))
  | _, _, _, .natZero hN => .natZero hN
  | _, _, _, .natSucc hN => .natSucc hN
  | _, _, _, .natBinOp hp hN hev => .natBinOp hp hN hev
  | _, _, _, .strExpand hp hS => .strExpand hp hS
  | _, _, _, .proofIrrel hP ha hb =>
    .proofIrrel (wellTyped_append tail hP) (wellTyped_append tail ha) (wellTyped_append tail hb)
  | _, _, _, .funEta hf => .funEta (wellTyped_append tail hf)
  | _, _, _, .structEta he hlu hlp hs => .structEta he hlu hlp (wellTyped_append tail hs)

end

end LambKernel.Calculus
