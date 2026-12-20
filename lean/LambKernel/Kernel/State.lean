import LambKernel.Arena.WordMem
import LambKernel.Arena.BumpArena
import LambKernel.Arena.FlatStack
import LambKernel.Arena.InternPool
import LambKernel.Arena.HashConsLevel
import LambKernel.Arena.HashConsExpr
import LambKernel.Arena.EnvTable
import LambKernel.Arena.MemoTable
import LambKernel.Arena.BigNatSlice
import LambKernel.IR.Decode
import LambKernel.Calculus.MetaleanBridge
import LambKernel.Calculus.InductiveRules
import LambKernel.Calculus.QuotientRules
import LambKernel.Calculus.Sharing

/-!
Stage 2 Wave B: Full `ArenaKernelState` tying all 8 flat-arena primitives,
verified fast lookup/memo tables, `KernelStateInv`, environment monotonicity,
and O(N) bottom-up IR-to-Calculus conversion with exact equivalence proofs.
-/

namespace LambKernel.Kernel

open LambKernel.Arena
open LambKernel.IR
open LambKernel.Calculus

/-- Configuration passed to `checkLkirInArena`. -/
structure CheckConfig where
  memoPow2 : UInt32 := 14
  maxFuel : Nat := 1000000
  deriving Repr, DecidableEq, Inhabited

/-- Maximum valid `memoPow2` matching `crates/lamb-kernel-core/src/lib.rs`. -/
def maxMemoPow2 : Nat := 24

/-- Deterministic kernel check outcome. -/
structure CheckOutcome where
  accepted : Bool
  declsChecked : Nat
  errorKind : Option ErrorKind
  irError : Option IrError
  hasSorryAx : Bool
  usedAxioms : List KName
  usedAxiomsCount : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Construct a rejected `CheckOutcome`. -/
def CheckOutcome.fail (kind : ErrorKind) (irErr : Option IrError := none)
    (declsChecked : Nat := 0) : CheckOutcome :=
  { accepted := false
    declsChecked := declsChecked
    errorKind := some kind
    irError := irErr
    hasSorryAx := false
    usedAxioms := []
    usedAxiomsCount := 0 }

/-! ### Fast Verified Constant Lookup Table (`DeclTable`) -/

def declTableBuckets : Nat := 1024

/-- Deterministic structural hash on `KName`. -/
def knameHash : KName -> Nat
  | .anon => 17
  | .str p s => (knameHash p * 31 + s.length * 131 + (s.front?.map Char.toNat |>.getD 0)) % 1048576
  | .num p n => (knameHash p * 31 + n * 17 + 7) % 1048576

def declBucketIdx (n : KName) : Nat :=
  knameHash n % declTableBuckets

/-- Bucketed constant table mirroring `KEnv.decls`. -/
abbrev DeclTable := Array (List KDecl)

def declTableEmpty : DeclTable :=
  Array.replicate declTableBuckets []

def declTableLookup (tbl : DeclTable) (n : KName) : Option KDecl :=
  (tbl.getD (declBucketIdx n) []).find? (fun d => d.name == n)

def declTableInsert (tbl : DeclTable) (d : KDecl) : DeclTable :=
  let b := declBucketIdx d.name
  let cur := tbl.getD b []
  tbl.setIfInBounds b (d :: cur)

def declTableInsertList (tbl : DeclTable) : List KDecl -> DeclTable
  | [] => tbl
  | d :: ds => declTableInsert (declTableInsertList tbl ds) d

/-- Soundness invariant: `declTableLookup` agrees everywhere with `KEnv.lookup`. -/
def DeclTableSound (E : KEnv) (tbl : DeclTable) : Prop :=
  tbl.size = declTableBuckets /\
  forall n, declTableLookup tbl n = E.lookup n

private theorem array_getD_eq_getElem?_getD {Alpha : Type} (arr : Array Alpha) (i : Nat) (d : Alpha) :
    arr.getD i d = (arr[i]?).getD d := by
  unfold Array.getD
  by_cases h : i < arr.size
  . simp [h]
  . simp [h]

private theorem array_getD_setIfInBounds {Alpha : Type} (arr : Array Alpha)
    (idx i : Nat) (v d : Alpha) (hi : i < arr.size) :
    (arr.setIfInBounds idx v).getD i d = if i = idx then v else arr.getD i d := by
  rw [array_getD_eq_getElem?_getD, array_getD_eq_getElem?_getD]
  have hSz : (arr.setIfInBounds idx v).size = arr.size := Array.size_setIfInBounds
  rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hi]
  by_cases hEq : i = idx
  . subst hEq; simp [Array.getElem_setIfInBounds_self]
  . simp only [hEq, reduceIte, Option.getD_some]
    exact Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hEq)

private theorem array_getD_push_lt {Alpha : Type} (arr : Array Alpha) (v d : Alpha)
    (i : Nat) (hi : i < arr.size) : (arr.push v).getD i d = arr.getD i d := by
  rw [array_getD_eq_getElem?_getD, array_getD_eq_getElem?_getD]
  rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

private theorem array_getD_push_eq {Alpha : Type} (arr : Array Alpha) (v d : Alpha) :
    (arr.push v).getD arr.size d = v := by
  rw [array_getD_eq_getElem?_getD, Array.getElem?_push_size]; rfl

theorem declTable_empty_sound : DeclTableSound KEnv.empty declTableEmpty := by
  refine .intro (by simp [declTableEmpty]) (fun n => ?_)
  unfold declTableLookup declTableEmpty KEnv.empty KEnv.lookup
  have hb : declBucketIdx n < declTableBuckets := Nat.mod_lt _ (by decide)
  rw [array_getD_eq_getElem?_getD, Array.getElem?_eq_getElem (by simp [hb])]
  simp

theorem declTable_insert_sound {E : KEnv} {tbl : DeclTable} {d : KDecl}
    (hS : DeclTableSound E tbl) :
    DeclTableSound { E with decls := d :: E.decls } (declTableInsert tbl d) := by
  have (.intro hSz hEq) := hS
  refine .intro (by simp [declTableInsert, hSz]) (fun n => ?_)
  unfold declTableLookup declTableInsert KEnv.lookup
  simp only [List.find?_cons]
  have hLtN : declBucketIdx n < tbl.size := by rw [hSz]; exact Nat.mod_lt _ (by decide)
  rw [array_getD_setIfInBounds tbl (declBucketIdx d.name) (declBucketIdx n) _ [] hLtN]
  by_cases hB : declBucketIdx n = declBucketIdx d.name
  . simp only [hB, reduceIte, List.find?_cons]
    cases hd : (d.name == n)
    . have hOld := hEq n; unfold declTableLookup KEnv.lookup at hOld
      rw [hB] at hOld; exact hOld
    . rfl
  . have hNe : (d.name == n) = false := by
      apply beq_false_of_ne; intro hEqN; apply hB; rw [hEqN]
    simp only [hB, hNe, reduceIte]
    exact hEq n

theorem declTable_insertList_sound {E : KEnv} {tbl : DeclTable}
    (hS : DeclTableSound E tbl) :
    forall ds : List KDecl,
      DeclTableSound { E with decls := ds ++ E.decls } (declTableInsertList tbl ds)
  | [] => hS
  | d :: ds => by
    unfold declTableInsertList
    exact declTable_insert_sound (declTable_insertList_sound hS ds)

/-! ### Verified Caches (`Whnf`, `DefEq`, `Infer`) -/

def cacheSlots : Nat := 4096

def klevelHash : KLevel -> Nat
  | .zero => 3
  | .succ u => (klevelHash u * 17 + 5) % 1048576
  | .max u v => (klevelHash u * 31 + klevelHash v * 13 + 7) % 1048576
  | .imax u v => (klevelHash u * 37 + klevelHash v * 19 + 11) % 1048576
  | .param n => (knameHash n * 23 + 13) % 1048576

/-- Visit a bounded prefix of the term when choosing a bucket. Expanding a
    shared DAG to a tree here can be exponential. The lookups below compare
    complete keys, irrespective of this depth or of hash collisions. -/
private def termHash : Nat → KExpr → Nat
  | 0, _ => 0
  | _ + 1, .bvar i => (i * 31 + 1) % 1048576
  | _ + 1, .sort u => (klevelHash u * 37 + 2) % 1048576
  | _ + 1, .const n us => (knameHash n * 41 + us.length * 7 + 3) % 1048576
  | d + 1, .app f a => (termHash d f * 31 + termHash d a * 17 + 4) % 1048576
  | d + 1, .lam _ _ t b => (termHash d t * 29 + termHash d b * 19 + 5) % 1048576
  | d + 1, .forallE _ _ t b => (termHash d t * 23 + termHash d b * 43 + 6) % 1048576
  | d + 1, .letE _ _ t v b => (termHash d t * 13 + termHash d v * 17 + termHash d b * 23 + 7) % 1048576
  | _ + 1, .litNat k => (k * 53 + 8) % 1048576
  | _ + 1, .litStr s => (s.length * 59 + 9) % 1048576
  | d + 1, .proj tn i s => (knameHash tn * 31 + i * 17 + termHash d s * 11 + 10) % 1048576

def kexprHash : KExpr → Nat := termHash 6

def kctxHash (G : KCtx) : Nat :=
  match G with
  | [] => 1
  | t :: ts => (G.length * 61 + kexprHash t * 19 + ts.length) % 1048576

abbrev WhnfCache := Array (Option (Prod Bool (Prod KCtx (Prod KExpr KExpr))))
abbrev DefEqCache := Array (Option (Prod KCtx (Prod KExpr KExpr)))
/-- Independent typing problems can have equal shallow hashes, especially
for recursors in sibling dependent contexts. Retain a short chain and check
both keys on every hit. Truncation affects only the probability of a hit. -/
abbrev InferCache := Array (List (KCtx × KExpr × KExpr))

def whnfCacheEmpty : WhnfCache := Array.replicate cacheSlots none
def defEqCacheEmpty : DefEqCache := Array.replicate cacheSlots none
def inferCacheEmpty : InferCache := Array.replicate cacheSlots []

def whnfSlot (u : Bool) (G : KCtx) (e : KExpr) : Nat :=
  ((if u then 1 else 0) + kctxHash G * 31 + kexprHash e * 131) % cacheSlots

def defEqSlot (G : KCtx) (e1 e2 : KExpr) : Nat :=
  (kctxHash G * 31 + kexprHash e1 * 131 + kexprHash e2 * 257) % cacheSlots

def inferSlot (G : KCtx) (e : KExpr) : Nat :=
  (kctxHash G * 31 + kexprHash e * 197) % cacheSlots

open Sharing

def whnfCacheLookup (c : WhnfCache) (u : Bool) (G : KCtx) (e : KExpr) : Option KExpr :=
  match c.getD (whnfSlot u G e) none with
  | some (u', G', e', w) => if u == u' && sameCtx G G' && sameExpr e e' then some w else none
  | none => none

def whnfCacheInsert (c : WhnfCache) (u : Bool) (G : KCtx) (e w : KExpr) : WhnfCache :=
  c.setIfInBounds (whnfSlot u G e) (some (u, G, e, w))

def defEqCacheLookup (c : DefEqCache) (G : KCtx) (e1 e2 : KExpr) : Bool :=
  match c.getD (defEqSlot G e1 e2) none with
  | some (G', a, b) => sameCtx G G' && sameExpr e1 a && sameExpr e2 b
  | none => false

def defEqCacheInsert (c : DefEqCache) (G : KCtx) (e1 e2 : KExpr) : DefEqCache :=
  c.setIfInBounds (defEqSlot G e1 e2) (some (G, e1, e2))

def inferCacheLookup (c : InferCache) (G : KCtx) (e : KExpr) : Option KExpr :=
  let hits := c.getD (inferSlot G e) []
  (hits.find? fun ent => sameExpr e ent.2.1 && sameCtx G ent.1).map (·.2.2)

def inferCacheInsert (c : InferCache) (G : KCtx) (e ty : KExpr) : InferCache :=
  let i := inferSlot G e
  c.setIfInBounds i ((G, e, ty) :: (c.getD i []).take 31)

def WhnfCacheSound (E : KEnv) (c : WhnfCache) : Prop :=
  forall i, i < c.size ->
    match c.getD i none with
    | some (_, G, e, w) => DefEq E G e w
    | none => True

def DefEqCacheSound (E : KEnv) (c : DefEqCache) : Prop :=
  forall i, i < c.size ->
    match c.getD i none with
    | some (G, e1, e2) => DefEq E G e1 e2
    | none => True

def InferCacheSound (E : KEnv) (c : InferCache) : Prop :=
  ∀ i ent, ent ∈ c.getD i [] → WellTyped E ent.1 ent.2.1 ent.2.2

theorem whnfCache_lookup_sound {E : KEnv} {c : WhnfCache} {u : Bool} {G : KCtx} {e w : KExpr}
    (hS : WhnfCacheSound E c) (hHit : whnfCacheLookup c u G e = some w) :
    DefEq E G e w := by
  unfold whnfCacheLookup at hHit
  by_cases hLt : whnfSlot u G e < c.size
  . have hAt := hS (whnfSlot u G e) hLt
    cases hGet : c.getD (whnfSlot u G e) none with
    | none => rw [hGet] at hHit; cases hHit
    | some ent =>
      rw [hGet] at hHit hAt; cases ent with
      | mk u' r1 => cases r1 with | mk G' r2 => cases r2 with | mk e' w' =>
        dsimp only at hHit hAt
        split at hHit
        . rename_i hEq
          simp only [Bool.and_eq_true, beq_iff_eq, sameCtx_eq, sameExpr_eq] at hEq
          injection hHit with hw; subst hw; rw [hEq.1.2, hEq.2]; exact hAt
        . cases hHit
  . have hNone : c.getD (whnfSlot u G e) none = none := by
      simp [Array.getD, hLt]
    rw [hNone] at hHit; cases hHit

theorem defEqCache_lookup_sound {E : KEnv} {c : DefEqCache} {G : KCtx} {e1 e2 : KExpr}
    (hS : DefEqCacheSound E c) (hHit : defEqCacheLookup c G e1 e2 = true) :
    DefEq E G e1 e2 := by
  unfold defEqCacheLookup at hHit
  by_cases hLt : defEqSlot G e1 e2 < c.size
  . have hAt := hS (defEqSlot G e1 e2) hLt
    cases hGet : c.getD (defEqSlot G e1 e2) none with
    | none => rw [hGet] at hHit; cases hHit
    | some ent =>
      rw [hGet] at hHit hAt; cases ent with | mk G' r1 => cases r1 with | mk a b =>
        simp only [Bool.and_eq_true, sameCtx_eq, sameExpr_eq] at hHit
        rw [hHit.1.1, hHit.1.2, hHit.2]; exact hAt
  . have hNone : c.getD (defEqSlot G e1 e2) none = none := by simp [Array.getD, hLt]
    rw [hNone] at hHit; cases hHit

theorem inferCache_lookup_sound {E : KEnv} {c : InferCache} {G : KCtx} {e ty : KExpr}
    (hS : InferCacheSound E c) (hHit : inferCacheLookup c G e = some ty) :
    WellTyped E G e ty := by
  unfold inferCacheLookup at hHit
  obtain ⟨ent, found, rfl⟩ := Option.map_eq_some_iff.mp hHit
  have typed := hS _ ent (List.mem_of_find?_eq_some found)
  have equal := List.find?_some found
  simp only [Bool.and_eq_true, sameExpr_eq, sameCtx_eq] at equal
  rw [equal.1, equal.2]
  exact typed

theorem whnfCache_insert_sound {E : KEnv} {c : WhnfCache} {u : Bool} {G : KCtx} {e w : KExpr}
    (hS : WhnfCacheSound E c) (hDE : DefEq E G e w) :
    WhnfCacheSound E (whnfCacheInsert c u G e w) := by
  intro i hi
  simp only [whnfCacheInsert, Array.size_setIfInBounds] at hi |-
  rw [array_getD_setIfInBounds c (whnfSlot u G e) i _ none hi]
  by_cases hEq : i = whnfSlot u G e
  . simp only [hEq, reduceIte]; exact hDE
  . simp only [hEq, reduceIte]; exact hS i hi

theorem defEqCache_insert_sound {E : KEnv} {c : DefEqCache} {G : KCtx} {e1 e2 : KExpr}
    (hS : DefEqCacheSound E c) (hDE : DefEq E G e1 e2) :
    DefEqCacheSound E (defEqCacheInsert c G e1 e2) := by
  intro i hi
  simp only [defEqCacheInsert, Array.size_setIfInBounds] at hi |-
  rw [array_getD_setIfInBounds c (defEqSlot G e1 e2) i _ none hi]
  by_cases hEq : i = defEqSlot G e1 e2
  . simp only [hEq, reduceIte]; exact hDE
  . simp only [hEq, reduceIte]; exact hS i hi

theorem inferCache_insert_sound {E : KEnv} {c : InferCache} {G : KCtx} {e ty : KExpr}
    (hS : InferCacheSound E c) (hWT : WellTyped E G e ty) :
    InferCacheSound E (inferCacheInsert c G e ty) := by
  intro i ent mem
  unfold inferCacheInsert at mem
  by_cases hi : i < c.size
  · rw [array_getD_setIfInBounds _ _ _ _ [] hi] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | old
      · exact hWT
      · exact hS _ _ (List.mem_of_mem_take old)
    · exact hS i ent (by simpa only [Array.getD, hi, ↓reduceDIte] using mem)
  · simp [Array.getD, hi] at mem

/-! ### Environment Monotonicity of `WellTyped` and `DefEq` -/

theorem hasIndDecl_mono {E1 E2 : KEnv} (hExt : EnvExtends E1 E2) {n : KName}
    (h : HasIndDecl E1 n) : HasIndDecl E2 n :=
  let .intro lp (.intro ty hl) := h
  .intro lp (.intro ty (hExt.1 n _ hl))

theorem hasNatInd_mono {E1 E2 : KEnv} (hExt : EnvExtends E1 E2)
    (h : HasNatInd E1) : HasNatInd E2 :=
  .intro (hasIndDecl_mono hExt h.1)
    (.intro (let .intro lp (.intro ty hl) := h.2.1; .intro lp (.intro ty (hExt.1 _ _ hl)))
            (let .intro lp (.intro ty hl) := h.2.2; .intro lp (.intro ty (hExt.1 _ _ hl))))

theorem isAxiomIn_mono {E1 E2 : KEnv} (hExt : EnvExtends E1 E2) {n : KName}
    (h : IsAxiomIn E1 n) : IsAxiomIn E2 n :=
  let .intro lp (.intro ty hl) := h
  .intro lp (.intro ty (hExt.1 n _ hl))

theorem lookupUnfoldable_mono {E1 E2 : KEnv} (hExt : EnvExtends E1 E2) {n : KName}
    {lp : List KName} {val : KExpr} (h : E1.lookupUnfoldable n = some (lp, val)) :
    E2.lookupUnfoldable n = some (lp, val) := by
  unfold KEnv.lookupUnfoldable at h |-
  cases hl : E1.lookup n with
  | none => rw [hl] at h; cases h
  | some d => rw [hl] at h; rw [hExt.1 n d hl]; exact h

theorem usesOnly_extends {E₁ E₂ : KEnv} (h : EnvExtends E₁ E₂)
    (e : KExpr) (hu : e.usesOnly E₁ = true) : e.usesOnly E₂ = true := by
  have incl : forall n, (E₁.lookup n).isSome = true -> (E₂.lookup n).isSome = true := by
    intro n hn
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hn
    rw [h.1 _ _ hd]
    rfl
  induction e with
  | bvar | sort | litNat | litStr => rfl
  | const n => exact incl n hu
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp only [KExpr.usesOnly, Bool.and_eq_true] at hu ⊢
    exact ⟨ih1 hu.1, ih2 hu.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [KExpr.usesOnly, Bool.and_eq_true] at hu ⊢
    exact ⟨⟨ih1 hu.1.1, ih2 hu.1.2⟩, ih3 hu.2⟩
  | proj tn _ _ ih =>
    simp only [KExpr.usesOnly, Bool.and_eq_true] at hu ⊢
    exact ⟨incl tn hu.1, ih hu.2⟩

mutual

theorem wellTyped_mono {E1 E2 : KEnv} (hExt : EnvExtends E1 E2) :
    forall {G e T}, WellTyped E1 G e T -> WellTyped E2 G e T
  | _, _, _, .sort => .sort
  | _, _, _, .bvar h => .bvar h
  | _, _, _, .const hL hLen => .const (hExt.1 _ _ hL) hLen
  | _, _, _, .app hf ha => .app (wellTyped_mono hExt hf) (wellTyped_mono hExt ha)
  | _, _, _, .lam hA hb => .lam (wellTyped_mono hExt hA) (wellTyped_mono hExt hb)
  | _, _, _, .forallE hA hB => .forallE (wellTyped_mono hExt hA) (wellTyped_mono hExt hB)
  | _, _, _, .letE hA hv hu hb =>
    .letE (wellTyped_mono hExt hA) (wellTyped_mono hExt hv) (usesOnly_extends hExt _ hu)
      (wellTyped_mono hExt hb)
  | _, _, _, .litNat hN => .litNat (hasNatInd_mono hExt hN)
  | _, _, _, .litStr hS => .litStr (hasIndDecl_mono hExt hS)
  | _, _, _, .proj hp htn hi hlu hlp hind hft hs =>
    .proj (hExt.2.2.1 _ hp) htn hi hlu hlp hind hft (wellTyped_mono hExt hs)
  | _, _, _, .conv he hde ht =>
    .conv (wellTyped_mono hExt he) (defEq_mono hExt hde) (wellTyped_mono hExt ht)

theorem defEq_mono {E1 E2 : KEnv} (hExt : EnvExtends E1 E2) :
    forall {G e1 e2}, DefEq E1 G e1 e2 -> DefEq E2 G e1 e2
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (defEq_mono hExt h)
  | _, _, _, .trans h1 h2 => .trans (defEq_mono hExt h1) (defEq_mono hExt h2)
  | _, _, _, .sortCongr h => .sortCongr h
  | _, _, _, .constCongr hl hp => .constCongr hl hp
  | _, _, _, .appCongr hf ha => .appCongr (defEq_mono hExt hf) (defEq_mono hExt ha)
  | _, _, _, .lamCongr hA hb => .lamCongr (defEq_mono hExt hA) (defEq_mono hExt hb)
  | _, _, _, .forallCongr hA hb => .forallCongr (defEq_mono hExt hA) (defEq_mono hExt hb)
  | _, _, _, .letCongr hA hv hvt hb =>
    .letCongr (defEq_mono hExt hA) (defEq_mono hExt hv) (wellTyped_mono hExt hvt) (defEq_mono hExt hb)
  | _, _, _, .projCongr hs => .projCongr (defEq_mono hExt hs)
  | _, _, _, .beta ha => .beta (wellTyped_mono hExt ha)
  | _, _, _, .zeta => .zeta
  | _, _, _, .delta hu hl hc => .delta (lookupUnfoldable_mono hExt hu) hl hc
  | _, _, _, .iota hr hlu hla ht =>
    .iota (hExt.2.1 _ hr) hlu hla (fun q hq => wellTyped_mono hExt (ht q hq))
  | _, _, _, .quotLift hq ha he hA hr hB hf hh =>
    .quotLift (hExt.2.2.2.2 hq) (wellTyped_mono hExt ha) (hasIndDecl_mono hExt he)
      (wellTyped_mono hExt hA) (wellTyped_mono hExt hr) (wellTyped_mono hExt hB)
      (wellTyped_mono hExt hf) (wellTyped_mono hExt hh)
  | _, _, _, .projReduce hp hlu hlp hlf hg hla ht =>
    .projReduce (hExt.2.2.1 _ hp) hlu hlp hlf hg hla (fun q hq => wellTyped_mono hExt (ht q hq))
  | _, _, _, .natZero hN => .natZero (hasNatInd_mono hExt hN)
  | _, _, _, .natSucc hN => .natSucc (hasNatInd_mono hExt hN)
  | _, _, _, .natBinOp hp hN hev => .natBinOp (isAxiomIn_mono hExt hp) (hasNatInd_mono hExt hN) hev
  | _, _, _, .strExpand hp hS => .strExpand (isAxiomIn_mono hExt hp) (hasIndDecl_mono hExt hS)
  | _, _, _, .proofIrrel hP ha hb =>
    .proofIrrel (wellTyped_mono hExt hP) (wellTyped_mono hExt ha) (wellTyped_mono hExt hb)
  | _, _, _, .funEta hf => .funEta (wellTyped_mono hExt hf)
  | _, _, _, .structEta he hlu hlp hs => .structEta (hExt.2.2.2.1 _ he) hlu hlp (wellTyped_mono hExt hs)

end

theorem whnfCache_mono {E1 E2 : KEnv} {c : WhnfCache} (hExt : EnvExtends E1 E2)
    (hS : WhnfCacheSound E1 c) : WhnfCacheSound E2 c := by
  intro i hi; have h := hS i hi
  cases hG : c.getD i none with | none => trivial | some ent => rw [hG] at h; exact defEq_mono hExt h

theorem defEqCache_mono {E1 E2 : KEnv} {c : DefEqCache} (hExt : EnvExtends E1 E2)
    (hS : DefEqCacheSound E1 c) : DefEqCacheSound E2 c := by
  intro i hi; have h := hS i hi
  cases hG : c.getD i none with | none => trivial | some ent => rw [hG] at h; exact defEq_mono hExt h

theorem inferCache_mono {E1 E2 : KEnv} {c : InferCache} (hExt : EnvExtends E1 E2)
    (hS : InferCacheSound E1 c) : InferCacheSound E2 c :=
  fun i ent mem => wellTyped_mono hExt (hS i ent mem)

/-! ### Full `ArenaKernelState` and `KernelStateInv` -/

/-- Auxiliary inductive metadata for fast runtime checking (not trusted for `EnvWF`). -/
structure IndMeta where
  name : KName
  lparams : List KName
  numParams : Nat
  numIndices : Nat
  ctors : List (Prod KName (Prod KExpr Nat))
  isProp : Bool
  allowsLargeElim : Bool
  isKLike : Bool
  isStruct : Bool
  isNested : Bool
  deriving Repr, DecidableEq

/-- This executable uses full-expression caches. The three flat regions are
reserved at initialization and must stay empty. No word in them can supply a
typing or conversion result. The Rust VM uses a different representation. -/
def ReservedMemo (m : Mem) (tbl : MemoState) : Prop :=
  ∀ slot, slot < memoNumSlots tbl → readSlot m tbl slot = none

theorem ReservedMemo.miss {m : Mem} {tbl : MemoState} (h : ReservedMemo m tbl)
    (k : MemoKey) (g : Gen) (hg : g ≤ tbl.currentGen) : memoLookup m tbl g k = none := by
  cases found : memoLookup m tbl g k with
  | none => rfl
  | some v =>
    have sound : MemoSound (fun _ _ _ => False) m tbl := by
      constructor
      intro slot bound
      rw [h slot bound]
      trivial
    exact False.elim (memo_lookup_sound sound found hg)

/-- Full kernel state carrying all 8 flat-arena primitives plus verified fast tables. -/
structure ArenaKernelState where
  mem : Mem
  bump : BumpState
  stack : StackState
  intern : InternState
  levels : LevelPoolState
  exprs : ExprPoolState
  envTbl : EnvState
  whnfMemo : WhnfMemo
  defEqMemo : DefEqMemo
  inferMemo : InferMemo
  env : KEnv
  declTable : DeclTable
  whnfCache : WhnfCache
  defEqCache : DefEqCache
  inferCache : InferCache
  indMetas : List IndMeta
  unsafeNames : List (Prod KName KSafety)
  usedNatPrim : Bool
  hasSorryAx : Bool
  usedAxioms : List KName

/-- Combined invariant tying all 8 arena primitives, `EnvWF`, and verified caches. -/
structure KernelStateInv (st : ArenaKernelState) : Prop where
  bumpInv : BumpInv st.mem st.bump
  stackInv : StackInv st.mem st.stack
  internInv : InternInv st.mem st.intern
  levelInv : LevelPoolInv st.mem st.levels
  exprInv : ExprPoolInv st.mem st.exprs
  envTblInv : EnvInv st.mem st.envTbl
  whnfMemoInv : MemoInv st.mem st.whnfMemo
  whnfMemoSnd : ReservedMemo st.mem st.whnfMemo
  defEqMemoInv : MemoInv st.mem st.defEqMemo
  defEqMemoSnd : ReservedMemo st.mem st.defEqMemo
  inferMemoInv : MemoInv st.mem st.inferMemo
  inferMemoSnd : ReservedMemo st.mem st.inferMemo
  envWF : EnvWF st.env
  declTableSnd : DeclTableSound st.env st.declTable
  whnfCacheSnd : WhnfCacheSound st.env st.whnfCache
  defEqCacheSnd : DefEqCacheSound st.env st.defEqCache
  inferCacheSnd : InferCacheSound st.env st.inferCache
  natPrimOk : st.usedNatPrim = true -> IsAxiomIn st.env natPrimAxiomName
  axiomsTracked : forall ax, IsAxiomIn st.env ax -> Membership.mem st.usedAxioms ax

/-- Minimum flat arena word budget to partition all 8 arena primitives cleanly. -/
def minArenaWords : Nat := 800

/-- The requested DefEq table in the Rust VM needs five words per entry.
Power zero disables it. The independent logical cache representation below
has its own layout, so this is a resource check, not a layout equivalence. -/
def requestedMemoWords (p : Nat) : Nat := if p = 0 then 0 else 5 * (1 <<< p)

private theorem intern_init_inv_of_ok {m m' : Mem} {nb nc bb bc : Nat} {p : InternState}
    (hDisj : Region.Disjoint (Region.mk nb (nameNodeWords * nc)) (Region.mk bb bc))
    (hOk : internInit m nb nc bb bc = .ok (m', p)) :
    InternInv m' p /\ m'.size = m.size := by
  unfold internInit at hOk
  split at hOk
  . rename_i hc
    injection hOk with hp; injection hp with hm hp2; subst hm; subst hp2
    have hSz : (writeWords m nb [nameTagAnon, 0, 0, 0]).size = m.size := writeWords_size m nb _
    have hBound : nb + [nameTagAnon, 0, 0, 0].length <= m.size := by
      simp only [List.length_cons, List.length_nil, nameNodeWords] at hc |-; omega
    refine .intro {
      countPos := Nat.le_refl 1
      countCap := hc.1
      nodesInBounds := by rw [hSz]; exact hc.2.1
      bytesTopCap := Nat.zero_le _
      bytesInBounds := by rw [hSz]; exact hc.2.2
      disjoint := hDisj
      nodesWF := fun id hid => by
        dsimp only at hid
        have hid0 : id = 0 := by omega
        subst hid0
        unfold NameNodeWF nodeOff; simp only [Nat.mul_zero, Nat.add_zero]
        have r0 := readWord_writeWords_in m nb 0 [nameTagAnon, 0, 0, 0] (by decide) hBound
        simp only [Nat.add_zero, List.getElem_cons_zero] at r0
        rw [r0]; simp [nameTagAnon]
      unique := fun id1 id2 h1 h2 _ => by dsimp only at h1 h2; omega
    } hSz
  . cases hOk

private theorem level_pool_init_inv_of_ok {m m' : Mem} {base cap : Nat} {lp : LevelPoolState}
    (hOk : levelPoolInit m base cap = .ok (m', lp)) :
    LevelPoolInv m' lp /\ m'.size = m.size := by
  unfold levelPoolInit at hOk
  split at hOk
  . rename_i hc
    injection hOk with hp; injection hp with hm hlp; subst hm; subst hlp
    have hSz : (writeWords m base [lvlTagZero, 0, 0, 0]).size = m.size := writeWords_size m base _
    have hBound : base + [lvlTagZero, 0, 0, 0].length <= m.size := by
      simp only [List.length_cons, List.length_nil, lvlNodeWords] at hc |-; omega
    have r0 := readWord_writeWords_in m base 0 [lvlTagZero, 0, 0, 0] (by decide) hBound
    have r1 := readWord_writeWords_in m base 1 [lvlTagZero, 0, 0, 0] (by decide) hBound
    have r2 := readWord_writeWords_in m base 2 [lvlTagZero, 0, 0, 0] (by decide) hBound
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at r0 r1 r2
    refine .intro {
      countPos := Nat.le_refl 1
      countCap := hc.1
      inBounds := by rw [hSz]; exact hc.2
      nodesWF := fun id hid => by
        dsimp only at hid
        have hid0 : id = 0 := by omega
        subst hid0
        unfold LevelNodeWF readLvlTriple lvlOff; simp only [Nat.mul_zero, Nat.add_zero]
        rw [r0, r1, r2]; simp [lvlTagZero]
      unique := fun id1 id2 h1 h2 _ => by dsimp only at h1 h2; omega
    } hSz
  . cases hOk

private theorem intern_inv_agree {m1 m2 : Mem} {p : InternState}
    (hInv : InternInv m1 p) (hSz : m2.size = m1.size)
    (hAgN : forall i, i < p.nodesBase + nameNodeWords * p.nodesCap -> m2[i]? = m1[i]?)
    (hAgB : forall i, p.bytesBase <= i -> i < p.bytesBase + p.bytesCap -> m2[i]? = m1[i]?) :
    InternInv m2 p := by
  have hRW : forall idx, idx < p.nodesBase + nameNodeWords * p.nodesCap -> readWord m2 idx = readWord m1 idx := by
    intro idx hi; simp only [readWord_eq_getD, hAgN idx hi]
  have hNode : forall id, id < p.count ->
      readWord m2 (nodeOff p id) = readWord m1 (nodeOff p id) /\
      readWord m2 (nodeOff p id + 1) = readWord m1 (nodeOff p id + 1) /\
      readWord m2 (nodeOff p id + 2) = readWord m1 (nodeOff p id + 2) /\
      readWord m2 (nodeOff p id + 3) = readWord m1 (nodeOff p id + 3) := by
    intro id hid; have hcc := hInv.countCap
    unfold nodeOff nameNodeWords at *
    exact ⟨hRW _ (by omega), hRW _ (by omega), hRW _ (by omega), hRW _ (by omega)⟩
  refine {
    countPos := hInv.countPos, countCap := hInv.countCap
    nodesInBounds := by rw [hSz]; exact hInv.nodesInBounds
    bytesTopCap := hInv.bytesTopCap
    bytesInBounds := by rw [hSz]; exact hInv.bytesInBounds
    disjoint := hInv.disjoint
    nodesWF := fun id hid => by
      have hW := hInv.nodesWF id hid; have hN := hNode id hid
      unfold NameNodeWF at hW |-; dsimp only at hW |-
      rw [hN.1, hN.2.1, hN.2.2.1, hN.2.2.2]; exact hW
    unique := fun id1 id2 h1 h2 hEq => by
      apply hInv.unique id1 id2 h1 h2
      have hG : forall id, id < p.count -> getName m2 p id = getName m1 p id := by
        intro id hid; have hN := hNode id hid; have hW := hInv.nodesWF id hid
        unfold getName; simp only [hid, reduceIte, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2]
        by_cases ht0 : readWord m1 (nodeOff p id) == nameTagAnon
        . simp only [ht0, reduceIte]
        . simp only [ht0, Bool.false_eq_true, reduceIte]
          by_cases ht1 : readWord m1 (nodeOff p id) == nameTagStr
          . simp only [ht1, reduceIte]
            have hStr := beq_iff_eq.mp ht1; unfold NameNodeWF at hW; dsimp only at hW
            have hSub : (readWord m1 (nodeOff p id + 2)).toNat +
                bytesWordCount (readWord m1 (nodeOff p id + 3)).toNat <= p.bytesTop := by
              rcases hW.2 with ha | hs | hn
              . rw [ha] at hStr; cases hStr
              . exact hs.2.2
              . rw [hn.1] at hStr; cases hStr
            congr 2; unfold readPackedBytes; congr 2; apply List.map_congr_left; intro k hk
            simp only [List.mem_range] at hk; congr 1
            have hWordEq : readWord m1 (nodeOff p id + 2) = (m1[nodeOff p id + 2]?).getD 0 :=
              readWord_eq_getD m1 (nodeOff p id + 2)
            simp only [readWord_eq_getD]; rw [hAgB _ (by omega) (by
              have := hInv.bytesTopCap; unfold bytesWordCount at hSub; rw [hWordEq] at hSub; omega)]
          . simp only [ht1, Bool.false_eq_true, reduceIte]
      rw [<- hG id1 h1, <- hG id2 h2]; exact hEq
  }

private theorem level_inv_agree {m1 m2 : Mem} {lp : LevelPoolState}
    (hInv : LevelPoolInv m1 lp) (hSz : m2.size = m1.size)
    (hAg : forall i, lp.nodesBase <= i -> i < lp.nodesBase + lvlNodeWords * lp.nodesCap -> m2[i]? = m1[i]?) :
    LevelPoolInv m2 lp := by
  have hTri : forall id, id < lp.count -> readLvlTriple m2 lp id = readLvlTriple m1 lp id := by
    intro id hid; have hcc := hInv.countCap
    unfold readLvlTriple lvlOff lvlNodeWords at *
    simp only [readWord_eq_getD]
    rw [hAg _ (by omega) (by omega), hAg _ (by omega) (by omega), hAg _ (by omega) (by omega)]
  exact {
    countPos := hInv.countPos, countCap := hInv.countCap
    inBounds := by rw [hSz]; exact hInv.inBounds
    nodesWF := fun id hid => by
      have hW := hInv.nodesWF id hid; unfold LevelNodeWF at hW |-
      rw [hTri id hid]; exact hW
    unique := fun id1 id2 h1 h2 hEq => by
      apply hInv.unique id1 id2 h1 h2; rw [<- hTri id1 h1, <- hTri id2 h2]; exact hEq
  }

/-- Partition `arena` into disjoint fixed regions for all 8 arena primitives and initialize state. -/
def initArenaKernelState (arena : Mem) (cfg : CheckConfig) :
    Except ErrorKind ArenaKernelState :=
  if cfg.memoPow2.toNat > maxMemoPow2 then .error .invalidMemoPow2
  else if arena.size < requestedMemoWords cfg.memoPow2.toNat then .error .arenaOom
  else if arena.size < minArenaWords then .error .arenaOom
  else
    let bump := bumpInit arena.size
    let stack := stackInit 0 64
    match internInit arena 64 16 128 64 with
    | .error e => .error e
    | .ok (m1, intern) =>
      match levelPoolInit m1 192 16 with
      | .error e => .error e
      | .ok (m2, levels) =>
        let exprs := exprPoolInit 256 16
        let envTbl := envInit 352 16
        match memoInit .whnf m2 512 4 with
        | .error e => .error e
        | .ok (m3, wm) =>
          match memoInit .defEq m3 608 4 with
          | .error e => .error e
          | .ok (m4, dm) =>
            match memoInit .infer m4 704 4 with
            | .error e => .error e
            | .ok (m5, im) =>
              .ok {
                mem := m5, bump := bump, stack := stack, intern := intern,
                levels := levels, exprs := exprs, envTbl := envTbl,
                whnfMemo := wm, defEqMemo := dm, inferMemo := im,
                env := KEnv.empty, declTable := declTableEmpty,
                whnfCache := whnfCacheEmpty, defEqCache := defEqCacheEmpty,
                inferCache := inferCacheEmpty, indMetas := [], unsafeNames := [],
                usedNatPrim := false, hasSorryAx := false, usedAxioms := []
              }

private theorem memoInit_frame {kind : MemoKind} {m m' after : Mem} {base pow2 : Nat}
    {mt : MemoState} (init : memoInit kind m base pow2 = .ok (m', mt))
    (size : after.size = m'.size)
    (same : ∀ i, i < base + memoSlotWords * (1 <<< pow2) → after[i]? = m'[i]?) :
    MemoInv after mt ∧ ReservedMemo after mt := by
  obtain ⟨inv, generations, empty⟩ := memo_init_sound (fun _ _ _ => False) init
  refine ⟨⟨inv.genBound, by rw [size]; exact inv.inBounds⟩, ?_⟩
  intro slot bound
  have cleared : readSlot m' mt slot = none := by
    have hg := generations.bound slot bound
    have he := empty.sound slot bound
    cases read : readSlot m' mt slot with
    | none => rfl
    | some ent => rw [read] at hg he; exact False.elim (he hg)
  have layout : mt.base = base ∧ mt.pow2 = pow2 := by
    unfold memoInit at init
    dsimp only at init
    split at init
    · injection init with h; injection h with _ hmt; subst hmt; exact ⟨rfl, rfl⟩
    · cases init
  have off : memoSlotOff mt slot < base + memoSlotWords * (1 <<< pow2) := by
    unfold memoSlotOff
    rw [layout.1, ← layout.2]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left bound (by decide : 0 < memoSlotWords)) _
  have head := readWord_congr_getElem? _ _ _ (same _ off)
  unfold readSlot at cleared ⊢
  dsimp only at cleared ⊢
  rw [head]
  split at cleared
  · cases cleared
  · rename_i missing
    rw [ite_eq_right missing]

private theorem memoInit_size {kind : MemoKind} {m m' : Mem} {base pow2 : Nat} {tbl : MemoState}
    (h : memoInit kind m base pow2 = .ok (m', tbl)) : m'.size = m.size := by
  unfold memoInit at h; dsimp only at h; split at h
  . injection h with hp; injection hp with hm _; subst hm; exact writeZeros_size m base _
  . cases h

private theorem memoInit_outside {kind : MemoKind} {m m' : Mem} {base pow2 : Nat} {tbl : MemoState}
    (h : memoInit kind m base pow2 = .ok (m', tbl)) (i : Nat)
    (hOut : i < base \/ base + memoSlotWords * (1 <<< pow2) <= i) :
    m'[i]? = m[i]? := by
  unfold memoInit at h; dsimp only at h; split at h
  . injection h with hp; injection hp with hm _; subst hm
    exact writeZeros_outside m base _ i hOut
  . cases h

private theorem levelPoolInit_outside {m m' : Mem} {base cap : Nat} {lp : LevelPoolState}
    (h : levelPoolInit m base cap = .ok (m', lp)) (i : Nat)
    (hOut : i < base \/ base + 4 <= i) :
    m'[i]? = m[i]? := by
  unfold levelPoolInit at h; split at h
  . injection h with hp; injection hp with hm _; subst hm
    exact writeWords_outside m base i _ hOut
  . cases h

theorem initArenaKernelState_inv {arena : Mem} {cfg : CheckConfig} {st : ArenaKernelState}
    (hOk : initArenaKernelState arena cfg = .ok st) :
    KernelStateInv st /\ st.env = KEnv.empty /\ st.usedAxioms = [] := by
  unfold initArenaKernelState at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  rename_i _ _ hMin
  cases hI : internInit arena 64 16 128 64 with
  | error e => rw [hI] at hOk; cases hOk
  | ok p1 =>
    rw [hI] at hOk; dsimp only at hOk; cases p1 with | mk m1 intern =>
    have hInt := intern_init_inv_of_ok (Or.inl (by decide)) hI
    cases hL : levelPoolInit m1 192 16 with
    | error e => rw [hL] at hOk; cases hOk
    | ok p2 =>
      rw [hL] at hOk; dsimp only at hOk; cases p2 with | mk m2 levels =>
      have hLvl := level_pool_init_inv_of_ok hL
      cases hW : memoInit .whnf m2 512 4 with
      | error e => rw [hW] at hOk; cases hOk
      | ok p3 =>
        rw [hW] at hOk; dsimp only at hOk; cases p3 with | mk m3 wm =>
        have hSz3 := memoInit_size hW
        cases hD : memoInit .defEq m3 608 4 with
        | error e => rw [hD] at hOk; cases hOk
        | ok p4 =>
          rw [hD] at hOk; dsimp only at hOk; cases p4 with | mk m4 dm =>
          have hSz4 := memoInit_size hD
          cases hM : memoInit .infer m4 704 4 with
          | error e => rw [hM] at hOk; cases hOk
          | ok p5 =>
            rw [hM] at hOk; dsimp only at hOk; cases p5 with | mk m5 im =>
            have hIm := memoInit_frame (after := m5) hM rfl (fun _ _ => rfl)
            have hSz5 := memoInit_size hM
            injection hOk with hSt; subst hSt
            have hSz51 : m5.size = m1.size := by omega
            have hSz52 : m5.size = m2.size := by omega
            have hSz5a : m5.size = arena.size := by omega
            have hAgLt192 : forall i, i < 192 -> m5[i]? = m1[i]? := by
              intro i hi
              rw [memoInit_outside hM i (Or.inl (by omega)),
                  memoInit_outside hD i (Or.inl (by omega)),
                  memoInit_outside hW i (Or.inl (by omega)),
                  levelPoolInit_outside hL i (Or.inl (by omega))]
            have hAgLt256 : forall i, i < 256 -> m5[i]? = m2[i]? := by
              intro i hi
              rw [memoInit_outside hM i (Or.inl (by omega)),
                  memoInit_outside hD i (Or.inl (by omega)),
                  memoInit_outside hW i (Or.inl (by omega))]
            have hInt5 : InternInv m5 intern := by
              have hN : intern.nodesBase = 64 /\ intern.nodesCap = 16 /\
                  intern.bytesBase = 128 /\ intern.bytesCap = 64 := by
                unfold internInit at hI; split at hI
                . injection hI with hp; injection hp with _ hp2; subst hp2; exact ⟨rfl, rfl, rfl, rfl⟩
                . cases hI
              exact intern_inv_agree hInt.1 hSz51
                (fun i hi => hAgLt192 i (by unfold nameNodeWords at hi; omega))
                (fun i _ hi => hAgLt192 i (by omega))
            have hLvl5 : LevelPoolInv m5 levels := by
              have hP : levels.nodesBase = 192 /\ levels.nodesCap = 16 := by
                unfold levelPoolInit at hL; split at hL
                . injection hL with hp; injection hp with _ hlp; subst hlp; exact ⟨rfl, rfl⟩
                . cases hL
              exact level_inv_agree hLvl.1 hSz52
                (fun i _ hi => hAgLt256 i (by unfold lvlNodeWords at hi; omega))
            have hWm5 := memoInit_frame (after := m5) hW (by omega) (by
              intro i hi
              change i < 608 at hi
              rw [memoInit_outside hM i (Or.inl (by omega)), memoInit_outside hD i (Or.inl hi)])
            have hDm5 := memoInit_frame (after := m5) hD (by omega) (by
              intro i hi
              exact memoInit_outside hM i (Or.inl hi))
            have hMinA : minArenaWords <= arena.size := by omega
            refine .intro {
              bumpInv := bump_init_inv m5 arena.size (by omega)
              stackInv := stack_init_inv m5 0 64 (by unfold minArenaWords at hMinA; omega)
              internInv := hInt5
              levelInv := hLvl5
              exprInv := expr_pool_init_inv m5 256 16 (by unfold exprNodeWords minArenaWords at *; omega)
              envTblInv := env_init_inv m5 352 16 (by unfold envStride minArenaWords at *; omega)
              whnfMemoInv := hWm5.1, whnfMemoSnd := hWm5.2
              defEqMemoInv := hDm5.1, defEqMemoSnd := hDm5.2
              inferMemoInv := hIm.1, inferMemoSnd := hIm.2
              envWF := env_wf_nil
              declTableSnd := declTable_empty_sound
              whnfCacheSnd := fun i _ => by
                have hNone : whnfCacheEmpty.getD i none = none := by
                  simp [whnfCacheEmpty, Array.getD]
                rw [hNone]; trivial
              defEqCacheSnd := fun i _ => by
                have hNone : defEqCacheEmpty.getD i none = none := by
                  simp [defEqCacheEmpty, Array.getD]
                rw [hNone]; trivial
              inferCacheSnd := fun i _ mem => by
                simp [inferCacheEmpty, Array.getD] at mem
              natPrimOk := fun h => by cases h
              axiomsTracked := fun _ (.intro _ (.intro _ h)) => by simp [KEnv.empty, KEnv.lookup] at h
            } ⟨rfl, rfl⟩

/-! ### State Update Helpers Preserving `KernelStateInv` -/

def stLookup (st : ArenaKernelState) (n : KName) : Option KDecl :=
  declTableLookup st.declTable n

theorem stLookup_eq {st : ArenaKernelState} (hInv : KernelStateInv st) (n : KName) :
    stLookup st n = st.env.lookup n :=
  hInv.declTableSnd.2 n

def stLookupUnfoldable (st : ArenaKernelState) (n : KName) : Option (Prod (List KName) (Prod KExpr KHint)) :=
  match stLookup st n with
  | some (.defDecl _ lp _ val h) => some (lp, val, h)
  | some (.thmDecl _ lp _ val) => some (lp, val, .regular 0)
  | _ => none

theorem stLookupUnfoldable_sound {st : ArenaKernelState} (hInv : KernelStateInv st)
    {n : KName} {lp : List KName} {val : KExpr} {h : KHint}
    (hOk : stLookupUnfoldable st n = some (lp, val, h)) :
    st.env.lookupUnfoldable n = some (lp, val) := by
  unfold stLookupUnfoldable at hOk
  rw [stLookup_eq hInv n] at hOk
  unfold KEnv.lookupUnfoldable
  cases hl : st.env.lookup n with
  | none => rw [hl] at hOk; cases hOk
  | some d =>
    rw [hl] at hOk
    cases d <;> simp only at hOk <;> try cases hOk
    . rfl
    . rfl

def stAddSingleDecl (st : ArenaKernelState) (d : KDecl) (axName : Option KName := none) :
    ArenaKernelState :=
  { st with
    env := { st.env with decls := d :: st.env.decls }
    declTable := declTableInsert st.declTable d
    usedAxioms := match axName with | some ax => ax :: st.usedAxioms | none => st.usedAxioms }

theorem env_extends_cons_fresh {E : KEnv} {d : KDecl} (hFresh : E.lookup d.name = none) :
    EnvExtends E { E with decls := d :: E.decls } := by
  refine .intro (fun n d0 hL => ?_) (.intro (fun _ h => h) (.intro (fun _ h => h) (.intro (fun _ h => h) (fun h => h))))
  unfold KEnv.lookup at hFresh hL |-; simp only [List.find?_cons]
  have hNe : Ne d.name n := by intro h; subst h; rw [hFresh] at hL; cases hL
  rw [beq_false_of_ne hNe]; exact hL

theorem stAddSingleDecl_inv {st : ArenaKernelState} {d : KDecl} {axName : Option KName}
    (hInv : KernelStateInv st) (hFresh : st.env.lookup d.name = none)
    (hWF' : EnvWF { st.env with decls := d :: st.env.decls })
    (hAxTr : forall ax, IsAxiomIn { st.env with decls := d :: st.env.decls } ax ->
      Membership.mem (match axName with | some a => a :: st.usedAxioms | none => st.usedAxioms) ax) :
    KernelStateInv (stAddSingleDecl st d axName) /\
    EnvExtends st.env (stAddSingleDecl st d axName).env := by
  have hExt := env_extends_cons_fresh hFresh
  refine .intro {
    bumpInv := hInv.bumpInv, stackInv := hInv.stackInv, internInv := hInv.internInv
    levelInv := hInv.levelInv, exprInv := hInv.exprInv, envTblInv := hInv.envTblInv
    whnfMemoInv := hInv.whnfMemoInv, whnfMemoSnd := hInv.whnfMemoSnd
    defEqMemoInv := hInv.defEqMemoInv, defEqMemoSnd := hInv.defEqMemoSnd
    inferMemoInv := hInv.inferMemoInv, inferMemoSnd := hInv.inferMemoSnd
    envWF := hWF'
    declTableSnd := declTable_insert_sound hInv.declTableSnd
    whnfCacheSnd := whnfCache_mono hExt hInv.whnfCacheSnd
    defEqCacheSnd := defEqCache_mono hExt hInv.defEqCacheSnd
    inferCacheSnd := inferCache_mono hExt hInv.inferCacheSnd
    natPrimOk := fun h => isAxiomIn_mono hExt (hInv.natPrimOk h)
    axiomsTracked := hAxTr
  } hExt

/-- Insert internal `natPrimAxiomName` axiom lazily when kernel `Nat` binop/str reduction fires. -/
def ensureNatPrimAxiom (st : ArenaKernelState) : ArenaKernelState :=
  if st.usedNatPrim then st
  else match stLookup st natPrimAxiomName with
  | some _ => st
  | none =>
    let d := KDecl.axiomDecl natPrimAxiomName [] (.sort .zero)
    { st with
      env := { st.env with decls := d :: st.env.decls }
      declTable := declTableInsert st.declTable d
      usedNatPrim := true
      usedAxioms := natPrimAxiomName :: st.usedAxioms }

theorem ensureNatPrimAxiom_inv {st : ArenaKernelState} (hInv : KernelStateInv st)
    (hCanAdd : st.usedNatPrim = false -> st.env.lookup natPrimAxiomName = none) :
    KernelStateInv (ensureNatPrimAxiom st) /\
    EnvExtends st.env (ensureNatPrimAxiom st).env /\
    IsAxiomIn (ensureNatPrimAxiom st).env natPrimAxiomName := by
  unfold ensureNatPrimAxiom
  cases hU : st.usedNatPrim with
  | true => exact .intro hInv (.intro (env_extends_refl _) (hInv.natPrimOk hU))
  | false =>
    have hFresh := hCanAdd hU
    rw [stLookup_eq hInv natPrimAxiomName, hFresh]
    have hStd : StdAxiomHasValidType st.env natPrimAxiomName [] (.sort .zero) :=
      .intro (fun h => absurd h (by decide))
        (.intro (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    have hWF' : EnvWF { st.env with decls := .axiomDecl natPrimAxiomName [] (.sort .zero) :: st.env.decls } :=
      env_wf_cons_axiom hInv.envWF hFresh List.nodup_nil rfl WellTyped.sort hStd
    have hExt := env_extends_cons_fresh (d := .axiomDecl natPrimAxiomName [] (.sort .zero)) hFresh
    have hAx : IsAxiomIn { st.env with decls := .axiomDecl natPrimAxiomName [] (.sort .zero) :: st.env.decls }
        natPrimAxiomName := .intro [] (.intro (.sort .zero) (by simp [KEnv.lookup, KDecl.name]))
    refine .intro {
      bumpInv := hInv.bumpInv, stackInv := hInv.stackInv, internInv := hInv.internInv
      levelInv := hInv.levelInv, exprInv := hInv.exprInv, envTblInv := hInv.envTblInv
      whnfMemoInv := hInv.whnfMemoInv, whnfMemoSnd := hInv.whnfMemoSnd
      defEqMemoInv := hInv.defEqMemoInv, defEqMemoSnd := hInv.defEqMemoSnd
      inferMemoInv := hInv.inferMemoInv, inferMemoSnd := hInv.inferMemoSnd
      envWF := hWF'
      declTableSnd := declTable_insert_sound hInv.declTableSnd
      whnfCacheSnd := whnfCache_mono hExt hInv.whnfCacheSnd
      defEqCacheSnd := defEqCache_mono hExt hInv.defEqCacheSnd
      inferCacheSnd := inferCache_mono hExt hInv.inferCacheSnd
      natPrimOk := fun _ => hAx
      axiomsTracked := fun ax (.intro lp (.intro ty hL)) => by
        simp only [Bool.false_eq_true, reduceIte] at hL |-
        unfold KEnv.lookup at hL; dsimp only at hL
        rw [List.find?_cons] at hL; dsimp only [KDecl.name] at hL
        cases he : (natPrimAxiomName == ax) with
        | true => have heq := beq_iff_eq.mp he; subst heq; exact List.Mem.head _
        | false =>
          rw [he] at hL; dsimp only at hL
          exact List.Mem.tail _ (hInv.axiomsTracked ax (.intro lp (.intro ty hL)))
    } (.intro hExt hAx)

/-! ### IR to Calculus Conversion (`raw*ToK*`) and O(N) Bottom-Up Tables -/

def rawNameToKName (raw : RawEnv) (idx : UInt32) : KName :=
  resolveName raw raw.names.size idx

def rawLevelToKLevel (raw : RawEnv) (idx : UInt32) : KLevel :=
  resolveLevel raw raw.levels.size idx

def rawExprToKExpr (raw : RawEnv) (idx : UInt32) : KExpr :=
  resolveExpr raw raw.exprs.size idx

def rawDeclToKDecl (raw : RawEnv) : RawDecl -> Option KDecl
  | .axiomDecl n ls ll ty false =>
    let p := resolveNamedParams raw n ls ll
    some (.axiomDecl p.1 p.2 (rawExprToKExpr raw ty))
  | .defDecl n ls ll ty val h .safe =>
    let p := resolveNamedParams raw n ls ll
    some (.defDecl p.1 p.2 (rawExprToKExpr raw ty) (rawExprToKExpr raw val) (convRedHints h))
  | .thmDecl n ls ll ty val =>
    let p := resolveNamedParams raw n ls ll
    some (.thmDecl p.1 p.2 (rawExprToKExpr raw ty) (rawExprToKExpr raw val))
  | .opaqueDecl n ls ll ty val false =>
    let p := resolveNamedParams raw n ls ll
    some (.opaqueDecl p.1 p.2 (rawExprToKExpr raw ty) (rawExprToKExpr raw val))
  | _ => none

def resolveNameStep (raw : RawEnv) (acc : Array KName) (idx : Nat) : KName :=
  match raw.names.getD idx .anon with
  | .anon => .anon
  | .str p seg => .str (acc.getD p.toNat .anon) seg
  | .num p v => .num (acc.getD p.toNat .anon) v.toNat

def resolveAllNamesLoop (raw : RawEnv) : Nat -> Nat -> Array KName -> Array KName
  | 0, _, acc => acc
  | rem + 1, idx, acc => resolveAllNamesLoop raw rem (idx + 1) (acc.push (resolveNameStep raw acc idx))

def resolveAllNames (raw : RawEnv) : Array KName :=
  resolveAllNamesLoop raw raw.names.size 0 #[]

def resolveLevelStep (raw : RawEnv) (knames : Array KName) (acc : Array KLevel) (idx : Nat) : KLevel :=
  match raw.levels.getD idx .zero with
  | .zero => .zero
  | .succ a => .succ (acc.getD a.toNat .zero)
  | .max a b => .max (acc.getD a.toNat .zero) (acc.getD b.toNat .zero)
  | .imax a b => .imax (acc.getD a.toNat .zero) (acc.getD b.toNat .zero)
  | .param n => .param (knames.getD n.toNat .anon)

def resolveAllLevelsLoop (raw : RawEnv) (knames : Array KName) :
    Nat -> Nat -> Array KLevel -> Array KLevel
  | 0, _, acc => acc
  | rem + 1, idx, acc =>
    resolveAllLevelsLoop raw knames rem (idx + 1) (acc.push (resolveLevelStep raw knames acc idx))

def resolveAllLevels (raw : RawEnv) (knames : Array KName) : Array KLevel :=
  resolveAllLevelsLoop raw knames raw.levels.size 0 #[]

def resolveExprStep (raw : RawEnv) (knames : Array KName) (klevels : Array KLevel)
    (acc : Array KExpr) (idx : Nat) : KExpr :=
  match raw.exprs.getD idx (.bvar 0) with
  | .bvar k => .bvar k.toNat
  | .sort u => .sort (klevels.getD u.toNat .zero)
  | .const n ls ll =>
    .const (knames.getD n.toNat .anon)
      ((raw.getLevelList ls ll).map (fun l => klevels.getD l.toNat .zero))
  | .app f a => .app (acc.getD f.toNat (.bvar 0)) (acc.getD a.toNat (.bvar 0))
  | .lam n bi ty b =>
    .lam (knames.getD n.toNat .anon) (convBinderInfo bi) (acc.getD ty.toNat (.bvar 0)) (acc.getD b.toNat (.bvar 0))
  | .forallE n bi ty b =>
    .forallE (knames.getD n.toNat .anon) (convBinderInfo bi) (acc.getD ty.toNat (.bvar 0)) (acc.getD b.toNat (.bvar 0))
  | .letE n nd ty v b =>
    .letE (knames.getD n.toNat .anon) nd (acc.getD ty.toNat (.bvar 0))
      (acc.getD v.toNat (.bvar 0)) (acc.getD b.toNat (.bvar 0))
  | .litNat d => .litNat (parseDecimalNat d)
  | .litStr s => .litStr s
  | .proj tn i s => .proj (knames.getD tn.toNat .anon) i.toNat (acc.getD s.toNat (.bvar 0))

def resolveAllExprsLoop (raw : RawEnv) (knames : Array KName) (klevels : Array KLevel) :
    Nat -> Nat -> Array KExpr -> Array KExpr
  | 0, _, acc => acc
  | rem + 1, idx, acc =>
    resolveAllExprsLoop raw knames klevels rem (idx + 1)
      (acc.push (resolveExprStep raw knames klevels acc idx))

def resolveAllExprs (raw : RawEnv) (knames : Array KName) (klevels : Array KLevel) : Array KExpr :=
  resolveAllExprsLoop raw knames klevels raw.exprs.size 0 #[]

private theorem resolveName_fuel_indep (raw : RawEnv) (hWF : RawNamesWF raw.names) :
    forall fuel1 fuel2 (idx : UInt32), idx.toNat < raw.names.size ->
      idx.toNat < fuel1 -> idx.toNat < fuel2 ->
      resolveName raw fuel1 idx = resolveName raw fuel2 idx
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, idx, hLt, h1, h2 => by
    unfold resolveName
    by_cases hz : idx.toNat = 0
    . rw [hz, hWF.2.1]
    . have hStep := hWF.2.2 idx.toNat (by omega) hLt
      cases hG : raw.names.getD idx.toNat .anon with
      | anon => rw [hG] at hStep
      | str p seg =>
        rw [hG] at hStep; dsimp only
        congr 1; exact resolveName_fuel_indep raw hWF f1 f2 p (by omega) (by omega) (by omega)
      | num p v =>
        rw [hG] at hStep; dsimp only
        congr 1; exact resolveName_fuel_indep raw hWF f1 f2 p (by omega) (by omega) (by omega)

private theorem resolveAllNamesLoop_inv (raw : RawEnv) (hWF : RawEnvWF raw) :
    forall rem idx acc, acc.size = idx -> idx + rem <= raw.names.size ->
      (forall j, j < idx -> acc.getD j .anon = resolveName raw raw.names.size (UInt32.ofNat j)) ->
      let out := resolveAllNamesLoop raw rem idx acc
      out.size = idx + rem /\
      forall j, j < idx + rem -> out.getD j .anon = resolveName raw raw.names.size (UInt32.ofNat j)
  | 0, idx, acc, hSz, _, hPre => .intro (by simp [resolveAllNamesLoop, hSz]) hPre
  | rem + 1, idx, acc, hSz, hBd, hPre => by
    unfold resolveAllNamesLoop
    have hStep : resolveNameStep raw acc idx = resolveName raw raw.names.size (UInt32.ofNat idx) := by
      have hIdxLt : idx < raw.names.size := by omega
      have hU : (UInt32.ofNat idx).toNat = idx := by
        apply UInt32.toNat_ofNat_of_lt; have := UInt32.toNat_lt_size raw.header.nNames; have := hWF.namesSize; omega
      rw [resolveName_fuel_indep raw hWF.namesWF raw.names.size (idx + 1) (UInt32.ofNat idx) (by omega) (by omega) (by omega)]
      unfold resolveNameStep resolveName; rw [hU]
      by_cases hz : idx = 0
      . subst hz; rw [hWF.namesWF.2.1]
      . have hP := hWF.namesWF.2.2 idx (by omega) hIdxLt
        cases hG : raw.names.getD idx .anon with
        | anon => rw [hG] at hP
        | str p seg =>
          rw [hG] at hP; dsimp only; congr 1
          rw [hPre p.toNat hP, UInt32.ofNat_toNat]
          exact resolveName_fuel_indep raw hWF.namesWF raw.names.size idx p (by omega) (by omega) hP
        | num p v =>
          rw [hG] at hP; dsimp only; congr 1
          rw [hPre p.toNat hP, UInt32.ofNat_toNat]
          exact resolveName_fuel_indep raw hWF.namesWF raw.names.size idx p (by omega) (by omega) hP
    have hNext := resolveAllNamesLoop_inv raw hWF rem (idx + 1) (acc.push (resolveNameStep raw acc idx))
      (by simp [hSz]) (by omega) (fun j hj => by
        by_cases hji : j < idx
        . rw [array_getD_push_lt acc _ _ j (by omega)]; exact hPre j hji
        . have hje : j = idx := by omega
          subst hje; rw [<- hSz, array_getD_push_eq, hSz]; exact hStep)
    exact .intro (by rw [hNext.1]; omega) (fun j hj => hNext.2 j (by omega))

theorem resolveAllNames_eq (raw : RawEnv) (hWF : RawEnvWF raw) (i : UInt32)
    (hi : i.toNat < raw.names.size) :
    (resolveAllNames raw).getD i.toNat .anon = resolveName raw raw.names.size i := by
  have h := resolveAllNamesLoop_inv raw hWF raw.names.size 0 #[] rfl (by omega) (fun _ hj => by omega)
  have hAt := h.2 i.toNat (by omega)
  rw [UInt32.ofNat_toNat] at hAt; exact hAt

private theorem resolveLevel_fuel_indep (raw : RawEnv) (hWF : RawLevelsWF raw.levels raw.names.size) :
    forall fuel1 fuel2 (idx : UInt32), idx.toNat < raw.levels.size ->
      idx.toNat < fuel1 -> idx.toNat < fuel2 ->
      resolveLevel raw fuel1 idx = resolveLevel raw fuel2 idx
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, idx, hLt, h1, h2 => by
    unfold resolveLevel
    by_cases hz : idx.toNat = 0
    . rw [hz, hWF.2.1]
    . have hStep := hWF.2.2 idx.toNat (by omega) hLt
      cases hG : raw.levels.getD idx.toNat .zero with
      | zero => rw [hG] at hStep
      | succ a =>
        rw [hG] at hStep; dsimp only; congr 1
        exact resolveLevel_fuel_indep raw hWF f1 f2 a (by omega) (by omega) (by omega)
      | max a b =>
        rw [hG] at hStep; dsimp only; congr 1
        . exact resolveLevel_fuel_indep raw hWF f1 f2 a (by omega) (by omega) (by omega)
        . exact resolveLevel_fuel_indep raw hWF f1 f2 b (by omega) (by omega) (by omega)
      | imax a b =>
        rw [hG] at hStep; dsimp only; congr 1
        . exact resolveLevel_fuel_indep raw hWF f1 f2 a (by omega) (by omega) (by omega)
        . exact resolveLevel_fuel_indep raw hWF f1 f2 b (by omega) (by omega) (by omega)
      | param _ => rfl

private theorem resolveAllLevelsLoop_inv (raw : RawEnv) (hWF : RawEnvWF raw) :
    forall rem idx acc, acc.size = idx -> idx + rem <= raw.levels.size ->
      (forall j, j < idx -> acc.getD j .zero = resolveLevel raw raw.levels.size (UInt32.ofNat j)) ->
      let out := resolveAllLevelsLoop raw (resolveAllNames raw) rem idx acc
      out.size = idx + rem /\
      forall j, j < idx + rem -> out.getD j .zero = resolveLevel raw raw.levels.size (UInt32.ofNat j)
  | 0, idx, acc, hSz, _, hPre => .intro (by simp [resolveAllLevelsLoop, hSz]) hPre
  | rem + 1, idx, acc, hSz, hBd, hPre => by
    unfold resolveAllLevelsLoop
    have hStep : resolveLevelStep raw (resolveAllNames raw) acc idx =
        resolveLevel raw raw.levels.size (UInt32.ofNat idx) := by
      have hIdxLt : idx < raw.levels.size := by omega
      have hU : (UInt32.ofNat idx).toNat = idx := by
        apply UInt32.toNat_ofNat_of_lt; have := UInt32.toNat_lt_size raw.header.nLevels; have := hWF.levelsSize; omega
      rw [resolveLevel_fuel_indep raw hWF.levelsWF raw.levels.size (idx + 1) (UInt32.ofNat idx)
        (by omega) (by omega) (by omega)]
      unfold resolveLevelStep resolveLevel; rw [hU]
      by_cases hz : idx = 0
      . subst hz; rw [hWF.levelsWF.2.1]
      . have hP := hWF.levelsWF.2.2 idx (by omega) hIdxLt
        cases hG : raw.levels.getD idx .zero with
        | zero => rw [hG] at hP
        | succ a =>
          rw [hG] at hP; dsimp only; congr 1; rw [hPre a.toNat hP, UInt32.ofNat_toNat]
          exact resolveLevel_fuel_indep raw hWF.levelsWF raw.levels.size idx a (by omega) (by omega) hP
        | max a b =>
          rw [hG] at hP; dsimp only; congr 1
          . rw [hPre a.toNat hP.1, UInt32.ofNat_toNat]
            exact resolveLevel_fuel_indep raw hWF.levelsWF raw.levels.size idx a (by omega) (by omega) hP.1
          . rw [hPre b.toNat hP.2, UInt32.ofNat_toNat]
            exact resolveLevel_fuel_indep raw hWF.levelsWF raw.levels.size idx b (by omega) (by omega) hP.2
        | imax a b =>
          rw [hG] at hP; dsimp only; congr 1
          . rw [hPre a.toNat hP.1, UInt32.ofNat_toNat]
            exact resolveLevel_fuel_indep raw hWF.levelsWF raw.levels.size idx a (by omega) (by omega) hP.1
          . rw [hPre b.toNat hP.2, UInt32.ofNat_toNat]
            exact resolveLevel_fuel_indep raw hWF.levelsWF raw.levels.size idx b (by omega) (by omega) hP.2
        | param n =>
          rw [hG] at hP; dsimp only; congr 1; exact resolveAllNames_eq raw hWF n hP.2
    have hNext := resolveAllLevelsLoop_inv raw hWF rem (idx + 1)
      (acc.push (resolveLevelStep raw (resolveAllNames raw) acc idx))
      (by simp [hSz]) (by omega) (fun j hj => by
        by_cases hji : j < idx
        . rw [array_getD_push_lt acc _ _ j (by omega)]; exact hPre j hji
        . have hje : j = idx := by omega
          subst hje; rw [<- hSz, array_getD_push_eq, hSz]; exact hStep)
    exact .intro (by rw [hNext.1]; omega) (fun j hj => hNext.2 j (by omega))

theorem resolveAllLevels_eq (raw : RawEnv) (hWF : RawEnvWF raw) (i : UInt32)
    (hi : i.toNat < raw.levels.size) :
    (resolveAllLevels raw (resolveAllNames raw)).getD i.toNat .zero =
      resolveLevel raw raw.levels.size i := by
  have h := resolveAllLevelsLoop_inv raw hWF raw.levels.size 0 #[] rfl (by omega) (fun _ hj => by omega)
  have hAt := h.2 i.toNat (by omega)
  rw [UInt32.ofNat_toNat] at hAt; exact hAt

private theorem resolveExpr_fuel_indep (raw : RawEnv) (hWF : RawEnvWF raw) :
    forall fuel1 fuel2 (idx : UInt32), idx.toNat < raw.exprs.size ->
      idx.toNat < fuel1 -> idx.toNat < fuel2 ->
      resolveExpr raw fuel1 idx = resolveExpr raw fuel2 idx
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, idx, hLt, h1, h2 => by
    unfold resolveExpr
    have hStep := hWF.exprsWF idx.toNat hLt
    cases hG : raw.exprs.getD idx.toNat (.bvar 0) with
    | bvar _ | sort _ | const _ _ _ | litNat _ | litStr _ => rfl
    | app f a =>
      rw [hG] at hStep; dsimp only; congr 1
      . exact resolveExpr_fuel_indep raw hWF f1 f2 f (by omega) (by omega) (by omega)
      . exact resolveExpr_fuel_indep raw hWF f1 f2 a (by omega) (by omega) (by omega)
    | lam _ _ ty b | forallE _ _ ty b =>
      rw [hG] at hStep; dsimp only; congr 1
      . exact resolveExpr_fuel_indep raw hWF f1 f2 ty (by omega) (by omega) (by omega)
      . exact resolveExpr_fuel_indep raw hWF f1 f2 b (by omega) (by omega) (by omega)
    | letE _ _ ty v b =>
      rw [hG] at hStep; dsimp only; congr 1
      . exact resolveExpr_fuel_indep raw hWF f1 f2 ty (by omega) (by omega) (by omega)
      . exact resolveExpr_fuel_indep raw hWF f1 f2 v (by omega) (by omega) (by omega)
      . exact resolveExpr_fuel_indep raw hWF f1 f2 b (by omega) (by omega) (by omega)
    | proj _ _ s =>
      rw [hG] at hStep; dsimp only; congr 1
      exact resolveExpr_fuel_indep raw hWF f1 f2 s (by omega) (by omega) (by omega)

private theorem resolveAllExprsLoop_inv (raw : RawEnv) (hWF : RawEnvWF raw) :
    forall rem idx acc, acc.size = idx -> idx + rem <= raw.exprs.size ->
      (forall j, j < idx -> acc.getD j (.bvar 0) = resolveExpr raw raw.exprs.size (UInt32.ofNat j)) ->
      let out := resolveAllExprsLoop raw (resolveAllNames raw)
        (resolveAllLevels raw (resolveAllNames raw)) rem idx acc
      out.size = idx + rem /\
      forall j, j < idx + rem -> out.getD j (.bvar 0) = resolveExpr raw raw.exprs.size (UInt32.ofNat j)
  | 0, idx, acc, hSz, _, hPre => .intro (by simp [resolveAllExprsLoop, hSz]) hPre
  | rem + 1, idx, acc, hSz, hBd, hPre => by
    unfold resolveAllExprsLoop
    let kn := resolveAllNames raw
    let kl := resolveAllLevels raw kn
    have hStep : resolveExprStep raw kn kl acc idx =
        resolveExpr raw raw.exprs.size (UInt32.ofNat idx) := by
      have hIdxLt : idx < raw.exprs.size := by omega
      have hU : (UInt32.ofNat idx).toNat = idx := by
        apply UInt32.toNat_ofNat_of_lt; have := UInt32.toNat_lt_size raw.header.nExprs; have := hWF.exprsSize; omega
      rw [resolveExpr_fuel_indep raw hWF raw.exprs.size (idx + 1) (UInt32.ofNat idx)
        (by omega) (by omega) (by omega)]
      unfold resolveExprStep resolveExpr; rw [hU]
      have hP := hWF.exprsWF idx hIdxLt
      have hSub : forall c : UInt32, c.toNat < idx ->
          acc.getD c.toNat (.bvar 0) = resolveExpr raw idx c := by
        intro c hc; rw [hPre c.toNat hc, UInt32.ofNat_toNat]
        exact resolveExpr_fuel_indep raw hWF raw.exprs.size idx c (by omega) (by omega) hc
      cases hG : raw.exprs.getD idx (.bvar 0) with
      | bvar _ | litNat _ | litStr _ => rfl
      | sort u => rw [hG] at hP; dsimp only; congr 1; exact resolveAllLevels_eq raw hWF u hP
      | const n ls ll =>
        rw [hG] at hP; dsimp only; congr 1
        . exact resolveAllNames_eq raw hWF n hP.2.1
        . apply List.map_congr_left; intro l hl
          unfold RawEnv.getLevelList at hl; simp only [List.mem_map, List.mem_range] at hl
          have (.intro k (.intro hk hEq)) := hl; subst hEq
          exact resolveAllLevels_eq raw hWF _ (hWF.levelListsWF (ls.toNat + k) (by omega))
      | app f a => rw [hG] at hP; dsimp only; congr 1; exact hSub f hP.1; exact hSub a hP.2
      | lam n _ ty b | forallE n _ ty b =>
        rw [hG] at hP; dsimp only; congr 1
        . exact resolveAllNames_eq raw hWF n hP.1
        . exact hSub ty hP.2.1
        . exact hSub b hP.2.2
      | letE n _ ty v b =>
        rw [hG] at hP; dsimp only; congr 1
        . exact resolveAllNames_eq raw hWF n hP.1
        . exact hSub ty hP.2.1
        . exact hSub v hP.2.2.1
        . exact hSub b hP.2.2.2
      | proj tn _ s =>
        rw [hG] at hP; dsimp only; congr 1
        . exact resolveAllNames_eq raw hWF tn hP.2.1
        . exact hSub s hP.2.2
    have hNext := resolveAllExprsLoop_inv raw hWF rem (idx + 1)
      (acc.push (resolveExprStep raw kn kl acc idx))
      (by simp [hSz]) (by omega) (fun j hj => by
        by_cases hji : j < idx
        . rw [array_getD_push_lt acc _ _ j (by omega)]; exact hPre j hji
        . have hje : j = idx := by omega
          subst hje; rw [<- hSz, array_getD_push_eq, hSz]; exact hStep)
    exact .intro (by rw [hNext.1]; omega) (fun j hj => hNext.2 j (by omega))

theorem resolveAllExprs_eq (raw : RawEnv) (hWF : RawEnvWF raw) (i : UInt32)
    (hi : i.toNat < raw.exprs.size) :
    (resolveAllExprs raw (resolveAllNames raw) (resolveAllLevels raw (resolveAllNames raw))).getD i.toNat (.bvar 0) =
      resolveExpr raw raw.exprs.size i := by
  have h := resolveAllExprsLoop_inv raw hWF raw.exprs.size 0 #[] rfl (by omega) (fun _ hj => by omega)
  have hAt := h.2 i.toNat (by omega)
  rw [UInt32.ofNat_toNat] at hAt; exact hAt

end LambKernel.Kernel
