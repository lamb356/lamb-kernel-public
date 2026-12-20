import LambKernel.Arena.WordMem

/-!
Primitive 4: `HashConsLevel` over flat `Array UInt32`.
Hash-consed universe level DAG (`Zero = 0`, `Succ`, `Max`, `IMax`, `Param`)
with algebraic normalization (`mkMax`, `mkIMax`), exact valuation semantics,
and sound inequality/equivalence checking (`levelIsGeq`, `levelIsEquiv`).
-/

namespace LambKernel.Arena

/-- Abstract universe level AST (with canonical `Nat` parameter name IDs). -/
inductive ALevel where
  | zero
  | succ (a : ALevel)
  | max (a b : ALevel)
  | imax (a b : ALevel)
  | param (nameId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Exact Lean universe `imax` semantics: `imax a 0 = 0`, else `max a b`. -/
def evalIMax (a b : Nat) : Nat :=
  if b = 0 then 0 else Nat.max a b

/-- Evaluate an `ALevel` under parameter assignment `v : Nat -> Nat`. -/
def evalLevel (v : Nat -> Nat) : ALevel -> Nat
  | .zero => 0
  | .succ a => evalLevel v a + 1
  | .max a b => Nat.max (evalLevel v a) (evalLevel v b)
  | .imax a b => evalIMax (evalLevel v a) (evalLevel v b)
  | .param n => v n

/-- Flat node stride: 4 words `[tag, a, b, meta]`. -/
def lvlNodeWords : Nat := 4

def lvlTagZero : UInt32 := 0
def lvlTagSucc : UInt32 := 1
def lvlTagMax : UInt32 := 2
def lvlTagIMax : UInt32 := 3
def lvlTagParam : UInt32 := 4
def lvlU32Base : Nat := 4294967296

/-- Flat-arena state for `HashConsLevel`. -/
structure LevelPoolState where
  nodesBase : Nat
  nodesCap : Nat
  count : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Word offset of level node `id`. -/
def lvlOff (lp : LevelPoolState) (id : Nat) : Nat :=
  lp.nodesBase + lvlNodeWords * id

/-- Read the `(tag, a, b)` triple of level node `id`. -/
def readLvlTriple (m : Mem) (lp : LevelPoolState) (id : Nat) :
    Prod UInt32 (Prod Nat Nat) :=
  let off := lvlOff lp id
  (readWord m off, (readWord m (off + 1)).toNat, (readWord m (off + 2)).toNat)

/-- Fuel-bounded denotation of a level handle into `ALevel`. -/
def denoteLevelFuel (m : Mem) (lp : LevelPoolState) : Nat -> Nat -> ALevel
  | 0, _ => .zero
  | fuel + 1, id =>
    if id < lp.count then
      let (tag, a, b) := readLvlTriple m lp id
      if tag == lvlTagZero then .zero
      else if tag == lvlTagSucc then .succ (denoteLevelFuel m lp fuel a)
      else if tag == lvlTagMax then
        .max (denoteLevelFuel m lp fuel a) (denoteLevelFuel m lp fuel b)
      else if tag == lvlTagIMax then
        .imax (denoteLevelFuel m lp fuel a) (denoteLevelFuel m lp fuel b)
      else if tag == lvlTagParam then .param a
      else .zero
    else .zero

/-- Total denotation of a level handle into `ALevel`. -/
def denoteLevel (m : Mem) (lp : LevelPoolState) (id : Nat) : ALevel :=
  denoteLevelFuel m lp (id + 1) id

/-- Initialize a `LevelPoolState` with node `0 = zero`. -/
def levelPoolInit (m : Mem) (base cap : Nat) :
    Except ErrorKind (Prod Mem LevelPoolState) :=
  if 1 <= cap /\ base + lvlNodeWords * cap <= m.size then
    let m' := writeWords m base [lvlTagZero, 0, 0, 0]
    .ok (m', { nodesBase := base, nodesCap := cap, count := 1 })
  else .error .arenaOom

/-- Canonical `zero` level handle (always `0`). -/
def mkZero : Nat := 0

/-- Search `0..k` for an existing level node with exact `(tag, a, b)`. -/
def findLvlAux (m : Mem) (lp : LevelPoolState) (tag : UInt32) (a b : Nat) :
    Nat -> Option Nat
  | 0 => none
  | k + 1 =>
    let (t, a', b') := readLvlTriple m lp k
    if t == tag && a' == a && b' == b then some k
    else findLvlAux m lp tag a b k

/-- Low-level hash-cons insertion of a raw `(tag, a, b)` node. -/
def internLvlNode (m : Mem) (lp : LevelPoolState) (tag : UInt32) (a b : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem LevelPoolState)) :=
  match findLvlAux m lp tag a b lp.count with
  | some id => .ok (id, m, lp)
  | none =>
    if lp.count < lp.nodesCap /\ a < lvlU32Base /\ b < lvlU32Base then
      let ws := [tag, UInt32.ofNat a, UInt32.ofNat b, 0]
      let m' := writeWords m (lvlOff lp lp.count) ws
      .ok (lp.count, m', { lp with count := lp.count + 1 })
    else .error .arenaOom

/-- Construct or deduplicate `Level.param nameId`. -/
def mkParam (m : Mem) (lp : LevelPoolState) (nameId : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem LevelPoolState)) :=
  internLvlNode m lp lvlTagParam nameId 0

/-- Construct or deduplicate `Level.succ a`. -/
def mkSucc (m : Mem) (lp : LevelPoolState) (a : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem LevelPoolState)) :=
  if a < lp.count then internLvlNode m lp lvlTagSucc a 0
  else .error .malformedIr

/-- Construct normalized `Level.max a b` (`max 0 b = b`, `max a 0 = a`, `max a a = a`). -/
def mkMax (m : Mem) (lp : LevelPoolState) (a b : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem LevelPoolState)) :=
  if a < lp.count /\ b < lp.count then
    if a == 0 then .ok (b, m, lp)
    else if b == 0 then .ok (a, m, lp)
    else if a == b then .ok (a, m, lp)
    else internLvlNode m lp lvlTagMax a b
  else .error .malformedIr

/-- Check if a level node is guaranteed strictly positive (`>= 1` under all valuations). -/
def lvlIsNotZeroFuel (m : Mem) (lp : LevelPoolState) : Nat -> Nat -> Bool
  | 0, _ => false
  | fuel + 1, id =>
    if id < lp.count then
      let (tag, a, b) := readLvlTriple m lp id
      if tag == lvlTagSucc then true
      else if tag == lvlTagMax then
        lvlIsNotZeroFuel m lp fuel a || lvlIsNotZeroFuel m lp fuel b
      else if tag == lvlTagIMax then
        lvlIsNotZeroFuel m lp fuel b
      else false
    else false

/-- Construct normalized `Level.imax a b` with sound Lean kernel simplifications. -/
def mkIMax (m : Mem) (lp : LevelPoolState) (a b : Nat) :
    Except ErrorKind (Prod Nat (Prod Mem LevelPoolState)) :=
  if a < lp.count /\ b < lp.count then
    if b == 0 then .ok (0, m, lp)
    else if a == 0 then .ok (b, m, lp)
    else if a == b then .ok (a, m, lp)
    else if lvlIsNotZeroFuel m lp (b + 1) b then mkMax m lp a b
    else internLvlNode m lp lvlTagIMax a b
  else .error .malformedIr

/-- Decide `(a + da) >= (b + db)` across all valuations using sound structural rules. -/
def geqNatFuel (m : Mem) (lp : LevelPoolState) : Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a, da, b, db =>
    let (ta, a1, a2) := readLvlTriple m lp a
    let (tb, b1, b2) := readLvlTriple m lp b
    if a == b && decide (db <= da) then true
    else if tb == lvlTagZero && decide (db <= da) then true
    else if tb == lvlTagZero && lvlIsNotZeroFuel m lp (a + 1) a && decide (db <= da + 1) then true
    else if ta == lvlTagSucc then geqNatFuel m lp fuel a1 (da + 1) b db
    else if tb == lvlTagSucc then geqNatFuel m lp fuel a da b1 (db + 1)
    else if tb == lvlTagMax || tb == lvlTagIMax then
      geqNatFuel m lp fuel a da b1 db && geqNatFuel m lp fuel a da b2 db
    else if ta == lvlTagMax then
      geqNatFuel m lp fuel a1 da b db || geqNatFuel m lp fuel a2 da b db
    else if ta == lvlTagIMax then
      geqNatFuel m lp fuel a2 da b db ||
        (lvlIsNotZeroFuel m lp (a2 + 1) a2 && geqNatFuel m lp fuel a1 da b db)
    else false

/-- Checked universe level inequality `a >= b`. -/
def levelIsGeq (m : Mem) (lp : LevelPoolState) (fuel a b : Nat) :
    Except ErrorKind Bool :=
  if a < lp.count /\ b < lp.count then
    .ok (geqNatFuel m lp fuel a 0 b 0)
  else .error .malformedIr

/-- Checked universe level equivalence `a == b` (`a >= b /\ b >= a`). -/
def levelIsEquiv (m : Mem) (lp : LevelPoolState) (fuel a b : Nat) :
    Except ErrorKind Bool :=
  if a < lp.count /\ b < lp.count then
    .ok (geqNatFuel m lp fuel a 0 b 0 && geqNatFuel m lp fuel b 0 a 0)
  else .error .malformedIr

/-- Per-node well-formedness predicate (valid tag, acyclicity, zero at 0). -/
def LevelNodeWF (m : Mem) (lp : LevelPoolState) (id : Nat) : Prop :=
  let (tag, a, b) := readLvlTriple m lp id
  (id = 0 <-> tag = lvlTagZero) /\
  ((tag = lvlTagZero /\ a = 0 /\ b = 0) \/
   (tag = lvlTagSucc /\ a < id /\ b = 0) \/
   (tag = lvlTagMax /\ a < id /\ b < id) \/
   (tag = lvlTagIMax /\ a < id /\ b < id) \/
   (tag = lvlTagParam /\ b = 0))

/-- Representation invariant for `HashConsLevel`. -/
structure LevelPoolInv (m : Mem) (lp : LevelPoolState) : Prop where
  countPos : 1 <= lp.count
  countCap : lp.count <= lp.nodesCap
  inBounds : lp.nodesBase + lvlNodeWords * lp.nodesCap <= m.size
  nodesWF : forall id, id < lp.count -> LevelNodeWF m lp id
  unique : forall id1 id2, id1 < lp.count -> id2 < lp.count ->
    readLvlTriple m lp id1 = readLvlTriple m lp id2 -> id1 = id2

/-! ### Acyclicity, uniqueness, and denotation lemmas -/

theorem level_pool_acyclic (hInv : LevelPoolInv m lp) {nid : Nat} (hid : nid < lp.count) :
    ((readLvlTriple m lp nid).1 = lvlTagSucc -> (readLvlTriple m lp nid).2.1 < nid) /\
    ((readLvlTriple m lp nid).1 = lvlTagMax ->
      (readLvlTriple m lp nid).2.1 < nid /\ (readLvlTriple m lp nid).2.2 < nid) /\
    ((readLvlTriple m lp nid).1 = lvlTagIMax ->
      (readLvlTriple m lp nid).2.1 < nid /\ (readLvlTriple m lp nid).2.2 < nid) := by
  have hwf := hInv.nodesWF nid hid
  dsimp only [LevelNodeWF] at hwf
  rcases hwf.2 with h0 | h1 | h2 | h3 | h4
  . exact And.intro (fun hc => by rw [h0.1] at hc; cases hc)
      (And.intro (fun hc => by rw [h0.1] at hc; cases hc) (fun hc => by rw [h0.1] at hc; cases hc))
  . exact And.intro (fun _ => h1.2.1)
      (And.intro (fun hc => by rw [h1.1] at hc; cases hc) (fun hc => by rw [h1.1] at hc; cases hc))
  . exact And.intro (fun hc => by rw [h2.1] at hc; cases hc)
      (And.intro (fun _ => h2.2) (fun hc => by rw [h2.1] at hc; cases hc))
  . exact And.intro (fun hc => by rw [h3.1] at hc; cases hc)
      (And.intro (fun hc => by rw [h3.1] at hc; cases hc) (fun _ => h3.2))
  . exact And.intro (fun hc => by rw [h4.1] at hc; cases hc)
      (And.intro (fun hc => by rw [h4.1] at hc; cases hc) (fun hc => by rw [h4.1] at hc; cases hc))

theorem level_hash_cons_unique (hInv : LevelPoolInv m lp)
    (h1 : id1 < lp.count) (h2 : id2 < lp.count)
    (heq : readLvlTriple m lp id1 = readLvlTriple m lp id2) :
    id1 = id2 :=
  hInv.unique id1 id2 h1 h2 heq

theorem denoteLevelFuel_indep (hInv : LevelPoolInv m lp) :
    forall f1 f2 id, id < lp.count -> id < f1 -> id < f2 ->
      denoteLevelFuel m lp f1 id = denoteLevelFuel m lp f2 id := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; omega
  | succ k1 ih =>
    intro f2 id hid h1 h2
    cases f2 with
    | zero => omega
    | succ k2 =>
      unfold denoteLevelFuel
      simp only [hid, ite_true]
      have hwf := hInv.nodesWF id hid
      dsimp only [LevelNodeWF] at hwf
      rcases hwf.2 with h0 | h1 | h2 | h3 | h4
      . simp [h0.1]
      . simp only [h1.1, lvlTagSucc, lvlTagZero]
        have h10 : ((1 : UInt32) == 0) = false := rfl
        have h11 : ((1 : UInt32) == 1) = true := rfl
        simp only [h10, h11, Bool.false_eq_true, ite_false, ite_true]
        congr 1
        exact ih k2 _ (Nat.lt_trans h1.2.1 hid) (by omega) (by omega)
      . simp only [h2.1, lvlTagMax, lvlTagSucc, lvlTagZero]
        have h20 : ((2 : UInt32) == 0) = false := rfl
        have h21 : ((2 : UInt32) == 1) = false := rfl
        have h22 : ((2 : UInt32) == 2) = true := rfl
        simp only [h20, h21, h22, Bool.false_eq_true, ite_false, ite_true]
        rw [ih k2 _ (Nat.lt_trans h2.2.1 hid) (by omega) (by omega),
            ih k2 _ (Nat.lt_trans h2.2.2 hid) (by omega) (by omega)]
      . simp only [h3.1, lvlTagIMax, lvlTagMax, lvlTagSucc, lvlTagZero]
        have h30 : ((3 : UInt32) == 0) = false := rfl
        have h31 : ((3 : UInt32) == 1) = false := rfl
        have h32 : ((3 : UInt32) == 2) = false := rfl
        have h33 : ((3 : UInt32) == 3) = true := rfl
        simp only [h30, h31, h32, h33, Bool.false_eq_true, ite_false, ite_true]
        rw [ih k2 _ (Nat.lt_trans h3.2.1 hid) (by omega) (by omega),
            ih k2 _ (Nat.lt_trans h3.2.2 hid) (by omega) (by omega)]
      . simp [h4.1, lvlTagParam, lvlTagIMax, lvlTagMax, lvlTagSucc, lvlTagZero]

theorem denoteLevel_zero (hInv : LevelPoolInv m lp) :
    denoteLevel m lp 0 = .zero := by
  have hwf := hInv.nodesWF 0 hInv.countPos
  have ht : (readLvlTriple m lp 0).1 = lvlTagZero := hwf.1.mp rfl
  unfold denoteLevel denoteLevelFuel
  simp [ht]

theorem denoteLevel_step (hInv : LevelPoolInv m lp) {nid : Nat} (hid : nid < lp.count) :
    ((readLvlTriple m lp nid).1 = lvlTagZero -> denoteLevel m lp nid = .zero) /\
    ((readLvlTriple m lp nid).1 = lvlTagSucc ->
      denoteLevel m lp nid = .succ (denoteLevel m lp (readLvlTriple m lp nid).2.1)) /\
    ((readLvlTriple m lp nid).1 = lvlTagMax ->
      denoteLevel m lp nid =
        .max (denoteLevel m lp (readLvlTriple m lp nid).2.1)
             (denoteLevel m lp (readLvlTriple m lp nid).2.2)) /\
    ((readLvlTriple m lp nid).1 = lvlTagIMax ->
      denoteLevel m lp nid =
        .imax (denoteLevel m lp (readLvlTriple m lp nid).2.1)
              (denoteLevel m lp (readLvlTriple m lp nid).2.2)) /\
    ((readLvlTriple m lp nid).1 = lvlTagParam ->
      denoteLevel m lp nid = .param (readLvlTriple m lp nid).2.1) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro ht
    unfold denoteLevel denoteLevelFuel
    simp [hid, ht]
  . intro ht
    have ha : (readLvlTriple m lp nid).2.1 < nid := (level_pool_acyclic hInv hid).1 ht
    change denoteLevelFuel m lp (nid + 1) nid = _
    unfold denoteLevelFuel
    simp only [hid, ite_true]
    rw [ht]
    have h10 : (lvlTagSucc == lvlTagZero) = false := rfl
    have h11 : (lvlTagSucc == lvlTagSucc) = true := rfl
    simp only [h10, h11, Bool.false_eq_true, ite_false, ite_true]
    congr 1
    exact denoteLevelFuel_indep hInv nid ((readLvlTriple m lp nid).2.1 + 1) _
      (Nat.lt_trans ha hid) ha (Nat.lt_succ_self _)
  . intro ht
    have hab := (level_pool_acyclic hInv hid).2.1 ht
    change denoteLevelFuel m lp (nid + 1) nid = _
    unfold denoteLevelFuel
    simp only [hid, ite_true]
    rw [ht]
    have h20 : (lvlTagMax == lvlTagZero) = false := rfl
    have h21 : (lvlTagMax == lvlTagSucc) = false := rfl
    have h22 : (lvlTagMax == lvlTagMax) = true := rfl
    simp only [h20, h21, h22, Bool.false_eq_true, ite_false, ite_true]
    rw [denoteLevelFuel_indep hInv nid ((readLvlTriple m lp nid).2.1 + 1) _
          (Nat.lt_trans hab.1 hid) hab.1 (Nat.lt_succ_self _),
        denoteLevelFuel_indep hInv nid ((readLvlTriple m lp nid).2.2 + 1) _
          (Nat.lt_trans hab.2 hid) hab.2 (Nat.lt_succ_self _)]
    rfl
  . intro ht
    have hab := (level_pool_acyclic hInv hid).2.2 ht
    change denoteLevelFuel m lp (nid + 1) nid = _
    unfold denoteLevelFuel
    simp only [hid, ite_true]
    rw [ht]
    have h30 : (lvlTagIMax == lvlTagZero) = false := rfl
    have h31 : (lvlTagIMax == lvlTagSucc) = false := rfl
    have h32 : (lvlTagIMax == lvlTagMax) = false := rfl
    have h33 : (lvlTagIMax == lvlTagIMax) = true := rfl
    simp only [h30, h31, h32, h33, Bool.false_eq_true, ite_false, ite_true]
    rw [denoteLevelFuel_indep hInv nid ((readLvlTriple m lp nid).2.1 + 1) _
          (Nat.lt_trans hab.1 hid) hab.1 (Nat.lt_succ_self _),
        denoteLevelFuel_indep hInv nid ((readLvlTriple m lp nid).2.2 + 1) _
          (Nat.lt_trans hab.2 hid) hab.2 (Nat.lt_succ_self _)]
    rfl
  . intro ht
    unfold denoteLevel denoteLevelFuel
    simp only [hid, ite_true]
    rw [ht]
    rfl

/-! ### `lvlIsNotZeroFuel` and `levelIsGeq` soundness -/

theorem lvlIsNotZero_sound (hInv : LevelPoolInv m lp) :
    forall fuel id, id < lp.count -> lvlIsNotZeroFuel m lp fuel id = true ->
      forall v, 1 <= evalLevel v (denoteLevel m lp id) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro id hid hnz v
    unfold lvlIsNotZeroFuel at hnz
    simp only [hid, ite_true] at hnz
    have hstep := denoteLevel_step hInv hid
    have hacyc := level_pool_acyclic hInv hid
    by_cases ht1 : (readLvlTriple m lp id).1 = lvlTagSucc
    . rw [hstep.2.1 ht1]
      simp [evalLevel]
    . have hb1 : ((readLvlTriple m lp id).1 == lvlTagSucc) = false := beq_false_of_ne ht1
      simp only [hb1, Bool.false_eq_true, ite_false] at hnz
      by_cases ht2 : (readLvlTriple m lp id).1 = lvlTagMax
      . have hb2 : ((readLvlTriple m lp id).1 == lvlTagMax) = true := beq_iff_eq.mpr ht2
        simp only [hb2, ite_true] at hnz
        rw [hstep.2.2.1 ht2]
        have hab := hacyc.2.1 ht2
        simp only [Bool.or_eq_true] at hnz
        cases hnz with
        | inl ha =>
          have h1 := ih _ (Nat.lt_trans hab.1 hid) ha v
          simp only [evalLevel, Nat.max_def]; split <;> omega
        | inr hb =>
          have h2 := ih _ (Nat.lt_trans hab.2 hid) hb v
          simp only [evalLevel, Nat.max_def]; split <;> omega
      . have hb2 : ((readLvlTriple m lp id).1 == lvlTagMax) = false := beq_false_of_ne ht2
        simp only [hb2, Bool.false_eq_true, ite_false] at hnz
        by_cases ht3 : (readLvlTriple m lp id).1 = lvlTagIMax
        . have hb3 : ((readLvlTriple m lp id).1 == lvlTagIMax) = true := beq_iff_eq.mpr ht3
          simp only [hb3, ite_true] at hnz
          rw [hstep.2.2.2.1 ht3]
          have hab := hacyc.2.2 ht3
          have h2 := ih _ (Nat.lt_trans hab.2 hid) hnz v
          simp only [evalLevel, evalIMax, Nat.max_def]
          split <;> first | omega | (split <;> omega)
        . have hb3 : ((readLvlTriple m lp id).1 == lvlTagIMax) = false := beq_false_of_ne ht3
          simp only [hb3, Bool.false_eq_true, ite_false] at hnz

private theorem geqNatFuel_sound (hInv : LevelPoolInv m lp) :
    forall fuel a da b db, a < lp.count -> b < lp.count ->
      geqNatFuel m lp fuel a da b db = true ->
      forall v, evalLevel v (denoteLevel m lp b) + db <= evalLevel v (denoteLevel m lp a) + da := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro a da b db ha hb hgeq v
    unfold geqNatFuel at hgeq
    dsimp only at hgeq
    have hsa := denoteLevel_step hInv ha
    have hsb := denoteLevel_step hInv hb
    have haca := level_pool_acyclic hInv ha
    have hacb := level_pool_acyclic hInv hb
    split at hgeq
    . rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rw [hc.1]; omega
    split at hgeq
    . rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rw [hsb.1 hc.1]; simp only [evalLevel]; omega
    split at hgeq
    . rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rw [hsb.1 hc.1.1]
      have hpos := lvlIsNotZero_sound hInv (a + 1) a ha hc.1.2 v
      simp only [evalLevel]; omega
    split at hgeq
    . rename_i hc
      have ht := beq_iff_eq.mp hc
      rw [hsa.2.1 ht]
      have hsub := ih _ (da + 1) b db (Nat.lt_trans (haca.1 ht) ha) hb hgeq v
      simp only [evalLevel]; omega
    split at hgeq
    . rename_i hc
      have ht := beq_iff_eq.mp hc
      rw [hsb.2.1 ht]
      have hsub := ih a da _ (db + 1) ha (Nat.lt_trans (hacb.1 ht) hb) hgeq v
      simp only [evalLevel]; omega
    split at hgeq
    . rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      simp only [Bool.and_eq_true] at hgeq
      cases hc with
      | inl ht =>
        have hch := hacb.2.1 ht
        have h1 := ih a da _ db ha (Nat.lt_trans hch.1 hb) hgeq.1 v
        have h2 := ih a da _ db ha (Nat.lt_trans hch.2 hb) hgeq.2 v
        rw [hsb.2.2.1 ht]; simp only [evalLevel, Nat.max_def]; split <;> omega
      | inr ht =>
        have hch := hacb.2.2 ht
        have h1 := ih a da _ db ha (Nat.lt_trans hch.1 hb) hgeq.1 v
        have h2 := ih a da _ db ha (Nat.lt_trans hch.2 hb) hgeq.2 v
        rw [hsb.2.2.2.1 ht]; simp only [evalLevel, evalIMax, Nat.max_def]
        split <;> first | omega | (split <;> omega)
    split at hgeq
    . rename_i hc
      have ht := beq_iff_eq.mp hc
      have hch := haca.2.1 ht
      simp only [Bool.or_eq_true] at hgeq
      rw [hsa.2.2.1 ht]; simp only [evalLevel, Nat.max_def]
      cases hgeq with
      | inl h1 =>
        have r1 := ih _ da b db (Nat.lt_trans hch.1 ha) hb h1 v
        split <;> omega
      | inr h2 =>
        have r2 := ih _ da b db (Nat.lt_trans hch.2 ha) hb h2 v
        split <;> omega
    split at hgeq
    . rename_i hc
      have ht := beq_iff_eq.mp hc
      have hch := haca.2.2 ht
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hgeq
      rw [hsa.2.2.2.1 ht]; simp only [evalLevel, evalIMax, Nat.max_def]
      cases hgeq with
      | inl h2 =>
        have r2 := ih _ da b db (Nat.lt_trans hch.2 ha) hb h2 v
        split <;> first | omega | (split <;> omega)
      | inr h1 =>
        have hpos := lvlIsNotZero_sound hInv _ _ (Nat.lt_trans hch.2 ha) h1.1 v
        have r1 := ih _ da b db (Nat.lt_trans hch.1 ha) hb h1.2 v
        split <;> first | omega | (split <;> omega)
    . cases hgeq

theorem level_is_geq_sound
    (hInv : LevelPoolInv m lp)
    (hOk : levelIsGeq m lp fuel a b = .ok true) :
    forall v : Nat -> Nat,
      evalLevel v (denoteLevel m lp a) >= evalLevel v (denoteLevel m lp b) := by
  unfold levelIsGeq at hOk
  split at hOk
  . rename_i hab
    injection hOk with htrue
    intro v
    have h := geqNatFuel_sound hInv fuel a 0 b 0 hab.1 hab.2 htrue v
    omega
  . cases hOk

theorem level_is_equiv_sound
    (hInv : LevelPoolInv m lp)
    (hOk : levelIsEquiv m lp fuel a b = .ok true) :
    forall v : Nat -> Nat,
      evalLevel v (denoteLevel m lp a) = evalLevel v (denoteLevel m lp b) := by
  unfold levelIsEquiv at hOk
  split at hOk
  . rename_i hab
    injection hOk with htrue
    simp only [Bool.and_eq_true] at htrue
    intro v
    have h1 := geqNatFuel_sound hInv fuel a 0 b 0 hab.1 hab.2 htrue.1 v
    have h2 := geqNatFuel_sound hInv fuel b 0 a 0 hab.2 hab.1 htrue.2 v
    omega
  . cases hOk

/-! ### Interning & constructor preservation proofs -/

private theorem findLvlAux_some (m : Mem) (lp : LevelPoolState) (tag : UInt32) (a b : Nat) :
    forall k id, findLvlAux m lp tag a b k = some id ->
      id < k /\ readLvlTriple m lp id = (tag, a, b) := by
  intro k
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro id h
    unfold findLvlAux at h
    dsimp only at h
    split at h
    . rename_i hc
      injection h with hid; subst hid
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine And.intro (Nat.lt_succ_self k) ?_
      cases ht : readLvlTriple m lp k with
      | mk t ab =>
        cases ab with
        | mk a' b' =>
          rw [ht] at hc
          dsimp only at hc
          rw [hc.1.1, hc.1.2, hc.2]
    . have r := ih id h
      exact And.intro (by omega) r.2

private theorem findLvlAux_none (m : Mem) (lp : LevelPoolState) (tag : UInt32) (a b : Nat) :
    forall k, findLvlAux m lp tag a b k = none ->
      forall id, id < k -> Not (readLvlTriple m lp id = (tag, a, b)) := by
  intro k
  induction k with
  | zero => intro _ id hi; omega
  | succ k ih =>
    intro h id hi
    unfold findLvlAux at h
    dsimp only at h
    split at h
    . cases h
    . rename_i hnc
      by_cases heq : id = k
      . subst heq
        intro htr
        apply hnc
        rw [htr]
        simp
      . exact ih h id (by omega)

private theorem denoteLevelFuel_congr_existing
    (hInv : LevelPoolInv m lp)
    (hCnt : lp.count <= lp'.count)
    (hTri : forall i, i < lp.count -> readLvlTriple m' lp' i = readLvlTriple m lp i) :
    forall fuel id, id < lp.count -> id < fuel ->
      denoteLevelFuel m' lp' fuel id = denoteLevelFuel m lp fuel id := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ f ih =>
    intro id hid hlt
    unfold denoteLevelFuel
    have hid' : id < lp'.count := by omega
    simp only [hid, hid', ite_true]
    rw [hTri id hid]
    have hwf := hInv.nodesWF id hid
    dsimp only [LevelNodeWF] at hwf
    rcases hwf.2 with h0 | h1 | h2 | h3 | h4
    . simp [h0.1]
    . simp only [h1.1, lvlTagSucc, lvlTagZero]
      have h10 : ((1 : UInt32) == 0) = false := rfl
      have h11 : ((1 : UInt32) == 1) = true := rfl
      simp only [h10, h11, Bool.false_eq_true, ite_false, ite_true]
      congr 1
      exact ih _ (Nat.lt_trans h1.2.1 hid) (by omega)
    . simp only [h2.1, lvlTagMax, lvlTagSucc, lvlTagZero]
      have h20 : ((2 : UInt32) == 0) = false := rfl
      have h21 : ((2 : UInt32) == 1) = false := rfl
      have h22 : ((2 : UInt32) == 2) = true := rfl
      simp only [h20, h21, h22, Bool.false_eq_true, ite_false, ite_true]
      rw [ih _ (Nat.lt_trans h2.2.1 hid) (by omega), ih _ (Nat.lt_trans h2.2.2 hid) (by omega)]
    . simp only [h3.1, lvlTagIMax, lvlTagMax, lvlTagSucc, lvlTagZero]
      have h30 : ((3 : UInt32) == 0) = false := rfl
      have h31 : ((3 : UInt32) == 1) = false := rfl
      have h32 : ((3 : UInt32) == 2) = false := rfl
      have h33 : ((3 : UInt32) == 3) = true := rfl
      simp only [h30, h31, h32, h33, Bool.false_eq_true, ite_false, ite_true]
      rw [ih _ (Nat.lt_trans h3.2.1 hid) (by omega), ih _ (Nat.lt_trans h3.2.2 hid) (by omega)]
    . simp [h4.1, lvlTagParam, lvlTagIMax, lvlTagMax, lvlTagSucc, lvlTagZero]

private theorem internLvlNode_sound
    (hInv : LevelPoolInv m lp)
    (hTagOk : (tag = lvlTagSucc /\ a < lp.count /\ b = 0) \/
              (tag = lvlTagMax /\ a < lp.count /\ b < lp.count) \/
              (tag = lvlTagIMax /\ a < lp.count /\ b < lp.count) \/
              (tag = lvlTagParam /\ b = 0))
    (hOk : internLvlNode m lp tag a b = .ok (r, m', lp')) :
    LevelPoolInv m' lp' /\
    r < lp'.count /\
    readLvlTriple m' lp' r = (tag, a, b) /\
    (forall i, i < lp.count -> denoteLevel m' lp' i = denoteLevel m lp i) := by
  unfold internLvlNode at hOk
  cases hFind : findLvlAux m lp tag a b lp.count with
  | some id =>
    rw [hFind] at hOk
    injection hOk with hPair
    injection hPair with hId hRest
    injection hRest with hMem hLp
    subst hId; subst hMem; subst hLp
    have hf := findLvlAux_some m lp tag a b lp.count id hFind
    exact And.intro hInv (And.intro hf.1 (And.intro hf.2 (fun _ _ => rfl)))
  | none =>
    rw [hFind] at hOk
    dsimp only at hOk
    split at hOk
    . rename_i hFit
      injection hOk with hPair
      injection hPair with hId hRest
      injection hRest with hMem hLp
      subst hId; subst hMem; subst hLp
      let ws := [tag, UInt32.ofNat a, UInt32.ofNat b, 0]
      let m1 := writeWords m (lvlOff lp lp.count) ws
      let lp1 : LevelPoolState := { lp with count := lp.count + 1 }
      have hSize : m1.size = m.size := writeWords_size m _ ws
      have hTriOld : forall i, i < lp.count -> readLvlTriple m1 lp1 i = readLvlTriple m lp i := by
        intro i hi
        unfold readLvlTriple
        have hlo : lvlOff lp1 i = lvlOff lp i := rfl
        rw [hlo]
        dsimp only [m1]
        have r0 := readWord_writeWords_outside m (lvlOff lp lp.count) (lvlOff lp i) ws
          (Or.inl (by unfold lvlOff lvlNodeWords; omega))
        have r1 := readWord_writeWords_outside m (lvlOff lp lp.count) (lvlOff lp i + 1) ws
          (Or.inl (by unfold lvlOff lvlNodeWords; omega))
        have r2 := readWord_writeWords_outside m (lvlOff lp lp.count) (lvlOff lp i + 2) ws
          (Or.inl (by unfold lvlOff lvlNodeWords; omega))
        rw [r0, r1, r2]
      have hTriNew : readLvlTriple m1 lp1 lp.count = (tag, a, b) := by
        unfold readLvlTriple
        have hlo : lvlOff lp1 lp.count = lvlOff lp lp.count := rfl
        rw [hlo]
        dsimp only [m1]
        have hb : lvlOff lp lp.count + ws.length <= m.size := by
          have hIn := hInv.inBounds
          unfold lvlNodeWords at hIn
          unfold lvlOff lvlNodeWords; simp [ws]; omega
        have r0 := readWord_writeWords_in m (lvlOff lp lp.count) 0 ws (by simp [ws]) hb
        have r1 := readWord_writeWords_in m (lvlOff lp lp.count) 1 ws (by simp [ws]) hb
        have r2 := readWord_writeWords_in m (lvlOff lp lp.count) 2 ws (by simp [ws]) hb
        simp only [Nat.add_zero] at r0
        rw [r0, r1, r2]
        simp only [ws, List.getElem_cons_zero, List.getElem_cons_succ]
        have haN : (UInt32.ofNat a).toNat = a := u32_toNat_ofNat_lt a hFit.2.1
        have hbN : (UInt32.ofNat b).toNat = b := u32_toNat_ofNat_lt b hFit.2.2
        rw [haN, hbN]
      have hInv' : LevelPoolInv m1 lp1 := by
        refine {
          countPos := by dsimp [lp1]; have := hInv.countPos; omega
          countCap := by dsimp [lp1]; omega
          inBounds := by rw [hSize]; exact hInv.inBounds
          nodesWF := ?_
          unique := ?_
        }
        . intro id hid
          by_cases heq : id = lp.count
          . subst heq
            unfold LevelNodeWF
            rw [hTriNew]
            have hcp := hInv.countPos
            rcases hTagOk with h1 | h2 | h3 | h4
            . refine And.intro (by constructor <;> intro hc; omega; rw [h1.1] at hc; cases hc) ?_
              exact Or.inr (Or.inl h1)
            . refine And.intro (by constructor <;> intro hc; omega; rw [h2.1] at hc; cases hc) ?_
              exact Or.inr (Or.inr (Or.inl h2))
            . refine And.intro (by constructor <;> intro hc; omega; rw [h3.1] at hc; cases hc) ?_
              exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
            . refine And.intro (by constructor <;> intro hc; omega; rw [h4.1] at hc; cases hc) ?_
              exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
          . have hidOld : id < lp.count := by dsimp [lp1] at hid; omega
            unfold LevelNodeWF
            rw [hTriOld id hidOld]
            exact hInv.nodesWF id hidOld
        . intro id1 id2 h1 h2 hEq
          have hNone := findLvlAux_none m lp tag a b lp.count hFind
          by_cases c1 : id1 = lp.count
          . by_cases c2 : id2 = lp.count
            . rw [c1, c2]
            . subst c1
              have h2old : id2 < lp.count := by dsimp [lp1] at h2; omega
              rw [hTriNew, hTriOld id2 h2old] at hEq
              exact False.elim (hNone id2 h2old hEq.symm)
          . by_cases c2 : id2 = lp.count
            . subst c2
              have h1old : id1 < lp.count := by dsimp [lp1] at h1; omega
              rw [hTriOld id1 h1old, hTriNew] at hEq
              exact False.elim (hNone id1 h1old hEq)
            . have h1old : id1 < lp.count := by dsimp [lp1] at h1; omega
              have h2old : id2 < lp.count := by dsimp [lp1] at h2; omega
              rw [hTriOld id1 h1old, hTriOld id2 h2old] at hEq
              exact hInv.unique id1 id2 h1old h2old hEq
      have hPres : forall i, i < lp.count -> denoteLevel m1 lp1 i = denoteLevel m lp i := by
        intro i hi
        exact denoteLevelFuel_congr_existing hInv (by dsimp [lp1]; omega) hTriOld
          (i + 1) i hi (Nat.lt_succ_self i)
      exact And.intro hInv' (And.intro (by dsimp [lp1]; omega) (And.intro hTriNew hPres))
    . cases hOk

theorem level_mk_max_sem
    (hInv : LevelPoolInv m lp)
    (hOk : mkMax m lp a b = .ok (r, m', lp')) :
    LevelPoolInv m' lp' /\
    r < lp'.count /\
    (forall i, i < lp.count -> denoteLevel m' lp' i = denoteLevel m lp i) /\
    forall v : Nat -> Nat,
      evalLevel v (denoteLevel m' lp' r) =
      Nat.max (evalLevel v (denoteLevel m lp a)) (evalLevel v (denoteLevel m lp b)) := by
  unfold mkMax at hOk
  split at hOk
  . rename_i hab
    split at hOk
    . rename_i ha0
      have haEq : a = 0 := beq_iff_eq.mp ha0
      subst haEq
      injection hOk with hP; injection hP with hr hR; injection hR with hm hl
      subst hr; subst hm; subst hl
      refine And.intro hInv (And.intro hab.2 (And.intro (fun _ _ => rfl) ?_))
      intro v; rw [denoteLevel_zero hInv]; simp only [evalLevel, Nat.max_def]; split <;> omega
    split at hOk
    . rename_i hb0
      have hbEq : b = 0 := beq_iff_eq.mp hb0
      subst hbEq
      injection hOk with hP; injection hP with hr hR; injection hR with hm hl
      subst hr; subst hm; subst hl
      refine And.intro hInv (And.intro hab.1 (And.intro (fun _ _ => rfl) ?_))
      intro v; rw [denoteLevel_zero hInv]; simp only [evalLevel, Nat.max_def]; split <;> omega
    split at hOk
    . rename_i heq
      have hEq : a = b := beq_iff_eq.mp heq
      subst hEq
      injection hOk with hP; injection hP with hr hR; injection hR with hm hl
      subst hr; subst hm; subst hl
      refine And.intro hInv (And.intro hab.1 (And.intro (fun _ _ => rfl) ?_))
      intro v; simp only [Nat.max_def]; split <;> omega
    . have res := internLvlNode_sound hInv (Or.inr (Or.inl (And.intro rfl hab))) hOk
      refine And.intro res.1 (And.intro res.2.1 (And.intro res.2.2.2 ?_))
      intro v
      have hst := (denoteLevel_step res.1 res.2.1).2.2.1
      rw [res.2.2.1] at hst
      rw [hst rfl, res.2.2.2 a hab.1, res.2.2.2 b hab.2]
      rfl
  . cases hOk

theorem level_mk_imax_sem
    (hInv : LevelPoolInv m lp)
    (hOk : mkIMax m lp a b = .ok (r, m', lp')) :
    LevelPoolInv m' lp' /\
    r < lp'.count /\
    (forall i, i < lp.count -> denoteLevel m' lp' i = denoteLevel m lp i) /\
    forall v : Nat -> Nat,
      evalLevel v (denoteLevel m' lp' r) =
      evalIMax (evalLevel v (denoteLevel m lp a)) (evalLevel v (denoteLevel m lp b)) := by
  unfold mkIMax at hOk
  split at hOk
  . rename_i hab
    split at hOk
    . rename_i hb0
      have hbEq : b = 0 := beq_iff_eq.mp hb0
      subst hbEq
      injection hOk with hP; injection hP with hr hR; injection hR with hm hl
      subst hr; subst hm; subst hl
      refine And.intro hInv (And.intro hInv.countPos (And.intro (fun _ _ => rfl) ?_))
      intro v; rw [denoteLevel_zero hInv]; simp [evalLevel, evalIMax]
    split at hOk
    . rename_i ha0
      have haEq : a = 0 := beq_iff_eq.mp ha0
      subst haEq
      injection hOk with hP; injection hP with hr hR; injection hR with hm hl
      subst hr; subst hm; subst hl
      refine And.intro hInv (And.intro hab.2 (And.intro (fun _ _ => rfl) ?_))
      intro v; rw [denoteLevel_zero hInv]; simp only [evalLevel, evalIMax, Nat.max_def]
      split <;> first | omega | (split <;> omega)
    split at hOk
    . rename_i heq
      have hEq : a = b := beq_iff_eq.mp heq
      subst hEq
      injection hOk with hP; injection hP with hr hR; injection hR with hm hl
      subst hr; subst hm; subst hl
      refine And.intro hInv (And.intro hab.1 (And.intro (fun _ _ => rfl) ?_))
      intro v; simp only [evalIMax, Nat.max_def]; split <;> first | omega | (split <;> omega)
    split at hOk
    . rename_i hnz
      have res := level_mk_max_sem hInv hOk
      refine And.intro res.1 (And.intro res.2.1 (And.intro res.2.2.1 ?_))
      intro v
      rw [res.2.2.2 v]
      have hpos := lvlIsNotZero_sound hInv (b + 1) b hab.2 hnz v
      simp only [evalIMax]
      split <;> omega
    . have res := internLvlNode_sound hInv (Or.inr (Or.inr (Or.inl (And.intro rfl hab)))) hOk
      refine And.intro res.1 (And.intro res.2.1 (And.intro res.2.2.2 ?_))
      intro v
      have hst := (denoteLevel_step res.1 res.2.1).2.2.2.1
      rw [res.2.2.1] at hst
      rw [hst rfl, res.2.2.2 a hab.1, res.2.2.2 b hab.2]
      rfl
  . cases hOk

end LambKernel.Arena
