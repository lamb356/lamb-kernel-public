import LambKernel.Arena.WordMem
import LambKernel.Arena.BumpArena

/-!
Primitive 8: `BigNatSlice` over flat `Array UInt32` and `BumpArena`.
Canonical little-endian base-2^32 arbitrary-precision natural arithmetic
(`fromNat`, `add`, `sub`, `mul`, `divMod`, `cmp`) proved exact against Lean `Nat`
semantics (including saturating `Nat.sub` and total `Nat.div`/`Nat.mod` by 0).
-/

namespace LambKernel.Arena

/-- Handle to a canonical little-endian base-2^32 limb slice in `Mem`. -/
structure BigNatHandle where
  off : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Limb radix `2 ^ 32`. -/
def bigNatBase : Nat := 4294967296

/-- Exact `Nat` value of `len` little-endian `UInt32` limbs starting at `off`. -/
def limbsToNat (m : Mem) (off : Nat) : Nat -> Nat
  | 0 => 0
  | len + 1 => (readWord m off).toNat + bigNatBase * limbsToNat m (off + 1) len

/-- Canonical representation invariant: in-bounds and no leading zero limb. -/
def BigNatCanonical (m : Mem) (h : BigNatHandle) : Prop :=
  h.off + h.len <= m.size /\ (h.len = 0 \/ Not (readWord m (h.off + h.len - 1) = 0))

/-- Exact `Nat` value of a little-endian limb list. -/
def listToNat : List UInt32 -> Nat
  | [] => 0
  | w :: ws => w.toNat + bigNatBase * listToNat ws

/-- Canonical limb-list predicate: empty or last (most-significant) limb nonzero. -/
def IsCanonicalLimbs (xs : List UInt32) : Prop :=
  xs = [] \/ Not (xs.getLast? = some 0)

/-- Strip trailing zero limbs to produce a canonical little-endian list. -/
def trimLimbs : List UInt32 -> List UInt32
  | [] => []
  | w :: ws =>
    let r := trimLimbs ws
    if r.isEmpty && w == 0 then [] else w :: r

/-- Fuel-bounded conversion from `Nat` to little-endian base-2^32 limbs. -/
def natToLimbsFuel : Nat -> Nat -> List UInt32
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else UInt32.ofNat (n % bigNatBase) :: natToLimbsFuel fuel (n / bigNatBase)

/-- Convert a `Nat` to its canonical little-endian base-2^32 limb list. -/
def natToLimbs (n : Nat) : List UInt32 :=
  natToLimbsFuel n n

/-- Propagate an incoming carry `0` or `1` through one limb list. -/
def addLimbCarry1 : List UInt32 -> Nat -> List UInt32
  | [], carry => if carry == 0 then [] else [UInt32.ofNat carry]
  | y :: ys, carry =>
    let s := y.toNat + carry
    UInt32.ofNat (s % bigNatBase) :: addLimbCarry1 ys (s / bigNatBase)

/-- Ripple-carry addition on little-endian limb lists with incoming carry `0` or `1`. -/
def addLimbsCarry : List UInt32 -> List UInt32 -> Nat -> List UInt32
  | [], ys, carry => addLimbCarry1 ys carry
  | x :: xs, [], carry =>
    let s := x.toNat + carry
    UInt32.ofNat (s % bigNatBase) :: addLimbsCarry xs [] (s / bigNatBase)
  | x :: xs, y :: ys, carry =>
    let s := x.toNat + y.toNat + carry
    UInt32.ofNat (s % bigNatBase) :: addLimbsCarry xs ys (s / bigNatBase)

/-- Canonical limb addition. -/
def addLimbs (xs ys : List UInt32) : List UInt32 :=
  trimLimbs (addLimbsCarry xs ys 0)

/-- Axiom-free comparison on `Nat`. -/
def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Lexicographic comparison of two reversed (MSB-first) limb lists of equal length. -/
def cmpMsb : List UInt32 -> List UInt32 -> Ordering
  | [], _ => .eq
  | x :: xs, ys =>
    match ys with
    | [] => .eq
    | y :: ys =>
      match cmpNat x.toNat y.toNat with
      | .lt => .lt
      | .eq => cmpMsb xs ys
      | .gt => .gt

/-- Canonical comparison of two limb lists. -/
def cmpLimbs (xs ys : List UInt32) : Ordering :=
  let tx := trimLimbs xs
  let ty := trimLimbs ys
  match cmpNat tx.length ty.length with
  | .lt => .lt
  | .eq => cmpMsb tx.reverse ty.reverse
  | .gt => .gt

/-- Ripple-borrow subtraction assuming `listToNat ys + borrow <= listToNat xs`. -/
def subLimbsBorrow : List UInt32 -> List UInt32 -> Nat -> List UInt32
  | [], _, _ => []
  | x :: xs, [], borrow =>
    if borrow <= x.toNat then
      UInt32.ofNat (x.toNat - borrow) :: subLimbsBorrow xs [] 0
    else
      UInt32.ofNat (x.toNat + bigNatBase - borrow) :: subLimbsBorrow xs [] 1
  | x :: xs, y :: ys, borrow =>
    let need := y.toNat + borrow
    if need <= x.toNat then
      UInt32.ofNat (x.toNat - need) :: subLimbsBorrow xs ys 0
    else
      UInt32.ofNat (x.toNat + bigNatBase - need) :: subLimbsBorrow xs ys 1

/-- Saturating canonical limb subtraction (matches Lean `Nat.sub`). -/
def subLimbs (xs ys : List UInt32) : List UInt32 :=
  match cmpLimbs xs ys with
  | .lt => []
  | .eq => trimLimbs (subLimbsBorrow xs ys 0)
  | .gt => trimLimbs (subLimbsBorrow xs ys 0)

/-- Multiply a limb list by one `UInt32` scalar plus carry `< 2^32`. -/
def mulLimbScalar : List UInt32 -> UInt32 -> Nat -> List UInt32
  | [], _, carry => if carry == 0 then [] else [UInt32.ofNat carry]
  | x :: xs, k, carry =>
    let p := x.toNat * k.toNat + carry
    UInt32.ofNat (p % bigNatBase) :: mulLimbScalar xs k (p / bigNatBase)

/-- Schoolbook canonical limb multiplication. -/
def mulLimbs : List UInt32 -> List UInt32 -> List UInt32
  | [], _ => []
  | x :: xs, ys =>
    let lo := mulLimbScalar ys x 0
    let hi := mulLimbs xs ys
    addLimbs lo (0 :: hi)

/-- Shift a limb list left by 1 bit and inject low bit `b`. -/
def shiftLeftBitCarry : List UInt32 -> Nat -> List UInt32
  | [], carry => if carry == 0 then [] else [UInt32.ofNat carry]
  | x :: xs, carry =>
    let v := 2 * x.toNat + carry
    UInt32.ofNat (v % bigNatBase) :: shiftLeftBitCarry xs (v / bigNatBase)

def shiftLeftBit (xs : List UInt32) (b : Bool) : List UInt32 :=
  trimLimbs (shiftLeftBitCarry xs (if b then 1 else 0))

/-- Extract the 32 bits of a `UInt32` limb from MSB (bit 31) down to LSB (bit 0). -/
def wordBitsMsbAux (w : UInt32) : Nat -> List Bool -> List Bool
  | 0, acc => acc
  | n + 1, acc =>
    let bit := decide ((w.toNat / (2 ^ (31 - n))) % 2 = 1)
    wordBitsMsbAux w n (bit :: acc)

def wordBitsMsb (w : UInt32) : List Bool :=
  (List.range 32).map (fun i => decide ((w.toNat / (2 ^ (31 - i))) % 2 = 1))

/-- Convert a little-endian limb list to a MSB-first bit stream. -/
def limbsToBitsMsb (xs : List UInt32) : List Bool :=
  xs.reverse.flatMap wordBitsMsb

/-- Single binary long-division step processing one dividend bit `b`. -/
def divModBitStep (ys q r : List UInt32) (b : Bool) : Prod (List UInt32) (List UInt32) :=
  let r1 := shiftLeftBit r b
  match cmpLimbs r1 ys with
  | .lt => (shiftLeftBit q false, r1)
  | .eq => (shiftLeftBit q true, subLimbs r1 ys)
  | .gt => (shiftLeftBit q true, subLimbs r1 ys)

/-- Iterate binary long division over MSB-first dividend bits. -/
def divModLoop (ys : List UInt32) :
    List Bool -> List UInt32 -> List UInt32 -> Prod (List UInt32) (List UInt32)
  | [], q, r => (trimLimbs q, trimLimbs r)
  | b :: bs, q, r =>
    let (q1, r1) := divModBitStep ys q r b
    divModLoop ys bs q1 r1

/-- Canonical limb division and remainder (with Lean's `div x 0 = 0`, `mod x 0 = x`). -/
def divModLimbs (xs ys : List UInt32) : Prod (List UInt32) (List UInt32) :=
  let ty := trimLimbs ys
  if ty.isEmpty then ([], trimLimbs xs)
  else divModLoop ty (limbsToBitsMsb xs) [] []

/-! ### Flat-arena `BigNatSlice` operations over `BumpArena` -/

/-- Allocate and store a limb list into `BumpArena`. -/
def storeLimbs (m : Mem) (b : BumpState) (limbs : List UInt32) :
    Except ErrorKind (Prod BigNatHandle (Prod Mem BumpState)) :=
  match bumpAlloc m b limbs.length with
  | .error e => .error e
  | .ok (off, m1, b1) =>
    .ok (BigNatHandle.mk off limbs.length, writeWords m1 off limbs, b1)

def bignatFromNat (m : Mem) (b : BumpState) (n : Nat) :
    Except ErrorKind (Prod BigNatHandle (Prod Mem BumpState)) :=
  storeLimbs m b (natToLimbs n)

def bignatAdd (m : Mem) (b : BumpState) (x y : BigNatHandle) :
    Except ErrorKind (Prod BigNatHandle (Prod Mem BumpState)) :=
  storeLimbs m b (addLimbs (readWords m x.off x.len) (readWords m y.off y.len))

def bignatSub (m : Mem) (b : BumpState) (x y : BigNatHandle) :
    Except ErrorKind (Prod BigNatHandle (Prod Mem BumpState)) :=
  storeLimbs m b (subLimbs (readWords m x.off x.len) (readWords m y.off y.len))

def bignatMul (m : Mem) (b : BumpState) (x y : BigNatHandle) :
    Except ErrorKind (Prod BigNatHandle (Prod Mem BumpState)) :=
  storeLimbs m b (mulLimbs (readWords m x.off x.len) (readWords m y.off y.len))

def bignatDivMod (m : Mem) (b : BumpState) (x y : BigNatHandle) :
    Except ErrorKind (Prod BigNatHandle (Prod BigNatHandle (Prod Mem BumpState))) :=
  let (ql, rl) := divModLimbs (readWords m x.off x.len) (readWords m y.off y.len)
  match storeLimbs m b ql with
  | .error e => .error e
  | .ok (qh, m1, b1) =>
    match storeLimbs m1 b1 rl with
    | .error e => .error e
    | .ok (rh, m2, b2) => .ok (qh, rh, m2, b2)

def bignatCmp (m : Mem) (x y : BigNatHandle) : Ordering :=
  cmpLimbs (readWords m x.off x.len) (readWords m y.off y.len)

/-! ### Core bridge lemmas between `Mem` and limb lists -/

theorem limbsToNat_eq_listToNat (m : Mem) (off len : Nat) :
    limbsToNat m off len = listToNat (readWords m off len) := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [limbsToNat, readWords, listToNat, ih]

private theorem u32_mod_base (n : Nat) :
    (UInt32.ofNat (n % bigNatBase)).toNat = n % bigNatBase :=
  u32_toNat_ofNat_lt _ (Nat.mod_lt n (by unfold bigNatBase; omega))

theorem listToNat_trimLimbs (xs : List UInt32) :
    listToNat (trimLimbs xs) = listToNat xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    unfold trimLimbs
    dsimp only
    split
    . rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
      rw [hc.1] at ih
      simp only [listToNat] at ih
      simp [listToNat, hc.2, <- ih]
    . simp only [listToNat, ih]

private theorem getLast?_cons_nonempty (w : UInt32) (xs : List UInt32) (hne : Not (xs = [])) :
    (w :: xs).getLast? = xs.getLast? := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

theorem trimLimbs_canonical (xs : List UInt32) :
    IsCanonicalLimbs (trimLimbs xs) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons w ws ih =>
    unfold trimLimbs
    dsimp only
    split
    . exact Or.inl rfl
    . rename_i hnc
      cases hr : trimLimbs ws with
      | nil =>
        refine Or.inr ?_
        intro h0
        simp only [List.getLast?_singleton, Option.some.injEq] at h0
        apply hnc
        simp [hr, h0]
      | cons y ys =>
        rw [hr] at ih
        cases ih with
        | inl hnil => cases hnil
        | inr hlast =>
          refine Or.inr ?_
          rw [getLast?_cons_nonempty w (y :: ys) (by intro hc; cases hc)]
          exact hlast

private theorem list_getLast?_eq_getElem (xs : List UInt32) (hne : Not (xs = [])) :
    xs.getLast? = some (xs[xs.length - 1]'(by cases xs with | nil => exact False.elim (hne rfl) | cons _ _ => simp)) := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      have hne' : Not (y :: ys = []) := fun h => by cases h
      rw [getLast?_cons_nonempty x (y :: ys) hne', ih hne']
      simp

theorem storeLimbs_exact
    (hInv : BumpInv m b)
    (hCan : IsCanonicalLimbs limbs)
    (hOk : storeLimbs m b limbs = .ok (h, m', b')) :
    BumpInv m' b' /\
    BigNatCanonical m' h /\
    limbsToNat m' h.off h.len = listToNat limbs /\
    (forall i, i < b.top -> m'[i]? = m[i]?) := by
  unfold storeLimbs at hOk
  cases ha : bumpAlloc m b limbs.length with
  | error e => rw [ha] at hOk; cases hOk
  | ok res =>
    cases res with
    | mk off rest =>
      cases rest with
      | mk m1 b1 =>
        rw [ha] at hOk
        dsimp only at hOk
        injection hOk with hP; injection hP with hh hR; injection hR with hm hb'
        subst hh; subst hm; subst hb'
        have hba := bump_alloc_sound hInv ha
        have hBound : off + limbs.length <= m1.size := by
          have hbd := hba.1.bounds
          rw [hba.2.1]
          omega
        have hSize : (writeWords m1 off limbs).size = m1.size := writeWords_size m1 off limbs
        have hInv' : BumpInv (writeWords m1 off limbs) b1 :=
          BumpInv.mk (by rw [hSize]; exact hba.1.bounds)
        have hVal : limbsToNat (writeWords m1 off limbs) off limbs.length = listToNat limbs := by
          rw [limbsToNat_eq_listToNat, readWords_writeWords m1 off limbs hBound]
        have hCan' : BigNatCanonical (writeWords m1 off limbs) (BigNatHandle.mk off limbs.length) := by
          refine And.intro (by rw [hSize]; exact hBound) ?_
          cases hCan with
          | inl hnil => left; rw [hnil]; rfl
          | inr hlast =>
            cases limbs with
            | nil => left; rfl
            | cons w ws =>
              right
              have hne : Not (w :: ws = []) := fun hc => by cases hc
              have hgl := list_getLast?_eq_getElem (w :: ws) hne
              have hidx : (w :: ws).length - 1 < (w :: ws).length := by simp
              have hadd : off + (w :: ws).length - 1 = off + ((w :: ws).length - 1) := by simp
              rw [hadd, readWord_writeWords_in m1 off ((w :: ws).length - 1) (w :: ws) hidx hBound]
              intro h0
              apply hlast
              rw [hgl, h0]
        have hPres : forall i, i < b.top -> (writeWords m1 off limbs)[i]? = m[i]? := by
          intro i hi
          rw [writeWords_outside m1 off i limbs (Or.inl (by omega))]
          exact hba.2.2.2.2.1 i hi
        exact And.intro hInv' (And.intro hCan' (And.intro hVal hPres))

/-! ### Exactness of `natToLimbs` and `addLimbs` -/

private theorem natToLimbsFuel_exact :
    forall fuel n, n <= fuel ->
      listToNat (natToLimbsFuel fuel n) = n /\ IsCanonicalLimbs (natToLimbsFuel fuel n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hle
    have h0 : n = 0 := by omega
    subst h0
    simp [natToLimbsFuel, listToNat, IsCanonicalLimbs]
  | succ f ih =>
    intro n hle
    unfold natToLimbsFuel
    by_cases h0 : n = 0
    . subst h0; simp [listToNat, IsCanonicalLimbs]
    . have hb : (n == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ite_false]
      have hdiv : n / bigNatBase < n :=
        Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by unfold bigNatBase; omega)
      have sub := ih (n / bigNatBase) (by omega)
      have hlo : (UInt32.ofNat (n % bigNatBase)).toNat = n % bigNatBase := u32_mod_base n
      refine And.intro ?_ ?_
      . simp only [listToNat, hlo, sub.1]
        have hdm := Nat.div_add_mod n bigNatBase
        omega
      . cases htl : natToLimbsFuel f (n / bigNatBase) with
        | nil =>
          refine Or.inr ?_
          rw [htl] at sub
          have hq0 : n / bigNatBase = 0 := by simpa [listToNat] using sub.1.symm
          have hhr : n = n % bigNatBase := by
            have hdm := Nat.div_add_mod n bigNatBase
            rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
            exact hdm.symm
          have hrPos : 0 < n % bigNatBase := by omega
          intro hc
          simp only [List.getLast?_singleton, Option.some.injEq] at hc
          have h0' : (UInt32.ofNat (n % bigNatBase)).toNat = 0 := by rw [hc]; rfl
          rw [hlo] at h0'
          omega
        | cons y ys =>
          rw [htl] at sub
          cases sub.2 with
          | inl hnil => cases hnil
          | inr hlast =>
            refine Or.inr ?_
            rw [getLast?_cons_nonempty _ (y :: ys) (by intro hc; cases hc)]
            exact hlast

theorem natToLimbs_exact (n : Nat) :
    listToNat (natToLimbs n) = n /\ IsCanonicalLimbs (natToLimbs n) :=
  natToLimbsFuel_exact n n (Nat.le_refl n)

private theorem listToNat_addLimbCarry1 (ys : List UInt32) :
    forall carry, carry <= 1 ->
      listToNat (addLimbCarry1 ys carry) = listToNat ys + carry := by
  induction ys with
  | nil =>
    intro carry hc
    unfold addLimbCarry1
    by_cases h0 : carry = 0
    . subst h0; simp [listToNat]
    . have hb : (carry == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ite_false, listToNat]
      rw [u32_toNat_ofNat_lt carry (by omega)]
      omega
  | cons y ys ih =>
    intro carry hc
    unfold addLimbCarry1
    dsimp only
    have hy : y.toNat < bigNatBase := y.toFin.isLt
    have hdiv : (y.toNat + carry) / bigNatBase <= 1 := by unfold bigNatBase at *; omega
    simp only [listToNat, ih _ hdiv]
    rw [u32_mod_base, Nat.mul_add]
    have hdm := Nat.div_add_mod (y.toNat + carry) bigNatBase
    omega

theorem listToNat_addLimbsCarry (xs ys : List UInt32) :
    forall carry, carry <= 1 ->
      listToNat (addLimbsCarry xs ys carry) = listToNat xs + listToNat ys + carry := by
  induction xs generalizing ys with
  | nil =>
    intro carry hc
    unfold addLimbsCarry
    rw [listToNat_addLimbCarry1 ys carry hc]
    simp [listToNat]
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro carry hc
      unfold addLimbsCarry
      dsimp only
      have hx : x.toNat < bigNatBase := x.toFin.isLt
      have hdiv : (x.toNat + carry) / bigNatBase <= 1 := by unfold bigNatBase at *; omega
      simp only [listToNat, ih [] _ hdiv]
      rw [u32_mod_base, Nat.add_zero, Nat.mul_add]
      have hdm := Nat.div_add_mod (x.toNat + carry) bigNatBase
      omega
    | cons y ys =>
      intro carry hc
      unfold addLimbsCarry
      dsimp only
      have hx : x.toNat < bigNatBase := x.toFin.isLt
      have hy : y.toNat < bigNatBase := y.toFin.isLt
      have hdiv : (x.toNat + y.toNat + carry) / bigNatBase <= 1 := by
        unfold bigNatBase at *; omega
      simp only [listToNat, ih ys _ hdiv]
      rw [u32_mod_base, Nat.mul_add, Nat.mul_add]
      have hdm := Nat.div_add_mod (x.toNat + y.toNat + carry) bigNatBase
      omega

theorem listToNat_addLimbs (xs ys : List UInt32) :
    listToNat (addLimbs xs ys) = listToNat xs + listToNat ys := by
  unfold addLimbs
  rw [listToNat_trimLimbs, listToNat_addLimbsCarry xs ys 0 (Nat.zero_le 1)]
  omega

/-! ### Exactness of `cmpLimbs` and `subLimbs` -/

private theorem listToNat_lt_pow (xs : List UInt32) :
    listToNat xs < bigNatBase ^ xs.length := by
  induction xs with
  | nil => simp [listToNat]
  | cons x xs ih =>
    simp only [listToNat, List.length_cons, Nat.pow_succ]
    have hx : x.toNat < bigNatBase := x.toFin.isLt
    have hmul : bigNatBase * listToNat xs <= bigNatBase * (bigNatBase ^ xs.length - 1) :=
      Nat.mul_le_mul_left bigNatBase (by omega)
    have hpos : 1 <= bigNatBase ^ xs.length := Nat.one_le_pow _ _ (by unfold bigNatBase; omega)
    have hsub : bigNatBase * (bigNatBase ^ xs.length - 1) + bigNatBase =
        bigNatBase ^ xs.length * bigNatBase := by
      have h1 : bigNatBase * (bigNatBase ^ xs.length - 1) + bigNatBase =
          bigNatBase * ((bigNatBase ^ xs.length - 1) + 1) := (Nat.mul_succ _ _).symm
      rw [h1, Nat.sub_add_cancel hpos, Nat.mul_comm]
    omega

private theorem listToNat_append (xs ys : List UInt32) :
    listToNat (xs ++ ys) = listToNat xs + bigNatBase ^ xs.length * listToNat ys := by
  induction xs with
  | nil => simp [listToNat]
  | cons x xs ih =>
    simp only [List.cons_append, listToNat, List.length_cons, ih, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (bigNatBase ^ xs.length) bigNatBase, Nat.mul_assoc]
    omega

private theorem getLast?_append_singleton (xs : List UInt32) (top : UInt32) :
    (xs ++ [top]).getLast? = some top := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : Not (xs ++ [top] = []) := by intro h; cases xs <;> cases h
    rw [List.cons_append, getLast?_cons_nonempty x (xs ++ [top]) hne, ih]

private theorem listToNat_ge_pow_pred (xs : List UInt32)
    (hc : IsCanonicalLimbs xs) (hne : Not (xs = [])) :
    bigNatBase ^ (xs.length - 1) <= listToNat xs := by
  cases hc with
  | inl hnil => exact False.elim (hne hnil)
  | inr hlast =>
    have hrev := List.reverse_reverse xs
    cases h : xs.reverse with
    | nil =>
      have : xs = [] := List.reverse_eq_nil_iff.mp h
      exact False.elim (hne this)
    | cons top rest =>
      have hxs : xs = rest.reverse ++ [top] := by
        rw [<- hrev, h]; simp
      have hgl : xs.getLast? = some top := by
        rw [hxs, getLast?_append_singleton]
      have htopNe : Not (top = 0) := fun h0 => hlast (by rw [hgl, h0])
      have htopPos : 1 <= top.toNat := by
        by_cases h0 : top.toNat = 0
        . exfalso
          apply htopNe
          have hof := UInt32.ofNat_toNat (x := top)
          rw [h0] at hof
          exact hof.symm
        . omega
      rw [hxs, listToNat_append]
      simp only [List.length_append, List.length_reverse, List.length_singleton,
        Nat.add_sub_cancel, listToNat, Nat.mul_zero, Nat.add_zero]
      have hmul : bigNatBase ^ rest.length * 1 <= bigNatBase ^ rest.length * top.toNat :=
        Nat.mul_le_mul_left _ htopPos
      omega

private theorem cmpNat_eq_compare (a b : Nat) : cmpNat a b = compare a b := by
  unfold cmpNat
  by_cases h1 : a < b
  . simp only [h1, ite_true]
    exact (Nat.compare_eq_lt.mpr h1).symm
  . by_cases h2 : b < a
    . simp only [h1, h2, ite_false, ite_true]
      exact (Nat.compare_eq_gt.mpr h2).symm
    . simp only [h1, h2, ite_false]
      exact (Nat.compare_eq_eq.mpr (by omega)).symm

private theorem cmpMsb_exact (rx ry : List UInt32) (hlen : rx.length = ry.length) :
    cmpMsb rx ry = compare (listToNat rx.reverse) (listToNat ry.reverse) := by
  induction rx generalizing ry with
  | nil =>
    cases ry with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ry with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      unfold cmpMsb
      dsimp only
      rw [cmpNat_eq_compare]
      simp only [List.reverse_cons, listToNat_append, listToNat, Nat.mul_zero, Nat.add_zero,
        List.length_reverse, hlen']
      have hxLt : listToNat xs.reverse < bigNatBase ^ ys.length := by
        have h := listToNat_lt_pow xs.reverse
        rw [List.length_reverse, hlen'] at h
        exact h
      have hyLt : listToNat ys.reverse < bigNatBase ^ ys.length := by
        have h := listToNat_lt_pow ys.reverse
        rw [List.length_reverse] at h
        exact h
      cases hcmp : compare x.toNat y.toNat with
      | lt =>
        have hlt : x.toNat < y.toNat := Nat.compare_eq_lt.mp hcmp
        have hmul : bigNatBase ^ ys.length * (x.toNat + 1) <= bigNatBase ^ ys.length * y.toNat :=
          Nat.mul_le_mul_left _ (by omega)
        have hdist : bigNatBase ^ ys.length * (x.toNat + 1) =
            bigNatBase ^ ys.length * x.toNat + bigNatBase ^ ys.length := Nat.mul_succ _ _
        exact (Nat.compare_eq_lt.mpr (by omega)).symm
      | gt =>
        have hgt : y.toNat < x.toNat := Nat.compare_eq_gt.mp hcmp
        have hmul : bigNatBase ^ ys.length * (y.toNat + 1) <= bigNatBase ^ ys.length * x.toNat :=
          Nat.mul_le_mul_left _ (by omega)
        have hdist : bigNatBase ^ ys.length * (y.toNat + 1) =
            bigNatBase ^ ys.length * y.toNat + bigNatBase ^ ys.length := Nat.mul_succ _ _
        exact (Nat.compare_eq_gt.mpr (by omega)).symm
      | eq =>
        have heq : x.toNat = y.toNat := Nat.compare_eq_eq.mp hcmp
        rw [heq, ih ys hlen']
        cases hc2 : compare (listToNat xs.reverse) (listToNat ys.reverse) with
        | lt =>
          have h := Nat.compare_eq_lt.mp hc2
          exact (Nat.compare_eq_lt.mpr (by omega)).symm
        | eq =>
          have h := Nat.compare_eq_eq.mp hc2
          exact (Nat.compare_eq_eq.mpr (by omega)).symm
        | gt =>
          have h := Nat.compare_eq_gt.mp hc2
          exact (Nat.compare_eq_gt.mpr (by omega)).symm

theorem cmpLimbs_exact (xs ys : List UInt32) :
    cmpLimbs xs ys = compare (listToNat xs) (listToNat ys) := by
  unfold cmpLimbs
  dsimp only
  let tx := trimLimbs xs
  let ty := trimLimbs ys
  have htxVal : listToNat tx = listToNat xs := listToNat_trimLimbs xs
  have htyVal : listToNat ty = listToNat ys := listToNat_trimLimbs ys
  have htxCan : IsCanonicalLimbs tx := trimLimbs_canonical xs
  have htyCan : IsCanonicalLimbs ty := trimLimbs_canonical ys
  rw [<- htxVal, <- htyVal, cmpNat_eq_compare]
  cases hc : compare tx.length ty.length with
  | eq =>
    have hlen : tx.length = ty.length := Nat.compare_eq_eq.mp hc
    have hrev : tx.reverse.length = ty.reverse.length := by simp [hlen]
    rw [cmpMsb_exact tx.reverse ty.reverse hrev, List.reverse_reverse, List.reverse_reverse]
  | lt =>
    have hlt : tx.length < ty.length := Nat.compare_eq_lt.mp hc
    have hne : Not (ty = []) := by intro h; rw [h] at hlt; simp at hlt
    have h1 := listToNat_lt_pow tx
    have h2 := listToNat_ge_pow_pred ty htyCan hne
    have hpow : bigNatBase ^ tx.length <= bigNatBase ^ (ty.length - 1) :=
      Nat.pow_le_pow_right (by unfold bigNatBase; omega) (by omega)
    exact (Nat.compare_eq_lt.mpr (by omega)).symm
  | gt =>
    have hgt : ty.length < tx.length := Nat.compare_eq_gt.mp hc
    have hne : Not (tx = []) := by intro h; rw [h] at hgt; simp at hgt
    have h1 := listToNat_lt_pow ty
    have h2 := listToNat_ge_pow_pred tx htxCan hne
    have hpow : bigNatBase ^ ty.length <= bigNatBase ^ (tx.length - 1) :=
      Nat.pow_le_pow_right (by unfold bigNatBase; omega) (by omega)
    exact (Nat.compare_eq_gt.mpr (by omega)).symm

private theorem listToNat_subLimbsBorrow (xs ys : List UInt32) :
    forall borrow, borrow <= 1 -> listToNat ys + borrow <= listToNat xs ->
      listToNat (subLimbsBorrow xs ys borrow) = listToNat xs - listToNat ys - borrow := by
  induction xs generalizing ys with
  | nil =>
    intro borrow _ hle
    simp only [listToNat] at hle
    simp [subLimbsBorrow, listToNat]
  | cons x xs ih =>
    have hx : x.toNat < bigNatBase := x.toFin.isLt
    have hxBase : x.toNat < 4294967296 := hx
    cases ys with
    | nil =>
      intro borrow hb hle
      unfold subLimbsBorrow
      simp only [listToNat] at hle
      split
      . rename_i hge
        have hsub : listToNat [] + 0 <= listToNat xs := by simp [listToNat]
        simp only [listToNat, ih [] 0 (by omega) hsub]
        rw [u32_toNat_ofNat_lt _ (by omega)]
        simp only [Nat.sub_zero]
        omega
      . rename_i hlt
        have hsub : listToNat [] + 1 <= listToNat xs := by
          simp only [listToNat]; unfold bigNatBase at hle; omega
        simp only [listToNat, ih [] 1 (by omega) hsub]
        rw [u32_toNat_ofNat_lt _ (by unfold bigNatBase; omega)]
        simp only [Nat.sub_zero]
        have hxsPos : 1 <= listToNat xs := by simp only [listToNat] at hsub; omega
        have hmul : bigNatBase * (listToNat xs - 1) + bigNatBase = bigNatBase * listToNat xs := by
          have h1 : bigNatBase * (listToNat xs - 1) + bigNatBase =
              bigNatBase * ((listToNat xs - 1) + 1) := (Nat.mul_succ _ _).symm
          rw [h1, Nat.sub_add_cancel hxsPos]
        omega
    | cons y ys =>
      intro borrow hb hle
      have hy : y.toNat < bigNatBase := y.toFin.isLt
      have hyBase : y.toNat < 4294967296 := hy
      unfold subLimbsBorrow
      dsimp only
      simp only [listToNat] at hle
      split
      . rename_i hge
        have hsub : listToNat ys + 0 <= listToNat xs := by
          unfold bigNatBase at hle; omega
        simp only [listToNat, ih ys 0 (by omega) hsub]
        rw [u32_toNat_ofNat_lt _ (by omega)]
        simp only [Nat.sub_zero]
        have hmul : bigNatBase * (listToNat xs - listToNat ys) + bigNatBase * listToNat ys =
            bigNatBase * listToNat xs := by
          rw [<- Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      . rename_i hlt
        have hsub : listToNat ys + 1 <= listToNat xs := by
          unfold bigNatBase at hle; omega
        simp only [listToNat, ih ys 1 (by omega) hsub]
        rw [u32_toNat_ofNat_lt _ (by unfold bigNatBase; omega)]
        have hmul : bigNatBase * (listToNat xs - listToNat ys - 1) +
            bigNatBase * (listToNat ys + 1) = bigNatBase * listToNat xs := by
          rw [<- Nat.mul_add]
          have heq : listToNat xs - listToNat ys - 1 + (listToNat ys + 1) = listToNat xs := by omega
          rw [heq]
        have hmul2 : bigNatBase * (listToNat ys + 1) = bigNatBase * listToNat ys + bigNatBase :=
          Nat.mul_succ _ _
        omega

theorem listToNat_subLimbs (xs ys : List UInt32) :
    listToNat (subLimbs xs ys) = listToNat xs - listToNat ys := by
  unfold subLimbs
  rw [cmpLimbs_exact]
  cases hc : compare (listToNat xs) (listToNat ys) with
  | lt =>
    have hlt := Nat.compare_eq_lt.mp hc
    simp [listToNat]; omega
  | eq =>
    have heq := Nat.compare_eq_eq.mp hc
    rw [listToNat_trimLimbs, listToNat_subLimbsBorrow xs ys 0 (Nat.zero_le 1) (by omega)]
    omega
  | gt =>
    have hgt := Nat.compare_eq_gt.mp hc
    rw [listToNat_trimLimbs, listToNat_subLimbsBorrow xs ys 0 (Nat.zero_le 1) (by omega)]
    omega

theorem subLimbs_canonical (xs ys : List UInt32) :
    IsCanonicalLimbs (subLimbs xs ys) := by
  unfold subLimbs
  cases cmpLimbs xs ys with
  | lt => exact Or.inl rfl
  | eq => exact trimLimbs_canonical _
  | gt => exact trimLimbs_canonical _

/-! ### Exactness of `mulLimbs` -/

private theorem listToNat_mulLimbScalar (xs : List UInt32) (k : UInt32) :
    forall carry, carry < bigNatBase ->
      listToNat (mulLimbScalar xs k carry) = listToNat xs * k.toNat + carry := by
  have hk : k.toNat < bigNatBase := k.toFin.isLt
  induction xs with
  | nil =>
    intro carry hc
    unfold mulLimbScalar
    by_cases h0 : carry = 0
    . subst h0; simp [listToNat]
    . have hb : (carry == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ite_false, listToNat]
      rw [u32_toNat_ofNat_lt carry hc]
      omega
  | cons x xs ih =>
    intro carry hc
    have hx : x.toNat < bigNatBase := x.toFin.isLt
    have hprod : x.toNat * k.toNat + carry < bigNatBase * bigNatBase := by
      have h1 : x.toNat * k.toNat <= (bigNatBase - 1) * (bigNatBase - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      unfold bigNatBase at *; omega
    have hdiv : (x.toNat * k.toNat + carry) / bigNatBase < bigNatBase := by
      unfold bigNatBase at *; omega
    unfold mulLimbScalar
    dsimp only
    simp only [listToNat, ih _ hdiv]
    rw [u32_mod_base]
    have hdm := Nat.div_add_mod (x.toNat * k.toNat + carry) bigNatBase
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega

theorem listToNat_mulLimbs (xs ys : List UInt32) :
    listToNat (mulLimbs xs ys) = listToNat xs * listToNat ys := by
  induction xs with
  | nil => simp [mulLimbs, listToNat]
  | cons x xs ih =>
    unfold mulLimbs
    dsimp only
    rw [listToNat_addLimbs, listToNat_mulLimbScalar ys x 0 (by unfold bigNatBase; omega)]
    simp only [listToNat, ih, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_comm (listToNat ys) x.toNat, Nat.mul_assoc]
    have h0 : (0 : UInt32).toNat = 0 := rfl
    rw [h0]
    omega

theorem mulLimbs_canonical (xs ys : List UInt32) :
    IsCanonicalLimbs (mulLimbs xs ys) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x xs => exact trimLimbs_canonical _

/-! ### Exactness of `divModLimbs` (binary long division) -/

private theorem listToNat_shiftLeftBitCarry (xs : List UInt32) :
    forall carry, carry <= 1 ->
      listToNat (shiftLeftBitCarry xs carry) = 2 * listToNat xs + carry := by
  induction xs with
  | nil =>
    intro carry hc
    unfold shiftLeftBitCarry
    by_cases h0 : carry = 0
    . subst h0; simp [listToNat]
    . have hb : (carry == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ite_false, listToNat]
      rw [u32_toNat_ofNat_lt carry (by omega)]
      omega
  | cons x xs ih =>
    intro carry hc
    have hx : x.toNat < bigNatBase := x.toFin.isLt
    have hdiv : (2 * x.toNat + carry) / bigNatBase <= 1 := by unfold bigNatBase at *; omega
    unfold shiftLeftBitCarry
    dsimp only
    simp only [listToNat, ih _ hdiv]
    rw [u32_mod_base, Nat.mul_add]
    have hdm := Nat.div_add_mod (2 * x.toNat + carry) bigNatBase
    rw [Nat.mul_left_comm]
    omega

private theorem listToNat_shiftLeftBit (xs : List UInt32) (b : Bool) :
    listToNat (shiftLeftBit xs b) = 2 * listToNat xs + (if b then 1 else 0) := by
  unfold shiftLeftBit
  rw [listToNat_trimLimbs, listToNat_shiftLeftBitCarry xs _ (by cases b <;> simp)]

/-- Accumulate a MSB-first bit stream into `Nat` starting from `acc`. -/
def bitsMsbAcc : List Bool -> Nat -> Nat
  | [], acc => acc
  | b :: bs, acc => bitsMsbAcc bs (2 * acc + (if b then 1 else 0))

private theorem bitsMsbAcc_append (bs1 bs2 : List Bool) (acc : Nat) :
    bitsMsbAcc (bs1 ++ bs2) acc = bitsMsbAcc bs2 (bitsMsbAcc bs1 acc) := by
  induction bs1 generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih _

private theorem bit_decide_eq_mod2 (q : Nat) :
    (if decide (q % 2 = 1) = true then 1 else 0) = q % 2 := by
  have hmod2 : q % 2 < 2 := Nat.mod_lt q (by omega)
  by_cases h1 : q % 2 = 1
  . rw [h1]; rfl
  . have h0 : q % 2 = 0 := by omega
    rw [h0]; rfl

private theorem bitsMsbAcc_wordBits (w : UInt32) (acc : Nat) :
    bitsMsbAcc (wordBitsMsb w) acc = bigNatBase * acc + w.toNat := by
  have hw : w.toNat < 2 ^ 32 := w.toFin.isLt
  have hgen : forall k a, k <= 32 ->
      bitsMsbAcc ((List.range k).map (fun i => decide ((w.toNat / (2 ^ (31 - i))) % 2 = 1))) a =
      2 ^ k * a + w.toNat / (2 ^ (32 - k)) := by
    intro k
    induction k with
    | zero =>
      intro a _
      simp only [List.range_zero, List.map_nil, bitsMsbAcc, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
      have h0 : w.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt hw
      omega
    | succ k ih =>
      intro a hk
      rw [List.range_succ, List.map_append, bitsMsbAcc_append, ih a (by omega)]
      simp only [List.map_cons, List.map_nil, bitsMsbAcc]
      have hpow : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
        have h1 : 32 - k = (32 - (k + 1)) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      have hexp : 31 - k = 32 - (k + 1) := by omega
      rw [hexp]
      have hdiv2 : w.toNat / 2 ^ (32 - k) = (w.toNat / 2 ^ (32 - (k + 1))) / 2 := by
        rw [hpow, Nat.mul_comm, Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (w.toNat / 2 ^ (32 - (k + 1))) 2
      rw [bit_decide_eq_mod2, hdiv2, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      omega
  have h32 := hgen 32 acc (Nat.le_refl 32)
  unfold wordBitsMsb bigNatBase
  simpa using h32

private theorem bitsMsbAcc_limbsToBitsMsb (xs : List UInt32) :
    forall acc, bitsMsbAcc (limbsToBitsMsb xs) acc =
      bigNatBase ^ xs.length * acc + listToNat xs := by
  induction xs with
  | nil => intro acc; simp [limbsToBitsMsb, bitsMsbAcc, listToNat]
  | cons x xs ih =>
    intro acc
    unfold limbsToBitsMsb
    rw [List.reverse_cons, List.flatMap_append, bitsMsbAcc_append]
    change bitsMsbAcc (List.flatMap wordBitsMsb [x]) (bitsMsbAcc (limbsToBitsMsb xs) acc) = _
    rw [ih acc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [bitsMsbAcc_wordBits, List.length_cons, listToNat, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (bigNatBase ^ xs.length) bigNatBase, Nat.mul_assoc]
    omega

private theorem divModLoop_inv (ys : List UInt32) (hyPos : 0 < listToNat ys) :
    forall bs q r, listToNat r < listToNat ys ->
      let res := divModLoop ys bs q r
      IsCanonicalLimbs res.1 /\ IsCanonicalLimbs res.2 /\
      listToNat res.2 < listToNat ys /\
      listToNat res.1 * listToNat ys + listToNat res.2 =
        bitsMsbAcc bs (listToNat q * listToNat ys + listToNat r) := by
  intro bs
  induction bs with
  | nil =>
    intro q r hr
    simp only [divModLoop, bitsMsbAcc, listToNat_trimLimbs]
    exact And.intro (trimLimbs_canonical q) (And.intro (trimLimbs_canonical r) (And.intro hr trivial))
  | cons b bs ih =>
    intro q r hr
    unfold divModLoop divModBitStep
    dsimp only
    rw [cmpLimbs_exact]
    cases hc : compare (listToNat (shiftLeftBit r b)) (listToNat ys) with
    | lt =>
      have hlt := Nat.compare_eq_lt.mp hc
      have hsub := ih (shiftLeftBit q false) (shiftLeftBit r b) hlt
      refine And.intro hsub.1 (And.intro hsub.2.1 (And.intro hsub.2.2.1 ?_))
      rw [hsub.2.2.2]
      simp only [bitsMsbAcc]
      congr 1
      rw [listToNat_shiftLeftBit q false, listToNat_shiftLeftBit r b]
      cases b <;> simp <;> rw [Nat.mul_assoc] <;> omega
    | eq =>
      have heq := Nat.compare_eq_eq.mp hc
      have hr1 := listToNat_shiftLeftBit r b
      have hrNew : listToNat (subLimbs (shiftLeftBit r b) ys) < listToNat ys := by
        rw [listToNat_subLimbs]; omega
      have hsub := ih (shiftLeftBit q true) (subLimbs (shiftLeftBit r b) ys) hrNew
      refine And.intro hsub.1 (And.intro hsub.2.1 (And.intro hsub.2.2.1 ?_))
      rw [hsub.2.2.2]
      simp only [bitsMsbAcc]
      congr 1
      rw [listToNat_shiftLeftBit q true, listToNat_subLimbs, hr1]
      rw [Nat.add_mul, Nat.mul_assoc]
      cases b
      . simp only [Bool.false_eq_true, ite_false, ite_true, Nat.one_mul]
        rw [hr1] at heq
        simp only [Bool.false_eq_true, ite_false] at heq
        omega
      . simp only [ite_true, Nat.one_mul]
        rw [hr1] at heq
        simp only [ite_true] at heq
        omega
    | gt =>
      have hgt := Nat.compare_eq_gt.mp hc
      have hr1 := listToNat_shiftLeftBit r b
      have hrNew : listToNat (subLimbs (shiftLeftBit r b) ys) < listToNat ys := by
        rw [listToNat_subLimbs]
        cases b <;> simp at hr1 <;> omega
      have hsub := ih (shiftLeftBit q true) (subLimbs (shiftLeftBit r b) ys) hrNew
      refine And.intro hsub.1 (And.intro hsub.2.1 (And.intro hsub.2.2.1 ?_))
      rw [hsub.2.2.2]
      simp only [bitsMsbAcc]
      congr 1
      rw [listToNat_shiftLeftBit q true, listToNat_subLimbs, hr1]
      rw [Nat.add_mul, Nat.mul_assoc]
      cases b
      . simp only [Bool.false_eq_true, ite_false, ite_true, Nat.one_mul]
        rw [hr1] at hgt
        simp only [Bool.false_eq_true, ite_false] at hgt
        omega
      . simp only [ite_true, Nat.one_mul]
        rw [hr1] at hgt
        simp only [ite_true] at hgt
        omega

private theorem nat_div_mod_unique (x y q r : Nat)
    (hr : r < y) (heq : q * y + r = x) :
    q = x / y /\ r = x % y := by
  have hy : 0 < y := by omega
  have h1 : x / y = q := by
    rw [<- heq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left r q hy, Nat.div_eq_of_lt hr]
    omega
  have h2 : x % y = r := by
    rw [<- heq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact And.intro h1.symm h2.symm

theorem divModLimbs_exact (xs ys : List UInt32) :
    let res := divModLimbs xs ys
    IsCanonicalLimbs res.1 /\ IsCanonicalLimbs res.2 /\
    listToNat res.1 = listToNat xs / listToNat ys /\
    listToNat res.2 = listToNat xs % listToNat ys := by
  unfold divModLimbs
  dsimp only
  cases hty : trimLimbs ys with
  | nil =>
    have hy0 : listToNat ys = 0 := by rw [<- listToNat_trimLimbs ys, hty]; rfl
    simp only [List.isEmpty_nil, ite_true]
    exact And.intro (Or.inl rfl) (And.intro (trimLimbs_canonical xs)
      (And.intro (by simp [hy0, listToNat]) (by rw [listToNat_trimLimbs, hy0]; simp)))
  | cons y0 ys' =>
    have hne : Not (y0 :: ys' = []) := fun h => by cases h
    have hcan := trimLimbs_canonical ys
    rw [hty] at hcan
    have hge := listToNat_ge_pow_pred (y0 :: ys') hcan hne
    have hpowPos : 1 <= bigNatBase ^ ((y0 :: ys').length - 1) :=
      Nat.one_le_pow _ _ (by unfold bigNatBase; omega)
    have hyPos : 0 < listToNat (y0 :: ys') := by omega
    have hZeroLt : listToNat [] < listToNat (y0 :: ys') := by
      change 0 < listToNat (y0 :: ys'); exact hyPos
    have hInv := divModLoop_inv (y0 :: ys') hyPos (limbsToBitsMsb xs) [] [] hZeroLt
    have hAcc := bitsMsbAcc_limbsToBitsMsb xs 0
    simp only [Nat.mul_zero, Nat.zero_add] at hAcc
    have hEq := hInv.2.2.2
    simp only [listToNat, Nat.zero_mul, Nat.add_zero] at hEq
    rw [hAcc] at hEq
    have hUniq := nat_div_mod_unique (listToNat xs) (listToNat (y0 :: ys')) _ _ hInv.2.2.1 hEq
    have hyEq : listToNat (y0 :: ys') = listToNat ys := by
      rw [<- hty, listToNat_trimLimbs]
    rw [hyEq] at hUniq
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    exact And.intro hInv.1 (And.intro hInv.2.1 hUniq)

/-! ### Top-level flat-arena `BigNatSlice` exactness theorems -/

theorem bignat_from_nat_exact
    (hInv : BumpInv m b)
    (hOk : bignatFromNat m b n = .ok (h, m', b')) :
    BumpInv m' b' /\ BigNatCanonical m' h /\ limbsToNat m' h.off h.len = n := by
  have he := natToLimbs_exact n
  have hs := storeLimbs_exact hInv he.2 hOk
  exact And.intro hs.1 (And.intro hs.2.1 (by rw [hs.2.2.1, he.1]))

theorem bignat_add_exact
    (hInv : BumpInv m b)
    (hOk : bignatAdd m b x y = .ok (z, m', b')) :
    BumpInv m' b' /\ BigNatCanonical m' z /\
    limbsToNat m' z.off z.len = limbsToNat m x.off x.len + limbsToNat m y.off y.len := by
  have hs := storeLimbs_exact hInv (trimLimbs_canonical _) hOk
  refine And.intro hs.1 (And.intro hs.2.1 ?_)
  rw [hs.2.2.1, listToNat_trimLimbs, listToNat_addLimbsCarry _ _ 0 (Nat.zero_le 1),
      <- limbsToNat_eq_listToNat, <- limbsToNat_eq_listToNat]
  omega

theorem bignat_sub_exact
    (hInv : BumpInv m b)
    (hOk : bignatSub m b x y = .ok (z, m', b')) :
    BumpInv m' b' /\ BigNatCanonical m' z /\
    limbsToNat m' z.off z.len = limbsToNat m x.off x.len - limbsToNat m y.off y.len := by
  have hs := storeLimbs_exact hInv (subLimbs_canonical _ _) hOk
  refine And.intro hs.1 (And.intro hs.2.1 ?_)
  rw [hs.2.2.1, listToNat_subLimbs, <- limbsToNat_eq_listToNat, <- limbsToNat_eq_listToNat]

theorem bignat_mul_exact
    (hInv : BumpInv m b)
    (hOk : bignatMul m b x y = .ok (z, m', b')) :
    BumpInv m' b' /\ BigNatCanonical m' z /\
    limbsToNat m' z.off z.len = limbsToNat m x.off x.len * limbsToNat m y.off y.len := by
  have hs := storeLimbs_exact hInv (mulLimbs_canonical _ _) hOk
  refine And.intro hs.1 (And.intro hs.2.1 ?_)
  rw [hs.2.2.1, listToNat_mulLimbs, <- limbsToNat_eq_listToNat, <- limbsToNat_eq_listToNat]

theorem bignat_div_mod_exact
    (hInv : BumpInv m b)
    (hOk : bignatDivMod m b x y = .ok (q, r, m', b')) :
    BumpInv m' b' /\ BigNatCanonical m' q /\ BigNatCanonical m' r /\
    limbsToNat m' q.off q.len = limbsToNat m x.off x.len / limbsToNat m y.off y.len /\
    limbsToNat m' r.off r.len = limbsToNat m x.off x.len % limbsToNat m y.off y.len := by
  unfold bignatDivMod at hOk
  dsimp only at hOk
  have hdm := divModLimbs_exact (readWords m x.off x.len) (readWords m y.off y.len)
  cases hq : storeLimbs m b (divModLimbs (readWords m x.off x.len) (readWords m y.off y.len)).1 with
  | error e => rw [hq] at hOk; cases hOk
  | ok res1 =>
    cases res1 with
    | mk qh rest1 =>
      cases rest1 with
      | mk m1 b1 =>
        rw [hq] at hOk
        dsimp only at hOk
        cases hr : storeLimbs m1 b1 (divModLimbs (readWords m x.off x.len) (readWords m y.off y.len)).2 with
        | error e => rw [hr] at hOk; cases hOk
        | ok res2 =>
          cases res2 with
          | mk rh rest2 =>
            cases rest2 with
            | mk m2 b2 =>
              rw [hr] at hOk
              dsimp only at hOk
              injection hOk with hP; injection hP with hqEq hR1
              injection hR1 with hrEq hR2; injection hR2 with hmEq hbEq
              subst hqEq; subst hrEq; subst hmEq; subst hbEq
              have hs1 := storeLimbs_exact hInv hdm.1 hq
              have hs2 := storeLimbs_exact hs1.1 hdm.2.1 hr
              have hqBound : qh.off + qh.len <= b1.top := by
                unfold storeLimbs at hq
                cases hba : bumpAlloc m b _ with
                | error _ => rw [hba] at hq; cases hq
                | ok ares =>
                  cases ares with
                  | mk off arest =>
                    cases arest with
                    | mk ma ba =>
                      rw [hba] at hq; dsimp only at hq
                      injection hq with h1; injection h1 with h2 h3; injection h3 with _ h4
                      subst h2; subst h4
                      have hsound := bump_alloc_sound hInv hba
                      dsimp only; omega
              have hqAgree : forall i, qh.off <= i /\ i < qh.off + qh.len -> m2[i]? = m1[i]? :=
                fun i hi => hs2.2.2.2 i (by omega)
              have hqCan2 : BigNatCanonical m2 qh := by
                have hSize2 : m2.size = m1.size := by
                  unfold storeLimbs at hr
                  cases hba : bumpAlloc m1 b1 _ with
                  | error _ => rw [hba] at hr; cases hr
                  | ok ares =>
                    cases ares with
                    | mk off arest =>
                      cases arest with
                      | mk ma ba =>
                        rw [hba] at hr; dsimp only at hr
                        injection hr with h1; injection h1 with _ h2; injection h2 with h3 _
                        subst h3
                        rw [writeWords_size, (bump_alloc_sound hs1.1 hba).2.2.2.1]
                refine And.intro (by rw [hSize2]; exact hs1.2.1.1) ?_
                cases hs1.2.1.2 with
                | inl h0 => exact Or.inl h0
                | inr hnz =>
                  by_cases hlen0 : qh.len = 0
                  . exact Or.inl hlen0
                  . right
                    have hpos : 0 < qh.len := by omega
                    rw [readWord_congr_getElem? m2 m1 (qh.off + qh.len - 1)
                      (hqAgree _ (And.intro (by omega) (by omega)))]
                    exact hnz
              have hqVal2 : limbsToNat m2 qh.off qh.len = limbsToNat m1 qh.off qh.len := by
                rw [limbsToNat_eq_listToNat, limbsToNat_eq_listToNat,
                    readWords_congr m2 m1 qh.off qh.len hqAgree]
              refine And.intro hs2.1 (And.intro hqCan2 (And.intro hs2.2.1 (And.intro ?_ ?_)))
              . rw [hqVal2, hs1.2.2.1, hdm.2.2.1, <- limbsToNat_eq_listToNat, <- limbsToNat_eq_listToNat]
              . rw [hs2.2.2.1, hdm.2.2.2, <- limbsToNat_eq_listToNat, <- limbsToNat_eq_listToNat]

theorem bignat_cmp_exact (m : Mem) (x y : BigNatHandle) :
    bignatCmp m x y = compare (limbsToNat m x.off x.len) (limbsToNat m y.off y.len) := by
  unfold bignatCmp
  rw [cmpLimbs_exact, <- limbsToNat_eq_listToNat, <- limbsToNat_eq_listToNat]

end LambKernel.Arena
