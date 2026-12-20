import LambKernel.Arena.WordMem

/-!
Primitive 6: `EnvTable` over flat `Array UInt32`.
Append-only monotonic kernel declaration environment mapping `NameId -> DeclRecord`
with duplicate-name rejection (`ErrorKind.alreadyDeclared`), monotonic extension
`EnvExtends`, and full frame preservation.
-/

namespace LambKernel.Arena

/-- Declaration kind matching Lean 4 kernel constants. -/
inductive DeclKind where
  | axiomDecl
  | definition
  | theoremDecl
  | opaqueDecl
  | quot
  | inductiveDecl
  | constructorDecl
  | recursor
  deriving DecidableEq, Repr, Inhabited

/-- Declaration safety classification. -/
inductive Safety where
  | safe
  | unsafeDecl
  | partialDecl
  deriving DecidableEq, Repr, Inhabited

/-- Reducibility hint classification. -/
inductive HintKind where
  | opaqueHint
  | abbrevHint
  | regularHint
  deriving DecidableEq, Repr, Inhabited

/-- Fixed-size declaration record stored in `EnvTable`. -/
structure DeclRecord where
  name : UInt32
  kind : DeclKind
  safety : Safety
  hintKind : HintKind
  hintHeight : UInt32
  ty : UInt32
  val : UInt32
  numParams : UInt32
  numIndices : UInt32
  numFields : UInt32
  auxOff : UInt32
  auxLen : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Word stride per declaration record (10 words). -/
def envStride : Nat := 10

def DeclKind.toNat : DeclKind -> Nat
  | .axiomDecl => 0
  | .definition => 1
  | .theoremDecl => 2
  | .opaqueDecl => 3
  | .quot => 4
  | .inductiveDecl => 5
  | .constructorDecl => 6
  | .recursor => 7

def DeclKind.decodeNat : Nat -> Option DeclKind
  | 0 => some .axiomDecl
  | 1 => some .definition
  | 2 => some .theoremDecl
  | 3 => some .opaqueDecl
  | 4 => some .quot
  | 5 => some .inductiveDecl
  | 6 => some .constructorDecl
  | 7 => some .recursor
  | _ => none

def Safety.toNat : Safety -> Nat
  | .safe => 0
  | .unsafeDecl => 1
  | .partialDecl => 2

def Safety.decodeNat : Nat -> Option Safety
  | 0 => some .safe
  | 1 => some .unsafeDecl
  | 2 => some .partialDecl
  | _ => none

def HintKind.toNat : HintKind -> Nat
  | .opaqueHint => 0
  | .abbrevHint => 1
  | .regularHint => 2

def HintKind.decodeNat : Nat -> Option HintKind
  | 0 => some .opaqueHint
  | 1 => some .abbrevHint
  | 2 => some .regularHint
  | _ => none

/-- Pack `(kind, safety, hintKind)` into a single `UInt32` metadata word. -/
def packDeclMeta (k : DeclKind) (s : Safety) (h : HintKind) : UInt32 :=
  UInt32.ofNat (k.toNat + 16 * (s.toNat + 4 * h.toNat))

/-- Encode a `DeclRecord` into 10 `UInt32` words. -/
def encodeDecl (r : DeclRecord) : List UInt32 :=
  [r.name, packDeclMeta r.kind r.safety r.hintKind, r.hintHeight, r.ty, r.val,
   r.numParams, r.numIndices, r.numFields, r.auxOff, r.auxLen]

/-- Decode a 10-word slot starting at `off` into `Option DeclRecord`. -/
def decodeDeclAt (m : Mem) (off : Nat) : Option DeclRecord :=
  let metaW := (readWord m (off + 1)).toNat
  match DeclKind.decodeNat (metaW % 16) with
  | none => none
  | some k =>
    match Safety.decodeNat ((metaW / 16) % 4) with
    | none => none
    | some s =>
      match HintKind.decodeNat ((metaW / 64) % 4) with
      | none => none
      | some h =>
        some {
          name := readWord m off, kind := k, safety := s, hintKind := h,
          hintHeight := readWord m (off + 2), ty := readWord m (off + 3),
          val := readWord m (off + 4), numParams := readWord m (off + 5),
          numIndices := readWord m (off + 6), numFields := readWord m (off + 7),
          auxOff := readWord m (off + 8), auxLen := readWord m (off + 9)
        }

/-- Flat-arena state for `EnvTable`. -/
structure EnvState where
  base : Nat
  cap : Nat
  count : Nat
  epoch : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Memory region owned by `EnvTable`. -/
def EnvState.region (env : EnvState) : Region :=
  Region.mk env.base (envStride * env.cap)

/-- Slot offset for declaration index `i`. -/
def envSlotOff (env : EnvState) (i : Nat) : Nat :=
  env.base + envStride * i

/-- Initialize an empty `EnvTable` at `[base, base + 10 * cap)`. -/
def envInit (base cap : Nat) : EnvState :=
  { base := base, cap := cap, count := 0, epoch := 0 }

/-- Scan slots `0..k` for `nameId`. -/
def envLookupAux (m : Mem) (env : EnvState) (nameId : UInt32) : Nat -> Option DeclRecord
  | 0 => none
  | k + 1 =>
    if readWord m (envSlotOff env k) == nameId then
      decodeDeclAt m (envSlotOff env k)
    else
      envLookupAux m env nameId k

/-- Lookup a declaration by canonical `NameId`. -/
def envLookup (m : Mem) (env : EnvState) (nameId : UInt32) : Option DeclRecord :=
  envLookupAux m env nameId env.count

/-- Insert a new declaration; rejects duplicates with `alreadyDeclared` and full tables with `arenaOom`. -/
def envInsert (m : Mem) (env : EnvState) (rec : DeclRecord) :
    Except ErrorKind (Prod Mem EnvState) :=
  match envLookup m env rec.name with
  | some _ => .error .alreadyDeclared
  | none =>
    if env.count < env.cap then
      .ok (writeWords m (envSlotOff env env.count) (encodeDecl rec),
           { env with count := env.count + 1, epoch := env.epoch + 1 })
    else .error .arenaOom

/-- Monotonic environment extension predicate. -/
def EnvExtends (m1 : Mem) (e1 : EnvState) (m2 : Mem) (e2 : EnvState) : Prop :=
  e1.count <= e2.count /\
  e1.epoch <= e2.epoch /\
  forall n d, envLookup m1 e1 n = some d -> envLookup m2 e2 n = some d

/-- Representation invariant for `EnvTable`. -/
structure EnvInv (m : Mem) (env : EnvState) : Prop where
  countCap : env.count <= env.cap
  inBounds : env.base + envStride * env.cap <= m.size
  slotsValid : forall i, i < env.count -> (decodeDeclAt m (envSlotOff env i)).isSome = true
  uniqueNames : forall i j, i < env.count -> j < env.count ->
    readWord m (envSlotOff env i) = readWord m (envSlotOff env j) -> i = j

/-! ### Encoding round-trip & environment soundness proofs -/

private theorem packDeclMeta_toNat (k : DeclKind) (s : Safety) (h : HintKind) :
    (packDeclMeta k s h).toNat = k.toNat + 16 * (s.toNat + 4 * h.toNat) := by
  unfold packDeclMeta
  apply u32_toNat_ofNat_lt
  cases k <;> cases s <;> cases h <;> decide

theorem decodeDeclAt_writeWords_encodeDecl (m : Mem) (off : Nat) (rec : DeclRecord)
    (hb : off + envStride <= m.size) :
    decodeDeclAt (writeWords m off (encodeDecl rec)) off = some rec := by
  have hlen : (encodeDecl rec).length = envStride := rfl
  have hb' : off + (encodeDecl rec).length <= m.size := by rw [hlen]; exact hb
  have r : forall j (hj : j < 10),
      readWord (writeWords m off (encodeDecl rec)) (off + j) = (encodeDecl rec)[j] :=
    fun j hj => readWord_writeWords_in m off j (encodeDecl rec) hj hb'
  unfold decodeDeclAt
  have r0 := r 0 (by omega); simp only [Nat.add_zero] at r0
  rw [r0, r 1 (by omega), r 2 (by omega), r 3 (by omega), r 4 (by omega),
      r 5 (by omega), r 6 (by omega), r 7 (by omega), r 8 (by omega), r 9 (by omega)]
  simp only [encodeDecl, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [packDeclMeta_toNat]
  cases rec with
  | mk name kind safety hintKind hintHeight ty val numParams numIndices numFields auxOff auxLen =>
    dsimp only
    cases kind <;> cases safety <;> cases hintKind <;> rfl

theorem decodeDeclAt_congr (m1 m2 : Mem) (off : Nat)
    (h : forall j, j < envStride -> readWord m1 (off + j) = readWord m2 (off + j)) :
    decodeDeclAt m1 off = decodeDeclAt m2 off := by
  unfold decodeDeclAt
  have r0 := h 0 (by unfold envStride; omega); simp only [Nat.add_zero] at r0
  rw [r0, h 1 (by unfold envStride; omega), h 2 (by unfold envStride; omega),
      h 3 (by unfold envStride; omega), h 4 (by unfold envStride; omega),
      h 5 (by unfold envStride; omega), h 6 (by unfold envStride; omega),
      h 7 (by unfold envStride; omega), h 8 (by unfold envStride; omega),
      h 9 (by unfold envStride; omega)]

private theorem envLookupAux_congr (m1 m2 : Mem) (e1 e2 : EnvState) (n : UInt32)
    (hBase : e1.base = e2.base)
    (hRead : forall i j, i < k -> j < envStride ->
      readWord m1 (envSlotOff e1 i + j) = readWord m2 (envSlotOff e2 i + j)) :
    envLookupAux m1 e1 n k = envLookupAux m2 e2 n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold envLookupAux
    have r0 := hRead k 0 (Nat.lt_succ_self k) (by unfold envStride; omega)
    simp only [Nat.add_zero] at r0
    rw [r0]
    split
    . have hoff : envSlotOff e1 k = envSlotOff e2 k := by unfold envSlotOff; rw [hBase]
      rw [hoff]
      apply decodeDeclAt_congr
      intro j hj
      have hr := hRead k j (Nat.lt_succ_self k) hj
      rw [hoff] at hr
      exact hr
    . exact ih (fun i j hi hj => hRead i j (by omega) hj)

private theorem envLookupAux_none_iff (m : Mem) (env : EnvState) (n : UInt32) :
    forall k, k <= env.count ->
      (forall i, i < k -> (decodeDeclAt m (envSlotOff env i)).isSome = true) ->
      (envLookupAux m env n k = none <-> forall i, i < k -> Not (readWord m (envSlotOff env i) = n)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact Iff.intro (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)) (fun _ => rfl)
  | succ k ih =>
    intro hk hval
    unfold envLookupAux
    constructor
    . intro h i hi
      by_cases heq : readWord m (envSlotOff env k) = n
      . have hb : (readWord m (envSlotOff env k) == n) = true := beq_iff_eq.mpr heq
        simp only [hb, ite_true] at h
        have hv := hval k (Nat.lt_succ_self k)
        rw [h] at hv
        cases hv
      . have hb : (readWord m (envSlotOff env k) == n) = false := beq_false_of_ne heq
        simp only [hb, Bool.false_eq_true, ite_false] at h
        by_cases hik : i = k
        . subst hik; exact heq
        . exact (ih (by omega) (fun j hj => hval j (by omega))).mp h i (by omega)
    . intro hall
      have hne := hall k (Nat.lt_succ_self k)
      have hb : (readWord m (envSlotOff env k) == n) = false := beq_false_of_ne hne
      simp only [hb, Bool.false_eq_true, ite_false]
      exact (ih (by omega) (fun j hj => hval j (by omega))).mpr (fun j hj => hall j (by omega))

theorem env_init_inv (m : Mem) (base cap : Nat) (hb : base + envStride * cap <= m.size) :
    EnvInv m (envInit base cap) :=
  { countCap := Nat.zero_le cap
    inBounds := hb
    slotsValid := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
    uniqueNames := fun _ _ hi => False.elim (Nat.not_lt_zero _ hi) }

theorem env_insert_duplicate_fails (m : Mem) (env : EnvState) (rec : DeclRecord)
    (hDup : envLookup m env rec.name = some d) :
    envInsert m env rec = .error .alreadyDeclared := by
  simp [envInsert, hDup]

theorem env_insert_oom_fails (m : Mem) (env : EnvState) (rec : DeclRecord)
    (hNone : envLookup m env rec.name = none) (hFull : env.cap <= env.count) :
    envInsert m env rec = .error .arenaOom := by
  have hNot : Not (env.count < env.cap) := by omega
  simp [envInsert, hNone, hNot]

theorem env_insert_unique_and_monotonic
    (hInv : EnvInv m env)
    (hOk : envInsert m env rec = .ok (m', env')) :
    EnvInv m' env' /\
    envLookup m env rec.name = none /\
    envLookup m' env' rec.name = some rec /\
    (forall n, Not (n = rec.name) -> envLookup m' env' n = envLookup m env n) /\
    EnvExtends m env m' env' := by
  unfold envInsert at hOk
  cases hLk : envLookup m env rec.name with
  | some _ => rw [hLk] at hOk; cases hOk
  | none =>
    rw [hLk] at hOk
    dsimp only at hOk
    split at hOk
    . rename_i hCap
      injection hOk with hPair
      injection hPair with hMem hEnv
      subst hMem; subst hEnv
      let m1 := writeWords m (envSlotOff env env.count) (encodeDecl rec)
      let env1 : EnvState := { env with count := env.count + 1, epoch := env.epoch + 1 }
      have hSize : m1.size = m.size := writeWords_size m _ _
      have hReadOld : forall i j, i < env.count -> j < envStride ->
          readWord m1 (envSlotOff env i + j) = readWord m (envSlotOff env i + j) := by
        intro i j hi hj
        exact readWord_writeWords_outside m (envSlotOff env env.count) (envSlotOff env i + j)
          (encodeDecl rec) (Or.inl (by unfold envSlotOff envStride at *; omega))
      have hBoundNew : envSlotOff env env.count + envStride <= m.size := by
        have := hInv.inBounds
        unfold envSlotOff envStride at *; omega
      have hDecNew : decodeDeclAt m1 (envSlotOff env env.count) = some rec :=
        decodeDeclAt_writeWords_encodeDecl m (envSlotOff env env.count) rec hBoundNew
      have hNameNew : readWord m1 (envSlotOff env env.count) = rec.name := by
        dsimp only [m1]
        have r0 := readWord_writeWords_in m (envSlotOff env env.count) 0 (encodeDecl rec)
          (by simp [encodeDecl]) (by exact hBoundNew)
        simp only [Nat.add_zero] at r0
        rw [r0]
        rfl
      have hNoneOld : forall i, i < env.count -> Not (readWord m (envSlotOff env i) = rec.name) :=
        (envLookupAux_none_iff m env rec.name env.count (Nat.le_refl _) hInv.slotsValid).mp hLk
      have hInv' : EnvInv m1 env1 := by
        refine {
          countCap := by dsimp [env1]; omega
          inBounds := by rw [hSize]; exact hInv.inBounds
          slotsValid := ?_
          uniqueNames := ?_
        }
        . intro i hi
          have hoff : envSlotOff env1 i = envSlotOff env i := rfl
          rw [hoff]
          by_cases heq : i = env.count
          . subst heq; rw [hDecNew]; rfl
          . have hiOld : i < env.count := by dsimp [env1] at hi; omega
            rw [decodeDeclAt_congr m1 m (envSlotOff env i) (fun j hj => hReadOld i j hiOld hj)]
            exact hInv.slotsValid i hiOld
        . intro i j hi hj hEq
          have hoffi : envSlotOff env1 i = envSlotOff env i := rfl
          have hoffj : envSlotOff env1 j = envSlotOff env j := rfl
          rw [hoffi, hoffj] at hEq
          by_cases ci : i = env.count
          . by_cases cj : j = env.count
            . rw [ci, cj]
            . subst ci
              have hjOld : j < env.count := by dsimp [env1] at hj; omega
              have r0 := hReadOld j 0 hjOld (by unfold envStride; omega); simp only [Nat.add_zero] at r0
              rw [hNameNew, r0] at hEq
              exact False.elim (hNoneOld j hjOld hEq.symm)
          . by_cases cj : j = env.count
            . subst cj
              have hiOld : i < env.count := by dsimp [env1] at hi; omega
              have r0 := hReadOld i 0 hiOld (by unfold envStride; omega); simp only [Nat.add_zero] at r0
              rw [r0, hNameNew] at hEq
              exact False.elim (hNoneOld i hiOld hEq)
            . have hiOld : i < env.count := by dsimp [env1] at hi; omega
              have hjOld : j < env.count := by dsimp [env1] at hj; omega
              have r0i := hReadOld i 0 hiOld (by unfold envStride; omega); simp only [Nat.add_zero] at r0i
              have r0j := hReadOld j 0 hjOld (by unfold envStride; omega); simp only [Nat.add_zero] at r0j
              rw [r0i, r0j] at hEq
              exact hInv.uniqueNames i j hiOld hjOld hEq
      have hLkNew : envLookup m1 env1 rec.name = some rec := by
        unfold envLookup
        dsimp only [env1]
        unfold envLookupAux
        have hoff : envSlotOff env1 env.count = envSlotOff env env.count := rfl
        rw [hoff, hNameNew]
        simp [hDecNew]
      have hLkOther : forall n, Not (n = rec.name) -> envLookup m1 env1 n = envLookup m env n := by
        intro n hne
        change envLookupAux m1 env1 n (env.count + 1) = envLookupAux m env n env.count
        have hstep : envLookupAux m1 env1 n (env.count + 1) =
            if readWord m1 (envSlotOff env1 env.count) == n then
              decodeDeclAt m1 (envSlotOff env1 env.count)
            else envLookupAux m1 env1 n env.count := rfl
        rw [hstep]
        have hoff : envSlotOff env1 env.count = envSlotOff env env.count := rfl
        rw [hoff, hNameNew]
        have hb : (rec.name == n) = false := beq_false_of_ne (fun h => hne h.symm)
        simp only [hb, Bool.false_eq_true, ite_false]
        exact envLookupAux_congr m1 m env1 env n rfl hReadOld
      have hExt : EnvExtends m env m1 env1 := by
        refine And.intro (by dsimp [env1]; omega) (And.intro (by dsimp [env1]; omega) ?_)
        intro n d hnd
        by_cases hne : n = rec.name
        . subst hne; rw [hLk] at hnd; cases hnd
        . rw [hLkOther n hne]; exact hnd
      exact And.intro hInv' (And.intro rfl (And.intro hLkNew (And.intro hLkOther hExt)))
    . cases hOk

theorem env_insert_preserves_outside
    (_hInv : EnvInv m env)
    (hOk : envInsert m env rec = .ok (m', env'))
    (i : Nat) (hi : i < env.base \/ env.base + envStride * env.cap <= i) :
    m'[i]? = m[i]? := by
  unfold envInsert at hOk
  cases hLk : envLookup m env rec.name with
  | some _ => rw [hLk] at hOk; cases hOk
  | none =>
    rw [hLk] at hOk
    dsimp only at hOk
    split at hOk
    . rename_i hCap
      have hMem := (Prod.mk.inj (Except.ok.inj hOk)).1
      rw [<- hMem]
      have hout : i < envSlotOff env env.count \/
          envSlotOff env env.count + (encodeDecl rec).length <= i := by
        have hlen : (encodeDecl rec).length = 10 := rfl
        rw [hlen]
        unfold envSlotOff envStride
        unfold envStride at hi
        rcases hi with hL | hR
        . exact Or.inl (by omega)
        . exact Or.inr (by omega)
      exact writeWords_outside m (envSlotOff env env.count) i (encodeDecl rec) hout
    . cases hOk

end LambKernel.Arena
