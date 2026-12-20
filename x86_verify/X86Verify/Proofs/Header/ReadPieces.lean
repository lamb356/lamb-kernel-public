import X86Verify.Proofs.Header.Tearing

/-!
Reassemble a torn little-endian load. In each physical piece the stable bytes
contribute to their own bit positions. The final OR is independent of issue order.
-/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Tearing
open X86 X86.User X86.User.WpEnv Machine

variable {s : WpEnv} {x : InstrState} {n : Nat}

private theorem widen (n : Nat) (m : Contents) (loc : Loc) :
    Bits.zext n (m.read (8 * loc.length) loc) = m.read n loc := by
  have bound := value_lt (loc.map m.get)
  rw [List.length_map] at bound
  unfold Contents.read Bits.ofBytes Bits.ofList Bits.zext Bits.ofNat
  rw [← BitVec.ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

private theorem ofShift (n y k : Nat) :
    BitVec.ofNat n (y <<< k) = BitVec.ofNat n y <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod]

private theorem readCons (n : Nat) (m : Contents) (a : PAddr) (loc : Loc) :
    m.read n (a :: loc) = Bits.zext n (m.get a) ||| (m.read n loc <<< 8) := by
  let y := (loc.map m.get).foldr (fun b v => b.toNat + 2 ^ 8 * v) 0
  change BitVec.ofNat n ((m.get a).toNat + 2 ^ 8 * y) =
    Bits.zext n (m.get a) ||| (BitVec.ofNat n y <<< 8)
  rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt (m.get a).isLt,
    Nat.or_comm, BitVec.ofNat_or, Nat.mul_comm, ← Nat.shiftLeft_eq, ofShift]
  exact congrArg (· ||| (BitVec.ofNat n y <<< 8)) (BitVec.ofNat_toNat n _)

private def val (n : Nat) (m : Contents) (p : Piece) : Bits n :=
  m.read n p.loc <<< (8 * p.offset)

private theorem valueCons (n : Nat) (m : Contents) (k a : Nat) (loc : Loc) :
    val n m ⟨k, a :: loc⟩ = val n m ⟨k, [a]⟩ ||| val n m ⟨k + 1, loc⟩ := by
  have one : m.read n [a] = Bits.zext n (m.get a) := by
    rw [readCons]
    change _ ||| ((0#n : Bits n) <<< 8) = _
    simp
  unfold val
  dsimp only
  rw [one, readCons, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
    Nat.mul_succ, Nat.add_comm 8]

private def collect (n : Nat) (m : Contents) (ps : List Piece) (initial : Bits n) :=
  (ps.map (val n m)).foldl (· ||| ·) initial

private def pieces (starts : Nat → Bool) (k : Nat) (loc : Loc) : List Piece :=
  (Physical.groups starts k loc).map fun g => ⟨g.1, g.2⟩

private theorem locations (starts : Nat → Bool) (k : Nat) (loc : Loc) :
    (pieces starts k loc).flatMap Piece.loc = loc := by
  induction loc generalizing k with
  | nil => rfl
  | cons a loc ih =>
    rw [pieces, Physical.groups]
    specialize ih (k + 1)
    unfold pieces at ih
    generalize Physical.groups starts (k + 1) loc = gs at *
    cases gs with
    | nil => exact congrArg (a :: ·) ih
    | cons g gs => cases starts (k + 1) <;> exact congrArg (a :: ·) ih

private theorem assemble (n : Nat) (m : Contents) (starts : Nat → Bool) (k : Nat)
    (loc : Loc) (init : Bits n) :
    collect n m (pieces starts k loc) init = init ||| val n m ⟨k, loc⟩ := by
  induction loc generalizing k init with
  | nil =>
    change init = init ||| ((0#n : Bits n) <<< (8 * k))
    simp
  | cons a loc ih =>
    have step := ih (k + 1) (init ||| val n m ⟨k, [a]⟩)
    rw [valueCons, ← BitVec.or_assoc, ← step, pieces, pieces, Physical.groups]
    generalize eq : Physical.groups starts (k + 1) loc = gs
    cases gs with
    | nil => rfl
    | cons g gs =>
      obtain ⟨offset, bytes⟩ := g
      have start : offset = k + 1 := firstOffset eq
      subst offset
      cases starts (k + 1)
      · change collect n m _ (init ||| val n m ⟨k, a :: bytes⟩) =
          collect n m _ ((init ||| val n m ⟨k, [a]⟩) ||| val n m ⟨k + 1, bytes⟩)
        rw [valueCons, BitVec.or_assoc]
      · rfl

private theorem assembled {ps qs : List Piece} (perm : ps.Perm qs)
    (n : Nat) (m : Contents) (init : Bits n) :
    collect n m ps init = collect n m qs init := by
  refine (perm.map (val n m)).foldl_eq' ?_ init
  intro a _ b _ z
  rw [BitVec.or_assoc, BitVec.or_comm a, BitVec.or_assoc]

private theorem splitRead {Q : List Piece → InstrState → Prop} (cpu : CpuModel)
    (n : Nat) (loc : Loc)
    (k : ∀ ps : List Piece, (ps.flatMap Piece.loc).Perm loc →
      collect n x.mem ps 0#n = x.mem.read n loc → Q ps x) :
    s.Wp (Physical.split cpu .ordinary false ⟨0, loc⟩) x Q := by
  have plain : Q [⟨0, loc⟩] x := k _ (by simp) (by simp [collect, val])
  have cut (starts : Nat → Bool) :
      s.Wp (Physical.arrange .ordinary false (Physical.cut starts ⟨0, loc⟩)) x Q := by
    refine shuffle .loadsReorder _ fun ps perm => k ps ?_ ?_
    · have same := perm.flatMap_right Piece.loc
      rw [show Physical.cut starts ⟨0, loc⟩ = pieces (fun j => starts (j - 0)) 0 loc from rfl,
        locations] at same
      exact same
    · rw [assembled perm, show Physical.cut starts ⟨0, loc⟩ =
        pieces (fun j => starts (j - 0)) 0 loc from rfl, assemble]
      simp [val]
  have grain :
      s.Wp (Physical.grain .ordinary false (Physical.lineOffset (loc.headD 0)) loc.length) x
        (fun starts y => s.Wp (Physical.arrange .ordinary false (Physical.cut starts ⟨0, loc⟩)) y Q) := by
    refine ⟨trivial, fun fine _ => ?_⟩
    cases fine
    · exact cut _
    · exact ⟨trivial, fun _ _ => cut _⟩
  refine .bind ?_
  unfold Physical.tears
  cases Physical.tearing cpu .ordinary (loc.headD 0) loc.length with
  | none => exact plain
  | some d =>
    refine ⟨trivial, fun b _ => ?_⟩
    cases b
    · exact plain
    · exact .bind grain

private theorem readAll {Q : List (Bits n) → InstrState → Prop} (ps : List Piece)
    (access : s.space.Permits .read (ps.flatMap Piece.loc))
    (stable : ∀ a, a ∈ ps.flatMap Piece.loc → s.footprint.stable a)
    (k : Q (ps.map (val n x.mem)) x) :
    s.Wp (Prog.mapM (Physical.loadPiece n) ps) x Q := by
  induction ps generalizing Q with
  | nil => exact k
  | cons p ps ih =>
    rw [List.flatMap_cons] at access stable
    rw [Prog.mapM]
    refine .bind ⟨trivial, Or.inl ⟨fun a mem => access a (List.mem_append_left _ mem),
      fun seen same => ?_⟩⟩
    have value : Bits.zext n (seen.read (8 * p.loc.length) p.loc) <<< (8 * p.offset) =
        val n x.mem p := by
      rw [widen, Contents.read_congr n
        (fun a mem => same a (stable a (List.mem_append_left _ mem)))]
      rfl
    change s.Wp ((Prog.mapM (Physical.loadPiece n) ps).bind fun bs =>
      .ret ((Bits.zext n (seen.read (8 * p.loc.length) p.loc) <<< (8 * p.offset)) :: bs)) x Q
    refine .bind (ih (fun a mem => access a (List.mem_append_right _ mem))
      (fun a mem => stable a (List.mem_append_right _ mem)) ?_)
    rw [List.map_cons, ← value] at k
    exact k

theorem load {la : Nat} {v : Bits n} {Q : Bits n → InstrState → Prop}
    (cpu : CpuModel) (scalar : Scalar n)
    (held : PointsTo s.space s.footprint x.mem .read la v.toBytes)
    (k : Q v x) :
    s.Wp (Physical.load cpu .ordinary n (s.space.loc .read la (n / 8))) x Q := by
  rw [← bytes_size v]
  refine .bind (splitRead cpu n _ fun ps perm total => ?_)
  refine .bind (readAll ps (fun a mem => permits_loc a (perm.mem_iff.mp mem))
    (fun a mem => held.allows (perm.mem_iff.mp mem)) ?_)
  change Q (collect n x.mem ps 0#n) x
  rw [total, Contents.read, held.values, fromBytes scalar]
  exact k

end X86Verify.Header.Tearing
