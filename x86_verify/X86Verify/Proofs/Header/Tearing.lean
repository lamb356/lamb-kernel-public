import X86Verify.Machine.Access

/-!
The BadMagic payload is written at offset one. It crosses an aligned word boundary.
Rattle may divide that MOV into an arbitrary allowed collection of pieces and reorder them.
Flattening the pieces yields a permutation of one little-endian store, and distinct
linear addresses have distinct physical locations in a Machine.Context.
-/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Tearing
open X86 X86.User X86.User.WpEnv Machine

variable {s : WpEnv} {x : InstrState} {α : Type}

private theorem any {bound Q} (k : ∀ v, Q v x) : s.Wp (Prog.anyUpTo bound) x Q := by
  unfold Prog.anyUpTo
  split
  · exact k _
  · exact ⟨trivial, fun v _ => k v⟩

private theorem reorder {Q} (passes : α → α → Bool) (xs : List α)
    (k : ∀ ys, ys.Perm xs → Q ys x) : s.Wp (Prog.reorder passes xs) x Q := by
  induction xs generalizing Q with
  | nil => exact k _ (.refl _)
  | cons a xs ih =>
    rw [Prog.reorder]
    refine .bind (ih ?_)
    intro ys perm
    refine .bind (any fun i => ?_)
    refine k _ (List.perm_middle.trans ?_)
    rw [List.take_append_drop]
    exact perm.cons a

theorem shuffle {Q} (d : Choice) (xs : List α)
    (k : ∀ ys, ys.Perm xs → Q ys x) : s.Wp (Prog.shuffle d xs) x Q := by
  have either (b) : s.Wp (if b = true then Prog.permute xs else pure xs) x Q := by
    cases b
    · exact k _ (.refl _)
    · exact reorder _ _ k
  refine .bind ?_
  unfold Prog.reorders
  split
  · exact either false
  · exact ⟨trivial, fun b _ => either b⟩

private def atOffset (v : U64) (k : Nat) (loc : Loc) : Bytes :=
  (loc.zipIdx k).map fun p => (p.1, v.lane 8 p.2)

private theorem place_eq (v : U64) (k : Nat) (loc : Loc) :
    loc.place (v >>> (8 * k)) = atOffset v k loc := by
  apply List.ext_getElem
  · simp [Loc.place, atOffset]
  intro i _ _
  simp only [Loc.place, atOffset, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  simp only [Bits.lane, Bits.slice, Nat.mul_add, BitVec.shiftRight_add]

theorem firstOffset {starts k} {loc : Loc} {g gs}
    (h : Physical.groups starts k loc = g :: gs) : g.1 = k := by
  cases loc with
  | nil => cases h
  | cons a rest =>
    rw [Physical.groups] at h
    generalize Physical.groups starts (k + 1) rest = pieces at h
    cases pieces with
    | nil => cases h; rfl
    | cons first more =>
      cases e : starts (k + 1) <;> rw [e] at h <;> cases h <;> rfl

private def places (v : U64) (g : Nat × Loc) : Bytes := atOffset v g.1 g.2

private theorem groupBytes (v : U64) (starts : Nat → Bool) (k : Nat) (loc : Loc) :
    (Physical.groups starts k loc).flatMap (places v) = atOffset v k loc := by
  induction loc generalizing k with
  | nil => rfl
  | cons a rest ih =>
    have joined (b : Bool) (ps) (eq : Physical.groups starts (k + 1) rest = ps) :
        (Physical.join b k a ps).flatMap (places v) =
          (a, v.lane 8 k) :: ps.flatMap (places v) := by
      cases ps with
      | nil => rfl
      | cons g gs =>
        obtain ⟨off, part⟩ := g
        have head : off = k + 1 := firstOffset eq
        subst off
        cases b <;> rfl
    rw [Physical.groups, joined _ _ rfl, ih]
    rfl

private def piece (v : U64) (p : Piece) : Bytes := p.loc.place (v >>> (8 * p.offset))

private theorem cutBytes (v : U64) (starts : Nat → Bool) (p : Piece) :
    (Physical.cut starts p).flatMap (piece v) = piece v p := by
  rw [Physical.cut, List.flatMap_map]
  have ident :
      (fun g : Nat × Loc => piece v ⟨g.1, g.2⟩) = places v := by
    funext g
    exact place_eq v g.1 g.2
  rw [ident, groupBytes]
  exact (place_eq v p.offset p.loc).symm

private theorem splitBytes {Q} (cpu : CpuModel) (v : U64) (p : Piece)
    (k : ∀ ps, (ps.flatMap (piece v)).Perm (piece v p) → Q ps x) :
    s.Wp (Physical.split cpu .ordinary true p) x Q := by
  have plain : Q [p] x := k _ (by simp)
  have cut (starts : Nat → Bool) :
      s.Wp (Physical.arrange .ordinary true (Physical.cut starts p)) x Q := by
    refine shuffle .storesReorder _ fun ps perm => k ps ?_
    have same := perm.flatMap_right (piece v)
    rwa [cutBytes] at same
  have grain :
      s.Wp (Physical.grain .ordinary true (Physical.lineOffset (p.loc.headD 0)) p.loc.length) x
        (fun starts y => s.Wp (Physical.arrange .ordinary true (Physical.cut starts p)) y Q) := by
    refine ⟨trivial, fun fine _ => ?_⟩
    cases fine <;> exact ⟨trivial, fun _ _ => cut _⟩
  refine .bind ?_
  unfold Physical.tears
  cases Physical.tearing cpu .ordinary (p.loc.headD 0) p.loc.length with
  | none => exact plain
  | some d =>
    refine ⟨trivial, fun b _ => ?_⟩
    cases b
    · exact plain
    · exact .bind grain

theorem noAlias {space : AddressSpace} (h : space.Apart) (la n : Nat) :
    (space.loc .write la n).Nodup := by
  refine List.Pairwise.filterMap _ ?_ (List.nodup_range' 1)
  intro i j diff a left b right e
  subst b
  exact diff (h _ _ _ _ a left right)

private theorem writePerm {bs cs : Bytes} (p : bs.Perm cs) (nd : cs.loc.Nodup) (m : Contents) :
    m.write bs = m.write cs := by
  have loc : bs.loc.Perm cs.loc := p.map _
  have unique := loc.symm.nodup nd
  apply Table.ext
  intro a
  by_cases inCs : a ∈ cs.loc
  · obtain ⟨⟨address, value⟩, mem, eq⟩ := List.mem_map.mp inCs
    change address = a at eq
    subst address
    exact (Contents.holds_iff.mp (m.holds_write unique) _ (p.mem_iff.mpr mem)).trans
      (Contents.holds_iff.mp (m.holds_write nd) _ mem).symm
  · rw [Contents.get_write, written_outside (mt loc.mem_iff.mp inCs),
      Contents.get_write, written_outside inCs]

private theorem writePieces {Q} (v : U64) (ps : List Piece)
    (access : s.space.Permits .write (Bytes.loc (ps.flatMap (piece v))))
    (writes : s.footprint.Writes (Bytes.loc (ps.flatMap (piece v))))
    (k : Q () (x.write (ps.flatMap (piece v)))) :
    s.Wp (Prog.forM (Physical.storePiece .plain v) ps) x Q := by
  induction ps generalizing x with
  | nil => exact k
  | cons p ps ih =>
    have loc : (Bytes.loc (piece v p ++ ps.flatMap (piece v))) =
        (piece v p).loc ++ (Bytes.loc (ps.flatMap (piece v))) := List.map_append
    rw [List.flatMap_cons, loc] at access writes
    rw [List.flatMap_cons, InstrState.write, Contents.write, List.foldl_append] at k
    refine ⟨fun a mem => access a (List.mem_append_left _ mem),
      fun a mem => writes a (List.mem_append_left _ mem), ?_⟩
    exact ih (x := x.write (piece v p)) (fun a mem => access a (List.mem_append_right _ mem))
      (fun a mem => writes a (List.mem_append_right _ mem)) k

/-- All splits and issue orders retire with the same contents as the single MOV. -/
theorem store {la Q} (cpu : CpuModel) (v : U64) (apart : s.space.Apart)
    (writable : s.footprint.Writes (s.space.loc .write la 8))
    (size : (s.space.loc .write la 8).length = 8)
    (k : Q () { x with mem := s.space.store x.mem la v.toBytes }) :
    s.Wp (Physical.store cpu .ordinary .plain (s.space.loc .write la 8) v) x Q := by
  let loc := s.space.loc .write la 8
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [loc, Loc.place, Bits.toBytes, size]
  have last : Q () (x.write (loc.place v)) := by
    rw [zip]
    exact k
  refine .bind (splitBytes cpu v _ fun ps same => ?_)
  change (ps.flatMap (piece v)).Perm (loc.place (v >>> (8 * 0))) at same
  rw [Nat.mul_zero, BitVec.ushiftRight_zero] at same
  have perm : (Bytes.loc (ps.flatMap (piece v))).Perm loc := by
    simpa only [Loc.place_loc] using
      (show (Bytes.loc (ps.flatMap (piece v))).Perm (loc.place v).loc from same.map _)
  have nd : (loc.place v).loc.Nodup := by rw [Loc.place_loc]; exact noAlias apart _ _
  refine writePieces v ps (fun a mem => permits_loc a (perm.mem_iff.mp mem))
    (fun a mem => writable a (perm.mem_iff.mp mem)) ?_
  rw [InstrState.write, writePerm same nd]
  exact last

end X86Verify.Header.Tearing
