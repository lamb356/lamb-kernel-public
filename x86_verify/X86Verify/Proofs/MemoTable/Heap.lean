import X86Verify.Proofs.MemoTable.Rows

/-! Transport of the caller's descriptor, arena slice and set across disjoint stores. -/
namespace X86Verify.MemoTable
open X86 X86.User Machine

set_option pp.maxSteps 160
set_option pp.deepTerms false

variable {c : Context} {m n : Contents} {t : Call} {s : State} {p : U64}
    {counters : Counters} {allowed : Nat → Prop} {la : Nat}

theorem Stats.keep (h : Stats c m p counters) (bound : p.toNat + 24 ≤ 2 ^ 47)
    (out : Outside c m n allowed) (apart : ∀ x, Region p 24 x → ¬ allowed x) :
    Stats c n p counters := by
  refine ⟨out.cell h.hits ?_, out.cell h.misses ?_, out.cell h.evictions ?_⟩
  · intro j lt
    exact apart _ (by unfold Region; omega)
  · intro j lt
    rw [addNat p 8 (by omega)]
    exact apart _ (by unfold Region; omega)
  · intro j lt
    rw [addNat p 16 (by omega)]
    exact apart _ (by unfold Region; omega)

/-- Arithmetic here is parametric in the data pointer. No step needs to
normalize the hash expression used to select that pointer. -/
private theorem disjointRegions {q : U64} {left right : Nat} (sep : Separate p left q right)
    (inside : Region p (left / 8) la) : ¬ Region q (right / 8) la := by
  unfold Separate at sep
  unfold Region at *
  omega

theorem statsInside (inside : Region p 24 la) : Region p 36 la := by
  unfold Region at *
  omega

theorem OffStack.avoid {sp : U64} {count : Nat} (apart : OffStack sp p count)
    (lo : sp.toNat - 96 ≤ la) (hi : la < sp.toNat + 16) : ¬ Region p count la := by
  unfold Region
  unfold OffStack at apart
  omega

theorem OffStack.scratch {sp : U64} {count : Nat} (apart : OffStack sp p count)
    (inside : Region p count la) (sc : Scratch sp 12 la) : False :=
  apart.avoid sc.1 (Nat.lt_trans sc.2 (Nat.lt_add_of_pos_right (by decide))) inside

theorem OffStack.returnAddress {sp ret : U64} (apart : OffStack sp p 80)
    (st : Stack c m sp ret 12) : Separate (slot sp 10) 64 p 640 := by
  have := st.room
  unfold OffStack at apart
  rw [Separate, st.slotNat (i := 10) (by decide)]
  omega

theorem Layout.fields (l : Layout t) (lo : t.table.toNat + 24 ≤ la)
    (hi : la < t.table.toNat + 36) : ¬ Writes t la := by
  have inside : Region t.table 36 la := ⟨by omega, hi⟩
  rintro (sc | ⟨active, tbl | data⟩)
  · exact l.tableStack.scratch inside sc
  · exact Nat.not_lt_of_ge lo tbl.2
  · exact disjointRegions (l.tableRows active) inside data

theorem Layout.slice (l : Layout t) (lo : t.arena.toNat ≤ la)
    (hi : la < t.arena.toNat + 16) : ¬ Writes t la := by
  have inside : Region t.arena 16 la := ⟨lo, hi⟩
  rintro (sc | ⟨active, tbl | data⟩)
  · exact l.arenaStack.scratch inside sc
  · exact disjointRegions l.apart (statsInside tbl) inside
  · exact disjointRegions (l.arenaRows active) inside data

theorem Layout.stackArgs (l : Layout t) (lo : t.sp.toNat ≤ la)
    (hi : la < t.sp.toNat + 16) : ¬ Writes t la := by
  have lower := Nat.le_trans (Nat.sub_le t.sp.toNat 96) lo
  rintro (sc | ⟨active, tbl | data⟩)
  · exact Nat.not_lt_of_ge lo sc.2
  · exact l.tableStack.avoid lower hi (statsInside tbl)
  · exact (l.rowStack active).avoid lower hi data

/-- Reconstruct the invariant from the two possibly mutable parts. -/
theorem Heap.rebuild (h : Heap c m t s) (l : Layout t) (out : Outside c m n (Writes t))
    {after : State} (stats : Stats c n t.table after.stats)
    (rows : t.active → Rows c n t.ptr after.ways) : Heap c n t after := by
  have tbl := l.table
  have arena := l.arena
  refine ⟨stats, out.read h.base ?_, out.read h.power ?_, out.read h.mask ?_,
    out.read h.data ?_, out.read h.len ?_, rows⟩
  · intro j lt
    rw [addNat t.table 24 (by omega)]
    exact l.fields (by omega) (by omega)
  · intro j lt
    rw [addNat t.table 28 (by omega)]
    exact l.fields (by omega) (by omega)
  · intro j lt
    rw [addNat t.table 32 (by omega)]
    exact l.fields (by omega) (by omega)
  · intro j lt
    exact l.slice (by omega) (by omega)
  · intro j lt
    rw [addNat t.arena 8 (by omega)]
    exact l.slice (by omega) (by omega)

theorem Heap.scratch (h : Heap c m t s) (l : Layout t)
    (out : Outside c m n (Scratch t.sp 12)) : Heap c n t s := by
  refine h.rebuild l (out.weaken fun _ => Or.inl) ?_ ?_
  · have := l.table
    apply h.stats.keep (by omega) out
    exact fun _ inside => l.tableStack.scratch (statsInside inside)
  · intro active
    exact (h.rows active).keep (l.ptrLow active) out fun _ => (l.rowStack active).scratch

theorem Heap.newRows {ways : Bucket} (h : Heap c m t s) (l : Layout t) (active : t.active)
    (change : Changed c m n t.ptr ways) : Heap c n t { s with ways := ways } := by
  refine h.rebuild l (change.frame.weaken fun _ inside => .inr ⟨active, .inr inside⟩)
    ?_ (fun _ => change.rows)
  have := l.table
  apply h.stats.keep (by omega) change.frame
  exact fun _ inside => disjointRegions (l.tableRows active) (statsInside inside)

theorem Heap.newStats (h : Heap c m t s) (l : Layout t) (active : t.active)
    (out : Outside c m n (Region t.table 24)) (stats : Stats c n t.table counters) :
    Heap c n t { s with stats := counters } := by
  refine h.rebuild l (out.weaken fun _ inside => .inr ⟨active, .inl inside⟩)
    stats fun _ => ?_
  apply (h.rows active).keep (l.ptrLow active) out
  exact fun _ inside tbl => disjointRegions (l.tableRows active) (statsInside tbl) inside

/-- The only scalar updates to the descriptor. -/
inductive Counter | hits | misses | evictions

def Counter.addr (p : U64) : Counter → U64
  | .hits => p
  | .misses => p + 8#64
  | .evictions => p + 16#64

def Counter.value (s : Counters) : Counter → U64
  | .hits => s.hits
  | .misses => s.misses
  | .evictions => s.evictions

def Counter.bump (s : Counters) : Counter → Counters
  | .hits => { s with hits := s.hits + 1#64 }
  | .misses => { s with misses := s.misses + 1#64 }
  | .evictions => { s with evictions := s.evictions + 1#64 }

theorem Stats.get (h : Stats c m p counters) (field : Counter) :
    Cell c m (field.addr p) (field.value counters) := by
  cases field
  · exact h.hits
  · exact h.misses
  · exact h.evictions

theorem Stats.bump (h : Stats c m p counters) (low : p.toNat + 36 ≤ 2 ^ 47) (field : Counter) :
    Stats c (c.store m (field.addr p) (field.value counters + 1#64)) p (field.bump counters) := by
  have eight := addNat p 8 (by omega)
  have sixteen := addNat p 16 (by omega)
  cases field <;> simp only [Counter.addr, Counter.bump, Counter.value]
  · exact ⟨h.hits.put _, h.misses.keep (by unfold Separate; rw [eight]; omega),
      h.evictions.keep (by unfold Separate; rw [sixteen]; omega)⟩
  · exact ⟨h.hits.keep (by unfold Separate; rw [eight]; omega), h.misses.put _,
      h.evictions.keep (by unfold Separate; rw [eight, sixteen]; omega)⟩
  · exact ⟨h.hits.keep (by unfold Separate; rw [sixteen]; omega),
      h.misses.keep (by unfold Separate; rw [eight, sixteen]; omega), h.evictions.put _⟩

theorem Counter.frame (field : Counter) (low : p.toNat + 36 ≤ 2 ^ 47) (x : U64) :
    Outside c m (c.store m (field.addr p) x) (Region p 24) := by
  refine .store fun i small => ?_
  cases field
  · simp only [Counter.addr, Region]; omega
  · rw [Counter.addr, addNat p 8 (by omega), Region]; omega
  · rw [Counter.addr, addNat p 16 (by omega), Region]; omega

end X86Verify.MemoTable
