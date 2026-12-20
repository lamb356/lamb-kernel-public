import X86Verify.Proofs.Header.Probe
import X86Verify.Proofs.Header.Memory

/-!
An access of at most eight bytes can cross at most one page boundary. Translate
either part first, accounting for repeated page translations, interleaved requests,
and separate cache-line translations. No virtual or physical alignment is needed.
-/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header.Unaligned
open X86 X86.User X86.User.WpEnv X86.Insn Machine
variable {s : WpEnv} {x : InstrState} {p : U64} {n : Nat} {kind : AccessKind}
  {space : AddressSpace} {r : Regs}

def Mapped (space : AddressSpace) (kind : AccessKind) (p : U64) (n : Nat) :=
  ∀ i, i < n → ∃ a, space.lookup kind (p.toNat + i) = some a

private abbrev acc (kind : AccessKind) : Access := ⟨kind, .user, .b64⟩

private theorem contiguous {a la : Nat}
    (all : ∀ j, j < n → space.lookup kind (la + j) = some (a + j)) :
    space.loc kind la n = List.range' a n := by
  induction n generalizing a la with
  | zero => rfl
  | succ n ih =>
    have here : space.lookup kind la = some a := all 0 (by omega)
    rw [AddressSpace.loc_succ here, List.range'_succ]
    congr 1
    refine ih fun j lt => ?_
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using all (j + 1) (by omega)

private theorem locAppend (space : AddressSpace) (kind : AccessKind) (la a b : Nat) :
    space.loc kind la a ++ space.loc kind (la + a) b = space.loc kind la (a + b) := by
  unfold AddressSpace.loc
  rw [← List.filterMap_append, List.range'_append_1]

private theorem inPage (plain : Plain x.saved.user) (restart : s.Restarts x)
    (low : p.toNat + n ≤ 2 ^ 47) (pos : 0 < n) (within : p.toNat % pageBytes + n ≤ pageBytes)
    (mapped : Mapped s.space kind p n) :
    Probe s (· = s.space.loc kind p.toNat n) (Physical.locateInPage p n (acc kind)) x := by
  obtain ⟨a, found⟩ := mapped 0 pos
  change s.space.lookup kind p.toNat = some a at found
  refine Probe.bind (Probe.translate plain (by omega : p.toNat < 2 ^ 47) found restart) ?_
  intro value same
  subst value
  change List.range' a n = _
  obtain ⟨entry, present, rfl⟩ := Option.map_eq_some_iff.mp found
  symm
  apply contiguous
  intro i lt
  have page : (p.toNat + i) / pageBytes = p.toNat / pageBytes := by
    unfold pageBytes at *
    omega
  rw [AddressSpace.lookup, page, present, Option.map_some]
  exact congrArg some (by unfold PAddr pageBytes; unfold pageBytes at within; omega)

private theorem inLines (plain : Plain x.saved.user) (restart : s.Restarts x)
    (low : p.toNat + n ≤ 2 ^ 47) (pos : 0 < n) (within : p.toNat % pageBytes + n ≤ pageBytes)
    (mapped : Mapped s.space kind p n) :
    Probe s (· = s.space.loc kind p.toNat n) (Physical.locateLines p n (acc kind)) x := by
  let first := lineBytes - p.toNat % lineBytes
  have whole := inPage plain restart low pos within mapped
  rw [Physical.locateLines]
  split
  · exact whole
  next beyond =>
    have short : first < n := Nat.lt_of_not_ge (mt leb_iff.mpr beyond)
    have positive : 0 < first := by unfold first lineBytes; omega
    have after : (p + Bits.ofNat 64 first).toNat = p.toNat + first := addNat (by omega)
    have left := inPage (kind := kind) (p := p) (n := first) plain restart (by omega) positive
      (by omega) (fun i lt => mapped i (by omega))
    have right := inPage (kind := kind) (p := p + Bits.ofNat 64 first) (n := n - first)
      plain restart (by omega) (by omega) (by unfold pageBytes at *; omega) (by
        intro j lt
        rw [after, Nat.add_assoc]
        exact mapped _ (by omega))
    refine Probe.bind (Probe.shows .linesTranslatedApart) fun divided _ => ?_
    cases divided
    · exact whole
    · refine Probe.bind left fun front hfront => ?_
      refine Probe.bind right fun back hback => ?_
      change front ++ back = _
      rw [hfront, hback, after, locAppend, Nat.add_sub_of_le (Nat.le_of_lt short)]

private theorem retried {ps : Prog (List Loc)} {ls : List Loc}
    (h : Probe s (· = ls) ps x) : Probe s (· = ls) (Physical.retried ps) x := by
  refine Probe.bind h fun first ok => ?_
  refine Probe.bind (Probe.shows .pagesTranslatedTwice) fun again _ => ?_
  cases again
  · exact ok
  · exact h

theorem locate (plain : Plain x.saved.user) (restart : s.Restarts x)
    (low : p.toNat + n ≤ 2 ^ 47) (pos : 0 < n) (small : n ≤ 8)
    (mapped : Mapped s.space kind p n) :
    Probe s (· = s.space.loc kind p.toNat n) (Physical.locate p n (acc kind)) x := by
  by_cases same : p.toNat % pageBytes + n ≤ pageBytes
  · have first : min n (pageBytes - p.toNat % pageBytes) = n := by omega
    rw [Physical.locate, first, if_pos (beq_iff_eq.mpr rfl)]
    exact inLines plain restart low pos same mapped
  let cut := pageBytes - p.toNat % pageBytes
  have first : min n (pageBytes - p.toNat % pageBytes) = cut := by unfold cut; omega
  have short : cut < n := by unfold cut; omega
  have positive : 0 < cut := by unfold cut pageBytes; omega
  have after : (p + Bits.ofNat 64 cut).toNat = p.toNat + cut := addNat (by omega)
  have left := inPage (kind := kind) (p := p) (n := cut) plain restart (by omega) positive
    (by unfold cut pageBytes; omega) (fun i lt => mapped i (by omega))
  have right := inPage (kind := kind) (p := p + Bits.ofNat 64 cut) (n := n - cut)
    plain restart (by omega) (by omega) (by unfold cut pageBytes at *; omega) (by
      intro i lt
      rw [after, Nat.add_assoc]
      exact mapped _ (by omega))
  have one : (n - cut - 1) / pageBytes + 1 = 1 := by unfold pageBytes; omega
  have rest : min pageBytes (n - cut) = n - cut := by unfold pageBytes; omega
  rw [Physical.locate, first, if_neg (mt beq_iff_eq.mp (Nat.ne_of_lt short)), one]
  let d := if ((acc kind).privilege == .implicit || (acc kind).isShadow) then
      Choice.accessesReorder else .laterFaultFirst
  change Probe s _ ((Physical.retried (Prog.parAll d [
    Physical.locateInPage p cut (acc kind),
    Physical.locateInPage (p + Bits.ofNat 64 cut) (min pageBytes (n - cut)) (acc kind)])).bind
      fun pages => .ret pages.flatten) x
  rw [rest]
  refine Probe.bind (retried (Probe.parTwo d left right)) fun pages eq => ?_
  subst pages
  change [s.space.loc kind p.toNat cut,
    s.space.loc kind (p + Bits.ofNat 64 cut).toNat (n - cut)].flatten = _
  rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
    after, locAppend, Nat.add_sub_of_le (Nat.le_of_lt short)]

end X86Verify.Header.Unaligned
