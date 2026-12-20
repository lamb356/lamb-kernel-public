import X86Verify.Proofs.Header.Tearing
import X86Verify.Proofs.Header.Translation
import X86Verify.Machine.Scalar

/-!
The one unaligned result store in parse_header. Even when the last byte lands on a
different page, Rattle can translate the two parts independently, in either order
and twice. No extra cache-line or page alignment is required of the output.
-/
set_option pp.maxSteps 500
set_option pp.deepTerms false

namespace X86Verify.Header
open X86 X86.User X86.User.WpEnv X86.Insn Machine

namespace Unaligned
variable {s : WpEnv} {x : InstrState} {p : U64} {n : Nat} {q : Nat}
  {space : AddressSpace} {r : Regs}

private theorem storeBytes {old Q} (v : U64)
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restart : s.Restarts x)
    (apart : s.space.Apart) (low : p.toNat + 8 ≤ 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat old) (len : old.length = 8)
    (k : ∀ y : InstrState, y.saved = x.saved → y.mem = s.space.store x.mem p.toNat v.toBytes → Q () r y) :
    s.Runs (Sem.locate .ds p 8 .write) r x fun loc z y => s.Runs (Sem.store loc v) z y Q := by
  have mapped : Mapped s.space .write p 8 := by
    intro i lt
    obtain ⟨a, found, _⟩ := held.at (k := i) (by omega)
    exact ⟨a, found⟩
  have size := congrArg List.length held.values
  rw [List.length_map, len] at size
  have write := held.writes
  rw [len] at write
  have span : Span p 8 := ⟨low, by decide⟩
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) (.lift ?_))
  refine (locate plain restart low (by decide) (by decide) mapped).wp ?_
  rintro _ y xy rfl
  refine .bind (.done rfl (.lift (Tearing.store _ v apart write size ?_)))
  exact k _ xy.saved (by change s.space.store y.mem _ _ = _; rw [xy.memory])

theorem store {a : IntRegs} {c : Context} {m : Contents} {Q : Post} {old v}
    {pc next : U64} {image bytes} (enc : Encoding image pc next
      (.move (.mov .b64 (.mem (operand .rbx 1#64) (.reg (.low .rax))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (addressEq : addr a.gpr .rbx 1#64 = p) (value : a.gpr.get .rax = v)
    (low : p.toNat + 8 ≤ 2 ^ 47)
    (room : PointsTo c.space c.fp m .write p.toNat old) (len : old.length = 8)
    (k : Exec c Q { a with rip := next } (c.store m p v)) : Exec c Q a m := by
  refine .effect enc code rip id (c.store m p v) k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  have reg : readRegAt r.gpr .b64 .rax = v := by
    change r.gpr.get .rax = v
    rw [eq, value]
  have address : addr r.gpr .rbx 1#64 = p := by rw [eq, addressEq]
  refine .bind (.bind (.done Machine.address ?_))
  rw [address]
  refine storeBytes (readRegAt r.gpr .b64 .rax) o plain restart c.apart low room len ?_
  intro y saved written
  exact ⟨saved, rfl, reg ▸ written⟩

end Unaligned

/-- The contents of a writable region at the time of a store. -/
theorem Writable.points {c : Context} {p : U64} {n : Nat} (h : Writable c p n) (m : Contents) :
    ∃ old : List Byte, old.length = n ∧ PointsTo c.space c.fp m .read p.toNat old ∧
      PointsTo c.space c.fp m .write p.toNat old := by
  let data := (List.range n).map (fun i => m.get ((c.space.lookup .read (p.toNat + i)).getD 0))
  have rights (kind) (allowed : kind = AccessKind.read ∨ kind = .write) :
      PointsTo c.space c.fp m kind p.toNat data := by
    refine ⟨fun i b found => ?_⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
    obtain ⟨a, read, write, stable, canWrite⟩ := h.access i (by simpa [data] using lt)
    have value : m.get a = data[i] := by simp [data, read]
    rcases allowed with rfl | rfl
    · exact ⟨a, read, value, stable⟩
    · exact ⟨a, write, value, stable, canWrite⟩
  exact ⟨data, by simp [data], rights .read (.inl rfl), rights .write (.inr rfl)⟩

end X86Verify.Header
