import X86Verify.Specs.Zero
import X86Verify.Proofs.Header.ReadPieces
import X86Verify.Proofs.Header.Unaligned

/-!
An unlocked AND with zero still reads the destination and can fault on a
second translation. Both the preliminary flag computation and the final
write use Rattle's ordinary memory operations. In particular, the eight
bytes starting at offset 156 may be split across lines or pages.
-/
namespace X86Verify.Zero
open X86 X86.User X86.User.WpEnv X86.Insn Machine

set_option pp.maxSteps 250
set_option pp.deepTerms false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private structure Field (space : AddressSpace) (fp : Footprint) (m : Contents)
    (p : U64) {n : Nat} (old : Bits n) : Prop where
  width : n = 32 ∨ n = 64
  low : p.toNat + n / 8 ≤ 2 ^ 47
  aligned : p.toNat % 4 = 0
  apart : space.Apart
  read : PointsTo space fp m .read p.toNat old.toBytes
  write : PointsTo space fp m .write p.toNat old.toBytes

variable {s : WpEnv} {x : InstrState} {r : Regs} {p : U64} {n : Nat} {v : Bits n}
  {base : Gpr} {disp : U64}

/- Each translation may run with the delayed-fault bit already set. Its
continuation works for either value of this bit, preserving saved state
and memory. This also applies to translations inside the fault handler. -/
private theorem locate {Q : Loc → Regs → InstrState → Prop}
    (field : Field s.space s.footprint x.mem p v)
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restart : s.Restarts x)
    (atAddr : addr r.gpr base disp = p)
    (k : ∀ d, Q (s.space.loc .write p.toNat (n / 8)) r { x with delayed := d }) :
    s.Runs (locateMem (operand base disp) (n / 8) .write) r x Q := by
  have width := field.width
  have span : Span p (n / 8) := ⟨field.low, by omega⟩
  have flat : Segmentation.longModeBase r (operand base disp).seg = 0#64 := by
    simp only [operand, Decode.DecodeM.usualSeg]
    split <;> rfl
  have mapped : Header.Unaligned.Mapped s.space .write p (n / 8) := by
    intro i lt
    obtain ⟨a, found, _⟩ := field.write.at (k := i) (by rw [bytes_size]; exact lt)
    exact ⟨a, found⟩
  refine .bind (.done Machine.address ?_)
  rw [atAddr]
  refine .bind (.done (o.linearAligned (.flat flat span) span) ?_)
  refine .bind (.done (o.programAccess _) (.lift ?_))
  refine (Header.Unaligned.locate plain restart field.low (by omega) (by omega) mapped).wp ?_
  rintro _ y xy rfl
  have same : y = { x with delayed := y.delayed } := by
    change InstrState.mk y.saved y.mem y.delayed = _
    rw [xy.saved, xy.memory]
  rw [same]
  exact k _

/- The read part of an unlocked update uses the write translation. -/
private theorem sameLoc {space : AddressSpace} {fp : Footprint} {m : Contents}
    {la : Nat} {old : List Byte}
    (rd : PointsTo space fp m .read la old) (wr : PointsTo space fp m .write la old) :
    space.loc .write la old.length = space.loc .read la old.length := by
  induction old generalizing la with
  | nil => rfl
  | cons _ _ ih =>
    obtain ⟨_, first, _⟩ := rd.head
    obtain ⟨_, other, _⟩ := wr.head
    rw [List.length_cons, AddressSpace.loc_succ first, AddressSpace.loc_succ other,
      AddressSpace.address_unique other first, ih rd.tail wr.tail]

private theorem load {Q : Bits n → Regs → InstrState → Prop}
    (field : Field s.space s.footprint x.mem p v) (k : Q v r x) :
    s.Runs (Sem.load n (s.space.loc .write p.toNat (n / 8))) r x Q := by
  have same := sameLoc field.read field.write
  rw [bytes_size] at same
  rw [same]
  refine .bind (.done rfl (.lift (Header.Tearing.load _ ?_ field.read k)))
  exact .inr (.inr field.width)

private theorem store {Q : Unit → Regs → InstrState → Prop}
    (field : Field s.space s.footprint x.mem p v) (w : Bits n)
    (k : Q () r { x with mem := s.space.store x.mem p.toNat w.toBytes }) :
    s.Runs (Sem.store (s.space.loc .write p.toNat (n / 8)) w) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  have writes := field.write.writes
  have size := congrArg List.length field.write.values
  rw [List.length_map, bytes_size] at size
  rw [bytes_size] at writes
  rcases field.width with rfl | rfl
  · let loc := s.space.loc .write p.toNat 4
    change loc.length = 4 at size
    obtain ⟨a, found, _⟩ := field.write.at (k := 0) (by rw [bytes_size]; omega)
    change s.space.lookup .write p.toNat = some a at found
    have head : loc.headD 0 = a := by
      unfold loc
      rw [AddressSpace.loc_succ found]
      rfl
    have whole : Physical.within 8 a 4 = true := by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
      have align := field.aligned
      exact leb_iff.2 (by unfold pageBytes PAddr; omega)
    have zip : loc.place w = loc.zip w.toBytes := by
      apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, size]
    have allowed : s.space.Permits .write (loc.place w).loc := by
      rw [Loc.place_loc]
      exact permits_loc
    have writable : s.footprint.Writes (loc.place w).loc := by
      rw [Loc.place_loc]
      exact writes
    change s.Wp (Physical.store _ .ordinary .plain loc w) x _
    rw [Physical.store, Physical.split, Physical.tears, Physical.tearing, head, size, if_pos whole]
    refine ⟨allowed, writable, ?_⟩
    rw [AddressSpace.store, bytes_size, ← zip] at k
    exact k
  · exact Header.Tearing.store _ w field.apart writes size k

/- Only AF is undefined after a logic operation. Both the chip's own
choice and an arbitrary AF leave DF unchanged. -/
private theorem logic {Q : Unit → Regs → InstrState → Prop} (w : Bits n)
    (k : ∀ f : Flags, f.df = r.flags.df → Q () { r with flags := f } x) :
    s.Runs (logicFlags w).write r x Q := by
  refine .bind (.done rfl (.bind ⟨trivial, fun free _ => ?_⟩))
  cases free
  · exact k _ rfl
  · exact ⟨trivial, fun _ _ => k _ rfl⟩

private theorem attempt {α : Type} {t : Prog α} {Q : Sum Exception α → InstrState → Prop}
    (run : { s with onFault := fun e => Q (.inl e) }.Wp t x (fun a => Q (.inr a))) :
    s.Wp t.attempt x Q := by
  induction t generalizing x with
  | ret => exact run
  | exit e => cases e <;> exact run
  | ask _ _ ih => exact ⟨run.1, run.2.mono fun a _ => ih a⟩

private theorem beforeFault {α : Type} {body : Sem α} {first : Sem Unit}
    {Q : α → Regs → InstrState → Prop}
    (run : { s with onFault := fun e y => s.Runs (do first; Sem.raise e) r y Q }.Runs
      body r x Q) :
    s.Runs (Sem.beforeFault body first) r x Q := by
  refine .bind (.bind (.done rfl (.lift (attempt ?_))))
  exact WpEnv.Wp.bind (WpEnv.Wp.bind run)

private theorem late {Q : Unit → Regs → InstrState → Prop}
    (field : Field s.space s.footprint x.mem p v)
    (o : Ordinary s.config r) (saved : Ordinary s.config x.saved)
    (retry : ∀ f : Flags, f.df = r.flags.df → s.Restarts { x with saved.flags := f })
    (atAddr : addr r.gpr base disp = p)
    (k : ∀ d, Q () r { x with delayed := d }) :
    s.Runs (faultLate (operand base disp) (n / 8) .write
      (do (logicFlags (0#n)).write; persistFlags)) r x Q := by
  let first : Sem Unit := do (logicFlags (0#n)).write; persistFlags
  let env := { s with onFault := fun e y => s.Runs (do first; Sem.raise e) r y Q }
  have restart : env.Restarts x := by
    intro la acc cause here
    change s.Runs (do first; Sem.raise (.pageFault la acc cause)) r _ Q
    refine .bind (.bind (logic _ fun f df => ?_))
    have restored : ∀ z, RestoreKept z z := by
      intro z
      cases z with
      | none => trivial
      | some _ => exact .inr ⟨_, rfl, fun _ => id⟩
    refine ⟨⟨rfl, ⟨saved.hidden, restored _⟩, ⟨rfl, rfl, saved.user.data⟩,
      ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
    exact retry f df la acc cause here
  refine beforeFault (.bind ?_)
  exact locate (s := env) field o saved.user restart atAddr fun _ => k _

private theorem translateAgain {Q : Bool → Regs → InstrState → Prop}
    (k : ∀ twice, Q twice r x) :
    s.Runs (Sem.shows .rmwTranslatesTwice) r x Q :=
  ⟨trivial, fun twice _ => k twice⟩

private theorem update {sz : Size} {old : Bits sz.bits} {Q : Unit → Regs → InstrState → Prop}
    (field : Field s.space s.footprint x.mem p old)
    (o : Ordinary s.config r) (saved : Ordinary s.config x.saved) (restart : s.Restarts x)
    (retry : ∀ f : Flags, f.df = r.flags.df → s.Restarts { x with saved.flags := f })
    (atAddr : addr r.gpr base disp = p)
    (k : ∀ f : Flags, f.df = r.flags.df → ∀ d, Q () { r with flags := f }
      { x with mem := s.space.store x.mem p.toNat (Bits.toBytes 0#sz.bits), delayed := d }) :
    s.Runs (Ndd.modifyWithFlags (sz := sz) (.inPlace (.mem .unlocked (operand base disp)))
      (fun a => a &&& 0#sz.bits) fun _ result => (logicFlags result).write) r x Q := by
  rw [show (fun a : Bits sz.bits => a &&& 0#sz.bits) = (fun _ => 0#sz.bits) by
    funext a; simp]
  have early {R : Unit → Regs → InstrState → Prop} (finish : ∀ d, R () r { x with delayed := d }) :
      s.Runs (memFlagsFirst (operand base disp)
        (fun _ : Bits sz.bits => (logicFlags (0#sz.bits)).write) .unlocked) r x R := by
    refine .bind ⟨trivial, fun _ _ => .when (fun _ => ?_) fun _ => finish _⟩
    refine .bind (locate field o saved.user restart atAddr fun d => ?_)
    refine .bind (load field ?_)
    exact late field o saved retry atAddr finish
  refine .bind (early fun d => ?_)
  refine .bind (.bind (locate field o saved.user restart atAddr fun d' => ?_))
  refine .bind (load field ?_)
  refine .bind (translateAgain fun twice => ?_)
  cases twice
  · refine .bind (.done rfl (.bind (store (x := { x with delayed := d' }) field _ ?_)))
    exact logic (0#sz.bits) fun f df => k f df d'
  · refine .bind (locate field o saved.user restart atAddr fun d'' => ?_)
    refine .bind (store (x := { x with delayed := d'' }) field _ ?_)
    exact logic (0#sz.bits) fun f df => k f df d''

theorem correct : Correct := by
  intro c a m Q pc next bs base disp p sz width enc code rip atAddr room aligned k
  obtain ⟨bytes, len, rd, wr⟩ := room.points m
  have field : Field c.space c.fp m p (Bits.ofBytes sz.bits bytes) := by
    refine ⟨?_, room.low, aligned, c.apart, ?_, ?_⟩
    · rcases width with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rwa [repack len]
    · rwa [repack len]
  refine .update (Run c Q) ?_ fun _ _ run => run
  intro h cpu r fault f0 s cmov ordinary df0 eq retry
  have atPc : r.rip = pc := (congrArg IntRegs.rip eq).trans rip
  have regs : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have df : r.flags.df = a.flags.df := (congrArg (fun b => b.flags.df) eq).trans df0
  clear rip
  subst pc
  rw [ordinary.system.cycle]
  refine WpEnv.Wp.cycle (s := s) (subset := fun _ _ _ => true) rfl rfl ordinary rfl
    enc.low (code.code enc) (enc.decode cpu cmov) (retry r.flags df) ?_
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine update (sz := sz) field (ordinary.fetched _) ordinary (retry r.flags df)
    (fun f same => retry f (same.trans df)) (regs ▸ atAddr) ?_
  intro f same d
  refine ⟨ordinary.user.noStep, rfl, ⟨{ ordinary.user with }, ordinary.system, ordinary.hidden⟩,
    rfl, same.trans df, ?_⟩
  change Run c Q ⟨r.gpr, r.rip + Bits.ofNat 64 bs.length, f⟩ (c.store m p (0#sz.bits))
  rw [regs, enc.after]
  exact k f (same.trans df)

end X86Verify.Zero
