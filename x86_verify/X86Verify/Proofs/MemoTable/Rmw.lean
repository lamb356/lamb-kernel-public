import X86Verify.Machine.Scalar

/-!
Unlocked read-modify-write. Rattle may translate for the read, translate again
for the store, and even change arithmetic flags on a late page fault. Every
translation is checked and a retry can start with any arithmetic flags.
-/
namespace X86Verify.MemoTable
open X86 X86.User X86.User.WpEnv X86.Insn Machine

set_option maxHeartbeats 800000
set_option pp.maxSteps 160
set_option pp.deepTerms false
set_option maxRecDepth 4096

namespace Rmw
variable {s : WpEnv} {x : InstrState} {r : Regs} {p : U64} {n : Nat} {v : Bits n}
  {base : Gpr} {disp : U64} {idx : Option Index}

/-- A handler for faults within an instruction, including delayed translations. -/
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
  refine WpEnv.Wp.bind (WpEnv.Wp.bind ?_)
  exact run

private theorem changeFlags {Q : Unit → Regs → InstrState → Prop} (change : FlagChange)
    (k : ∀ f, Q () { r with flags := f } x) :
    s.Runs change.write r x Q := by
  cases change with
  | exact _ => exact k _
  | leaving => exact .bind (.done rfl (.undefine fun _ => k _))

private theorem flat {disp idx} :
    Segmentation.longModeBase r (operand base disp idx).seg = 0#64 := by
  simp only [operand, Decode.DecodeM.usualSeg]
  split <;> rfl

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

/-- `loadThenStore` uses *write* translations for a load. Matching read
permissions justify the stable load at those exact physical addresses. -/
private theorem loadAt {loc : Loc} {Q : Bits n → Regs → InstrState → Prop}
    (w : Machine.Scalar n) (rd : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (wr : PointsTo s.space s.footprint x.mem .write p.toNat v.toBytes)
    (here : loc = s.space.loc .write p.toNat v.toBytes.length)
    (len : loc.length = n / 8)
    (whole : ∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false)
    (k : Q v r x) : s.Runs (Sem.load n loc) r x Q := by
  rw [sameLoc rd wr] at here
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split, whole]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have width : 8 * loc.length = n := by unfold Machine.Scalar at w; omega
  have value : v = 0#n ||| Bits.zext n (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, width, here, rd.seen same, fromBytes w]
    simp [Bits.zext]
  rwa [value] at k

private theorem storeAt {loc : Loc} {old : List Byte} {Q : Unit → Regs → InstrState → Prop}
    (w : Machine.Scalar n) (wr : PointsTo s.space s.footprint x.mem .write p.toNat old)
    (size : old.length = n / 8) (here : loc = s.space.loc .write p.toNat old.length)
    (len : loc.length = n / 8)
    (whole : ∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false)
    (k : Q () r { x with mem := s.space.store x.mem p.toNat v.toBytes }) :
    s.Runs (Sem.store loc v) r x Q := by
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, len]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, bytes_size, ← size, ← here, ← zip] at k
  rw [Physical.store, Physical.split, whole]
  rcases w with rfl | rfl | rfl | rfl <;>
    exact ⟨(places ▸ permits_loc :), (places ▸ wr.writes :), k⟩

/-- At a late fault only the arithmetic flags can be persisted. -/
private theorem late {Q : Unit → Regs → InstrState → Prop}
    (ordinary : Ordinary s.config r) (saved : Ordinary s.config x.saved)
    (restarts : ∀ f, s.Restarts { x with saved.flags := f })
    (whereAt : addr r.gpr base disp idx = p)
    (w : Machine.Scalar n) (wr : PointsTo s.space s.footprint x.mem .write p.toNat v.toBytes)
    (within : p.toNat % 8 + n / 8 ≤ 8) (low : p.toNat < 2 ^ 47)
    (change : FlagChange) (k : Q () r x) :
    s.Runs (faultLate (operand base disp idx) (n / 8) .write
      (do change.write; persistFlags)) r x Q := by
  subst p
  let first : Sem Unit := do change.write; persistFlags
  let env := { s with onFault := fun e y => s.Runs (do first; Sem.raise e) r y Q }
  have retry : env.Restarts x := by
    intro la acc cause here
    change s.Runs (do first; Sem.raise (.pageFault la acc cause)) r _ Q
    refine .bind (.bind (changeFlags change fun f => ?_))
    have restored : ∀ z, RestoreKept z z := by
      intro z
      cases z with
      | none => trivial
      | some _ => exact .inr ⟨_, rfl, fun _ => id⟩
    refine ⟨⟨rfl, ⟨saved.hidden, restored _⟩, ⟨rfl, rfl, saved.user.data⟩,
      ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
    exact restarts f la acc cause here
  refine beforeFault (.bind (.bind (.done address ?_)))
  exact locateWithin (s := env) ordinary saved.user retry flat wr (bytes_size _)
    (by unfold Machine.Scalar at w; omega) within low fun _ _ _ _ => k

private theorem shows {Q : Bool → Regs → InstrState → Prop}
    (feature : X86.Choice) (next : ∀ choice, Q choice r x) :
    s.Runs (Sem.shows feature) r x Q :=
  ⟨trivial, fun choice _ => next choice⟩

/-- Model both the optional early read (before the real update) and the
processor's independent decision to translate the store a second time. -/
private theorem update {Q : Unit → Regs → InstrState → Prop} {sz : Size} {v : Bits sz.bits}
    (ordinary : Ordinary s.config r) (saved : Ordinary s.config x.saved)
    (restarts : ∀ f, s.Restarts { x with saved.flags := f })
    (whereAt : addr r.gpr base disp idx = p)
    (rd : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (wr : PointsTo s.space s.footprint x.mem .write p.toNat v.toBytes)
    (within : p.toNat % 8 + sz.bits / 8 ≤ 8) (low : p.toNat < 2 ^ 47)
    (op : Bits sz.bits → Bits sz.bits) (change : Bits sz.bits → Bits sz.bits → FlagChange)
    (k : ∀ f, Q () { r with flags := f }
      { x with mem := s.space.store x.mem p.toNat (op v).toBytes }) :
    s.Runs (Ndd.modifyWithFlags (sz := sz) (.inPlace (.mem .unlocked (operand base disp idx)))
      op fun a b => (change a b).write) r x Q := by
  subst p
  have w : Machine.Scalar sz.bits := by unfold Machine.Scalar; cases sz <;> decide
  have pos : 0 < sz.bits / 8 := by unfold Machine.Scalar at w; omega
  have restart : s.Restarts x := restarts x.saved.flags
  have early {R : Unit → Regs → InstrState → Prop} (finish : R () r x) :
      s.Runs (memFlagsFirst (operand base disp idx)
        (fun a => (change a (op a)).write) .unlocked) r x R := by
    refine .bind ⟨trivial, fun _ _ => .when (fun _ => ?_) fun _ => finish⟩
    refine .bind (.bind (.done address ?_))
    refine locateWithin ordinary saved.user restart flat wr (bytes_size _) pos within low
      fun loc here len whole => ?_
    refine .bind (loadAt w rd wr here len whole ?_)
    exact late ordinary saved restarts rfl w wr within low (change v (op v)) finish
  refine .bind (early ?_)
  refine .bind (.bind (.bind (.done address ?_)))
  refine locateWithin ordinary saved.user restart flat wr (bytes_size _) pos within low
    fun loc here len whole => ?_
  refine .bind (loadAt w rd wr here len whole ?_)
  refine .bind (shows .rmwTranslatesTwice fun twice => ?_)
  cases twice
  · refine .bind (.done rfl (.bind (storeAt w wr (bytes_size _) here len whole ?_)))
    exact changeFlags _ k
  · refine .bind (.bind (.done address ?_))
    refine locateWithin ordinary saved.user restart flat wr (bytes_size _) pos within low
      fun dest maps size intact => ?_
    refine .bind (storeAt w wr (bytes_size _) maps size intact ?_)
    exact changeFlags _ k

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Machine.Image}
   {pc next : U64} {bytes : List Byte}

theorem inc {old : U64}
    (enc : Encoding image pc next (.arithmetic (.unary .inc .b64
      (.inPlace (.mem .unlocked (operand base disp idx))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (whereAt : addr a.gpr base disp idx = p) (cell : Cell c m p old)
    (k : ∀ f, Exec c Q ⟨a.gpr, next, f⟩ (c.store m p (old + 1#64))) :
    Exec c Q a m := by
  refine Exec.computeRmw enc code rip ?_
  intro _ _ _ _ _ _ saved restart r ordinary eq
  have ge : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have ip : r.rip = next := congrArg IntRegs.rip eq
  rw [← ge, ← ip] at k
  refine .bind (.done rfl ?_)
  refine update (sz := .b64) ordinary saved restart (ge ▸ whereAt) cell.read cell.write
    cell.within cell.low (fun x => x + 1#64)
    (fun x y => .exact fun f => UnaryOp.inc.flags x y f) ?_
  exact fun _ => ⟨rfl, _, rfl, k _⟩

theorem byte {old mask : Byte} {op : AluOp}
    (enc : Encoding image pc next (.arithmetic (.alu op .b8
      (.inPlace (.mem .unlocked (operand base disp idx) (.imm mask))) .set)) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (whereAt : addr a.gpr base disp idx = p) (cell : Cell c m p old)
    (k : ∀ f, Exec c Q ⟨a.gpr, next, f⟩ (c.store m p (op.apply old mask))) :
    Exec c Q a m := by
  refine Exec.computeRmw enc code rip ?_
  intro _ _ _ _ _ _ saved restart r ordinary eq
  have ge : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  have ip : r.rip = next := congrArg IntRegs.rip eq
  rw [← ge, ← ip] at k
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine update (sz := .b8) ordinary saved restart (ge ▸ whereAt) cell.read cell.write
    cell.within cell.low (fun x => op.apply x mask) (fun x y => op.flags x mask y) ?_
  exact fun _ => ⟨rfl, _, rfl, k _⟩

end Rmw
end X86Verify.MemoTable
