-- The access rules extend Rattle X86Demo.Proofs.Instructions (Anthropic PBC, Apache-2.0).
import X86Verify.Machine.Memory

/-!
Loads and stores through data segments. Prove translation and the absence of tearing once
for every access within one aligned eight-byte block. This also covers byte/word operations,
and for unaligned accesses it suffices to prove containment in that block.
-/
namespace X86Verify.Machine
open X86 X86.User X86.User.WpEnv X86.Insn

private theorem contiguous {space : AddressSpace} {kind : AccessKind} {n la a : Nat}
    (each : ∀ j, j < n → space.lookup kind (la + j) = some (a + j)) :
    space.loc kind la n = List.range' a n := by
  induction n generalizing la a with
  | zero => rfl
  | succ n ih =>
    have head : space.lookup kind la = some a := each 0 (by omega)
    rw [AddressSpace.loc_succ head, List.range'_succ]
    congr 1
    apply ih
    intro j lt
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using each (j + 1) (by omega)

variable {s : WpEnv} {x : InstrState} {r : Regs} {p : U64} {seg : Seg}
  {kind : AccessKind} {n : Nat} {v : Bits n}

theorem locateWithin {old : List Byte} {Q}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (flat : Segmentation.longModeBase r seg = 0#64)
    (held : PointsTo s.space s.footprint x.mem kind p.toNat old)
    (size : old.length = n) (positive : 0 < n)
    (within : p.toNat % 8 + n ≤ 8) (low : p.toNat < 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind p.toNat old.length → loc.length = n →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
    s.Runs (Sem.locate seg p n kind) r x Q := by
  have span : Span p n := ⟨by omega, positive⟩
  have ⟨a, (found : s.space.lookup kind p.toNat = some a), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat flat span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  have page : min n (pageBytes - p.toNat % pageBytes) = n := by unfold pageBytes; omega
  have line : n ≤ lineBytes - p.toNat % lineBytes := by unfold lineBytes; omega
  rw [Physical.locate, page, if_pos (beq_iff_eq.2 rfl), Physical.locateLines, if_pos (leb_iff.2 line)]
  obtain ⟨mapping, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain low found restarts
    (k _ ?_ List.length_range' fun cpu => ?_)))
  · rw [size]
    symm
    apply contiguous
    intro j lt
    have same : (p.toNat + j) / pageBytes = p.toNat / pageBytes := by unfold pageBytes; omega
    rw [AddressSpace.lookup, same, mapped, Option.map_some]
    exact congrArg some (by unfold pageBytes PAddr; omega)
  · have whole : Physical.within 8 (mapping.frame * pageBytes + p.toNat % pageBytes) n = true :=
      leb_iff.2 (by unfold pageBytes; omega)
    have head (a : Nat) : (List.range' a n).headD 0 = a := by
      cases n
      · cases positive
      · rfl
    rw [List.length_range', head, Physical.tears, Physical.tearing, if_pos whole]
    rfl

/-- The widths of ordinary scalar memory operands. -/
def Scalar (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

theorem fromBytes (w : Scalar n) (v : Bits n) : Bits.ofBytes n v.toBytes = v := by
  rcases w with rfl | rfl | rfl | rfl
  · exact Contents.read_write_place (Table.const 0#8) (loc := List.range 1) rfl List.nodup_range v
  · exact Contents.read_write_place (Table.const 0#8) (loc := List.range 2) rfl List.nodup_range v
  · exact Contents.read_write_place (Table.const 0#8) (loc := List.range 4) rfl List.nodup_range v
  · exact ofBytes_toBytes v

theorem loadWithin {Q} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (restarts : s.Restarts x) (flat : Segmentation.longModeBase r seg = 0#64)
    (w : Scalar n) (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (within : p.toNat % 8 + n / 8 ≤ 8) (low : p.toNat < 2 ^ 47) (k : Q v r x) :
    s.Runs (Sem.locate seg p (n / 8) .read) r x fun loc r y =>
      s.Runs (Sem.load n loc) r y Q := by
  refine locateWithin o plain restarts flat held (bytes_size v) (by unfold Scalar at w; omega)
    within low fun loc here len whole => ?_
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split, whole]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have width : 8 * loc.length = n := by unfold Scalar at w; omega
  have value : v = 0#n ||| Bits.zext n (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, width, here, held.seen same, fromBytes w]
    simp [Bits.zext]
  rwa [value] at k

theorem storeWithin {old Q} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (restarts : s.Restarts x) (flat : Segmentation.longModeBase r seg = 0#64)
    (w : Scalar n) (held : PointsTo s.space s.footprint x.mem .write p.toNat old)
    (size : old.length = n / 8) (within : p.toNat % 8 + n / 8 ≤ 8) (low : p.toNat < 2 ^ 47)
    (k : Q () r { x with mem := s.space.store x.mem p.toNat v.toBytes }) :
    s.Runs (Sem.locate seg p (n / 8) .write) r x fun loc r y =>
      s.Runs (Sem.store loc v) r y Q := by
  refine locateWithin o plain restarts flat held size (by unfold Scalar at w; omega)
    within low fun loc here len whole => ?_
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, len]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, bytes_size, ← size, ← here, ← zip] at k
  rw [Physical.store, Physical.split, whole]
  rcases w with rfl | rfl | rfl | rfl <;>
    exact ⟨(places ▸ permits_loc :), (places ▸ held.writes :), k⟩

/-- The default segment is SS for RSP/RBP and DS otherwise. Both are flat in long mode. -/
def operand (base : Gpr) (disp : U64) (index : Option Index := none) : Address :=
  ⟨Decode.DecodeM.usualSeg (some base), .regs (some base) index, disp, .b64⟩

private theorem operand_flat {base disp idx} :
    Segmentation.longModeBase r (operand base disp idx).seg = 0#64 := by
  simp only [operand, Decode.DecodeM.usualSeg]
  split <;> rfl

def addr (gprs : Table Gpr U64) (base : Gpr) (disp : U64) (idx : Option Index := none) : U64 :=
  gprs.get base + (idx.map fun i => gprs.get i.reg <<< i.scale.shift).getD 0#64 + disp

@[simp] theorem addr_base {gprs base disp} :
    addr gprs base disp = gprs.get base + disp := by simp [addr]

theorem address {base disp idx env} :
    effectiveAddress (operand base disp idx) env r = .ret (addr r.gpr base disp idx, r) := by
  refine bind_done rfl ?_
  change Prog.ret (Bits.zext 64 (Bits.zext 64 (addr r.gpr base disp idx)), r) = _
  simp [Bits.zext]

theorem readData {base disp idx} {size : Size} {v : Bits size.bits}
    {Q : Bits size.bits → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atAddr : addr r.gpr base disp idx = p)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (within : p.toNat % 8 + size.bits / 8 ≤ 8) (low : p.toNat < 2 ^ 47) (k : Q v r x) :
    s.Runs (readMem size (operand base disp idx)) r x Q := by
  subst p
  refine .bind (.bind (.done address ?_))
  have scalar : Scalar size.bits := by unfold Scalar; cases size <;> decide
  exact loadWithin o plain restarts (operand_flat (base := base) (disp := disp) (idx := idx)) scalar held within low k

theorem writeData {base disp idx old Q} {size : Size} {v : Bits size.bits}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (atAddr : addr r.gpr base disp idx = p)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat old)
    (width : old.length = size.bits / 8)
    (within : p.toNat % 8 + size.bits / 8 ≤ 8) (low : p.toNat < 2 ^ 47)
    (k : Q () r { x with mem := s.space.store x.mem p.toNat v.toBytes }) :
    s.Runs (writeMem size (operand base disp idx) v) r x Q := by
  subst p
  refine .bind (.bind (.done address ?_))
  have scalar : Scalar size.bits := by unfold Scalar; cases size <;> decide
  exact storeWithin o plain restarts (operand_flat (base := base) (disp := disp) (idx := idx)) scalar held width within low k

end X86Verify.Machine
