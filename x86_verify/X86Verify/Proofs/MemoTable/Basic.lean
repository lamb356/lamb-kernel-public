import X86Verify.Specs.MemoTable

/-! Memory and register facts independent of any instruction stream. -/
namespace X86Verify.MemoTable
open X86 X86.User Machine

set_option maxHeartbeats 120000
set_option pp.maxSteps 160
set_option pp.deepTerms false

theorem addNat (p : U64) (d : Nat) (small : p.toNat + d ≤ 2 ^ 47) :
    (p + Bits.ofNat 64 d).toNat = p.toNat + d := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem dword (x : Word) : Bits.zext 32 (Bits.zext 64 x) = x := by
  simp [Bits.zext]

theorem byteLow (x : U64) (y : Byte) :
    Bits.zext 8 (Bits.splice x 0 y) = y := by
  simp [Bits.splice, Bits.slice, Bits.zext, ← BitVec.xor_assoc]

theorem byteOfWord (x : Word) :
    Bits.zext 8 (Bits.zext 64 x) = Bits.zext 8 x := by
  simp [Bits.zext]

theorem wordOfReg (x : U64) :
    Bits.zext 8 (Bits.zext 32 x) = Bits.zext 8 x := by
  simp [Bits.zext]

theorem lowByteMov (x : U64) :
    Bits.zext 8 (Bits.zext 64 (Bits.zext 32 x)) = Bits.zext 8 x :=
  (byteOfWord _).trans (wordOfReg _)

/-- Rattle also models the APX registers R16–R31. -/
def High (a b : IntRegs) : Prop :=
  ∀ g : Gpr, 16 ≤ g.number → b.gpr.get g = a.gpr.get g

theorem High.refl {a : IntRegs} : High a a := fun _ _ => rfl

theorem High.trans {a b d : IntRegs} (ab : High a b) (bd : High b d) : High a d :=
  fun g h => (bd g h).trans (ab g h)

theorem High.fromKept {a b : IntRegs} {changed : List Gpr} (h : Preserved a b changed)
    (small : ∀ g ∈ changed, g.number < 16) : High a b :=
  fun g ge => h g fun mem => Nat.not_lt_of_ge ge (small g mem)

macro "preserve_high" : tactic =>
  `(tactic| (intro g ge; cases g <;> first | exact False.elim (by revert ge; decide) | rfl))

/-- Keep the address arithmetic independent of the concrete hash expression. -/
private theorem indexedLow (data : U64) (off : Nat)
    (bound : data.toNat + 4 * (off + 20) ≤ 2 ^ 47) :
    (data + Bits.ofNat 64 (4 * off)).toNat + 80 ≤ 2 ^ 47 := by
  rw [addNat data (4 * off) (by omega)]
  omega

theorem Layout.ptrLow {t : Call} (l : Layout t) (active : t.active) :
    t.ptr.toNat + 80 ≤ 2 ^ 47 :=
  indexedLow t.data t.off.toNat (l.inArena active)

theorem wayNat {p : U64} (h : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo) :
    (wayAddr p i).toNat = p.toNat + 20 * i.val :=
  addNat _ _ (by have := i.isLt; omega)

theorem wayLow {p : U64} (h : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo) :
    (wayAddr p i).toNat + 20 ≤ 2 ^ 47 := by
  rw [wayNat h]
  have := i.isLt
  omega

theorem wayInside {p : U64} (h : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo) {la : Nat}
    (inside : Region (wayAddr p i) 20 la) : Region p 80 la := by
  rw [Region, wayNat h] at inside
  have := i.isLt
  unfold Region
  omega

def tag (p : U64) (i : WayNo) := wayAddr p i + 16#64

theorem tagNat {p : U64} (h : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo) :
    (tag p i).toNat = p.toNat + 20 * i.val + 16 := by
  have := wayLow h i
  rw [tag, addNat (wayAddr p i) 16 (by omega), wayNat h]

theorem tagLow {p : U64} (h : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo) :
    (tag p i).toNat + 4 ≤ 2 ^ 47 := by
  rw [tagNat h]
  have := i.isLt
  omega

theorem tagInside {p : U64} (h : p.toNat + 80 ≤ 2 ^ 47) (i : WayNo) {la : Nat}
    (inside : Region (tag p i) 4 la) : Region (wayAddr p i) 20 la := by
  rw [Region, tagNat h] at inside
  rw [Region, wayNat h]
  omega

theorem byteBytes (x : Byte) : x.toBytes = [x] := by
  change [Bits.zext 8 (x >>> 0)] = _
  simp [Bits.zext]

theorem subByte {c : Context} {m : Contents} {p : U64} {n : Nat} {v : Bits n}
    (h : Cell c m p v) (j : Nat) (inside : j < n / 8) (low : p.toNat + n / 8 ≤ 2 ^ 47) :
    Cell c m (p + Bits.ofNat 64 j) (Bits.lane v 8 j) := by
  have pos := addNat p j (by omega)
  have held {kind} (old : PointsTo c.space c.fp m kind p.toNat v.toBytes) :
      PointsTo c.space c.fp m kind (p + Bits.ofNat 64 j).toNat (Bits.lane v 8 j).toBytes := by
    rw [pos, byteBytes]
    obtain ⟨a, found, value, ok⟩ := old.byte j (Bits.lane v 8 j)
      (by simp [Bits.toBytes, List.getElem?_range inside])
    exact .cons found value ok .nil
  exact ⟨⟨by omega, by omega, held h.read⟩, held h.write⟩

theorem keptHigh {a b : IntRegs} {changed : List Gpr}
    (h : Preserved a b changed) (small : changed.all (fun g => decide (g.number < 16)) = true) :
    High a b :=
  High.fromKept h fun g mem => of_decide_eq_true (List.all_eq_true.mp small g mem)

end X86Verify.MemoTable
