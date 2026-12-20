import X86Verify.Machine.Access
import X86Verify.Machine.Flags

/-!
Scalar instructions with register destinations and ordinary data accesses. A rule's last
argument is a continuation on the exact new state. The rules retain upper register bits on
byte and word writes and zero them on doubleword writes.
-/
namespace X86Verify.Machine
open X86 X86.User X86.User.WpEnv X86.Insn

def regValue {n : Nat} (old : U64) (value : Bits n) : U64 :=
  if n <ᵇ 32 then Bits.splice old 0 value else Bits.zext 64 value

@[simp] theorem regValue32 (old : U64) (value : Bits 32) :
    regValue old value = Bits.zext 64 value := rfl

@[simp] theorem regValue64 (old value : U64) : regValue old value = value := by
  change Bits.zext 64 value = value
  simp [Bits.zext]

def readRegAt (gprs : Table Gpr U64) (sz : Size) (g : Gpr) : Bits sz.bits :=
  Bits.zext sz.bits (gprs.get g)

def writeRegAt (gprs : Table Gpr U64) (g : Gpr) {n : Nat} (v : Bits n) : Table Gpr U64 :=
  gprs.set g (regValue (gprs.get g) v)

variable {c : Context} {a : IntRegs} {m : Contents} {Q : Post} {image : Image}
    {pc next : U64} {bytes : List Byte} {i : Instr} {base dst src : Gpr}
    {disp p : U64} {idx : Option Index} {sz : Size} {v old : Bits sz.bits}

namespace Exec

/-- A deterministic integer-state effect. The working registers can be identified with
the continuation's integer registers after doing the computation once at arbitrary `r`. -/
theorem effect (enc : Encoding image pc next i bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (change : IntRegs → IntRegs) (mem : Contents)
    (k : Exec c Q (change { a with rip := next }) mem)
    (run : ∀ h fault env saved,
      let s : WpEnv := ⟨h, c.space, c.fp, fault, env⟩
      Plain saved.user → s.Restarts ⟨saved, m, false⟩ →
      ∀ r, Ordinary h r → r.gpr = a.gpr →
        s.Runs i.dispatch r ⟨saved, m, false⟩ fun _ r' y =>
          y.saved = saved ∧ r' = withIntRegs r (change (intRegs r.user)) ∧ y.mem = mem) :
    Exec c Q a m := by
  refine compute enc code rip ?_
  intro h fault env saved _ plain restart r o eq
  refine (run h fault env saved plain restart r o (congrArg IntRegs.gpr eq)).mono ?_
  rintro _ _ _ ⟨kept, result, stored⟩
  exact ⟨kept, _, result, by rwa [eq, stored]⟩

theorem load
    (enc : Encoding image pc next
      (.move (.mov sz (.reg (.low dst) (.mem (operand base disp idx))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p v)
    (k : Exec c Q ⟨writeRegAt a.gpr dst v, next, a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b => { b with gpr := writeRegAt b.gpr dst v }) m k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind ?_))
  exact readData o plain restart (eq ▸ atAddr) held.read held.within held.low ⟨rfl, rfl, rfl⟩

theorem store
    (enc : Encoding image pc next
      (.move (.mov sz (.mem (operand base disp idx) (.reg (.low src))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Cell c m p old)
    (value : readRegAt a.gpr sz src = v)
    (k : Exec c Q { a with rip := next } (c.store m p v)) : Exec c Q a m := by
  refine effect enc code rip id (c.store m p v) k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine writeData o plain restart (eq ▸ atAddr) held.write (bytes_size _) held.within held.low
    ⟨rfl, rfl, ?_⟩
  change c.store m p (readRegAt r.gpr sz src) = c.store m p v
  rw [eq, value]

theorem storeImm
    (enc : Encoding image pc next
      (.move (.mov sz (.mem (operand base disp idx) (.imm v)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Cell c m p old)
    (k : Exec c Q { a with rip := next } (c.store m p v)) : Exec c Q a m := by
  refine effect enc code rip id (c.store m p v) k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact writeData o plain restart (eq ▸ atAddr) held.write (bytes_size _) held.within held.low
    ⟨rfl, rfl, rfl⟩

theorem mov
    (enc : Encoding image pc next
      (.move (.mov sz (.reg (.low dst) (.reg (.low src))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (readRegAt a.gpr sz src), next, a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip
    (fun b => { b with gpr := writeRegAt b.gpr dst (readRegAt b.gpr sz src) }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem movImm
    (enc : Encoding image pc next (.move (.mov sz (.reg (.low dst) (.imm v)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst v, next, a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b => { b with gpr := writeRegAt b.gpr dst v }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem lea {size : Size16Up}
    (enc : Encoding image pc next (.move (.lea size dst (operand base disp idx))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (Bits.zext size.bits (addr a.gpr base disp idx)),
      next, a.flags⟩ m) : Exec c Q a m := by
  refine effect enc code rip (fun b =>
    { b with gpr := writeRegAt b.gpr dst (Bits.zext size.bits (addr b.gpr base disp idx)) }) m k ?_
  intro _ _ _ _ _ _ _ _ _ _
  exact .bind (.done rfl (.bind (.done address ⟨rfl, rfl, rfl⟩)))

theorem cmp (enc : Encoding image pc next
      (.arithmetic (.cmp sz (.reg (.low dst) (.reg (.low src))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨a.gpr, next,
      compareFlags (readRegAt a.gpr sz dst) (readRegAt a.gpr sz src) a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b =>
    { b with flags := compareFlags (readRegAt b.gpr sz dst) (readRegAt b.gpr sz src) b.flags }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem cmpImm (enc : Encoding image pc next
      (.arithmetic (.cmp sz (.reg (.low dst) (.imm v)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨a.gpr, next, compareFlags (readRegAt a.gpr sz dst) v a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b =>
    { b with flags := compareFlags (readRegAt b.gpr sz dst) v b.flags }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem cmpLoad (enc : Encoding image pc next
      (.arithmetic (.cmp sz (.reg (.low dst) (.mem (operand base disp idx))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p v)
    (k : Exec c Q ⟨a.gpr, next, compareFlags (readRegAt a.gpr sz dst) v a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b =>
    { b with flags := compareFlags (readRegAt b.gpr sz dst) v b.flags }) m k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  exact readData o plain restart (eq ▸ atAddr) held.read held.within held.low ⟨rfl, rfl, rfl⟩

theorem cmpMem (enc : Encoding image pc next
      (.arithmetic (.cmp sz (.mem (operand base disp idx) (.reg (.low src))))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p v)
    (k : Exec c Q ⟨a.gpr, next, compareFlags v (readRegAt a.gpr sz src) a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b =>
    { b with flags := compareFlags v (readRegAt b.gpr sz src) b.flags }) m k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind ?_))
  exact readData o plain restart (eq ▸ atAddr) held.read held.within held.low ⟨rfl, rfl, rfl⟩


theorem movzx {size : Size16Up} {source : Size32Down}
    (enc : Encoding image pc next
      (.move (.extend .unsigned size dst source (.reg (.low src)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (k : Exec c Q ⟨writeRegAt a.gpr dst
      (Bits.zext size.bits (readRegAt a.gpr source.size src)), next, a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b =>
    { b with gpr := writeRegAt b.gpr dst (Bits.zext size.bits (readRegAt b.gpr source.size src)) }) m k ?_
  exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem movzxLoad {size : Size16Up} {source : Size32Down} {x : Bits source.size.bits}
    (enc : Encoding image pc next
      (.move (.extend .unsigned size dst source (.mem (operand base disp idx)))) bytes)
    (code : image.Loaded c m) (rip : a.rip = pc)
    (atAddr : addr a.gpr base disp idx = p) (held : Read c m p x)
    (k : Exec c Q ⟨writeRegAt a.gpr dst (Bits.zext size.bits x), next, a.flags⟩ m) :
    Exec c Q a m := by
  refine effect enc code rip (fun b =>
    { b with gpr := writeRegAt b.gpr dst (Bits.zext size.bits x) }) m k ?_
  intro _ _ _ _ _ plain restart r o eq
  refine .bind (.done rfl (.bind ?_))
  exact readData o plain restart (eq ▸ atAddr) held.read held.within held.low ⟨rfl, rfl, rfl⟩

end Exec
end X86Verify.Machine
