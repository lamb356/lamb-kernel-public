import X86Verify.Specs.Front
import X86Verify.Proofs.Abi.Frame

/-! The parser may overwrite its own stack and 56 bytes of caller storage.
The proof keeps both return addresses, the six Rust saves and the wrapper's
outgoing arguments separate from all of those writes. -/
namespace X86Verify.Front
open X86 X86.User Machine

variable {c : Context} {x : Abi.Call} {a : IntRegs} {m n o : Contents} {k i : Nat}

def below (x : Abi.Call) (k : Nat) (p : Nat) :=
  x.inStack p ∧ p < x.sp.toNat - 8 * (32 + k)

theorem Frame.buffers (f : Frame c x a m k n) (h : Abi.CorePre c x a m) :
    Abi.Buffers c n x :=
  h.buffers.restore (f.outside.weaken fun _ hit => hit.1)

theorem Frame.keep (f : Frame c x a m k n) {allowed : Nat → Prop}
    (depth : k ≤ x.depth) (write : Outside c n o allowed) (code : programImage.Loaded c o)
    (cut : ∀ p, allowed p → below x k p) : Frame c x a m k o := by
  have preserve {j : Nat} {v : U64} (old : Read c n (slot x.sp j) v)
      (fit : j ≤ 32 + x.depth) (le : j ≤ 32+k) : Read c o (slot x.sp j) v := by
    refine write.read old fun i lt hit => ?_
    have upper := (cut _ hit).2
    rw [f.stack.slotNat fit] at upper
    omega
  refine ⟨code, ⟨write.read f.stack.ra ?_, f.stack.low, f.stack.room, ?_⟩, ?_,
    f.outside.trans (write.weaken ?_), preserve f.ra (by omega) (by omega),
    preserve f.ptr (by omega) (by omega), preserve f.count (by omega) (by omega)⟩
  · intro i lt hit
    have := (cut _ hit).2
    omega
  · intro j positive le
    obtain ⟨_, cell⟩ := f.stack.cells j positive le
    exact cell.refresh o
  · intro j positive le
    exact preserve (f.spills j positive le) (by omega) (by omega)
  · intro p hit
    have located := cut p hit
    exact ⟨located.1, by have := located.2; omega⟩

theorem Frame.put (f : Frame c x a m k n) (after : 32 + k < i)
    (fit : i ≤ 32+x.depth) (v : U64) :
    Frame c x a m k (c.store n (slot x.sp i) v) := by
  obtain ⟨_, held⟩ := f.stack.cells i (by omega) fit
  have room := f.stack.room
  refine f.keep (by omega) Outside.single (held.loaded f.code v) ?_
  intro p loc
  rw [Region, f.stack.slotNat fit] at loc
  unfold below Abi.Call.inStack Scratch
  omega

theorem Frame.push (f : Frame c x a m k n) (fit : k+1 ≤ x.depth) :
    Frame c x a m (k+1) (c.store n (slot x.sp (32+(k+1))) (a.gpr.get (saved (k+1)))) := by
  have h := f.put (i := 32+(k+1)) (by omega) (by omega) (a.gpr.get (saved (k+1)))
  refine ⟨h.code, h.stack, ?_, h.outside, h.ra, h.ptr, h.count⟩
  intro j pos le
  by_cases last : j = k+1
  · subst j
    obtain ⟨_, cell⟩ := f.stack.cells (32+(k+1)) (by omega) (by omega)
    exact (cell.put _).toRead
  · exact h.spills j pos (by omega)

theorem parseWrites (f : Frame c x a m 6 n) (deep : 70 ≤ x.depth)
    {p : Nat} (loc : Header.ParseWrites (parser x) p) :
    below x 6 p ∧ (p < x.sp.toNat - 672 ∨ x.sp.toNat - 640 ≤ p) := by
  have room := f.stack.room
  change Scratch (slot x.sp 84) 18 p ∨ Region (slot x.sp 80) 56 p at loc
  rw [Scratch, Region, f.stack.slotNat (by omega), f.stack.slotNat (by omega)] at loc
  unfold below Abi.Call.inStack Scratch
  omega

end X86Verify.Front
