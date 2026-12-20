import X86Verify.Specs.Dispatch
import X86Verify.Proofs.Front.Frame
import X86Verify.Proofs.Header.Memory

/-! A common frame invariant for all three callees. The two outstanding
loops may write the arena. None may overwrite the saved registers, the
wrapper's empty output slice or either caller's return address. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine
set_option maxRecDepth 4096

variable {c : Context} {x : Abi.Call} {a : IntRegs} {m n o : Contents}

structure Saved (c : Context) (x : Abi.Call) (a : IntRegs) (m n : Contents) : Prop where
  code : programImage.Loaded c n
  stack : Stack c n x.sp x.ret (32 + x.depth)
  spills : ∀ i, 0 < i → i ≤ 6 → Read c n (slot x.sp (32+i)) (a.gpr.get (Front.saved i))
  outside : Outside c m n (Abi.coreWrites x)
  ra : Read c n (slot x.sp 32) 0x40d651#64
  ptr : Read c n (slot x.sp 31) 4#64
  count : Read c n (slot x.sp 30) 0#64

theorem saved (f : Front.Frame c x a m 6 n) : Saved c x a m n :=
  ⟨f.code, f.stack, f.spills, f.outside.weaken
    (fun _ hit => .inl ⟨hit.1, by have := hit.2; omega⟩), f.ra, f.ptr, f.count⟩

def allowed (x : Abi.Call) (p : Nat) :=
  Front.below x 6 p ∨ x.inArena p ∨ Region x.result 176 p

theorem Saved.keep (h : Saved c x a m n) (pre : Abi.CorePre c x a m)
    {w : Nat → Prop} (out : Outside c n o w) (code : programImage.Loaded c o)
    (cut : ∀ p, w p → allowed x p) : Saved c x a m o := by
  have deep := pre.buffers.parserRoom
  have room := h.stack.room
  have result : x.result.toNat = x.sp.toNat - 224 := h.stack.slotNat (i := 28) (by omega)
  have protect {p : Nat} (lo : x.sp.toNat - 304 ≤ p) (hi : p < x.sp.toNat + 8)
      (safe : p < x.sp.toNat - 224 ∨ x.sp.toNat ≤ p) : ¬w p := by
    intro hit
    rcases cut p hit with r | ar | r
    · have := r.2
      omega
    · exact (pre.buffers.apart p (by omega) hi).2.1 ar
    · unfold Region at r
      omega
  have read {i : Nat} {v : U64} (r : Read c n (slot x.sp i) v)
      (lo : 30 ≤ i) (hi : i ≤ 38) : Read c o (slot x.sp i) v := by
    refine out.read r fun j small => ?_
    rw [h.stack.slotNat (by omega)]
    exact protect (by omega) (by omega) (.inl (by omega))
  have stack : Stack c o x.sp x.ret (32 + x.depth) := by
    refine ⟨out.read h.stack.ra (fun j small => protect (by omega) (by omega)
      (.inr (by omega))), h.stack.low, room, fun j pos le => ?_⟩
    obtain ⟨_, held⟩ := h.stack.cells j pos le
    exact held.refresh _
  refine ⟨code, stack, fun j lo hi => read (h.spills j lo hi) (by omega) (by omega),
    h.outside.trans (out.weaken ?_), read h.ra (by decide) (by decide),
    read h.ptr (by decide) (by decide), read h.count (by decide) (by decide)⟩
  intro p loc
  rcases cut p loc with localHit | ar | res
  · have := localHit.2
    exact .inl ⟨localHit.1, by omega⟩
  · exact .inr ar
  · unfold Region at res
    left
    unfold Abi.Call.inStack Scratch
    omega

theorem Saved.slot (h : Saved c x a m n) {i width p : Nat}
    (fit : i ≤ 32 + x.depth) (gap : 304 + width ≤ 8 * i)
    (loc : Region (Machine.slot x.sp i) width p) : allowed x p := by
  have room := h.stack.room
  rw [Region, h.stack.slotNat fit] at loc
  left
  unfold Front.below Abi.Call.inStack Scratch
  omega

theorem Saved.put (h : Saved c x a m n) (pre : Abi.CorePre c x a m)
    {i : Nat} {bits : Nat} {old : Bits bits} (held : Cell c n (Machine.slot x.sp i) old)
    (fit : i ≤ 32 + x.depth) (gap : 304 + bits / 8 ≤ 8 * i) (v : Bits bits) :
    Saved c x a m (c.store n (Machine.slot x.sp i) v) :=
  h.keep pre Outside.single (held.loaded h.code v) (fun _ => h.slot fit gap)

theorem Saved.preserve (h : Saved c x a m n) (pre : Abi.CorePre c x a m) {p}
    (loc : localWrites x p) : allowed x p := by
  have deep := pre.buffers.parserRoom
  rcases loc with ⟨st, lo⟩ | ar
  · rw [h.stack.slotNat (by omega)] at lo
    exact .inl ⟨st, by omega⟩
  · exact .inr (.inl ar)

theorem Saved.finish (h : Saved c x a m n) (pre : Abi.CorePre c x a m) {p}
    (loc : Outcome.writes x p) : allowed x p := by
  have deep := pre.buffers.parserRoom
  have room := h.stack.room
  rcases loc with lo | res
  · rw [Scratch, h.stack.slotNat (by omega)] at lo
    left
    unfold Front.below Abi.Call.inStack Scratch
    omega
  · exact .inr (.inr res)

end X86Verify.Dispatch
