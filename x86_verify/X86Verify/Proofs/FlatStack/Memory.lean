import X86Verify.Specs.FlatStack

/-! Separate the two possible stores from all other fields of the concrete stack and
arena. The same lemmas preserve the complete array and the caller's return slot. -/
namespace X86Verify.FlatStack
open X86 X86.User Machine

variable {c : Context} {m : Contents} {t : Layout} {s : State} {i : Nat} {mutable : Bool}

private theorem offset (p : U64) (d : Nat) (low : p.toNat + d ≤ 2 ^ 47) :
    (p + Bits.ofNat 64 d).toNat = p.toNat + d := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem elemNat (valid : t.Valid) (bound : i < t.len.toNat) :
    (t.elem i).toNat = t.buf.toNat + 4 * i := by
  have low := valid.bufLow
  unfold Bits.toNat at *
  simp only [Layout.elem, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

private theorem Element.keep {p q : U64} {v w : Word}
    (h : Element mutable c m p v) (sep : Separate p 32 q 32) :
    Element mutable c (c.store m q w) p v := by
  cases mutable
  · exact Read.keep h sep
  · exact Cell.keep h sep

theorem View.putDepth (view : View mutable c m t s) (valid : t.Valid) (d : Word) :
    View mutable c (c.store m t.depthPtr d) t { s with depth := d } := by
  have low := valid.selfLow
  have arena := valid.arenaLow
  have dp : t.depthPtr.toNat = t.self.toNat + 8 := offset _ 8 (by omega)
  have cp := offset t.self 4 (by omega)
  have len := offset t.arena 8 (by omega)
  have hdr := valid.selfArena
  have buf := valid.bufSelf
  have stk := valid.selfSp
  unfold Separate at hdr buf stk
  refine ⟨view.base.keep ?_, view.cap.keep ?_, view.depth.put d, view.buf.keep ?_,
    view.len.keep ?_, fun i hi => (view.data i hi).keep ?_, view.ra.keep ?_⟩
  · rw [Separate, dp]
    omega
  · rw [Separate, dp, cp]
    omega
  · rw [Separate, dp]
    omega
  · rw [Separate, dp, len]
    omega
  · rw [Separate, dp, elemNat valid hi]
    omega
  · rw [Separate, dp]
    omega

theorem View.putElement (view : View true c m t s) (valid : t.Valid) (bound : i < t.len.toNat)
    (v : Word) : View true c (c.store m (t.elem i) v) t (s.write i v) := by
  have low := valid.selfLow
  have arena := valid.arenaLow
  have dp : t.depthPtr.toNat = t.self.toNat + 8 := offset _ 8 (by omega)
  have cp := offset t.self 4 (by omega)
  have len := offset t.arena 8 (by omega)
  have pos := elemNat valid bound
  have hdr := valid.bufSelf
  have buf := valid.bufArena
  have stk := valid.bufSp
  unfold Separate at hdr buf stk
  refine ⟨view.base.keep ?_, view.cap.keep ?_, view.depth.keep ?_, view.buf.keep ?_,
    view.len.keep ?_, ?_, view.ra.keep ?_⟩
  · rw [Separate, pos]
    omega
  · rw [Separate, pos, cp]
    omega
  · rw [Separate, pos, dp]
    omega
  · rw [Separate, pos]
    omega
  · rw [Separate, pos, len]
    omega
  · intro j hj
    change Cell c _ _ (if j = i then v else s.words j)
    by_cases eq : j = i
    · subst j
      rw [if_pos rfl]
      exact Cell.put (view.data i bound) v
    · rw [if_neg eq]
      refine Cell.keep (view.data j hj) ?_
      rw [Separate, pos, elemNat valid hj]
      omega
  · rw [Separate, pos]
    omega

theorem pushFrame (ok : s.canPush t) (v : Word) :
    Outside c m (c.store (c.store m (t.elem s.pushIndex) v) t.depthPtr (s.pushed t v).depth)
      (fun la => s.canPush t ∧ (Region t.depthPtr 4 la ∨ Region (t.elem s.pushIndex) 4 la)) :=
  Outside.trans
    (Outside.single.weaken fun _ h => ⟨ok, Or.inr h⟩)
    (Outside.single.weaken fun _ h => ⟨ok, Or.inl h⟩)

end X86Verify.FlatStack
