import X86Verify.Specs.Abi

/-! Stack layout, register saves, and physical frames for the two nested calls. -/
namespace X86Verify.Abi
open X86 X86.User Machine

variable {c : Context} {x : Call} {a : IntRegs} {m n o : Contents}
  {i j k : Nat} {v : U64} {r : Answer}

def savedReg : Nat → Gpr
  | 1 => .rbp
  | 2 => .r15
  | 3 => .r14
  | 4 => .r13
  | 5 => .r12
  | _ => .rbx

/-- The first k of six caller registers have been spilled. The writes can
only touch the local stack, so all input and output mappings survive. -/
structure Spills (c : Context) (x : Call) (a : IntRegs) (m : Contents) (k : Nat) (n : Contents) :
    Prop where
  code : programImage.Loaded c n
  stack : Stack c n x.sp x.ret (32 + x.depth)
  saved : ∀ i, 0 < i → i ≤ k → Read c n (slot x.sp i) (a.gpr.get (savedReg i))
  frame : Outside c m n x.inStack

theorem Spills.push (h : Spills c x a m k n) (small : k < 6) :
    Spills c x a m (k+1) (c.store n (slot x.sp (k+1)) (a.gpr.get (savedReg (k+1)))) := by
  have fit : k + 1 ≤ 32 + x.depth := by omega
  obtain ⟨_, held⟩ := h.stack.cells (k+1) (by omega) fit
  refine ⟨held.loaded h.code _, h.stack.put (by omega) fit _, ?_,
    h.frame.trans (h.stack.store (by omega) fit)⟩
  intro i pos le
  by_cases atTop : i = k + 1
  · subst i
    exact (held.put _).toRead
  · exact (h.saved _ pos (by omega)).keep (h.stack.separate (by omega) fit atTop)

theorem Spills.put (h : Spills c x a m 6 n) (high : 6 < i) (fit : i ≤ 32 + x.depth)
    (w : U64) : Spills c x a m 6 (c.store n (slot x.sp i) w) := by
  obtain ⟨_, held⟩ := h.stack.cells i (by omega) fit
  refine ⟨held.loaded h.code _, h.stack.put (by omega) fit _, ?_,
    h.frame.trans (h.stack.store (by omega) fit)⟩
  intro j pos le
  exact (h.saved _ pos le).keep (h.stack.separate (by omega) fit (by omega))

theorem Buffers.restore (h : Buffers c m x) (write : Outside c m n x.inStack) :
    Buffers c n x := by
  have constants : ∀ p, rodataImage.base ≤ p → p < rodataImage.stop →
      PointsTo c.space c.fp n .read p [rodataImage.get p] := by
    intro p lo hi
    refine write.pointsTo (h.constants p lo hi) ?_
    intro i short
    have : i = 0 := by simpa using short
    exact this.symm ▸ (h.constantsApart p lo hi).1
  refine { h with constants, bytes := write.pointsTo h.bytes ?_, arena := ?_, output := ?_ }
  · intro i lt hp
    exact (h.apart _ hp.1 (Nat.lt_trans hp.2 (by omega))).1
      ⟨Nat.le_add_right .., Nat.add_lt_add_left lt _⟩
  · intro p loc
    obtain ⟨w, rd, wr⟩ := h.arena p loc
    have fresh : ∀ i, i < [w].length → ¬ x.inStack (p + i) := by
      intro i hi
      have : i = 0 := by simpa using hi
      subst i
      intro hp
      exact (h.apart p hp.1 (Nat.lt_trans hp.2 (by omega))).2.1 loc
    exact ⟨w, write.pointsTo rd fresh, write.pointsTo wr fresh⟩
  · intro i lt
    obtain ⟨w, cell⟩ := h.output _ lt
    exact cell.refresh n

/-- A register return needs the six saved values and the caller's return address.
The lower scratch slots can have arbitrary contents. -/
structure Live (c : Context) (x : Call) (a : IntRegs) (m n : Contents) : Prop where
  code : programImage.Loaded c n
  stack : Stack c n x.sp x.ret (32 + x.depth)
  saved : ∀ i, 0 < i → i ≤ 6 → Read c n (slot x.sp i) (a.gpr.get (savedReg i))
  frame : Outside c m n (writes x)

theorem Spills.live (h : Spills c x a m 6 n) : Live c x a m n :=
  ⟨h.code, h.stack, h.saved, h.frame.weaken fun _ s => .inl s⟩

/-- The caller frame above sp - 48 is intact, even if all writable slots
belonging to the callee changed. Executable mappings cannot alias any write. -/
theorem Live.keep {allowed : Nat → Prop} (h : Live c x a m n) (code : programImage.Loaded c o)
    (write : Outside c n o allowed) (within : ∀ p, allowed p → writes x p)
    (safe : ∀ p, x.sp.toNat - 48 ≤ p → p < x.sp.toNat + 8 → ¬ allowed p) :
    Live c x a m o := by
  have room := h.stack.room
  refine ⟨code, ⟨write.read h.stack.ra (fun i lt => safe _ (by omega) (by omega)),
    h.stack.low, room, ?_⟩, ?_, h.frame.trans (write.weaken within)⟩
  · intro i pos le
    obtain ⟨_, cell⟩ := h.stack.cells i pos le
    exact cell.refresh o
  · intro i pos le
    refine write.read (h.saved i pos le) fun j lt => safe _ ?_ ?_
    · rw [h.stack.slotNat (by omega)]
      omega
    · rw [h.stack.slotNat (by omega)]
      omega

theorem Live.afterCore (h : Live c x a m n) (valid : x.valid) (storage : Buffers c m x)
    (code : programImage.Loaded c o) (write : Outside c n o (coreWrites x)) : Live c x a m o := by
  apply h.keep code write
  · rintro p (⟨s, _⟩ | ar)
    · exact .inl s
    · exact .inr ⟨valid, .inl ar⟩
  · intro p lo hi
    rintro (⟨_, lt⟩ | ar)
    · omega
    · exact (storage.apart p (by omega) hi).2.1 ar

theorem Live.afterWrite (h : Live c x a m n) (valid : x.valid) (storage : Buffers c m x)
    (code : programImage.Loaded c o) (write : Outside c n o x.inOutput) : Live c x a m o := by
  exact h.keep code write (fun _ out => .inr ⟨valid, .inr out⟩)
    (fun p lo hi => (storage.apart p (by omega) hi).2.2)

end X86Verify.Abi
