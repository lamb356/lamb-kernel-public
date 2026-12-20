import X86Verify.Proofs.MemoTable.Rows

/-! Intermediate invariant between consecutive 32-bit stores to a single way.
All partially overwritten word values are tracked, including the old metadata. -/
namespace X86Verify.MemoTable
open X86 X86.User Machine

set_option pp.maxSteps 160
set_option pp.deepTerms false

structure Editing (c : Context) (m : Contents) (p : U64) (w : Way) (n : Contents) : Prop where
  low : p.toNat + 20 ≤ 2 ^ 47
  code : programImage.Loaded c n
  row : Row c n p w
  frame : Outside c m n (Region p 20)

namespace Editing
variable {c : Context} {m n : Contents} {p : U64} {w : Way} {ways : Bucket}

theorem start (i : WayNo) (code : programImage.Loaded c m)
    (rows : Rows c m p ways) (setLow : p.toNat + 80 ≤ 2 ^ 47) :
    Editing c m (wayAddr p i) (ways i) m :=
  ⟨wayLow setLow i, code, rows i, .refl⟩

theorem finish (i : WayNo) (e : Editing c m (wayAddr p i) w n)
    (rows : Rows c m p ways) (low : p.toNat + 80 ≤ 2 ^ 47) :
    Changed c m n p (replace ways i w) :=
  ⟨e.code, rows.replaceWay low i e.frame e.row, e.frame.weaken (fun _ => wayInside low i)⟩

theorem putX (e : Editing c m p w n) (v : Word) :
    Editing c m p { w with x := v } (c.store n p v) := by
  have low := e.low
  have p1 := addNat p 4 (by omega)
  have p2 := addNat p 8 (by omega)
  have p3 := addNat p 12 (by omega)
  have p4 := addNat p 16 (by omega)
  refine ⟨low, e.row.x.loaded e.code v, ⟨e.row.x.put v,
    e.row.y.keep (by rw [Separate, p1]; omega),
    e.row.lo.keep (by rw [Separate, p2]; omega),
    e.row.hi.keep (by rw [Separate, p3]; omega),
    e.row.metadata.keep (by rw [Separate, p4]; omega)⟩, e.frame.trans ?_⟩
  refine .store fun j small => ?_
  unfold Region
  omega

theorem putY (e : Editing c m p w n) (v : Word) :
    Editing c m p { w with y := v } (c.store n (p + 4#64) v) := by
  have low := e.low
  have p1 := addNat p 4 (by omega)
  have p2 := addNat p 8 (by omega)
  have p3 := addNat p 12 (by omega)
  have p4 := addNat p 16 (by omega)
  refine ⟨low, e.row.y.loaded e.code v, ⟨e.row.x.keep (by rw [Separate, p1]; omega),
    e.row.y.put v,
    e.row.lo.keep (by rw [Separate, p2, p1]; omega),
    e.row.hi.keep (by rw [Separate, p3, p1]; omega),
    e.row.metadata.keep (by rw [Separate, p4, p1]; omega)⟩, e.frame.trans ?_⟩
  refine .store fun j small => ?_
  rw [Region, p1]
  omega

theorem putLo (e : Editing c m p w n) (v : Word) :
    Editing c m p { w with lo := v } (c.store n (p + 8#64) v) := by
  have low := e.low
  have p1 := addNat p 4 (by omega)
  have p2 := addNat p 8 (by omega)
  have p3 := addNat p 12 (by omega)
  have p4 := addNat p 16 (by omega)
  refine ⟨low, e.row.lo.loaded e.code v, ⟨e.row.x.keep (by rw [Separate, p2]; omega),
    e.row.y.keep (by rw [Separate, p1, p2]; omega),
    e.row.lo.put v,
    e.row.hi.keep (by rw [Separate, p3, p2]; omega),
    e.row.metadata.keep (by rw [Separate, p4, p2]; omega)⟩, e.frame.trans ?_⟩
  refine .store fun j small => ?_
  rw [Region, p2]
  omega

theorem putHi (e : Editing c m p w n) (v : Word) :
    Editing c m p { w with hi := v } (c.store n (p + 12#64) v) := by
  have low := e.low
  have p1 := addNat p 4 (by omega)
  have p2 := addNat p 8 (by omega)
  have p3 := addNat p 12 (by omega)
  have p4 := addNat p 16 (by omega)
  refine ⟨low, e.row.hi.loaded e.code v, ⟨e.row.x.keep (by rw [Separate, p3]; omega),
    e.row.y.keep (by rw [Separate, p1, p3]; omega),
    e.row.lo.keep (by rw [Separate, p2, p3]; omega),
    e.row.hi.put v,
    e.row.metadata.keep (by rw [Separate, p4, p3]; omega)⟩, e.frame.trans ?_⟩
  refine .store fun j small => ?_
  rw [Region, p3]
  omega

theorem putMeta (e : Editing c m p w n) (v : Word) :
    Editing c m p { w with metadata := v } (c.store n (p + 16#64) v) := by
  have low := e.low
  have p1 := addNat p 4 (by omega)
  have p2 := addNat p 8 (by omega)
  have p3 := addNat p 12 (by omega)
  have p4 := addNat p 16 (by omega)
  refine ⟨low, e.row.metadata.loaded e.code v, ⟨e.row.x.keep (by rw [Separate, p4]; omega),
    e.row.y.keep (by rw [Separate, p1, p4]; omega),
    e.row.lo.keep (by rw [Separate, p2, p4]; omega),
    e.row.hi.keep (by rw [Separate, p3, p4]; omega),
    e.row.metadata.put v⟩, e.frame.trans ?_⟩
  refine .store fun j small => ?_
  rw [Region, p4]
  omega

end Editing
end X86Verify.MemoTable
