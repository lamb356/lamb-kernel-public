import X86Verify.Proofs.Header.Memory
import X86Verify.Proofs.Repeat.Code
import X86Verify.Proofs.Repeat.ZenStore.Cycle

/-! At every suspension or saved restart, the remaining writable suffix
lies inside the original destination. The register and memory frame for
the prefix therefore composes with every later batch. -/
namespace X86Verify.Repeat
open X86 X86.User Machine Header Header.Zen

namespace ZenStore

private structure Busy (c : Context) (a : IntRegs) (m : Contents) (dst : U64)
    (n : Nat) (pc : U64) (b : IntRegs) (w : Contents) : Prop where
  prior : Result c a m dst n pc b w
  pos : 0 < count b
  output : Writable c (b.gpr.get .rdi) (count b)
  inside : ∀ la, Region (b.gpr.get .rdi) (count b) la → Region dst n la

private def destination (c : Context) (b : IntRegs) (i : Nat) : PAddr :=
  (c.space.lookup .write ((b.gpr.get .rdi).toNat + i)).getD 0

variable {c : Context} {a b : IntRegs} {m w z : Contents} {dst pc next : U64} {n k : Nat}

private theorem Busy.window (h : Busy c a m dst n pc b w) :
    Window c.space c.fp b.gpr (destination c b) (count b) := by
  intro i lt
  have low := h.output.low
  have off : (offset b.gpr .rdi i).toNat = (b.gpr.get .rdi).toNat + i :=
    h.output.offset (by omega)
  obtain ⟨p, _, wr, _, writable⟩ := h.output.access i lt
  unfold destination
  rw [wr]
  exact ⟨⟨by omega, by rw [off]; exact wr⟩, writable⟩

private theorem Busy.result (h : Busy c a m dst n pc b w) (le : k ≤ count b)
    (writes : Written (row (destination c b)) k w z) :
    Result c a m dst n next (stored b k next) z := by
  have kept := h.prior.kept
  refine ⟨rfl, ⟨kept.rbx, kept.rbp, kept.r12, kept.r13, kept.r14, kept.r15, kept.df⟩,
    h.prior.rsp, h.prior.rax, h.prior.r8, h.prior.r9, ?_, h.prior.frame.trans ?_⟩
  · intro addr lo hi
    refine (h.prior.code addr lo hi).congr fun _ pa _ _ code =>
      writes.frame pa fun i lt same => ?_
    rw [same] at code
    exact (c.valid _ code).2 (h.window i (by omega)).2
  · intro pa keep
    refine writes.frame pa fun i lt same => ?_
    have site := (h.window i (by omega)).1
    refine keep (offset b.gpr .rdi i).toNat (by rw [same]; exact site.found) (h.inside _ ?_)
    have off : (offset b.gpr .rdi i).toNat = (b.gpr.get .rdi).toNat + i :=
      h.output.offset (by omega)
    rw [Region, off]
    omega

private theorem ready (dir : a.flags.df = false) (al : Bits.zext 8 (a.gpr.get .rax) = 0#8)
    (h : Busy c a m dst n pc b w) :
    ∃ d, Ready c.space c.fp next (Busy c a m dst n pc) (Result c a m dst n next) b w d := by
  refine ⟨destination c b, h.prior.kept.df.trans dir, ?_, h.pos, h.window, ?_, ?_⟩
  · rw [h.prior.rax, al]
  · intro k z _ lt writes
    rw [h.prior.rip]
    refine ⟨h.result (Nat.le_of_lt lt) writes, ?_, ?_, ?_⟩
    · rw [remaining]
      omega
    · rw [remaining]
      exact h.output.slice (d := k) (by omega)
    · intro la inside
      apply h.inside
      have moved : ((stored b k pc).gpr.get .rdi).toNat = (b.gpr.get .rdi).toNat + k :=
        h.output.offset (by omega)
      rw [Region, remaining, moved] at inside
      unfold Region
      omega
  · exact fun _ writes => h.result (Nat.le_refl _) writes

end ZenStore

theorem zenStore : StoreCorrect := by
  intro c a m dst code rip dir rcx al rdi output
  have size : count a = 72 := by rw [count, rcx]; rfl
  have initial : ZenStore.Busy c a m dst 72 0x41d63f#64 a m := by
    refine ⟨⟨rip, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, code, .refl⟩,
      by omega, ?_, ?_⟩
    · rw [rdi, size]
      exact output
    · rw [rdi, size]
      exact fun _ => id
  exact ZenStore.loop Code.i41d63f initial (fun _ _ h => h.prior.rip)
    (fun _ _ h => h.prior.code) (fun _ _ h => ZenStore.ready dir al h)

end X86Verify.Repeat
