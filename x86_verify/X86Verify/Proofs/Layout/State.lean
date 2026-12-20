import X86Verify.Specs.Layout
import X86Verify.Proofs.Layout.Code
import X86Verify.Proofs.Layout.Rules

/-! Register liveness and the common return continuation for the layout guards. -/
namespace X86Verify.Layout
open X86 X86.User X86.Insn Machine Code

/-- Freeze the state at entry, before any of the five argument registers are overwritten. -/
structure Call where
  c : Context
  a : IntRegs
  m : Contents
  sp : U64
  ret : U64
  input : U64
  len : U64
  arena : U64
  words : U64
  out : U64
  entry : Pre c a m sp ret input len arena words out a m

namespace Call

abbrev ok (s : Call) := Valid s.input s.len s.arena s.words s.out

/-- Each suffix discharges the same postcondition relative to the original state. -/
abbrev run (s : Call) (b : IntRegs) :=
  Exec s.c (Returned s.a s.m s.sp s.ret s.input s.len s.arena s.words s.out) b s.m

/-- RSP is unchanged until RET. RDX and R8 still hold the arena and output pointers. -/
def Keep (s : Call) (r : Table Gpr U64) : Prop :=
  ∀ g : Gpr, g ∉ [.rax, .rcx, .rdi, .rsi, .r9] → r.get g = s.a.gpr.get g

/-- RSI and RCX start with lengths, then contain the respective end pointers. -/
structure Live (s : Call) (r : Table Gpr U64) (x y : U64) : Prop where
  keep : s.Keep r
  rdi : r.get .rdi = s.input
  rsi : r.get .rsi = x
  rcx : r.get .rcx = y

variable {s : Call} {r : Table Gpr U64} {x y : U64} {b : IntRegs}

theorem Keep.set (h : s.Keep r) {dst : Gpr} (v : U64)
    (change : dst ∈ [.rax, .rcx, .rdi, .rsi, .r9]) : s.Keep (r.set dst v) := by
  intro g free
  have ne : g ≠ dst := fun eq => free (eq.symm ▸ change)
  simpa [Table.get_set, ne] using h g free

theorem Keep.rsp (h : s.Keep r) : r.get .rsp = s.sp :=
  (h .rsp (by decide)).trans s.entry.rsp

theorem Keep.rdx (h : s.Keep r) : r.get .rdx = s.arena :=
  (h .rdx (by decide)).trans s.entry.rdx

theorem Keep.r8 (h : s.Keep r) : r.get .r8 = s.out :=
  (h .r8 (by decide)).trans s.entry.r8

theorem Live.writeRax (h : s.Live r x y) (v : U64) : s.Live (r.set .rax v) x y :=
  ⟨h.keep.set v (by decide), h.rdi, h.rsi, h.rcx⟩

theorem Live.writeR9 (h : s.Live r x y) (v : U64) : s.Live (r.set .r9 v) x y :=
  ⟨h.keep.set v (by decide), h.rdi, h.rsi, h.rcx⟩

theorem Live.writeRsi (h : s.Live r x y) (v : U64) : s.Live (r.set .rsi v) v y :=
  ⟨h.keep.set v (by decide), h.rdi, rfl, h.rcx⟩

theorem Live.writeRcx (h : s.Live r x y) (v : U64) : s.Live (r.set .rcx v) x v :=
  ⟨h.keep.set v (by decide), h.rdi, h.rsi, rfl⟩

theorem finish {pc next : U64} {bytes : List Byte}
    (enc : Encoding programImage pc next (.branch (.ret .b64 0#16)) bytes)
    (rip : b.rip = pc) (keep : s.Keep b.gpr) (df : b.flags.df = s.a.flags.df)
    (al : Bits.zext 8 (b.gpr.get .rax) = if s.ok then 1#8 else 0#8) : s.run b := by
  refine Exec.ret enc s.entry.code rip keep.rsp s.entry.ra s.entry.low ?_
  refine .done ⟨rfl, rfl, rfl, al, ?_, df⟩
  intro g hg
  have rest : g ∉ [.rax, .rcx, .rdi, .rsi, .r9] := fun bad => hg (List.mem_cons_of_mem _ bad)
  have ne : g ≠ .rsp := fun eq => hg (List.mem_cons.mpr (.inl eq))
  simpa [Table.get_set, ne] using keep g rest

theorem reject (rip : b.rip = 0x40d5fb#64) (keep : s.Keep b.gpr) (df : b.flags.df = s.a.flags.df)
    (bad : ¬s.ok) : s.run b := by
  refine Rules.clear32 i40d5fb s.entry.code rip fun f => ?_
  refine finish i40d5fd rfl (keep.set (dst := .rax) 0#64 (by decide)) df ?_
  rw [if_neg bad]
  rfl

/-- All eight rejecting jumps target XOR EAX,EAX. The fall-through inherits the
corresponding necessary source condition. -/
theorem guard (s : Call) {pc next offset : U64} {cond : Cond} {bytes : List Byte} {p : Prop}
    (enc : Encoding programImage pc next (.branch (.jcc cond .b64 offset)) bytes)
    (rip : b.rip = pc) (target : next + offset = 0x40d5fb#64)
    (keep : s.Keep b.gpr) (df : b.flags.df = s.a.flags.df) (necessary : s.ok → p)
    (check : cond.holds b.flags = false ↔ p)
    (fall : p → s.run { b with rip := next }) : s.run b := by
  refine Exec.jcc enc s.entry.code rip (by rw [target]; decide) ?_ ?_
  · intro taken
    refine reject target keep df fun ok => ?_
    have skipped := check.mpr (necessary ok)
    rw [taken] at skipped
    contradiction
  · exact fun skipped => fall (check.mp skipped)

end Call
end X86Verify.Layout
