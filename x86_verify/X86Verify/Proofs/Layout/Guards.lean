import X86Verify.Proofs.Layout.State

/-! The first six guards validate addresses and lengths, then form the two end pointers
in RSI and RCX. Each continuation receives exactly the guard that just succeeded. -/
namespace X86Verify.Layout.Call
open X86 X86.User X86.Insn Machine Code Rules

variable (s : Call) {b : IntRegs}

/-- A guard that preserves the register information needed by the following block. -/
theorem guardLive {pc next offset x y : U64} {cond : Cond} {bytes : List Byte} {p : Prop}
    (enc : Encoding programImage pc next (.branch (.jcc cond .b64 offset)) bytes)
    (rip : b.rip = pc) (target : next + offset = 0x40d5fb#64)
    (live : s.Live b.gpr x y) (df : b.flags.df = s.a.flags.df) (necessary : s.ok → p)
    (check : cond.holds b.flags = false ↔ p)
    (fall : ∀ a : IntRegs, a.rip = next → s.Live a.gpr x y →
      a.flags.df = s.a.flags.df → p → s.run a) : s.run b :=
  s.guard enc rip target live.keep df necessary check (fun h => fall _ rfl live df h)

theorem nonnull (rip : b.rip = 0x40d575#64) (live : s.Live b.gpr s.len s.words)
    (df : b.flags.df = s.a.flags.df)
    (k : ∀ a : IntRegs, a.rip = 0x40d590#64 → s.Live a.gpr s.len s.words →
      a.flags.df = s.a.flags.df →
      (s.input.toNat ≠ 0 ∧ s.arena.toNat ≠ 0 ∧ s.out.toNat ≠ 0) → s.run a) : s.run b := by
  refine test64 i40d575 s.entry.code rip fun _ zi _ => ?_
  refine setBool (s.input == 0#64) i40d578 s.entry.code rfl
    (zi.trans (congrArg (· == 0#64) live.rdi)) ?_
  refine test64 i40d57b s.entry.code rfl fun _ za _ => ?_
  refine setBool (s.arena == 0#64) i40d57e s.entry.code rfl
    (za.trans (congrArg (· == 0#64) live.keep.rdx)) ?_
  refine orBool (s.arena == 0#64) (s.input == 0#64) i40d582 s.entry.code rfl
    (Checks.lowByte _ _) (Checks.lowByte _ _) fun _ _ => ?_
  refine test64 i40d585 s.entry.code rfl fun _ zo _ => ?_
  refine setBool (s.out == 0#64) i40d588 s.entry.code rfl
    (zo.trans (congrArg (· == 0#64) live.keep.r8)) ?_
  refine orBool (s.out == 0#64) ((s.arena == 0#64) || (s.input == 0#64)) i40d58b
    s.entry.code rfl (Checks.lowByte _ _) (Checks.lowByte _ _) fun f z => ?_
  refine s.guardLive i40d58e rfl rfl
    (live.writeRax _ |>.writeR9 _ |>.writeR9 _ |>.writeRax _ |>.writeRax _) df
    (fun ⟨i, a, o, _⟩ => ⟨i, a, o⟩) ?_ k
  change (!f.zf) = false ↔ _
  rw [z, Bool.not_not]
  exact Checks.nonnull _ _ _

theorem alignment (rip : b.rip = 0x40d590#64) (live : s.Live b.gpr s.len s.words)
    (df : b.flags.df = s.a.flags.df)
    (k : ∀ a : IntRegs, a.rip = 0x40d599#64 → s.Live a.gpr s.len s.words →
      a.flags.df = s.a.flags.df →
      (s.arena.toNat % 4 = 0 ∧ s.out.toNat % 4 = 0) → s.run a) : s.run b := by
  refine Exec.mov i40d590 s.entry.code rip ?_
  refine orReg i40d593 s.entry.code rfl fun _ _ => ?_
  refine testMask i40d595 s.entry.code rfl fun f z => ?_
  refine s.guardLive i40d597 rfl rfl ((live.writeRax _).writeRax _) df
    (fun ⟨_, _, _, a, o, _⟩ => ⟨a, o⟩) ?_ k
  change (!f.zf) = false ↔ _
  rw [Bool.not_eq_false', z]
  change ((Bits.zext 8 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 (Bits.zext 32
    (b.gpr.get .r8))) ||| Bits.zext 32 (b.gpr.get .rdx))) &&& 3#8) == 0#8) = true ↔ _
  rw [Checks.lowDword, live.keep.r8, live.keep.rdx]
  exact Checks.alignment _ _

theorem sizes (rip : b.rip = 0x40d599#64) (live : s.Live b.gpr s.len s.words)
    (df : b.flags.df = s.a.flags.df)
    (k : ∀ a : IntRegs, a.rip = 0x40d5af#64 → s.Live a.gpr s.len s.words →
      a.flags.df = s.a.flags.df →
      (s.len.toNat < 2 ^ 63 ∧ s.words.toNat < 2 ^ 61) → s.run a) : s.run b := by
  refine test64 i40d599 s.entry.code rip fun _ _ sign => ?_
  refine setBool (Bits.msb s.len) i40d59c s.entry.code rfl
    (sign.trans (congrArg Bits.msb live.rsi)) ?_
  refine Exec.mov i40d59f s.entry.code rfl ?_
  refine sizeShift .right i40d5a2 s.entry.code rfl fun _ zw => ?_
  refine setBool (!(s.words >>> 61 == 0#64)) i40d5a6 s.entry.code rfl
    (congrArg (!·) (zw.trans (congrArg (fun w : U64 => w >>> 61 == 0#64) live.rcx))) ?_
  refine orBool (!(s.words >>> 61 == 0#64)) (Bits.msb s.len) i40d5aa s.entry.code rfl
    (Checks.lowByte _ _) (Checks.lowByte _ _) fun f z => ?_
  refine s.guardLive i40d5ad rfl rfl
    (live.writeRax _ |>.writeR9 _ |>.writeR9 _ |>.writeR9 _ |>.writeR9 _) df
    (fun ⟨_, _, _, _, _, l, w, _⟩ => ⟨l, w⟩) ?_ k
  change (!f.zf) = false ↔ _
  rw [z, Bool.not_not]
  exact Checks.sizes _ _

abbrev inputEnd : U64 := s.len + s.input
abbrev arenaEnd : U64 := (s.words <<< 2) + s.arena
abbrev outEnd : U64 := s.out + 32#64

theorem inputBound (rip : b.rip = 0x40d5af#64) (live : s.Live b.gpr s.len s.words)
    (df : b.flags.df = s.a.flags.df)
    (k : ∀ a : IntRegs, a.rip = 0x40d5b4#64 → s.Live a.gpr s.inputEnd s.words →
      a.flags.df = s.a.flags.df →
      s.input.toNat + s.len.toNat < 2 ^ 64 → s.run a) : s.run b := by
  refine add64 s.len s.input i40d5af s.entry.code rip live.rsi live.rdi fun f carry => ?_
  refine s.guardLive i40d5b2 rfl rfl (live.writeRsi _) df
    (fun ⟨_, _, _, _, _, _, _, h, _⟩ => h) ?_ k
  change f.cf = false ↔ _
  rw [carry, decide_eq_false_iff_not]
  omega

theorem arenaBound (rip : b.rip = 0x40d5b4#64) (live : s.Live b.gpr s.inputEnd s.words)
    (df : b.flags.df = s.a.flags.df)
    (small : s.words.toNat < 2 ^ 61)
    (k : ∀ a : IntRegs, a.rip = 0x40d5bd#64 → s.Live a.gpr s.inputEnd s.arenaEnd →
      a.flags.df = s.a.flags.df →
      s.arena.toNat + s.words.toNat * 4 < 2 ^ 64 → s.run a) : s.run b := by
  have shifted : (b.gpr.get .rcx <<< 2) = s.words <<< 2 := by rw [live.rcx]
  refine sizeShift .left i40d5b4 s.entry.code rip fun _ _ => ?_
  refine add64 (s.words <<< 2) s.arena i40d5b8 s.entry.code rfl
    shifted live.keep.rdx fun f carry => ?_
  refine s.guardLive i40d5bb rfl rfl ((live.writeRcx _).writeRcx _) df
    (fun ⟨_, _, _, _, _, _, _, _, h, _⟩ => h) ?_ k
  change f.cf = false ↔ _
  rw [carry, decide_eq_false_iff_not, Checks.wordsBytes s.words small]
  omega

theorem outputBound (rip : b.rip = 0x40d5bd#64) (live : s.Live b.gpr s.inputEnd s.arenaEnd)
    (df : b.flags.df = s.a.flags.df)
    (k : ∀ a : IntRegs, a.rip = 0x40d5c3#64 → s.Live a.gpr s.inputEnd s.arenaEnd →
      a.flags.df = s.a.flags.df →
      s.out.toNat + 32 < 2 ^ 64 → s.run a) : s.run b := by
  refine Exec.cmpImm i40d5bd s.entry.code rip ?_
  refine s.guardLive i40d5c1 rfl rfl live df
    (fun ⟨_, _, _, _, _, _, _, _, _, h, _⟩ => h) ?_ k
  change Cond.above.holds (compareFlags (b.gpr.get .r8) 0xffffffffffffffdf#64 b.flags) = false ↔ _
  rw [above_compare, live.keep.r8, decide_eq_false_iff_not]
  change ¬ 18446744073709551583 < s.out.toNat ↔ _
  omega

end X86Verify.Layout.Call
