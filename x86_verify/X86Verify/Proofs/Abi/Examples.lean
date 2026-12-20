import X86Verify.Proofs.Abi.Witness

/-!
Concrete witnesses for the wrapper and the open interior obligation.
These witnesses do not assert correctness of the checker loops.
-/
namespace X86Verify.Abi.Witness
open X86 X86.User Machine

def entry (x : Call) : IntRegs where
  rip := 0x40d5fe#64
  flags := Flags.ofBits 0
  gpr := .ofFn fun
    | .rsp => x.sp
    | .rdi => x.input
    | .rsi => x.len
    | .rdx => x.arena
    | .rcx => x.words
    | .r8 => Bits.zext 64 x.memo
    | .r9 => x.out
    | _ => 0

def interior (x : Call) : IntRegs where
  rip := 0x40e53c#64
  flags := Flags.ofBits 0
  gpr := .ofFn fun
    | .rsp => slot x.sp 32
    | .rdi => x.result
    | .rsi => x.input
    | .rdx => x.len
    | .rcx => x.arena
    | .r8 => x.words
    | .r9 => Bits.zext 64 x.memo
    | _ => 0

variable {bs : List Byte} {memo : Word}

private theorem readEight {p val : U64} (lo : p.toNat + 8 ≤ 0x400000)
    (aligned : p.toNat % 8 = 0)
    (bytes : ∀ i, i < 8 → (mem bs).get (p.toNat + i) = val.toBytes[i]?.getD 0) :
    Read ctx (mem bs) p val := by
  refine ⟨by omega, by omega, ⟨fun i b ith => ?_⟩⟩
  have lt := (List.getElem?_eq_some_iff.mp ith).1
  rw [bytes_size] at lt
  obtain ⟨map, allow⟩ := dataAt (p := p.toNat+i) (by omega) .read (.inl rfl)
  refine ⟨_, map, ?_, allow⟩
  rw [bytes i lt, ith]
  rfl

private theorem eight {i : Nat} (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem wrapper (h : bs.length ≤ 65536) :
    let x := call bs memo
    Pre ctx x (entry x) (mem bs) (entry x) (mem bs) := by
  refine ⟨rfl, rfl, loaded _, stack _, fun _ => buffers h, rfl, rfl, rfl, rfl,
          rfl, rfl, ?_, rfl, rfl⟩
  change Bits.zext 32 (Bits.zext 64 memo) = memo
  simp [Bits.zext]

theorem checker (h : bs.length ≤ 65536) :
    CorePre ctx (call bs memo) (interior (call bs memo)) (mem bs) := by
  refine ⟨valid h, buffers h, stack _, loaded _, rfl, rfl, ?_, rfl, rfl, rfl,
          rfl, rfl, ?_, ?_, ?_, rfl⟩
  all_goals try (change Bits.zext 32 (Bits.zext 64 memo) = memo; simp [Bits.zext])
  all_goals
    dsimp only [call]
    refine readEight (by decide) (by decide) (fun i lt => ?_)
    rcases eight lt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp +decide only [mem, Table.get, Table.ofFn] <;> rfl

def bad (memo : Word) := { call [] memo with input := 0 }

theorem invalid (memo : Word) :
    ¬ (bad memo).valid ∧ Pre ctx (bad memo) (entry (bad memo)) (mem [])
        (entry (bad memo)) (mem []) := by
  have fails : ¬ (bad memo).valid := fun h => h.1 rfl
  refine ⟨fails, rfl, rfl, loaded _, stack _, fun h => False.elim (fails h), rfl, rfl,
          rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  change Bits.zext 32 (Bits.zext 64 memo) = memo
  simp [Bits.zext]

end X86Verify.Abi.Witness
