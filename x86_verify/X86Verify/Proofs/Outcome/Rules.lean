import X86Verify.Proofs.Outcome.Memory
import X86Verify.Specs.Zero
import X86Verify.Proofs.Header.Rules

/-! Instruction rules specialized to the result pointer and the
one-slot temporary used to load immediates into RCX. -/
namespace X86Verify.Outcome
open X86 X86.User Machine

variable {c : Context} {x : Abi.Call} {e : Fin 23} {src : U64}
    {a b : IntRegs} {m n : Contents} {Q : Post} {pc next : U64}
    {bytes : List Byte} {base reg : Gpr} {sz : Size}

theorem block (part : Exec c (Run c Q) b n) : Run c Q b n :=
  .scalar _ part fun _ _ rest => rest

theorem Entry.store (pre : Entry c x e src a m) (d : Nat)
    (enc : Encoding programImage pc next
      (.move (.mov sz (.mem (operand base (BitVec.ofNat 64 d)) (.reg (.low reg))))) bytes)
    (code : programImage.Loaded c n) (rip : b.rip = pc) (ptr : b.gpr.get base = x.result)
    (v : Bits sz.bits) (value : readRegAt b.gpr sz reg = v)
    (fit : d + sz.bits / 8 ≤ 176) (within : d % 8 + sz.bits / 8 ≤ 8)
    (k : ∀ o, Change c x n o (window d (sz.bits / 8)) → Field c x o d v →
      Exec c Q { b with rip := next } o) : Exec c Q b n := by
  obtain ⟨_, cell⟩ := pre.output.atOffset pre.aligned n d sz.bits fit within
    (by cases sz <;> decide)
  obtain ⟨step, held⟩ := Change.store pre.output code d v fit
  refine .store enc code rip ?_ cell value (k _ step held)
  rw [addr_base, ptr]

theorem Entry.zero (pre : Entry c x e src a m) (zero : Zero.Correct) (d : Nat)
    (enc : Encoding programImage pc next
      (.arithmetic (.alu .and sz
        (.inPlace (.mem .unlocked (operand base (BitVec.ofNat 64 d)) (.imm (0#sz.bits)))) .set))
      bytes)
    (code : programImage.Loaded c n) (rip : b.rip = pc) (ptr : b.gpr.get base = x.result)
    (size : sz = .b32 ∨ sz = .b64) (fit : d + sz.bits / 8 ≤ 176) (aligned : d % 4 = 0)
    (k : ∀ o (f : Flags), f.df = b.flags.df → Change c x n o (window d (sz.bits / 8)) →
      Field c x o d (0#sz.bits) → Run c Q ⟨b.gpr, next, f⟩ o) : Run c Q b n := by
  obtain ⟨step, held⟩ := Change.store pre.output code d (0#sz.bits) fit
  refine zero size enc code rip ?_ (pre.output.slice fit) ?_ fun f df => k _ f df step held
  · rw [addr_base, ptr]
  · rw [pre.output.offset (by omega)]
    have := pre.aligned
    omega

theorem Entry.count {mid value : U64} {popBytes : List Byte} (pre : Entry c x e src a m)
    (push : Encoding programImage pc mid (.stack (.push .b64 (.imm value))) bytes)
    (pop : Encoding programImage mid next (.stack (.pop .b64 (.reg (.low .rcx)))) popBytes)
    (code : programImage.Loaded c n) (rip : b.rip = pc) (rsp : b.gpr.get .rsp = slot x.sp 84)
    (k : ∀ o, Change c x n o (fun _ => False) →
      Exec c Q ⟨(b.gpr.set .rsp (slot x.sp 84)).set .rcx value, next, b.flags⟩ o) :
    Exec c Q b n := by
  obtain ⟨_, old⟩ := pre.stack.cells 1 (by decide) (by decide)
  obtain ⟨_, cell⟩ := old.refresh n
  have restore : slot (slot x.sp 84) 1 + 8#64 = slot x.sp 84 := by
    simpa using slot_next (slot x.sp 84) 0
  refine .pushImm push code rip (rsp.trans restore.symm) cell ?_
  have loaded := cell.loaded code value
  let temp := slot (slot x.sp 84) 1
  have same : (b.gpr.set .rsp temp).set .rsp (temp + 8#64) = b.gpr.set .rsp (slot x.sp 84) := by
    apply Table.ext
    intro reg
    by_cases eq : reg = .rsp <;> simp [Table.get_set, eq, temp, restore]
  refine .pop (sp := temp) pop loaded rfl rfl (cell.put value).toRead ?_
  change Exec c Q ⟨((b.gpr.set .rsp temp).set .rsp (temp + 8#64)).set .rcx value, next, b.flags⟩ _
  rw [same]
  refine k _ ⟨loaded, .store fun i hi => ?_⟩
  rw [pre.stack.slotNat (by decide)]
  have room := pre.stack.room
  have above := pre.above
  have below := pre.below
  exact ⟨Or.inl (by unfold Scratch; omega), fun d eq => by omega⟩

end X86Verify.Outcome
