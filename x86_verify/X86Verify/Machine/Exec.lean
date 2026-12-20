import X86Demo.Proofs.Instructions
import X86User.Proofs.Plain

/-!
Finite, composable blocks over Rattle's instruction entry point. A step quantifies over the
processor, ordinary 64-bit user state, and *all* Rattle request answers admitted by its WP.
A recoverable page fault may restart the current instruction. We promise a finite number of
retired instructions, with no assumption that a scheduler eventually resolves page faults.
-/
namespace X86Verify.Machine
open X86 X86.User

/-- Stable user mappings, without physical aliases or writable executable bytes. -/
structure Context where
  space : AddressSpace
  fp : Footprint
  apart : space.Apart
  valid : fp.Valid

abbrev Post := IntRegs → Contents → Prop

/-- CMOV belongs to Rattle's required feature set for Linux. -/
theorem supportsCmov {h : UserConfig} {e : Evidence} (valid : h.Valid e) (j) :
    (h.cfg.cpu j).has .cmov = true :=
  List.all_eq_true.mp (valid.features j) _ (.tail _ (.head _))

/-- An ordinary machine step. Successful execution preserves the non-integer state, except RF
which Rattle clears during fetch, and leaves the processor in ordinary user mode. -/
def Step (c : Context) (a : IntRegs) (m : Contents) (Q : Post) : Prop :=
  ∀ (h : UserConfig) (cpu : CpuModel) (r : Regs) (fault : Exception → InstrState → Prop),
    let s : WpEnv := ⟨h, c.space, c.fp, fault, cpu, r⟩
    cpu.has .cmov = true → Ordinary h r → intRegs r.user = a → s.Restarts ⟨r, m, false⟩ →
    s.Wp (x86Isa cpu r .instruction) ⟨r, m, false⟩ fun r' y =>
      y.saved = r ∧ Ordinary h r' ∧
      r' = withIntRegs { r with systemFlags.rf := false } (intRegs r'.user) ∧
      Q (intRegs r'.user) y.mem

/-- Unlocked memory updates can persist arithmetic flags before a recoverable fault.
Require the same continuation for every initial flag state and allow the fault handler to
restart with any flags. RIP, all integer registers and memory remain fixed across retries. -/
def RmwStep (c : Context) (a : IntRegs) (m : Contents) (Q : Post) : Prop :=
  ∀ (h : UserConfig) (cpu : CpuModel) (r : Regs) (fault : Exception → InstrState → Prop)
      (f0 : Flags),
    let s : WpEnv := ⟨h, c.space, c.fp, fault, cpu, r⟩
    cpu.has .cmov = true → Ordinary h r → intRegs r.user = { a with flags := f0 } →
    (∀ f : Flags, s.Restarts ⟨{ r with flags := f }, m, false⟩) →
    s.Wp (x86Isa cpu r .instruction) ⟨r, m, false⟩ fun r' y =>
      y.saved = r ∧ Ordinary h r' ∧
      r' = withIntRegs { r with systemFlags.rf := false } (intRegs r'.user) ∧
      Q (intRegs r'.user) y.mem

/-- Every branch reaches a state satisfying Q after finitely many retired instructions. -/
inductive Exec (c : Context) (Q : Post) : Post where
  | done {a m} (post : Q a m) : Exec c Q a m
  | cons {a m} (R : Post) (first : Step c a m R)
      (rest : ∀ b n, R b n → Exec c Q b n) : Exec c Q a m
  | rmw {a m} (R : Post) (first : RmwStep c a m R)
      (rest : ∀ b n, R b n → Exec c Q b n) : Exec c Q a m

def Triple (c : Context) (P Q : Post) : Prop := ∀ a m, P a m → Exec c Q a m

variable {c : Context} {P Q R : Post} {a : IntRegs} {m : Contents}

theorem Exec.bind (run : Exec c P a m) (k : ∀ b n, P b n → Exec c Q b n) :
    Exec c Q a m := by
  induction run with
  | done h => exact k _ _ h
  | cons _ first _ ih => exact .cons _ first ih
  | rmw _ first _ ih => exact .rmw _ first ih

/-- Retrying a faulted unlocked update needs no invariant on the persisted flags. -/
theorem Exec.retryRmw (first : RmwStep c a m R) (rest : ∀ b n, R b n → Exec c Q b n)
    (flags : Flags) : Exec c Q { a with flags := flags } m :=
  .rmw R first rest

theorem Exec.mono (run : Exec c P a m) (k : ∀ b n, P b n → Q b n) :
    Exec c Q a m := run.bind fun b n h => .done (k b n h)

theorem Triple.seq (first : Triple c P Q) (next : Triple c Q R) : Triple c P R :=
  fun a m p => (first a m p).bind next

/-- A range of executable bytes addressed by virtual PC. -/
structure Image where
  base : Nat
  stop : Nat
  get : Nat → Byte

def Image.Loaded (image : Image) (c : Context) (m : Contents) : Prop :=
  ∀ pc, image.base ≤ pc → pc < image.stop →
    PointsTo c.space c.fp m .execute pc [image.get pc]

/-- A concrete instruction certificate. Both the exact byte list and the next PC are checked.
No decoding hypothesis is needed of a caller of a block proved with these certificates. -/
structure Encoding (image : Image) (pc next : U64) (i : Instr) (bytes : List Byte) : Prop where
  first : image.base ≤ pc.toNat
  last : pc.toNat + bytes.length ≤ image.stop
  low : pc.toNat + bytes.length ≤ 2 ^ 47
  pin : (List.range' pc.toNat bytes.length).map image.get = bytes
  after : pc + Bits.ofNat 64 bytes.length = next
  decode : ∀ cpu : CpuModel, cpu.has .cmov = true → Decodes cpu bytes i

variable {image : Image} {pc next : U64} {i : Instr} {bytes : List Byte}

theorem Image.Loaded.code (loaded : image.Loaded c m) (enc : Encoding image pc next i bytes) :
    PointsTo c.space c.fp m .execute pc.toNat bytes := by
  refine ⟨fun k b e => ?_⟩
  have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 e
  have atPc := loaded (pc.toNat + k) (Nat.le_trans enc.first (Nat.le_add_right ..))
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left within _) enc.last)
  rw [← enc.pin, List.getElem?_map, List.getElem?_range' within, Nat.one_mul] at e
  cases e
  exact atPc.head

theorem Image.Loaded.store (loaded : image.Loaded c m) {addr old}
    (room : PointsTo c.space c.fp m .write addr old) (size : bytes.length = old.length) :
    image.Loaded c (c.space.store m addr bytes) := by
  intro p lo hi
  refine (loaded p lo hi).write_outside fun k a _ _ code inside => ?_
  have here := mem_of_zip inside
  rw [size] at here
  exact (c.valid a code).2 (room.writes a here)

/-- Lift the dispatch rule for one instruction through fetching, decoding, and trap handling.
The premises supplied to the continuation are precisely Rattle's ordinary-mode assumptions. -/
theorem Exec.compute (enc : Encoding image pc next i bytes) (loaded : image.Loaded c m)
    (rip : a.rip = pc)
    (compute : ∀ h fault env saved,
      let s : WpEnv := ⟨h, c.space, c.fp, fault, env⟩
      Plain saved.user → s.Restarts ⟨saved, m, false⟩ →
      s.Computes i { a with rip := next } ⟨saved, m, false⟩ (Exec c Q)) :
    Exec c Q a m := by
  refine .cons (Exec c Q) ?_ fun _ _ run => run
  intro h cpu r fault s cmov ordinary eq restarts
  subst a
  change r.rip = pc at rip
  subst pc
  rw [ordinary.system.cycle]
  refine WpEnv.Wp.cycle (s := s) (subset := fun _ _ _ => true) rfl rfl ordinary rfl
    enc.low (loaded.code enc) (enc.decode cpu cmov) restarts ?_
  refine (compute h fault ⟨cpu, r⟩ r ordinary.user restarts _
    (ordinary.fetched _) (enc.after ▸ rfl)).mono ?_
  rintro _ _ _ ⟨saved, b, rfl, run⟩
  exact ⟨ordinary.user.noStep, saved, ⟨{ ordinary.user with }, ordinary.system, ordinary.hidden⟩,
    rfl, run⟩

/-- Variant of `compute` for instructions that can persist flags before a page fault. -/
theorem Exec.computeRmw (enc : Encoding image pc next i bytes) (loaded : image.Loaded c m)
    (rip : a.rip = pc)
    (compute : ∀ h fault env saved (f0 : Flags),
      let s : WpEnv := ⟨h, c.space, c.fp, fault, env⟩
      Ordinary h saved → (∀ f : Flags, s.Restarts ⟨{ saved with flags := f }, m, false⟩) →
      s.Computes i { a with rip := next, flags := f0 } ⟨saved, m, false⟩ (Exec c Q)) :
    Exec c Q a m := by
  refine .rmw (Exec c Q) ?_ fun _ _ run => run
  intro h cpu r fault f0 s cmov ordinary eq restarts
  have atPc : r.rip = pc := (congrArg IntRegs.rip eq).trans rip
  clear rip
  subst pc
  rw [ordinary.system.cycle]
  refine WpEnv.Wp.cycle (s := s) (subset := fun _ _ _ => true) rfl rfl ordinary rfl
    enc.low (loaded.code enc) (enc.decode cpu cmov) (restarts r.flags) ?_
  have fetchedEq : intRegs (fetched r.user bytes.length) =
      { a with rip := next, flags := f0 } := by
    have regs : r.gpr = a.gpr := congrArg IntRegs.gpr eq
    have flags : r.flags = f0 := congrArg IntRegs.flags eq
    change IntRegs.mk r.gpr (r.rip + Bits.ofNat 64 bytes.length) r.flags = _
    rw [regs, enc.after, flags]
  refine (compute h fault ⟨cpu, r⟩ r f0 ordinary restarts _
    (ordinary.fetched _) fetchedEq).mono ?_
  rintro _ _ _ ⟨saved, b, rfl, run⟩
  exact ⟨ordinary.user.noStep, saved, ⟨{ ordinary.user with }, ordinary.system, ordinary.hidden⟩,
    rfl, run⟩

end X86Verify.Machine
