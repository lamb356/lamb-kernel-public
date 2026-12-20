import X86Verify.Specs.Header

/-! REP MOVSB with arbitrary Rattle batch sizes, prefetch, byte order and suspended
or saved progress. The three constraints are met by the measured Zen 4 profile. -/
namespace X86Verify.Header.Zen
open X86 X86.User Machine

structure ProfileForCopy (profile : Profile) : Prop where
  once : profile .repeatedStores = .never
  probe : profile .repProbesTarget = .never
  alias : profile .aliasedCopyUndefined = .never

/-- A committed prefix may be visible on a subsequent page fault. The fault continuation
must handle the original state and any intermediate state meeting the same strictly
progressing continuation as an instruction suspension. -/
def Restart (s : WpEnv) (r : Regs) (m : Contents) (P : Post) : Prop :=
  s.Restarts ⟨r, m, false⟩ ∧
  ∀ b n, b.rip = r.rip → P b n →
    s.Restarts ⟨withIntRegs r b, n, false⟩

/-- A successful cycle may have saved its entry state or a completed prefix.
The memory paired with a saved prefix is the one at that earlier commit. -/
def Saved (start saved : Regs) (P : Post) : Prop :=
  saved = start ∨ ∃ b m, saved = withIntRegs start b ∧ b.rip = start.rip ∧ P b m

def Step (c : Context) (a : IntRegs) (m : Contents) (P : Post) : Prop :=
  ∀ (h : UserConfig) (cpu : CpuModel) (r : Regs) (fault : Exception → InstrState → Prop),
    let s : WpEnv := ⟨h, c.space, c.fp, fault, cpu, r⟩
    cpu.has .cmov = true → ProfileForCopy h.cfg.profile → Ordinary h r → intRegs r.user = a →
    Restart s r m P →
    s.Wp (x86Isa cpu r .instruction) ⟨r, m, false⟩ fun r' y =>
      Saved r y.saved P ∧ Ordinary h r' ∧ r' = withIntRegs { r with systemFlags.rf := r'.systemFlags.rf }
        (intRegs r'.user) ∧ (r'.systemFlags.rf = false ∨ r'.rip = r.rip) ∧ P (intRegs r'.user) y.mem

inductive MoveRun (pc : U64) (c : Context) (Q : Post) : Post where
  | scalar {a m} (suffix : Exec c Q a m) : MoveRun pc c Q a m
  | copy {a m} (here : a.rip = pc) (P : Post) (first : Step c a m P)
      (progress : ∀ b n, P b n → (b.gpr.get .rcx).toNat < (a.gpr.get .rcx).toNat)
      (rest : ∀ b n, P b n → MoveRun pc c Q b n) : MoveRun pc c Q a m

/-- Nonempty forward copy between disjoint linear ranges. -/
structure MovePre (c : Context) (pc : U64) (a : IntRegs) (m : Contents) (bytes : List Byte) : Prop where
  code : programImage.Loaded c m
  rip : a.rip = pc
  forward : a.flags.df = false
  size : (a.gpr.get .rcx).toNat = bytes.length
  pos : 0 < bytes.length
  low : (a.gpr.get .rsi).toNat + bytes.length ≤ 2 ^ 47
  input : PointsTo c.space c.fp m .read (a.gpr.get .rsi).toNat bytes
  output : Writable c (a.gpr.get .rdi) bytes.length
  apart : (a.gpr.get .rsi).toNat + bytes.length ≤ (a.gpr.get .rdi).toNat ∨
    (a.gpr.get .rdi).toNat + bytes.length ≤ (a.gpr.get .rsi).toNat

def completed (a : IntRegs) (next : U64) : IntRegs :=
  let n := a.gpr.get .rcx
  let first := a.gpr.set .rsi (a.gpr.get .rsi + n)
  let second := first.set .rdi (a.gpr.get .rdi + n)
  ⟨second.set .rcx 0#64, next, a.flags⟩

structure MovePost (c : Context) (next : U64) (a : IntRegs) (m : Contents) (bytes : List Byte)
    (b : IntRegs) (w : Contents) : Prop where
  registers : b = completed a next
  code : programImage.Loaded c w
  output : PointsTo c.space c.fp w .read (a.gpr.get .rdi).toNat bytes
  frame : Outside c m w (Region (a.gpr.get .rdi) bytes.length)

/-- The encoded operation must be certified by the program image and hardware decoder. -/
def MoveCorrect : Prop :=
  ∀ pc next encoding, Encoding programImage pc next
    (.string ⟨.movs .ds .counted, .b8, .b64⟩) encoding →
    ∀ c a m bytes, MovePre c pc a m bytes → MoveRun pc c (MovePost c next a m bytes) a m

abbrev Run := MoveRun 0x4214d2#64

def Correct : Prop :=
  ∀ c a m t, Triple c (ParsePre c a m t) (Run c (Returned c a m t))

end X86Verify.Header.Zen
