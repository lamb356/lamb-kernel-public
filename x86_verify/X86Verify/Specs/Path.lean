import X86Verify.Specs.Execution

/-!
A finite Rattle user-machine execution with a fixed address space and a single
thread. The kernel has no external inputs and no modeled calls. Store buffers
are empty at both ends of the trace.
-/
namespace X86Verify.Machine.ExecutionPath
open X86 X86.User

def isolated : Interface where
  Request := Empty
  Reply := fun _ => Empty
  changed := fun q _ => q
  Notice := Empty
  Act := Empty
  modelled := nofun
  Status := Empty
  Program := Empty
  Choice := Empty
  Answer := fun _ => Empty
  allows := nofun

def kernel : Kernel isolated AddressSpace where
  viewOf := fun _ => id
  space := id
  ahead := fun _ => .const none
  unpromised := fun _ _ _ => .faults
  forgets := fun _ _ => false
  enter := fun _ _ _ => .exit .unmodelled
  signalPending := fun _ _ => false
  hasTiles := fun _ _ => none
  effectOf := fun _ => nofun
  Loads := fun _ _ => nofun

def machine (c : Context) (t : Thread isolated AddressSpace) (mem : Memory Nat) :
    UserMachine isolated AddressSpace :=
  ⟨[t], c.space, mem, none⟩

def ready (c : Context) (r : Regs) (m : Contents) : UserMachine isolated AddressSpace :=
  machine c (.ready r.user) (.initial m)

abbrev Steps (h : UserConfig) (s t : UserMachine isolated AddressSpace) : Prop :=
  ∃ labels, Lts.Steps (User.Step x86Isa h kernel) s labels t

/-- This is existential over the machine configuration and the trace. It
does not assert that every scheduler or fault handler eventually retires. -/
def Trace (c : Context) (Q : Post) (a : IntRegs) (m : Contents) : Prop :=
  ∃ (h : UserConfig) (r b : Regs) (n : Contents),
    h.Valid (.measured .zen4) ∧ h.cfg.Exact (.measured .zen4) ∧
    Ordinary h r ∧ intRegs r.user = a ∧ Steps h (ready c r m) (ready c b n) ∧
    Ordinary h b ∧ Q (intRegs b.user) n

end X86Verify.Machine.ExecutionPath
