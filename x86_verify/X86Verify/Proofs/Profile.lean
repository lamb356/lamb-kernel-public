import X86Verify.Proofs.Header.Zen.Operands
import X86User.Abi.ElfNumbers
import X86User.Proofs.Interp
import X86User.Proofs.ValidHost

/-! Every integer register file extends to an ordinary state on a valid Rattle host. -/
namespace X86Verify.Machine
open X86 X86.User

/-- Rattle's Linux entry segments and initial extended state, with arbitrary integer state. -/
private def initialUser (a : IntRegs) : UserRegs where
  gpr := a.gpr
  rip := a.rip
  flags := a.flags
  systemFlags := .ofBits X86_EFLAGS_IF
  cs := .flatCode64 (.ofBits USER_CS) ring3
  ss := .flatData (.ofBits USER_DS) ring3
  ds := .null ring0
  es := .null ring0
  fs := .null ring0
  gs := .null ring0
  vec := .const 0#512
  mask := .const 0#64
  x87 := .initial
  mxcsr := .initial
  tiles := .initial
  pkru := 0#32
  ssp := 0#64

private theorem initial_plain (a : IntRegs) : Plain (initialUser a) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, show 0 < 2 ^ 47 - pageBytes by decide⟩
  dsimp only [nullDataSegments, initialUser]
  decide

/-- Extend an integer state without changing the processor configuration. -/
theorem ordinary_extension (a : IntRegs) (h : UserConfig) :
    ∃ r : Regs, Ordinary h r ∧ intRegs r.user = a :=
  ⟨⟨initialUser a, h.systemRegs 0, .initial⟩, ⟨initial_plain a, h.userMode 0, rfl⟩, rfl⟩

/-- Rattle supplies an actual valid configuration with its exact measured Zen 4
choice profile. No override to the REP batch size is needed. -/
theorem configured_witness (a : IntRegs) :
    ∃ (h : UserConfig) (r : Regs),
      h.Valid (.measured .zen4) ∧ h.cfg.Exact (.measured .zen4) ∧
      Ordinary h r ∧ intRegs r.user = a := by
  obtain ⟨ok, existsHost⟩ := validHostExists 0 (.measured .zen4) (by decide)
  obtain ⟨host, _, _, valid, exact, _⟩ := existsHost _ ok
  obtain ⟨r, ordinary, eq⟩ := ordinary_extension a host.config
  exact ⟨host.config, r, valid.config, exact, ordinary, eq⟩

theorem profile_witness (a : IntRegs) :
    ∃ (h : UserConfig) (cpu : CpuModel) (r : Regs),
      cpu.has .cmov = true ∧ Header.Zen.ProfileForCopy h.cfg.profile ∧
      Ordinary h r ∧ intRegs r.user = a := by
  obtain ⟨h, r, valid, exact, ordinary, eq⟩ := configured_witness a
  exact ⟨h, h.cfg.cpu 0, r, supportsCmov valid 0, Header.Zen.profile_of_exact exact, ordinary, eq⟩

end X86Verify.Machine
