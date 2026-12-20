import X86Verify.Specs.Dispatch
import X86Verify.Specs.Reach
import X86Verify.Specs.Zero
import X86Verify.Specs.Repeat
import X86Verify.Specs.BumpArena
import X86Verify.Specs.FlatStack
import X86Verify.Specs.MemoTable
import X86Verify.Specs.Path

/-!
The frozen machine boundary. All addresses, instructions and return layouts
refer to one statically linked program. The meaning of the higher checker is
parameterized by a function on the input bytes, arena length and memo power.
The full entry-point theorem isolates the two unlifted calls to body
validation and view checking. No behavioral assumption about either is
needed on a layout, memo, malformed header or scratch-capacity failure.
-/
namespace X86Verify.Specs
open X86 X86.User Machine

/-- The digest is checked against the linked file and generated load segments
by the external ELF reader. Lean pins the resulting image used by every block. -/
def ImagePin : Prop :=
  elfSha256 = "469389cbdb0e1a8e82a6da321d76c6e89f8f49e33eb5470a39b3799ac37fe221" ∧
  entryPC = 0x40d4d4

def PrimitiveSpec : Prop :=
  BumpArena.Correct ∧ FlatStack.Correct ∧ MemoTable.Correct ∧
  Header.Correct ∧ Header.Zen.MoveCorrect ∧ Header.Zen.Correct ∧ Layout.Correct

/-- The complete parser can be sequenced with the same continuation as the
other compiler-output procedures, including on the REP MOVSB success path. -/
def HeaderRun : Prop :=
  ∀ c a m t, Triple c (Header.ParsePre c a m t) (Run c (Header.Returned c a m t))

/-- No assumption on the checker call is required to return status 3. -/
def InvalidLayout : Prop :=
  ∀ (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents), ¬ x.valid →
    ∀ r, Triple c (Abi.Pre c x a m) (Abi.Returned c x r a m)

/-- The assembly wrapper is proved against an arbitrary reference, conditional
only on the interior result, frame and return contract at the Rust CALL. -/
def LinkedChecker : Prop :=
  ∀ (ref : Abi.Reference) (c : Context) (x : Abi.Call) (a : IntRegs) (m : Contents),
    let result := ref x.data x.words.toNat x.memo
    (x.valid → Abi.CoreRefines c x result) →
    Triple c (Abi.Pre c x a m) (Run c (Abi.Returned c x result a m))

/-- Every completed block contract admits a trace of the underlying machine. -/
def Realization : Prop :=
  ∀ c Q a m, Run c Q a m → ExecutionPath.Trace c Q a m

/-- The initial machine may also be fixed by the caller. Every valid exact
Zen 4 configuration admits a finite path from the supplied ordinary state. -/
def Measured : Prop :=
  ∀ {c Q a m}, Run c Q a m → ∀ {h : UserConfig} (_ : Fin (h.lastCore + 1)),
    h.Valid (.measured .zen4) → h.cfg.Exact (.measured .zen4) →
    ∀ {r : Regs}, Ordinary h r → intRegs r.user = a →
    ∃ b n, ExecutionPath.Steps h (ExecutionPath.ready c r m) (ExecutionPath.ready c b n) ∧
      Ordinary h b ∧ Q (intRegs b.user) n

/-- An actual execution from the ABI entry to the caller, with the same two
conditional loop obligations as in the linked procedure proof. -/
def CheckerTrace : Prop :=
  ∀ (body : Dispatch.Body) c (x : Abi.Call) a m,
    let v := body x.data x.words.toNat x.memo
    (x.valid → Dispatch.early x = none → Dispatch.Loops c x v) →
    Abi.Pre c x a m a m →
    ExecutionPath.Trace c (Abi.Returned c x (Dispatch.response x v) a m) a m

def CompiledCheckerSpec : Prop :=
  ImagePin ∧ PrimitiveSpec ∧ HeaderRun ∧ InvalidLayout ∧ LinkedChecker ∧
    Front.Correct ∧ Zero.Correct ∧ Repeat.Correct ∧ Outcome.Correct ∧
    Dispatch.ReachesValidator ∧ Dispatch.ReachesChecker ∧ Dispatch.Correct ∧
    Dispatch.EarlyReturn ∧ Dispatch.Linked ∧ Measured ∧ Realization ∧ CheckerTrace

end X86Verify.Specs
