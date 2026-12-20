import X86Verify.Specs.Dispatch

/-! Reachability of the open calls in the linked checker. Passing the
initial guards suffices to enter validation. A validator that returns a
view suffices to enter the checker, irrespective of its later behavior. -/
namespace X86Verify.Dispatch
open X86 X86.User Machine

def ReachesValidator : Prop :=
  ∀ c x a m, Abi.Pre c x a m a m → x.valid → early x = none →
    Run c (ValidateEntry c x) a m

def ReachesChecker : Prop :=
  ∀ c x a m, Abi.Pre c x a m a m → x.valid → early x = none →
    ∀ view r, (∀ b n, ValidateEntry c x b n →
      Run c (Validated c x view (some r) b n) b n) →
    Run c (CheckEntry c x view) a m

end X86Verify.Dispatch
