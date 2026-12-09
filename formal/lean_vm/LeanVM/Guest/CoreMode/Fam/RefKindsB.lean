/-
  LeanVM.Guest.CoreMode.Fam.RefKindsB

  The token check of the guest's functions `300` to `899`, by the kernel.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

namespace LeanVM.Guest.EndExec

@[expose] public section

theorem tokOk_300 : tokOkFrom 300 300 = true := by decide +kernel
theorem tokOk_600 : tokOkFrom 600 300 = true := by decide +kernel

end

end LeanVM.Guest.EndExec
