/-
  LeanVM.Guest.CoreMode.Fam.RefKindsA

  The token check of the guest's functions `0` to `299`, by the kernel.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

namespace LeanVM.Guest.EndExec

@[expose] public section

theorem tokOk_0 : tokOkFrom 0 41 = true := by decide +kernel
theorem tokOk_41 : tokOkFrom 41 259 = true := by decide +kernel

end

end LeanVM.Guest.EndExec
