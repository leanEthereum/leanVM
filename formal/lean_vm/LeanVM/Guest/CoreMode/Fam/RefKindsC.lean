/-
  LeanVM.Guest.CoreMode.Fam.RefKindsC

  The token check of the guest's functions from `900`, by the kernel.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

namespace LeanVM.Guest.EndExec

@[expose] public section

theorem tokOk_900 : tokOkFrom 900 (core_count% - 900) = true := by decide +kernel

end

end LeanVM.Guest.EndExec
