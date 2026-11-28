/-
  LeanVM.Guest.B2C.CplAll

  Every compiled function's completeness, from the kernel's checks.
-/

module

public import LeanVM.Guest.B2C.CplcFn

/-!
# Every function's completeness

`cplOk_all`: each compiled function's `CplOk`, from its pack's local checks (`CplcFn.cplOk_all`,
the generated glue over `Cplc.cplcOk_mk` and `Cplc.cplOk_of`). It is where the completeness checks
enter: the proofs that use them read `CplOk` alone.
-/

namespace LeanVM.Guest.B2C

@[expose] public section

/-- **Every compiled function is complete.** -/
theorem cplOk_all : ∀ j, 1 ≤ j → j < nFns → CplOk j := CplcFn.cplOk_all

end
end LeanVM.Guest.B2C
