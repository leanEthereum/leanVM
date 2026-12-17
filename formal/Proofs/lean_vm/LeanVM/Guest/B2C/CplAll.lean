/-
  LeanVM.Guest.B2C.CplAll

  Every compiled function's completeness, from the kernel's checks.
-/

module

import LeanVM.Guest.Emit.All
public import LeanVM.Guest.B2C.CplOk

/-!
# Every function's completeness

`cplOk_all`: each compiled function's `CplOk`, from the verified emitter's check (`Emit.cplOk_all`,
by `Emit.cplOk_of_emitOkK2C`). It is where the completeness checks
enter: the proofs that use them read `CplOk` alone.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Core

@[expose] public section

/-- **Every compiled function is complete.** -/
theorem cplOk_all : ∀ j, 1 ≤ j → j < nFns → CplOk j := Emit.cplOk_all

end
end LeanVM.Guest.B2C
