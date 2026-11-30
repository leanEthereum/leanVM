/-
  Guest.BytecodeLevel.CplAll

  Every compiled function's completeness, from the kernel's checks.
-/

module

public import Guest.Emit.All

/-!
# Every function's completeness

`cplOk_all`: each compiled function's `CplOk`, from the verified emitter's check where it passes
(`Emit.cplOk_all`, by `Emit.cplOk_of_emitOkK2C`), from its pack's completeness certificate elsewhere (`BytecodeLevel/CplcFn`, the
generated glue over `CompletenessCerts.cplcOk_mk` and `CompletenessCerts.cplOk_of`). It is where the completeness checks
enter: the proofs that use them read `CplOk` alone.
-/

namespace LeanVM.Guest.BytecodeLevel

@[expose] public section

/-- **Every compiled function is complete.** -/
theorem cplOk_all : ∀ j, 1 ≤ j → j < nFns → CplOk j := Emit.cplOk_all

end
end LeanVM.Guest.BytecodeLevel
