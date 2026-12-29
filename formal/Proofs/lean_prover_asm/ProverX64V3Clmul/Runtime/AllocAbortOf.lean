module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `AllocStop` implies `AllocAbort` (x86-64)

`AllocAbort.of_stop`: `AllocStop`, the predicate of the shared proofs in `ProverAsm/Runtime/X64`, implies `AllocAbort`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`AllocStop` implies `AllocAbort`**, under any labels. -/
theorem AllocAbort.of_stop [Kraken.Labels] {st : MachineState} (h : AllocStop st) : AllocAbort st :=
  h.elim .of_alloc fun h ↦ .of_raw h.1 h.2

end

end ProverX64V3Clmul.Runtime
