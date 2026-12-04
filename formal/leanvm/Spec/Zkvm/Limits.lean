module

public import Isa.Statement.LeanIsa

/-!
# The memory sizes leanVM proves

The ISA runs a program on a memory of any size; the proof system handles between `2^minLogMem` and
`2^maxLogMem` memory words, the sizes the verifier accepts (`buildLayout`,
`Zkvm/Statement/Verifier/Layout.lean`). Knowledge soundness promises an execution within them, and
completeness assumes one (`WithinLimits`, `CostMachine.lean`).
-/

@[expose] public section

namespace LeanVM.Parameters

/-- The least memory log-size, `2^1` cells, the public input's two. -/
def minLogMem : ℕ := 1

/-- The greatest memory log-size, `2^30` cells. -/
def maxLogMem : ℕ := 30

end LeanVM.Parameters

end
