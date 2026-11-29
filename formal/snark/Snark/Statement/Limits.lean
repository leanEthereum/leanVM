module

public import Isa.Statement.LeanIsa

/-!
# The memory sizes leanVM proves

The ISA runs a program on a memory of any size; the proof system handles between `2^1` and `2^30`
memory words, the sizes the verifier accepts (`buildLayout`, `Snark/Statement/Verifier/Layout.lean`;
`crates/verifier/src/layout.rs`). Knowledge soundness promises an execution within them, and
completeness assumes one (`LeanVm.lean`). The bytecode's cap is the program's own
(`LeanIsaProgram.logSize_le`): the verifier hashes the program before it checks its size.
-/

@[expose] public section

namespace LeanVM.Parameters

/-- The least memory log-size, `2^1` cells, the public input's two (`MIN_LOG_MEMORY`,
`crates/verifier/src/layout.rs`). -/
def minLogMem : ℕ := 1

/-- The greatest memory log-size, `2^30` cells (`crates/verifier/src/layout.rs`,
`MAX_LOG_MEMORY`). -/
def maxLogMem : ℕ := 30

end LeanVM.Parameters

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics

/-- **An execution within leanVM's limits**: between `2^minLogMem` and `2^maxLogMem` memory
words. -/
def WithinLimits {program : LeanIsaProgram} (execution : Execution program) : Prop :=
  minLogMem ≤ execution.logMemorySize ∧ execution.logMemorySize ≤ maxLogMem

end LeanVM

end
