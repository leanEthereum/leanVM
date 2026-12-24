module

public import ProverAsm.Layout.FillJob.Block.Base

/-!
# The fills' block closures: a block's job

A block's job (`Job`), what a table's cut facts and steps are stated over: the runtime, the stack, the workers'
scratches, the fill's environment and arguments, the runtime's state and the scratch lines at the start, the task
and the start's state. A table names it (`abbrev Job := Block.Job`) to give it its own accessors.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout

@[expose] public section

/-- A block's job: the runtime, the stack, the workers' scratches, the fill's environment and arguments, the
runtime's state and the scratch lines at the start, the task and the start's state. -/
structure Job where
  rt : Runtime
  S : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  y : FillEnv
  a : FillArgs
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  t : Nat
  m0 : MachineData

end

end ProverAsm.Layout.FillJob.Block
