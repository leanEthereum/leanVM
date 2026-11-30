/-
  Rv64mc.Spec.Walk.ExecutionC

  `walk`'s and `verify_execution`'s two-sided postcondition (statement only): `PostC` says the result is `Ok` exactly
  where the Model's `verifyExecutionRust` returns a summary, beside the one-directional `Execution.Post`, so that a
  completeness theorem can use it (`campaign/scope-completeness.md`, Section 2). No contract over `PreAl` alone is
  stated with it: `PreAl` fixes `bc.len` only modulo `2^64`, so such a contract is false (`notes/status.md`, row 42).
  The proved contract is `Proof/WalkC`'s `specAlCWB`, which adds `bc.len < 2^64` (`WalkW.CtxF`), `WalkT.PreT` and
  `WalkB.CtxB`.

  ## Main definitions

  * `PostC`

  ## Main results

  * `post_of_postC`
-/

import Rv64mc.Spec.Walk.ExecutionAl
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Spec.Walk.Execution

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.Spec.Transcript

/-- **The two-sided postcondition**: the result is `Ok` exactly where the Model's `verify_execution` succeeds. -/
def PostC (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  ResultOkAt m' (regs .x10) ↔ (Model.verifyExecutionRust bc pi pf).isSome = true

theorem post_of_postC {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {m : MachineState} {r' : Reg → Word} {m' : MachineState} (h : PostC bc pi pf regs m r' m') :
    Post bc pi pf regs m r' m' :=
  h.mp

end Rv64mc.Spec.Walk.Execution
