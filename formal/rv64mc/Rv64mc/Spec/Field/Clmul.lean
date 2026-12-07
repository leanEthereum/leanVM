/-
  Rv64mc.Spec.Field.Clmul

  The postcondition of `verifier::field::clmul(a, b) -> u128` (`Post`): the carry-less product of `a0` and `a1`, as
  `Model.clmul` computes it, returned in `a0` (low) and `a1` (high).
-/

import Rv64mc.Spec.Field.Basic

namespace Rv64mc.Spec.Field.Clmul

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

def Post (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = lo128 (Model.clmul (regs .x10) (regs .x11)) ∧ r' .x11 = hi128 (Model.clmul (regs .x10) (regs .x11))

end Rv64mc.Spec.Field.Clmul
