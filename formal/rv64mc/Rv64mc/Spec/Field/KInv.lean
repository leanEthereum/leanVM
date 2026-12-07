/-
  Rv64mc.Spec.Field.KInv

  The postcondition of `K::inv` (`Post`): the inverse in `K` of `a0` (zero to zero), as `Model.kInv` computes it by
  Itoh-Tsujii, in `a0`. `Model.kInv_eq` makes it the inverse in `K`.
-/

import Rv64mc.Spec.Field.Clmul

namespace Rv64mc.Spec.Field.KInv

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

def Post (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = Model.kInv (regs .x10)

end Rv64mc.Spec.Field.KInv
