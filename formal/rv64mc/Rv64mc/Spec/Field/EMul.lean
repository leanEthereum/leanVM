/-
  Rv64mc.Spec.Field.EMul

  The postcondition of `<E as Mul>::mul` (`Post`): `self` (limbs in `a0`, `a1`) times the second operand (`a2`, `a3`),
  as `Model.eMul` computes it on limbs, in `a0`, `a1`. `Model.eMul_eq` makes it the product in `E`:
  `eMul (limbs x) (limbs z) = limbs (x * z)`.
-/

import Rv64mc.Spec.Field.Clmul

namespace Rv64mc.Spec.Field.EMul

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

def Post (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.eMul (regs .x10, regs .x11) (regs .x12, regs .x13)).1 ∧
    r' .x11 = (Model.eMul (regs .x10, regs .x11) (regs .x12, regs .x13)).2

end Rv64mc.Spec.Field.EMul
