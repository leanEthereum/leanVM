/-
  Rv64mc.Spec.Field.Scaled

  The postcondition of `Scaled::mul(&self, a)` (`MulPost`), the product by a fixed `r` through its tables: `a`'s limbs
  in `a2`, `a3`, and `Model.scaledMul`'s limbs returned in `a0`, `a1`. `Model.scaledMulE_eq` makes the pair the
  product by `r`.
-/

import Rv64mc.Core.Repr
import Rv64mc.Model.Field

namespace Rv64mc.Spec.Field.Scaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-! ## `Scaled::mul(&self, a)` -/

def MulPost (tabs : List Model.Limbs) (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = (Model.scaledMul tabs (regs .x12, regs .x13)).1 ∧ r' .x11 = (Model.scaledMul tabs (regs .x12, regs .x13)).2

end Rv64mc.Spec.Field.Scaled
