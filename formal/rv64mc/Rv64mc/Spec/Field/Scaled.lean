/-
  Rv64mc.Spec.Field.Scaled

  The contracts of `Scaled::new(r)` and `Scaled::mul(&self, a)` (`Scaled(Vec<E>)`, the tables of the product by a
  fixed `r`). `new` writes at `sret` (`a0`) a `Vec<E>` header (`VecAt`) of `Model.scaledNewE r`'s tables (`r`'s limbs
  in `a1`, `a2`), in a `Fresh` block. `mul` takes the tables as a slice (pointer `a0`, length `a1`; every lookup is
  bounds-checked against it, a failed check does not return) and `a`'s limbs in `a2`, `a3`, and returns
  `Model.scaledMul`'s limbs in `a0`, `a1`. `Model.scaledMulE_eq` makes the pair the product by `r`.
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
