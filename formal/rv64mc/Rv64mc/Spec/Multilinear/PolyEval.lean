/-
  Rv64mc.Spec.Multilinear.PolyEval

  The contract of `verifier::multilinear::poly_eval(coefficients: &[E], point: E) -> E`: the slice passed as a
  pointer and a length (`a0`, `a1`), its elements' limbs in the heap (`EListAt`, `Live`), the point's limbs in `a2`,
  `a3`; the result's limbs in `a0`, `a1` are `Model.polyEvalRust`'s value.
-/

import Rv64mc.Core.Repr
import Rv64mc.Spec.Field.EMul
import Rv64mc.Model.Multilinear

namespace Rv64mc.Spec.Multilinear.PolyEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

def Post (cs : List E) (pt : E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = (Model.limbs (Model.polyEvalRust cs pt)).1 ∧ r' .x11 = (Model.limbs (Model.polyEvalRust cs pt)).2

end Rv64mc.Spec.Multilinear.PolyEval
