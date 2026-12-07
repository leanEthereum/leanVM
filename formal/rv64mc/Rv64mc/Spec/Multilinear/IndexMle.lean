/-
  Rv64mc.Spec.Multilinear.IndexMle

  The contract of `verifier::multilinear::index_mle(point: &[E]) -> E`: the slice passed as a pointer and a length
  (`a0`, `a1`), its elements' limbs in the heap (`EListAt`, `Live`); the result's limbs in `a0`, `a1` are
  `Model.indexMleRust`'s value.
-/

import Rv64mc.Core.Repr
import Rv64mc.Model.Multilinear

namespace Rv64mc.Spec.Multilinear.IndexMle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

def Post (xs : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.limbs (Model.indexMleRust xs)).1 ∧ r' .x11 = (Model.limbs (Model.indexMleRust xs)).2

end Rv64mc.Spec.Multilinear.IndexMle
