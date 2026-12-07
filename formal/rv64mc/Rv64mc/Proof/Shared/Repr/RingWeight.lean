/-
  Rv64mc.Proof.Shared.Repr.RingWeight

  `RingWeightAtH`: a `RingWeight` in memory, its point's and its coefficients' `Vec<E>`s at their offsets.
-/

import Rv64mc.Proof.Shared.Repr.Vec

namespace Rv64mc.Proof.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff

/-- **The `RingWeight` at `a`**: its point's `Vec<E>` at `a` owning `bp`, its coefficients' at `a + 24` owning
`bc` (`Gen.Layouts.RingWeight`). -/
def RingWeightAtH (M : MachineState) (a : Word) (pt cs : List (Word × Word)) (bp bc : List Hole) : Prop :=
  EVecAtH M (a + BitVec.ofNat 64 Gen.Layouts.RingWeight.point) pt bp ∧
    EVecAtH M (a + BitVec.ofNat 64 Gen.Layouts.RingWeight.coefficients) cs bc

end Rv64mc.Proof.Shared
