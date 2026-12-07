/-
  Rv64mc.Proof.Shared.Repr.PendingRingWeight

  Track T's `RingWeightAtH`, copied verbatim from `Shared/Contracts/VecRuntime.lean` at `2c4ca03d4b`
  (`formal/rv64mc-faithful-wt4`, T3's statement round, in review) so that `StackWeightAtH` states T's predicate now.
  Replaced by an import of T's file when it reaches the faithful branch; the namespace `Pending` keeps the two apart
  until then.
-/

import Rv64mc.Proof.Shared.Repr.Vec

namespace Rv64mc.Proof.Shared.Pending

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Proof.Shared

/-- **The `RingWeight` at `a`**: its point's `Vec<E>` at `a` owning `bp`, its coefficients' at `a + 24` owning
`bc` (`Gen.Layouts.RingWeight`). -/
def RingWeightAtH (M : MachineState) (a : Word) (pt cs : List (Word × Word)) (bp bc : List Hole) : Prop :=
  EVecAtH M (a + BitVec.ofNat 64 Gen.Layouts.RingWeight.point) pt bp ∧
    EVecAtH M (a + BitVec.ofNat 64 Gen.Layouts.RingWeight.coefficients) cs bc

end Rv64mc.Proof.Shared.Pending
