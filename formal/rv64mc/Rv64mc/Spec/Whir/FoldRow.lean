/-
  Rv64mc.Spec.Whir.FoldRow

  The contract of `verifier::whir::fold_row(values: Vec<E>, x: K, rounds: &[FoldRound]) -> E`, which the compiled code
  calls with the `Vec`'s header (passed by value, so through a caller's copy) at `a0`, `x` in `a1` and the rounds as a
  pointer and a length in `a2`, `a3`: the result's limbs in `a0`, `a1` are `Model.foldRowRust`'s value wherever it
  has one (one value left; otherwise `assert_eq!` does not return). It folds in place, so it writes the `Vec`'s
  buffer (`Out`), which the caller gave away.
-/

import Rv64mc.Model.Whir
import Rv64mc.Core.Repr

namespace Rv64mc.Spec.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **The `FoldRound`s `rs` from `a`**, round `k` at `a + 32 k`: its `alpha`'s limbs, then its `beta`'s. -/
def RoundsAt (m : MachineState) (a : Word) (rs : List FoldRound) : Prop :=
  a.toNat + Gen.Layouts.FoldRound.byteSize * rs.length < 2 ^ 64 ∧ ∀ k (h : k < rs.length),
    EAt m (a + BitVec.ofNat 64 (Gen.Layouts.FoldRound.byteSize * k + Gen.Layouts.FoldRound.alpha)) (Model.limbs rs[k].alpha) ∧
      EAt m (a + BitVec.ofNat 64 (Gen.Layouts.FoldRound.byteSize * k + Gen.Layouts.FoldRound.beta)) (Model.limbs rs[k].beta)

end Rv64mc.Spec.Whir.FoldRow
