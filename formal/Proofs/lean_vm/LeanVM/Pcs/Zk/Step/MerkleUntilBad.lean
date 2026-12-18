module

public import LeanVM.Pcs.Zk.Step.MerkleLog

/-!
# `H1` and the Merkle-lazy world agree until a bad event

`merkleLazy_untilBad`: `romWorld` and the Merkle-lazy world on the honest table output `true`
with probabilities within that of `M1` or `M2` in the Merkle-lazy world's log.
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

set_option warningAsError false in
/-- **`H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`.** -/
theorem merkleLazy_untilBad : MerkleUntilBad := by
  intro distinguisher
  -- TODO(ZK, WP-M1): the coupled run, from `Coupled.game` (`MerkleGame.lean`).
  sorry

end LeanPcs.Zk

end
