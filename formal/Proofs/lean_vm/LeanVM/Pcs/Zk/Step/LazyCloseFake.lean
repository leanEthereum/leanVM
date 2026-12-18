module

public import LeanVM.Pcs.Zk.AlgInterface

/-!
# The tables' step

`lazy_close_fake : LazyCloseFake`: the Merkle-lazy worlds on the honest table and on the
simulator's output `true` with probabilities within `wordsError Q`.

The prover's moves from the commitment on, cut at the first bad history, have one law for the two
tables (`Common.Interactive.adaptive_equiv_untilBad`): for good challenges the masks `R` of the
honest table and `R + ρ + κ` of the simulator's give the same moves, `ρ` the masks that complete
the difference of the data into an invisible table (`AlgFacts.cancel`) and `κ` the simulator's
shift (`fakeMask`).
-/

@[expose] public section

namespace LeanPcs.Zk

set_option warningAsError false in
/-- The Merkle-lazy worlds on the honest table and on the simulator's are close
(`LazyCloseFake`). -/
theorem lazy_close_fake : LazyCloseFake := by
  -- TODO(ZK, WP-L, WP-E and WP-F; ZKALG for `AlgFacts.cancel`, the first round message's law and
  -- the count of the challenges not good)
  sorry

end LeanPcs.Zk

end
