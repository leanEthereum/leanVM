module

public import LeanVM.Protocol.LeanPcs.AgreeOwned

/-!
# What the leanPCS readers' prices take of a walked path

`WalkedFit`: a walked path as the decoder reads it off the frames. The readers of the paths
establish it (`LinkLeanPcsPath.lean`), the rebuilt openings' prices assume it (`LinkLeanPcsFull.lean`).
-/

namespace LeanVM.Ram.Price.Dec.LeanPcs

@[expose] public section

/-- A walked path as the decoder reads it: a position below `2^64`, a row of at most `96` words,
an owner below `2^34`, at most `24` siblings and `25` nodes, a tie's code below `2^64`. -/
structure WalkedFit (w : LeanPcs.Walked) : Prop where
  index : w.leafIndex < 2 ^ 64
  leaf : w.leaf.length ≤ 96
  owner : w.owner < 2 ^ 34
  siblings : w.siblings.length ≤ 24
  nodes : w.nodes.length ≤ 25
  tie : w.tie.code < 2 ^ 64

end

end LeanVM.Ram.Price.Dec.LeanPcs
