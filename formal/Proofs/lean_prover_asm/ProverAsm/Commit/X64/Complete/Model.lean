module

public import ProverAsm.Model.Merkle.Complete.Stage

/-!
# `MerkleBuilder::complete`'s model, step by step

`Fuel`: the fuel `complete` needs from a group below the whole level: one per level left to the root,
and one more for a group under eight nodes, which arrives at its own level. (A climb node by node,
`climbLevel_nodes` and `climb_succ`, is the model's, `Model/Merkle/Complete/Written.lean`.)
-/

@[expose] public section

namespace ProverAsm.Commit.X64.Complete

/-- The fuel `complete` needs from `n` nodes of `level` below the whole level of a tree of height `h`:
one per level to the root, one more under eight nodes. -/
def Fuel (h level n fuel : Nat) : Prop := h - level + 1 + (if n < 8 then 1 else 0) ≤ fuel

end ProverAsm.Commit.X64.Complete

end
