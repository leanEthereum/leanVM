module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The refusals' step

`refuse_close : RefuseClose`: the Merkle-lazy world on the simulator's table, false when no
commitment is made, and the same world going on with the commitment that stands for none output
`true` with probabilities within `refuseError Q`.

They differ only if every masks is refused: on a valid shape the levels exist, and each
out-of-domain point is the hash of a fresh root, each coordinate in `K` with probability `2^-128`.
-/

@[expose] public section

namespace LeanPcs.Zk

set_option warningAsError false in
/-- The Merkle-lazy world on the simulator's table, false or going on when no commitment is made
(`RefuseClose`). -/
theorem refuse_close : RefuseClose := by
  -- TODO(ZK, WP-R)
  sorry

end LeanPcs.Zk

end
