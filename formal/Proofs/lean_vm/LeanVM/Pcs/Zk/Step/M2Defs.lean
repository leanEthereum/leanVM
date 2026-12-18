module

public import LeanVM.Pcs.Zk.Masks

/-!
# The leaves the commitments plant

The Merkle-lazy commitment on the honest table plants, for each masks it tries, the tree of the
rows of level `0` of the table of the data and these masks. `plantedLeaves` is the bytes of these
rows, and `PlantedCollide` says that two leaves among those of all the masks are equal.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Prover (stackWordFast)

/-- **The leaves a commitment plants**: the bytes of the `2^(n - 4 + logInvRate)` rows of level
`0` of the table of the data and the masks. -/
def plantedLeaves (n logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) : List Bytes :=
  leafContents (n - 4 + logInvRate)
    (stackWordFast (n + 2) logInvRate (Zk.table data masks).toArray)

/-- **Two planted leaves are equal**, among those of all the masks. -/
def PlantedCollide (n logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : List (Vector K (2 ^ (n + 2)))) : Prop :=
  ¬ (masks.flatMap (plantedLeaves n logInvRate data)).Nodup

end LeanPcs.Zk

end
