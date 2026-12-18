module

public import LeanVM.Pcs.Zk.Step.MerkleWalk

/-!
# The honest prover's script follows the verifier's program until the program ends

`proveWhir_weakFollows`: the script `proveWhir` follows the program `verifyWhir` until the program
returns or fails (`WeakFollows`), whatever the claimed values are. In the random-oracle run the
out-of-domain point that `prove` computes again need not be that of `commit` (the simulated
permutation may answer another way after an inverse call), so the claimed values of an opening
need not be those of the table.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast)
open LeanPcs.Prover

set_option warningAsError false in
/-- **The honest prover's script follows the verifier's program until the program ends**, on a
valid shape, for the claims at points of `n` coordinates, whether their values hold of the table
or not. The matrix committed is the first word of the table. -/
theorem proveWhir_weakFollows {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (words : Vector K (2 ^ shape.n)) (point oodPoint : List E) (hp : point.length = shape.n)
    (ho : oodPoint.length = shape.n) (value oodValue : E) :
    WeakFollows (proveWhir (first :: rest) shape.n words.toArray point oodPoint)
      (verifyWhir (first :: rest) shape.n point value oodPoint oodValue)
      [(levelHeight shape.n first.whir, stackWordFast shape.n shape.logInvRate words.toArray)] := by
  -- TODO(ZK, WP-M1): from the completeness package's `Complete.follows_verifyWhir` for the new
  -- prover (the claims that hold), and the one shape of `verifyWhir` whatever the claimed values
  -- (the previous protocol's `Skel`).
  sorry

end LeanPcs.Zk

end
