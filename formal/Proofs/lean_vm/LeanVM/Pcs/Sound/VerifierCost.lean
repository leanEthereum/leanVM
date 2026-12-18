module

public import LeanVM.Pcs.Sound.Verifier

/-!
# The permutation calls of leanPCS's verifier

`pcsV_cost`: the verifier over the calls makes at most `verifierCallBound = 2^15 - 2` permutation
calls on every proof at every shape, a hash costing the blocks of its padded message
(`pcsBlocks`).
-/

@[expose] public section

set_option warningAsError false -- TODO(A1c): remove with the last `sorry`

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-- **leanPCS's verifier makes at most `verifierCallBound` permutation calls**, a hash costing the
blocks of its padded message. -/
theorem pcsV_cost (z : ExtractionInput) :
    Common.QueryCostAtMost (pcsV z) pcsBlocks verifierCallBound := by
  sorry -- TODO(A1c)


end LeanPcs

end
