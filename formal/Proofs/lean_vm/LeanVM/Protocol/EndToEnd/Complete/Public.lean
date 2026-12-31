/-
  LeanVM.Protocol.EndToEnd.Complete.Public

  The digest of a public input, the public statement of the honest prover.
-/

module

public import LeanVM.Protocol.EndToEnd.Complete.Claims
import LeanVM.Semantics.Lemmas

/-!
# The public input's digest

* `publicInputDigest input`: the digest of a public input, its four lanes as `u64` words, so that
  its two halves are the public input's two memory words
  (`digestScalars_publicDigest`); the inverse of the soundness side's reading
  `PublicInput.ofDigest`.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

@[expose] public section

export LeanVM (publicInputDigest)

/-- The digest's two halves are the public input's two memory words. -/
theorem digestScalars_publicDigest (input : PublicInput) :
    digestHalves (publicInputDigest input) = (input.word0, input.word1) := by
  simp [digestHalves, publicInputDigest, PublicInput.word0, PublicInput.word1, K.ofLane_lane]

end
end LeanVM.Protocol.EndToEnd.Complete
