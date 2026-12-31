/-
  LeanVM.Facts.DaWith

  The membership challenge the outer verifier derives from a root (`membershipChallengeOf`),
  outside the statement: no end statement names it.
-/

module

import Fast.Keccak
public import Spec.Schemes.LeanDa

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The membership challenge of a root**, as the outer verifier derives it
(`membership_challenge`, `crates/verifier/src/da.rs`): the statement's
`LeanDa.membershipChallenge` over Keccak-f[1600], its sponge seeded with the label's hash and
the root's Keccak-256 hash, then one squeeze. A DA claim's challenge is the root's where the outer verifier accepts
it. -/
def membershipChallengeOf (root : LeanPcs.Digest320) : E :=
  LeanDa.membershipChallenge root

end
end LeanVM.Da
