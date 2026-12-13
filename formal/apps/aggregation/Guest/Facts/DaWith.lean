/-
  Guest.Facts.DaWith

  The membership challenge the outer verifier derives from a root (`membershipChallengeOf`), and
  its form with the proofs' hash and duplex. Moved here from `Guest/Statement/LeanVmGuest.lean`, names
  kept: no end statement names them.
-/

module

import Spec.Common.Fast.Keccak
public import LeanDa.Statement.LeanDa

namespace LeanVM.Da

open Common.KeccakHash Common Common.Parameters

@[expose] public section

/-- **The membership challenge of a root**, as the outer verifier derives it
(`membership_challenge`, `crates/verifier/src/da.rs`): the statement's
`LeanDa.membershipChallengeWith` over Keccak-f[1600], its sponge seeded with the label's hash and
the root, then the smallest valid nonce's ground challenge; zero for a root with no valid `u64`
nonce, where the Rust search never ends. A DA claim's challenge is the root's where the outer
verifier accepts it. -/
def membershipChallengeOf (root : Digest256) : E :=
  (Id.run (LeanDa.membershipChallengeWith (m := Id) keccakF1600 root)).getD 0

end
end LeanVM.Da
