/-
  LeanVM.Facts.DaWith

  The membership challenge the outer verifier derives from a root (`membershipChallengeOf`), and
  its form with the proofs' hash and duplex. Moved here from `Statement/LeanVmGuest.lean`, names
  kept: no end statement names them.
-/

module

public import Statement.LeanVmGuest
public import LeanDa.Scheme
public import Statement.Keccak
public import FastFields.QuadExt
public import FastFields.FieldWords
public import LeanDa.WithHashBridge
public import LeanVM.Guest.WithHash

open EthLib.Cryptography.Hash.Keccak (State keccakF)

namespace LeanVM.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The membership challenge of a root**, as the outer verifier derives it
(`membership_challenge`, `crates/verifier/src/da.rs`): the statement's
`LeanDa.membershipChallengeWith` over Keccak-f[1600], its sponge seeded with the label's hash and
the root, then the smallest valid nonce's ground challenge; zero for a root with no valid `u64`
nonce, where the Rust search never ends. A DA claim's challenge is the root's where the outer
verifier accepts it. -/
def membershipChallengeOf (root : Digest256) : E :=
  (Id.run (LeanDa.membershipChallengeWith (m := Id) keccakF root)).getD 0

end
end LeanVM.Da
