/-
  Guest.Facts.MerkleLeaf

  A Merkle leaf's digest and an opening's climb, over the deployed Keccak.
-/

module

public import Guest.Statement.LeanVmGuestCompleteness

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

open Common Common.KeccakHash

open LeanVM.Parameters LeanVM.Protocol.Compile Common.Parameters Common.Transcript

/-- The digest of a Merkle leaf over Keccak-f[1600]: the statement's `merkleLeafDigestWith`. -/
def merkleLeafDigest (words : List K) : Digest256 :=
  keccak256 (words.flatMap K.toBytes)

end LeanVM.Protocol.KeccakHash

namespace LeanVM.Guest.Limits

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Common
  Common.Transcript

/-- The digest an opening's climb reaches from `node` at `leafPosition` over `path`. -/
def climbTo (node : Digest256) (leafPosition : ℕ) (path : List Digest256) : Digest256 :=
  Id.run (climb (m := Id) keccakF1600 node leafPosition path)

end LeanVM.Guest.Limits

end
