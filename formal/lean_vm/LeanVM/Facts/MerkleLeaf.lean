/-
  LeanVM.Facts.MerkleLeaf

  A Merkle leaf's digest and an opening's climb, over the deployed Keccak.
-/

module

public import Statement.LeanVmGuestCompleteness

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanes)

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- The digest of a Merkle leaf over Keccak-f[1600]: the statement's `merkleLeafDigestWith`
(`merkleLeafDigest_eq`). -/
def merkleLeafDigest (words : List K) : Lanes4 :=
  keccak256ToLanes ⟨(words.flatMap K.toBytes).toArray⟩

theorem merkleLeafDigest_eq (words : List K) :
    merkleLeafDigest words =
      Id.run (merkleLeafDigestWith (m := Id) keccakF words) :=
  rfl

end LeanVM.Protocol.KeccakHash

namespace LeanVM.Guest.Limits

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- The digest an opening's climb reaches from `node` at `leafPosition` over `path`. -/
def climbTo (node : Lanes4) (leafPosition : ℕ) (path : List Lanes4) : Lanes4 :=
  Id.run (climb (m := Id) keccakF node leafPosition path)

end LeanVM.Guest.Limits

end
