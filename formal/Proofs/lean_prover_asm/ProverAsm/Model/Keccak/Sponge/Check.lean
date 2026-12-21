import ProverAsm.Model.Keccak.Sponge.Nonce
import ProverAsm.Model.Keccak.Sponge.Linear
import ProverAsm.Model.Keccak.Sponge.Leaves
import Fast.FieldCopy

/-!
# The Keccak-256 sponge models on concrete inputs

The scalar `hash` is the specification's `keccak256` across the block boundaries, the batched hash
of several inputs from a zero prefix's state is the Merkle model's `hashFromState` of each (whole
groups of four and a remainder), `first_nonce` finds the scalar scan's nonce (in a whole batch, a
partial one, and next to the end of the `u64` range, where `first` saturates), and the bit-wise
linear part is `Keccak.linear`.
-/

namespace ProverAsm.Model.Keccak.Sponge.Check

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

def bytes (n k : Nat) : List UInt8 := (List.range n).map fun i ↦ (i * 37 + k * 11 + 5).toUInt8

def state (k : Nat) : KeccakState :=
  Vector.ofFn fun i ↦ ((i.val + 1) * 0x9e3779b97f4a7c15 + k * 0x0123456789abcdef).toUInt64

#guard [0, 1, 7, 8, 135, 136, 137, 271, 272, 300].all fun n ↦
  hash (bytes n 1) == digestBytes (keccak256 (bytes n 1))

#guard hashPair (digestBytes #v[1, 2, 3, 4]) (digestBytes #v[5, 6, 7, 8]) ==
  digestBytes (Merkle.hashPair keccakF1600 #v[1, 2, 3, 4] #v[5, 6, 7, 8])

/-- The batch of `n` inputs of `len` bytes from the zero prefix of `zb` blocks, against the Merkle
model's `hashFromState` of each. -/
def batchOk (len n zb : Nat) : Bool :=
  let data := bytes (n * len) (len + n)
  let st := zeroPrefixState zb
  hashManyFromStateUninit data len st n ==
    (List.range n).flatMap fun i ↦ digestBytes (Merkle.hashFromState keccakF1600 st (input data len i))

#guard batchOk 64 7 0
#guard batchOk 0 5 1
#guard batchOk 135 5 0
#guard batchOk 136 4 2
#guard batchOk 300 6 1
#guard batchOk 13 3 0

/-- `LeafHasher::hash` of `n` rows against the Merkle model's leaf hasher on each. -/
def leavesOk (row data leaf n : Nat) : Bool :=
  let h := Merkle.LeafHasher.new row data leaf
  let rows := bytes (n * row) (row + n)
  hashLeaves h rows n == (List.range n).flatMap fun i ↦ digestBytes (h.hash keccakF1600 (input rows row i))

-- Direct; staged with a tile of whole batches and a remainder; staged with rows cut to the image
-- in three chunks of two.
#guard leavesOk 40 40 40 6
#guard leavesOk 24 16 400 9
#guard leavesOk 8100 8000 8200 5

/-- `first_nonce` on `start ..< stop` against the scalar scan. -/
def nonceOk (start stop : UInt64) (out : Fin 5) (mask : UInt64) : Bool :=
  (firstNonce (state 3) 9 start stop out mask).map UInt64.toNat ==
    Transcript.firstNonce keccakF1600 (state 3) 9 start.toNat (stop.toNat - start.toNat) out.val mask

#guard nonceOk 0 64 3 15
#guard nonceOk 5 11 3 63
#guard nonceOk 0 64 0 0xffff
#guard nonceOk (2 ^ 64 - 6) (2 ^ 64 - 1) 2 7
#guard (firstNonce (state 3) 9 0 64 3 15).isSome

#guard (linear (· ^^ ·) (bitsOf (state 4)) (Vector.replicate 1600 false)).toList ==
  (bitsOf (Keccak.linear (state 4))).toList

end ProverAsm.Model.Keccak.Sponge.Check
