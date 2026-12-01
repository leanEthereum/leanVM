module

public import X86.Pilot.HashBytesModel
public import X86.Pilot.StackOpenModel
public import X86.Spec.Image

/-!
# `stable_pcs::merkle`: the leaf hasher and the Merkle tree, the model

`crates/stable_prover/pcs/src/merkle.rs` over values, digests as four little-endian words (`Hash`):

- `hash bs` (`keccak256::hash`), `hashPair a b` (`keccak256::hash_pair`: the two digests' 64 bytes);
- `leafHash rowWords leafWords row` (`LeafHasher::new(row_words, leaf_words).hash`, one row): Keccak-256 of
  `zeros(leaf_words - row_words) ‖ row`, the leading whole zero blocks one shared state (`zeroPrefix`,
  `zero_prefix_state`) and the rest hashed from it;
- `fromLeaves leaf` (`MerkleTree::from_leaves`): level `k + 1`'s node `t` the pair of level `k`'s `2t`, `2t + 1`; a
  tree is this node function with its height (`StackOpenModel.Oracle.node`, `.height`), its root `node height 0`
  (`Oracle.root`) and a path's siblings `node l (q / 2 ^ l ^^^ 1)` (`Oracle.path`, `fiat_shamir::merkle::open`).
-/

namespace X86.Model.Pcs.Merkle

open X86.Model.Keccak
open X86.Pilot.HasherModel (zeroState)
open X86.Pilot.HashBytesModel (digestL)
open X86.Pilot.StackOpenModel (Hash)

@[expose] public section

/-- A digest's 32 bytes: its four words, little-endian (`LeanVmCore.Prover.hashBytes`). -/
def hashBytes (h : Hash) : List UInt8 := (List.range 4).flatMap fun j => X86.leBytesOf 8 (h.getD j 0)

/-- A permuted state's digest: its first four lanes. -/
def digestOf (S : KeccakState) : Hash := (List.range 4).map fun j => (lane S j).toBitVec

/-- **`keccak256::hash(bytes)`**. -/
def hash (bs : List UInt8) : Hash := digestOf (digestL zeroState bs)

/-- **`keccak256::hash_pair(a, b)`**: Keccak-256 of the two digests' bytes. -/
def hashPair (a b : Hash) : Hash := hash (hashBytes a ++ hashBytes b)

/-! ## `LeafHasher` -/

/-- `zero_prefix_state(n)`: `n` zero blocks absorbed from the zero state, each one permutation. -/
def zeroPrefix : Nat → KeccakState
  | 0 => zeroState
  | n + 1 => keccakF1600 (zeroPrefix n)

/-- The whole zero blocks in front of a leaf's row. -/
def zeroBlocks (rowWords leafWords : Nat) : Nat := (8 * leafWords - 8 * rowWords) / 136

/-- The bytes a leaf hashes past them (`image`). -/
def image (rowWords leafWords : Nat) : Nat := 8 * leafWords - 136 * zeroBlocks rowWords leafWords

/-- **`LeafHasher::new(row_words, leaf_words).hash`** on one row: from the shared state, the zeros left over, then the
row's bytes. -/
def leafHash (rowWords leafWords : Nat) (row : List (BitVec 64)) : Hash :=
  digestOf (digestL (zeroPrefix (zeroBlocks rowWords leafWords))
    (List.replicate (image rowWords leafWords - 8 * rowWords) 0 ++ row.flatMap (X86.leBytesOf 8)))

/-! ## `MerkleTree` -/

/-- **`MerkleTree::from_leaves(leaves)`**: node `t` of level `k`, the leaves at level `0`. -/
def fromLeaves (leaf : Nat → Hash) : Nat → Nat → Hash
  | 0, t => leaf t
  | k + 1, t => hashPair (fromLeaves leaf k (2 * t)) (fromLeaves leaf k (2 * t + 1))

/-- `root()` of the tree over `2^height` leaves. -/
def root (leaf : Nat → Hash) (height : Nat) : Hash := fromLeaves leaf height 0

/-- A path's siblings at position `q`, leaf level first: `node(level, q >> level ^ 1)`, as `Oracle.path`. -/
def siblings (leaf : Nat → Hash) (height q : Nat) : List Hash :=
  (List.range height).map fun l => fromLeaves leaf l (q / 2 ^ l ^^^ 1)

end

end X86.Model.Pcs.Merkle
