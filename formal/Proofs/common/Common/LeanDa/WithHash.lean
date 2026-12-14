module

public import Spec.Schemes.LeanDa
public import Common.DigestBytes

/-!
# LeanDA with a hash of its own

The statement's LeanDA (`Spec/Schemes/LeanDa.lean`) hashes with Keccak-256 over the permutation it is
given (`keccak256With`), to leanVM's digests. Benedikt Wagner's framework and its proofs reason
with the hash a parameter of its own, `H`, answering `32` bytes: this is LeanDA's commitment in that
form, the statement's definition with the hash a parameter and its digests as bytes.
`Common.LeanDa.WithHashBridge` proves the statement's definition equal to it with the hash
Keccak-256 over the permutation.

The framework is Benedikt Wagner's (https://github.com/b-wagn/fv-pq-da).
-/

@[expose] public section

open Common

namespace LeanDa

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (keccak256With littleEndianLane)

/-! ## Digests as bytes

The statement's LeanDA hashes to leanVM's digests (`Digest256`, four words); Benedikt Wagner's
framework and its random oracle answer `32` bytes (`DigestBytes`). These are the statement's
byte-level pieces in that form, which `Common.LeanDa.WithHashBridge` relates to the statement's
through `Digest256.toBytes` and its inverse `digestOfBytes`. -/

/-- Keccak-256 over `π`, its digest as `32` bytes: the hash of the framework's form over a
permutation. -/
def keccakDigestBytes {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (bytes : List UInt8) : m DigestBytes :=
  LeanVM.Protocol.Digest256.toBytes <$> keccak256With π bytes

/-- The 64 bytes of a pair of digests (`hash_pair`, `fill_levels`). -/
def pairBytes (a b : DigestBytes) : List UInt8 := a.toList ++ b.toList

/-- The row count as the commitment hashes it, as bytes (`countDigest`, `mix_in_count`). -/
def countBytes (r : Nat) : DigestBytes := (countDigest r).toBytes

/-- The digest of 32 bytes: its four little-endian words (`Digest::words`). -/
def digestOfBytes (bytes : DigestBytes) : LeanVM.Protocol.Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ littleEndianLane bytes.toList i

/-! ## The commitment with a hash of its own -/

/-- Keccak-256 over `π`, LeanDA's 32 bytes: the hash of the deployed algorithms over a
permutation. -/
abbrev hashOver (π : KeccakState → KeccakState) (bytes : List UInt8) : DigestBytes :=
  Id.run (keccakDigestBytes π bytes)

/-- Cell `j` of a codeword given as a list of symbols. -/
def listCell (row : List Symbol) (j : Nat) : List Symbol :=
  (row.drop (j * cellSymbols)).take cellSymbols

section Pure

variable (H : List UInt8 → DigestBytes)

/-- The digest of a cell (`hash_cells`). -/
def cellDigestWithHash (x : Cell) : DigestBytes := H (cellBytes x)

/-- One level up a Merkle tree: node `i` hashes nodes `2i` and `2i + 1`. -/
def upWithHash (f : Nat → DigestBytes) (i : Nat) : DigestBytes :=
  H (pairBytes (f (2 * i)) (f (2 * i + 1)))

/-- The root of the Merkle tree over the leaves `f 0 … f (2^d - 1)` (`merkle_nodes_from_leaves`). -/
def merkleRootWithHash : Nat → (Nat → DigestBytes) → DigestBytes
  | 0, f => f 0
  | d + 1, f => merkleRootWithHash d (upWithHash H f)

/-- The leaves of padded row `i`'s tree: its `128` cell digests (`blob_merkle_nodes`). -/
def cellLeavesWithHash {r : Nat} (c : Fin (r * 128) → Cell) (i j : Nat) : DigestBytes :=
  cellDigestWithHash H (paddedCell c i j)

/-- The blob root of padded row `i`: the Merkle root of its cell digests (`blob_merkle_nodes`). -/
def blobRootWithHash {r : Nat} (c : Fin (r * 128) → Cell) (i : Nat) : DigestBytes :=
  merkleRootWithHash H 7 (cellLeavesWithHash H c i)

/-- **The commitment to a matrix** (`BlobMatrix::commitment`): the Merkle root of the padded rows'
blob roots, hashed with the row count. -/
def commitCellsWithHash {r : Nat} (c : Fin (r * 128) → Cell) : DigestBytes :=
  H (pairBytes (merkleRootWithHash H logMaxRows (blobRootWithHash H c)) (countBytes r))

/-- One level of a Merkle tree: the digests of neighbouring pairs (`merkle_nodes_from_leaves`). -/
def treeLevelWithHash (nodes : List DigestBytes) : List DigestBytes :=
  (List.range (nodes.length / 2)).map (upWithHash H fun i ↦ nodes.getD i default)

/-- The root of the Merkle tree over a power-of-two number of digests (`merkle_nodes_from_leaves`; on
other lengths, which `commitCodewords` never passes, the crate panics). -/
def treeRootWithHash (nodes : List DigestBytes) : DigestBytes :=
  if nodes.length ≤ 1 then nodes.headD default else treeRootWithHash (treeLevelWithHash H nodes)
termination_by nodes.length
decreasing_by simp only [treeLevelWithHash, List.length_map, List.length_range]; omega

/-- The digest of cell `j` of a codeword (`hash_cells`). -/
def listCellDigestWithHash (row : List Symbol) (j : Nat) : DigestBytes :=
  H ((listCell row j).flatMap Symbol.toBytes)

/-- The blob root of a codeword: the Merkle root of its `128` cell digests, built level by level
(`blob_merkle_nodes`, `fill_levels`). -/
def listBlobRootWithHash (row : List Symbol) : DigestBytes :=
  treeRootWithHash H ((List.range cellsPerRow).map (listCellDigestWithHash H row))

/-- The digest of the zero cell (`root_of_padding_blob`'s leaves). -/
def paddingCellWithHash : DigestBytes := H ((List.replicate cellSymbols 0).flatMap Symbol.toBytes)

/-- The blob root of the zero codeword, which pads the tree over the blob roots
(`root_of_padding_blob`, `commit.rs`). -/
def paddingBlobRootWithHash : DigestBytes :=
  treeRootWithHash H (List.replicate cellsPerRow (paddingCellWithHash H))

/-- **The commitment to a matrix of codewords, as the crate computes it** (`BlobMatrix::commitment`):
the rows padded to `maxRows` with zero codewords, the tree over their blob roots, hashed with the
row count. -/
def commitCodewordsWithHash (rows : List (List Symbol)) : DigestBytes :=
  H (pairBytes (treeRootWithHash H (rows.map (listBlobRootWithHash H) ++
    List.replicate (maxRows - rows.length) (paddingBlobRootWithHash H))) (countBytes rows.length))

end Pure

/-- **The commitment to a matrix of codewords, as the crate computes it** (`BlobMatrix::commitment`,
`commit.rs`), over a permutation `π`: on codewords of `2^14` symbols it is the statement's
`commitCells π (cellsOfRows rows)` as bytes (`commitCodewords_eq_commitCells`,
`Common.LeanDa.Commitment`, and `commitCells_eq_withHash`). The blob roots in the crate's order,
each tree built level by level, as compiled code computes it fast. -/
def commitCodewords (π : KeccakState → KeccakState) (rows : List (List Symbol)) : DigestBytes :=
  commitCodewordsWithHash (hashOver π) rows

end LeanDa

end
