module

public import Spec.Schemes.LeanDa

/-!
# LeanDA with a hash of its own

The statement's LeanDA (`Spec/Schemes/LeanDa.lean`) hashes with SHAKE256-320 over the permutation it
is given (`LeanPcs.shake256_320With`), to leanPCS's digests. Benedikt Wagner's framework and its
proofs reason with the hash a parameter of its own, `H`, answering `40` bytes: this is LeanDA's
commitment in that form, the statement's definition with the hash a parameter and its digests as
bytes. `Common.LeanDa.WithHashBridge` proves the statement's definition equal to it with the hash
SHAKE256-320 over the permutation.

The framework is Benedikt Wagner's (https://github.com/b-wagn/fv-pq-da).
-/

@[expose] public section

namespace LeanDa

open LeanVM.Semantics (KeccakState)
open LeanPcs (Digest320)

/-! ## Digests as bytes -/

/-- A digest as the framework's hash answers it: `40` bytes. -/
abbrev RootBytes := Vector UInt8 40

/-- The `40` bytes of a digest (`LeanPcs.digestBytes`) as a vector. -/
def _root_.LeanPcs.Digest320.toRootBytes (digest : Digest320) : RootBytes :=
  ⟨(LeanPcs.digestBytes digest).toArray, by
    obtain ⟨⟨l⟩, hl⟩ := digest
    match l, hl with
    | [_, _, _, _, _], _ => rfl⟩

/-- SHAKE256-320 over `π`, its digest as `40` bytes. -/
def shakeRootBytes {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (bytes : List UInt8) : m RootBytes :=
  Digest320.toRootBytes <$> LeanPcs.shake256_320With π bytes

/-- The 80 bytes of a pair of digests (`hash_pair`, `fill_levels`). -/
def pairBytes (a b : RootBytes) : List UInt8 := a.toList ++ b.toList

/-! ## The commitment with a hash of its own -/

/-- SHAKE256-320 over `π` as bytes: the hash of the deployed algorithms over a permutation. -/
abbrev hashOver (π : KeccakState → KeccakState) (bytes : List UInt8) : RootBytes :=
  Id.run (shakeRootBytes π bytes)

/-- Cell `j` of a codeword given as a list of symbols. -/
def listCell (row : List Symbol) (j : Nat) : List Symbol :=
  (row.drop (j * cellSymbols)).take cellSymbols

section Pure

variable (H : List UInt8 → RootBytes)

/-- The digest of a cell (`blob_merkle_nodes`, `verify_cell`). -/
def cellDigestWithHash (x : Cell) : RootBytes := H (cellBytes x)

/-- One level up a Merkle tree: node `i` hashes nodes `2i` and `2i + 1`. -/
def upWithHash (f : Nat → RootBytes) (i : Nat) : RootBytes :=
  H (pairBytes (f (2 * i)) (f (2 * i + 1)))

/-- The root of the Merkle tree over the leaves `f 0 … f (2^d - 1)` (`merkle_nodes_from_leaves`). -/
def merkleRootWithHash : Nat → (Nat → RootBytes) → RootBytes
  | 0, f => f 0
  | d + 1, f => merkleRootWithHash d (upWithHash H f)

/-- The leaves of padded row `i`'s tree: its `128` cell digests (`blob_merkle_nodes`). -/
def cellLeavesWithHash {r : Nat} (c : Fin (r * 128) → Cell) (i j : Nat) : RootBytes :=
  cellDigestWithHash H (paddedCell c i j)

/-- The blob root of padded row `i`: the Merkle root of its cell digests (`blob_merkle_nodes`). -/
def blobRootWithHash {r : Nat} (c : Fin (r * 128) → Cell) (i : Nat) : RootBytes :=
  merkleRootWithHash H 7 (cellLeavesWithHash H c i)

/-- **The commitment to a matrix** (`BlobMatrix::commitment`): the Merkle root of the padded rows'
blob roots, hashed with the row count. -/
def commitCellsWithHash {r : Nat} (c : Fin (r * 128) → Cell) : RootBytes :=
  H ((merkleRootWithHash H logMaxRows (blobRootWithHash H c)).toList ++ countBytes r)

/-- One level of a Merkle tree: the digests of neighbouring pairs (`merkle_nodes_from_leaves`). -/
def treeLevelWithHash (nodes : List RootBytes) : List RootBytes :=
  (List.range (nodes.length / 2)).map (upWithHash H fun i ↦ nodes.getD i default)

/-- The root of the Merkle tree over a power-of-two number of digests (`merkle_nodes_from_leaves`; on
other lengths, which `commitCodewords` never passes, the crate panics). -/
def treeRootWithHash (nodes : List RootBytes) : RootBytes :=
  if nodes.length ≤ 1 then nodes.headD default else treeRootWithHash (treeLevelWithHash H nodes)
termination_by nodes.length
decreasing_by simp only [treeLevelWithHash, List.length_map, List.length_range]; omega

/-- The digest of cell `j` of a codeword (`blob_merkle_nodes`). -/
def listCellDigestWithHash (row : List Symbol) (j : Nat) : RootBytes :=
  H ((listCell row j).flatMap Symbol.toBytes)

/-- The blob root of a codeword: the Merkle root of its `128` cell digests, built level by level
(`blob_merkle_nodes`, `fill_levels`). -/
def listBlobRootWithHash (row : List Symbol) : RootBytes :=
  treeRootWithHash H ((List.range cellsPerRow).map (listCellDigestWithHash H row))

/-- The digest of the zero cell (`root_of_padding_blob`'s leaves). -/
def paddingCellWithHash : RootBytes := H ((List.replicate cellSymbols 0).flatMap Symbol.toBytes)

/-- The blob root of the zero codeword, which pads the tree over the blob roots
(`root_of_padding_blob`, `commit.rs`). -/
def paddingBlobRootWithHash : RootBytes :=
  treeRootWithHash H (List.replicate cellsPerRow (paddingCellWithHash H))

/-- **The commitment to a matrix of codewords, as the crate computes it** (`BlobMatrix::commitment`):
the rows padded to `maxRows` with zero codewords, the tree over their blob roots, hashed with the
row count. -/
def commitCodewordsWithHash (rows : List (List Symbol)) : RootBytes :=
  H ((treeRootWithHash H (rows.map (listBlobRootWithHash H) ++
    List.replicate (maxRows - rows.length) (paddingBlobRootWithHash H))).toList ++ countBytes rows.length)

end Pure

/-- **The commitment to a matrix of codewords, as the crate computes it** (`BlobMatrix::commitment`,
`commit.rs`), over a permutation `π`: on codewords of `2^14` symbols it is the statement's
`commitCells π (cellsOfRows rows)` as bytes (`commitCodewords_eq_commitCells`,
`Common.LeanDa.Commitment`, and `commitCells_eq_withHash`). The blob roots in the crate's order,
each tree built level by level, as compiled code computes it fast. -/
def commitCodewords (π : KeccakState → KeccakState) (rows : List (List Symbol)) : RootBytes :=
  commitCodewordsWithHash (hashOver π) rows

end LeanDa

end
