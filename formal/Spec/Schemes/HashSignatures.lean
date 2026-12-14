module

public import Spec.Keccak

/-!
# Hash-based signatures: what leanXMSS and leanSPHINCS share

Both schemes' verifiers (`Spec/Schemes/LeanXmss.lean`, `Spec/Schemes/LeanSphincs.lean`) work on byte strings
(`Bytes`), leanSPHINCS's in FIPS 205's layout, with Keccak-256 (`keccak`) as their hash and WOTS+C
as their one-time signature (the repositories `ethereum/lean-xmss` and `ethereum/lean-sphincs`).
What they share: the 36-byte message (`Message`), big-endian numbers (`bigEndian`, `ofBigEndian`)
and digits (`base2b`), a signature's values (`chunks`), FIPS 205's compressed address (`address`)
and pure framing (`frame`), the tweakable hash on `n = 18` bytes (`th`), a WOTS+C key's chains
(`chain`) and the leaf a signature's chain values reach (`wotsLeaf`), and a Merkle path's fold
(`climb`, `treeNode`). -/

@[expose] public section

namespace HashSig

open LeanVM.Protocol.KeccakHash (keccak256 digestBytes)

/-- A byte string. -/
abbrev Bytes := List UInt8

/-- **A message**: its 36 bytes. -/
structure Message where
  bytes : Vector UInt8 36
deriving DecidableEq

/-- `n`, the bytes of a hash value: a chain value, a node, the public parameter `P`, a
randomizer. -/
def valueBytes : Nat := 18

/-! ## Bytes -/

/-- `BE_r(x)`: `x` on `width = r / 8` bytes, big-endian (FIPS 205's `toByte`). -/
def bigEndian (width x : Nat) : Bytes :=
  (List.range width).reverse.map fun i ↦ (x / 256 ^ i).toUInt8

/-- `BE^{-1}(x)`: the number whose big-endian bytes are `x` (FIPS 205's `toInt`). -/
def ofBigEndian (x : Bytes) : Nat :=
  x.foldl (fun value byte ↦ 256 * value + byte.toNat) 0

/-- The first `count` digits of `b` bits of `x`, the most significant first (FIPS 205's
`base_2b`, for `b · count ≤ 8 |x|`). -/
def base2b (x : Bytes) (b count : Nat) : List Nat :=
  (List.range count).map fun i ↦ ofBigEndian x / 2 ^ (8 * x.length - b * (i + 1)) % 2 ^ b

/-- The `count` values of `size` bytes at the start of `x`: value `i` is bytes `size · i` to
`size · i + size - 1`. -/
def chunks (count size : Nat) (x : Bytes) : List Bytes :=
  (List.range count).map fun i ↦ (x.drop (size * i)).take size

/-! ## Hashes -/

/-- FIPS 205's compressed address `ADRSc`, 22 bytes: the layer (1 byte, counted from the bottom),
the tree (8), the type (1), then the key pair and two words (4 each), big-endian. -/
def address (layer tree type : Nat) (keyPair word2 word3 : Nat := 0) : Bytes :=
  bigEndian 1 layer ++ bigEndian 8 tree ++ bigEndian 1 type ++ bigEndian 4 keyPair ++
    bigEndian 4 word2 ++ bigEndian 4 word3

/-- FIPS 205's pure framing under the context `ctx`, the bytes of `M'` before the message:
`BE_8(0) ‖ BE_8(|ctx|) ‖ ctx`. -/
def frame (context : Bytes) : Bytes :=
  [0, context.length.toUInt8] ++ context

/-- **Keccak-256** (Ethereum's, `Spec/Keccak.lean`): its digest's 32 bytes. -/
def keccak (x : Bytes) : Bytes :=
  digestBytes (keccak256 x)

/-- **The tweakable hash** `Th(P, A, x)`: the first `n` bytes of Keccak-256 of `P ‖ A ‖ x`. -/
def th (P A x : Bytes) : Bytes :=
  (keccak (P ++ A ++ x)).take valueBytes

/-! ## WOTS+C and Merkle trees -/

/-- Chain `i` of the WOTS+C key `(layer, tree, leaf)` from position `start` to `stop`: the step
leaving position `j` is `Th(P, A(layer, tree, 0, leaf, i, j), ·)` (type `0`, FIPS 205's
`WOTS_HASH`). -/
def chain (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat) : Bytes :=
  (List.range' start (stop - start)).foldl
    (fun value j ↦ th P (address layer tree 0 leaf i j) value) value

/-- The leaf of the WOTS+C key `(layer, tree, leaf)` that a signature's chain values reach under
the digits `x`: chain `i` walked from position `x_i` to its end `w - 1`, then the hash of the ends,
`Th(P, A(layer, tree, 1, leaf), ends)` (type `1`, FIPS 205's `WOTS_PK`). -/
def wotsLeaf (P : Bytes) (layer tree leaf w : Nat) (x : List Nat) (values : List Bytes) : Bytes :=
  let ends := values.zipIdx.map fun (value, i) ↦
    chain P layer tree leaf i value (x.getD i 0) (w - 1)
  th P (address layer tree 1 leaf) ends.flatten

/-- The root a leaf's value and its path reach in a tree whose node `i` at height `z` hashes its
children `x` as `node z i x`: the sibling at height `z` first, the node at height `z + 1` hashing
the two in index order. -/
def climb (node : Nat → Nat → Bytes → Bytes) (value : Bytes) (index : Nat) (path : List Bytes) :
    Bytes :=
  path.zipIdx.foldl (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-- Node `i` at height `z` of tree `tree` of layer `layer`: `Th(P, A(layer, tree, 2, 0, z, i), x)`
(type `2`, FIPS 205's `TREE`). -/
def treeNode (P : Bytes) (layer tree z i : Nat) (x : Bytes) : Bytes :=
  th P (address layer tree 2 0 z i) x

end HashSig
