module

public import Spec.Schemes.HashSignatures

/-!
# leanSPHINCS: verification

The scheme specified in the repository `ethereum/lean-sphincs`: SLH-DSA (FIPS 205) with
Keccak-256, WOTS+C as its one-time signature, and a hypertree of three layers of different heights.
What it shares with leanXMSS is `Spec/Schemes/HashSignatures.lean`'s (namespace `HashSig`).

* A public key is `P ‖ root`, 36 bytes; a message 36 bytes; a signature 5646 bytes: the randomizer
  `R`, then per FORS tree its leaf's secret and path, then per layer from the bottom up the WOTS+C
  counter, the 36 chain values and the path (`Signature`).
* Every hash of a chain, a tree or FORS is `Th(P, A, x)`, `A` naming its layer, tree and key.
* The digest is Keccak-256 of `R ‖ P ‖ root ‖ M'`, 132 bytes, `M'` FIPS 205's pure framing of the
  message under a fixed 40-byte context (`messageDigest`). Its first 20 bytes are the 16 FORS leaf
  indices, then a 28-bit index names one WOTS+C key on every layer (`position`).
* The FORS signature reaches a FORS key (`forsKey`), which the bottom layer's key signs; each
  layer's key signs the root of the layer below, its digits Keccak-256 of the signed value under
  the signature's counter, a codeword when they sum to 340 (`layerRoot`). The verifier accepts
  exactly when the top layer's root is the public key's.
-/

@[expose] public section

namespace Sphincs

open HashSig

/-! ## Parameters -/

/-- The heights of the three layers' trees, the bottom layer first: 28 in all. -/
def layerHeights : List Nat := [5, 5, 18]
/-- `k`, the FORS trees. -/
def forsTreeCount : Nat := 16
/-- `a`, the height of a FORS tree. -/
def forsTreeHeight : Nat := 10
/-- `v`, the chains of a WOTS+C key. -/
def chainCount : Nat := 36
/-- `w`, the positions of a chain: a digit has 4 bits. -/
def chainLength : Nat := 16
/-- `T`, the digit sum of a codeword. -/
def targetSum : Nat := 340

/-- The context of a message, the 40 ASCII bytes of `leanSPHINCS:n18:h5.5.18:k16a10w16v36T340`:
the parameter set. -/
def contextString : Bytes :=
  [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43,
    0x53, 0x3a, 0x6e, 0x31, 0x38, 0x3a, 0x68, 0x35, 0x2e, 0x35,
    0x2e, 0x31, 0x38, 0x3a, 0x6b, 0x31, 0x36, 0x61, 0x31, 0x30,
    0x77, 0x31, 0x36, 0x76, 0x33, 0x36, 0x54, 0x33, 0x34, 0x30]

/-! ## Keys and signatures -/

/-- **A public key**: `P ‖ root`, 36 bytes. -/
structure PublicKey where
  bytes : Vector UInt8 36
deriving DecidableEq

/-- The public parameter `P` (FIPS 205's `PK.seed`), the public key's first `n` bytes. -/
def PublicKey.seed (publicKey : PublicKey) : Bytes := publicKey.bytes.toList.take valueBytes

/-- The root of the top tree (`PK.root`), the public key's last `n` bytes. -/
def PublicKey.root (publicKey : PublicKey) : Bytes := publicKey.bytes.toList.drop valueBytes

/-- The bytes of a FORS tree's opening: its leaf's secret, then its path, `(a + 1) n`. -/
def forsOpeningBytes : Nat := (forsTreeHeight + 1) * valueBytes

/-- The bytes of layer `layer`'s signature: the counter, the `v` chain values, then the path,
`4 + v n + h_l n`. -/
def layerBytes (layer : Nat) : Nat :=
  4 + chainCount * valueBytes + layerHeights.getD layer 0 * valueBytes

/-- The bytes of a signature: `n + k (a + 1) n + Σ_l (4 + v n + h_l n) = 5646`. -/
def signatureByteCount : Nat :=
  valueBytes + forsTreeCount * forsOpeningBytes +
    ((List.range layerHeights.length).map layerBytes).sum

/-- **A signature**: `R`, the FORS openings tree by tree, then the layers' signatures from the
bottom up, `signatureByteCount` bytes. -/
structure Signature where
  bytes : Vector UInt8 signatureByteCount
deriving DecidableEq

/-- The randomizer `R`, the signature's first `n` bytes. -/
def Signature.randomizer (signature : Signature) : Bytes := signature.bytes.toList.take valueBytes

/-- The `k` FORS openings, tree by tree. -/
def Signature.forsOpenings (signature : Signature) : List Bytes :=
  chunks forsTreeCount forsOpeningBytes (signature.bytes.toList.drop valueBytes)

/-- Layer `layer`'s signature: `BE_32(c)`, the chain values, then the path from the leaf up. -/
def Signature.layer (signature : Signature) (layer : Nat) : Bytes :=
  let start := valueBytes + forsTreeCount * forsOpeningBytes +
    ((List.range layer).map layerBytes).sum
  ((signature.bytes.toList.drop start).take (layerBytes layer))

/-! ## The digest and the hypertree's keys -/

/-- **`R ‖ P ‖ root ‖ M'`**, the 132 bytes the digest hashes, `M' = frame(ctx) ‖ M`. -/
def messageDigestInput (R P root : Bytes) (message : Message) : Bytes :=
  R ++ P ++ root ++ frame contextString ++ message.bytes.toList

/-- The index (28 bits) and the `k` FORS leaf indices of the digest, as FIPS 205's Algorithm 19
splits it: its first 20 bytes are the leaf indices, `a` bits each, the most significant first; the
tree's 23 bits are bytes 20 to 22, big-endian, and the leaf's 5 bits byte 23. -/
def messageDigest (R P root : Bytes) (message : Message) : Nat × List Nat :=
  let d := keccak (messageDigestInput R P root message)
  (ofBigEndian ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5,
    base2b d forsTreeHeight forsTreeCount)

/-- `(tree, leaf)` of the WOTS+C key that the index names on a layer: the index's bits above the
layers below, split at the layer's height. -/
def position (index layer : Nat) : Nat × Nat :=
  let e := index / 2 ^ (layerHeights.take layer).sum
  (e / 2 ^ layerHeights.getD layer 0, e % 2 ^ layerHeights.getD layer 0)

/-! ## FORS: `k` trees of height `a` under the bottom key `(tree, leaf)` -/

/-- Node `i` at height `z` of FORS tree `c`, height `0` its leaves:
`Th(P, A(0, tree, 3, leaf, z, 2^(a - z) c + i), x)` (type `3`, FIPS 205's `FORS_TREE`). -/
def forsNode (P : Bytes) (tree leaf c z i : Nat) (x : Bytes) : Bytes :=
  th P (address 0 tree 3 leaf z (c * 2 ^ (forsTreeHeight - z) + i)) x

/-- The FORS key the openings reach at the leaf indices: tree `c`'s secret hashed into its leaf
`s_c` and climbed with its path, then the hash of the roots, `Th(P, A(0, tree, 4, leaf), roots)`
(type `4`, FIPS 205's `FORS_ROOTS`). -/
def forsKey (P : Bytes) (tree leaf : Nat) (indices : List Nat) (openings : List Bytes) : Bytes :=
  let roots := (indices.zip openings).zipIdx.map fun ((s, opening), c) ↦
    climb (forsNode P tree leaf c) (forsNode P tree leaf c 0 s (opening.take valueBytes)) s
      (chunks forsTreeHeight valueBytes (opening.drop valueBytes))
  th P (address 0 tree 4 leaf) roots.flatten

/-! ## The layers -/

/-- The `v` digits of what the key `(layer, tree, leaf)` signs, `M`, under the counter: Keccak-256
of `P ‖ A(layer, tree, 7, leaf) ‖ M ‖ counter` read as 4-bit digits (type `7`, the encoding's). -/
def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : List Nat :=
  base2b (keccak (P ++ address layer tree 7 leaf ++ M ++ counter)) 4 chainCount

/-- The root of layer `layer`'s tree that its signature `sig` reaches from what it signs, `M`, or
nothing if the digits under its counter are not a codeword: the leaf of the key the index names
(`wotsLeaf`), climbed with the path. -/
def layerRoot (P : Bytes) (index layer : Nat) (M sig : Bytes) : Option Bytes :=
  let (tree, leaf) := position index layer
  let x := digits P layer tree leaf M (sig.take 4)
  if x.sum ≠ targetSum then none
  else some (climb (treeNode P layer tree)
    (wotsLeaf P layer tree leaf chainLength x (chunks chainCount valueBytes (sig.drop 4))) leaf
    (chunks (layerHeights.getD layer 0) valueBytes (sig.drop (4 + chainCount * valueBytes))))

/-! ## Verification -/

/-- **`Ver(pk, M, σ)`**: the digest's index and FORS leaf indices, the FORS key under the bottom
key, then each layer from the bottom up signing the value below; accept exactly when the top
layer's root is the public key's. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  let P := publicKey.seed
  let (index, indices) := messageDigest signature.randomizer P publicKey.root message
  let (tree, leaf) := position index 0
  let signed := forsKey P tree leaf indices signature.forsOpenings
  (List.range layerHeights.length).foldlM
    (fun M layer ↦ layerRoot P index layer M (signature.layer layer)) signed == some publicKey.root

end Sphincs
