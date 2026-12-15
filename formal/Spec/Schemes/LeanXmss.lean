module

public import Spec.Schemes.HashSignatures

/-!
# leanXMSS: verification

The scheme specified in the repository `ethereum/lean-xmss`: one Merkle tree of height 32 over
`2^32` WOTS+C one-time keys, hashed as FIPS 205 hashes SLH-DSA's trees, with Keccak-256. A leaf
index `e < 2^32` names one-time key `e`, the tree's leaf `e`. What it shares with leanSPHINCS is
`Spec/Schemes/HashSignatures.lean`'s (namespace `HashSig`).

* A public key is `root ‖ P`, 40 bytes; a message 40 bytes; a signature
  `LE_32(e) ‖ R ‖ y_0 ‖ ... ‖ y_79 ‖ π_0 ‖ ... ‖ π_31`, 2264 bytes: the leaf index, then the
  randomizer, the chain values and the path from the leaf up, 20 bytes each. The leaf index is
  leanVM's prefix to the specification's 2260-byte signature, which takes it as an argument.
* Every hash of a chain or the tree is `Th(P, A, x)` at layer and tree `0`, the key pair `e`.
* The digest of key `e` is Keccak-256 of `R ‖ P ‖ root ‖ M' ‖ BE_32(e)`, 124 bytes, `M'` FIPS 205's
  pure framing of the message under a fixed 18-byte context. Its first 20 bytes are 80 digits of 2
  bits, most significant first, and a codeword when they sum to 160.
* The verifier rejects unless the digest is a codeword, walks chain `i` from position `x_i` to its
  end `3`, hashes the ends into the leaf, folds the leaf with the path, and accepts exactly when it
  reaches the root.
-/

@[expose] public section

namespace LeanXmss

open HashSig

/-! ## Parameters -/

/-- `v`, the chains of a one-time key. -/
def chainCount : Nat := 80
/-- `w`, a chain's positions: a digit has 2 bits. -/
def chainLength : Nat := 4
/-- `T`, a codeword's digit sum. -/
def targetSum : Nat := 160
/-- `h`, the height of the tree. -/
def logLifetime : Nat := 32

/-- The signed context `ctx`: the 18 ASCII bytes `leanXMSS:h32w4T160`. -/
def context : Bytes :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x68, 0x33, 0x32, 0x77, 0x34, 0x54, 0x31,
    0x36, 0x30]

/-! ## Keys and signatures -/

/-- **A public key**: `root ‖ P`, 40 bytes. -/
structure PublicKey where
  bytes : Vector UInt8 40
deriving DecidableEq

/-- The root of the tree, the public key's first `n` bytes. -/
def PublicKey.root (publicKey : PublicKey) : Bytes := publicKey.bytes.toList.take valueBytes

/-- The public parameter `P`, the public key's last `n` bytes. -/
def PublicKey.parameter (publicKey : PublicKey) : Bytes := publicKey.bytes.toList.drop valueBytes

/-- A signature's bytes, `4 + n (1 + v + h) = 2264`. -/
def signatureByteCount : Nat := 4 + valueBytes * (1 + chainCount + logLifetime)

/-- **A signature**: `LE_32(e) ‖ R ‖ y_0 ‖ ... ‖ y_{v-1} ‖ π_0 ‖ ... ‖ π_{h-1}`,
`signatureByteCount` bytes. -/
structure Signature where
  bytes : Vector UInt8 signatureByteCount
deriving DecidableEq

/-- The leaf index `e`, the signature's first 4 bytes read little-endian. -/
def Signature.leafIndex (signature : Signature) : Nat :=
  ofBigEndian (signature.bytes.toList.take 4).reverse

/-- The randomizer `R`, the `n` bytes after the leaf index. -/
def Signature.randomizer (signature : Signature) : Bytes :=
  (signature.bytes.toList.drop 4).take valueBytes

/-- The chain values `y_0, ..., y_{v-1}`, chain `i` opened at its digit. -/
def Signature.chainValues (signature : Signature) : List Bytes :=
  chunks chainCount valueBytes (signature.bytes.toList.drop (4 + valueBytes))

/-- The path `π_0, ..., π_{h-1}`: the siblings from the leaf up. -/
def Signature.path (signature : Signature) : List Bytes :=
  chunks logLifetime valueBytes (signature.bytes.toList.drop (4 + valueBytes * (1 + chainCount)))

/-! ## Verification -/

/-- The message digest's input for key `e`, `R ‖ P ‖ root ‖ M' ‖ BE_32(e)`, 124 bytes, with
`M' = frame(ctx) ‖ M`. -/
def digestInput (R P root : Bytes) (message : Message) (e : Nat) : Bytes :=
  R ++ P ++ root ++ frame context ++ message.bytes.toList ++ bigEndian 4 e

/-- **`Ver(pk, M, σ)`**: the digits `x` of the digest of key `e` must sum to `T`; then the leaf of
key `e` that the chain values reach under `x`, folded with the path, must be the root. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  let (P, root, e) := (publicKey.parameter, publicKey.root, signature.leafIndex)
  let x := base2b (keccak (digestInput signature.randomizer P root message e)) 2 chainCount
  if x.sum ≠ targetSum then false
  else climb (treeNode P 0 0) (wotsLeaf P 0 0 e chainLength x signature.chainValues) e
    signature.path == root

end LeanXmss
