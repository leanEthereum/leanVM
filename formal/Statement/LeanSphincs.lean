module

public import Statement.HashSignatures

/-!
# leanSPHINCS

The verifier of leanSPHINCS: SLH-DSA (FIPS 205) on Keccak-256, with WOTS+C as its one-time
signature, a hypertree of layers of different heights, and a key that keeps a part of its top tree.
Every value is a byte string (`HashInput`) and every hash is Keccak-256 (`keccak`) over a
permutation `π` of the Keccak state, in any monad. Key generation and signing are
`lean_sphincs/LeanSphincs/Signer.lean`'s, read by no theorem.

* `n = 20`: every hash value (`P`, a node, a chain value, a secret, `R`) has 20 bytes. The tweakable
  hash `Th(P, ADRS, x)` is the first 20 bytes of Keccak-256 of `P ‖ ADRS ‖ x` (`tweakableHash`),
  `ADRS` FIPS 205's 22-byte compressed address (`address`) and `x` the 20-byte values concatenated.
* The hypertree has 3 layers, of heights 5, 5 and 20 from the bottom (`layerHeights`): an index has
  30 bits, and names one WOTS+C key on every layer (`position`). FORS has 17 trees of height 10.
  WOTS+C has 40 chains of 16 positions, a codeword's 4-bit digits summing to 375, and a 4-byte
  counter.
* The public key is `P ‖ root`, 40 bytes (`PublicKey`).
* A message `m` has 40 bytes and is framed as pure SLH-DSA frames it under the 18-byte context
  `leanSPHINCS:160-v1` (`messageFrame`). The digest of `m` under the randomizer `R` is one
  Keccak-256 call on `R ‖ P ‖ root ‖ M'`, 120 bytes (`messageDigest`): its first 170 bits are the 17
  FORS leaf indices, then a 30-bit index: the low 25 bits of the big-endian integer of bytes 22 to
  25, then the low 5 bits of byte 26.
* A signature, 6772 bytes (`signatureByteCount`), is `R`, then per FORS tree its leaf's secret and
  path, then per layer from the bottom up the WOTS+C counter, the 40 chain values and the path.
-/

@[expose] public section

namespace Sphincs

open HashSig (HashInput Message bigEndian address)
open LeanVM.Semantics (KeccakState)

/-! ### Parameters -/

/-- `n`, the bytes of a hash value. -/
def valueBytes : Nat := 20
/-- The heights of the three layers' trees, the bottom layer first: 30 in all. -/
def layerHeights : List Nat := [5, 5, 20]
/-- `k`, the FORS trees. -/
def forsTreeCount : Nat := 17
/-- `a`, the height of a FORS tree. -/
def forsTreeHeight : Nat := 10
/-- `v`, the chains of a WOTS+C key. -/
def chainCount : Nat := 40
/-- `w`, the positions of a chain: a digit has 4 bits. -/
def chainLength : Nat := 16
/-- `T`, the digit sum of a codeword. -/
def targetSum : Nat := 375
/-- The bytes of a signature: `n + k (a + 1) n + Σ_l (4 + v n + h_l n) = 6772`. -/
def signatureByteCount : Nat :=
  valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes +
    (layerHeights.map fun h ↦ 4 + chainCount * valueBytes + h * valueBytes).sum
/-- The context of a message, the 18 ASCII bytes of `leanSPHINCS:160-v1`: the parameter set. -/
def contextString : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43,
    0x53, 0x3a, 0x31, 0x36, 0x30, 0x2d, 0x76, 0x31]

/-- FIPS 205's pure framing of a message under the context: `0x00 ‖ len(ctx) ‖ ctx`, the bytes
before the message in `M'`. -/
def messageFrame : HashInput := [0x00, contextString.length.toUInt8] ++ contextString

/-! ### Address types: `0` to `6` are FIPS 205's -/

namespace AddressType

/-- `WOTS_HASH`: a step of a chain. -/
def chain : Nat := 0
/-- `WOTS_PK`: a WOTS+C key's leaf, the hash of its chain ends. -/
def wotsPublicKey : Nat := 1
/-- `TREE`: a node of a tree of the hypertree. -/
def tree : Nat := 2
/-- `FORS_TREE`: a leaf or a node of a FORS tree. -/
def forsTree : Nat := 3
/-- `FORS_ROOTS`: the FORS key, the hash of the roots. -/
def forsRoots : Nat := 4
/-- A WOTS+C encoding. -/
def encoding : Nat := 7

end AddressType

/-! ### Bytes -/

/-- The number of a byte string, big-endian (FIPS 205's `toInt`). -/
def toNat (x : HashInput) : Nat := x.foldl (fun value byte ↦ 256 * value + byte.toNat) 0

/-- `x` cut into chunks of `size > 0` bytes, the last one shorter if `size` does not divide its
length: chunk `i` is bytes `size i` to `size i + size - 1`. -/
def chunks (x : HashInput) (size : Nat) : List HashInput :=
  (List.range ((x.length + size - 1) / size)).map fun i ↦ (x.drop (size * i)).take size

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **Keccak-256** over `π`: the 32 bytes of the digest. -/
def keccak (data : HashInput) : m HashInput :=
  LeanVM.Protocol.KeccakHash.digestBytes <$> LeanVM.Protocol.KeccakHash.keccak256With π data

/-- `Th(P, ADRS, x)`: the first `n` bytes of Keccak-256 of `P ‖ ADRS ‖ x`. -/
def tweakableHash (P address x : HashInput) : m HashInput :=
  (·.take valueBytes) <$> keccak π (P ++ address ++ x)

/-- The root a leaf's value and its path reach: the sibling at height `z` first, the node at height
`z + 1` hashing its children in index order. -/
def climb (node : Nat → Nat → HashInput → m HashInput) (value : HashInput) (index : Nat)
    (path : List HashInput) : m HashInput :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-- Node `i` at height `z` of tree `tree` of layer `layer`. -/
def treeNode (P : HashInput) (layer tree : Nat) : Nat → Nat → HashInput → m HashInput :=
  fun z i x ↦ tweakableHash π P (address layer tree AddressType.tree 0 z i) x

/-! #### WOTS+C: a key of `v` chains, at `(layer, tree, leaf)` -/

/-- Chain `i` of the key from position `start` to `stop`: the step leaving position `j` hashes at
the address carrying the chain `i` and the position `j`. -/
def chain (P : HashInput) (layer tree leaf i : Nat) (value : HashInput) (start stop : Nat) :
    m HashInput :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ tweakableHash π P (address layer tree AddressType.chain leaf i j) value) value

/-- The `v` digits of what the key signs under a counter, 4 bits each, the most significant first,
of Keccak-256 of `P ‖ ADRS ‖ M ‖ counter`. -/
def digits (P : HashInput) (layer tree leaf : Nat) (M counter : HashInput) : m (List Nat) := do
  let h ← toNat <$> keccak π (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter)
  pure ((List.range chainCount).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16)

/-- The leaf a WOTS+C signature of `M` reaches, or nothing if its counter does not encode `M`. -/
def wotsPublicKeyFromSignature (P : HashInput) (layer tree leaf : Nat) (M sig : HashInput) :
    m (Option HashInput) := do
  let x ← digits π P layer tree leaf M (sig.take 4)
  if x.sum ≠ targetSum then pure none else do
    let ends ← (chunks (sig.drop 4) valueBytes).zipIdx.mapM fun (value, i) ↦
      chain π P layer tree leaf i value (x.getD i 0) (chainLength - 1)
    some <$> tweakableHash π P (address layer tree AddressType.wotsPublicKey leaf) ends.flatten

/-! #### FORS: `k` trees of `2^a` secrets under the leaf `(tree, leaf)` of the bottom layer -/

/-- Node `i` at height `z` of FORS tree `c`, height `0` its leaves: the height in `word2`, the
node's index among the instance's nodes of its height, `2^(a - z) c + i`, in `word3`. -/
def forsNode (P : HashInput) (tree leaf c : Nat) : Nat → Nat → HashInput → m HashInput :=
  fun z i x ↦ tweakableHash π P
    (address 0 tree AddressType.forsTree leaf z (c * 2 ^ (forsTreeHeight - z) + i)) x

/-- The FORS key a FORS signature reaches at the leaf indices. -/
def forsPublicKeyFromSignature (P : HashInput) (tree leaf : Nat) (indices : List Nat)
    (sig : HashInput) : m HashInput := do
  let roots ← (indices.zip (chunks sig ((forsTreeHeight + 1) * valueBytes))).zipIdx.mapM
    fun ((s, opening), c) ↦ do
      let node := forsNode π P tree leaf c
      let leafHash ← node 0 s (opening.take valueBytes)
      climb node leafHash s (chunks (opening.drop valueBytes) valueBytes)
  tweakableHash π P (address 0 tree AddressType.forsRoots leaf) roots.flatten

/-! #### The message digest: FIPS 205's `H_msg`, one call -/

/-- **`R ‖ P ‖ root ‖ M'`**, the 120 bytes the digest hashes, `M'` the framed message. -/
def messageDigestInput (R P root message : HashInput) : HashInput :=
  R ++ P ++ root ++ messageFrame ++ message

/-- The index of the bottom leaf (30 bits: the tree's 25, then the leaf's 5) and the `k` FORS leaf
indices of the digest of `message`: its first 22 bytes hold the indices, `a` bits each, the most
significant first, their last 6 bits unused; then bytes 22 to 25 and byte 26 give the tree and the
leaf, big-endian, as FIPS 205's Algorithm 19 reads them. -/
def messageDigest (R P root message : HashInput) : m (Nat × List Nat) := do
  let d ← keccak π (messageDigestInput R P root message)
  let bits := toNat (d.take 22)
  let index := toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5
  pure (index, (List.range forsTreeCount).map fun c ↦
    bits / 2 ^ (176 - forsTreeHeight * (c + 1)) % 2 ^ forsTreeHeight)

end Algorithms

/-- `(tree, leaf)` of the WOTS+C key that index `index` names at a layer: the index's bits above
the layers below, split at the layer's height. -/
def position (index layer : Nat) : Nat × Nat :=
  let e := index / 2 ^ (layerHeights.take layer).sum
  (e / 2 ^ layerHeights.getD layer 0, e % 2 ^ layerHeights.getD layer 0)

/-! ### Keys and signatures -/

/-- **The public key**: `P ‖ root`, 40 bytes. -/
structure PublicKey where
  bytes : Vector UInt8 40
deriving DecidableEq

/-- The public key whose bytes are `bytes`, zeros past their end. -/
def PublicKey.ofBytes (bytes : HashInput) : PublicKey :=
  ⟨Vector.ofFn fun i ↦ bytes.getD i 0⟩

/-- **A signature**: `signatureByteCount` bytes. -/
structure Signature where
  bytes : Vector UInt8 signatureByteCount
deriving DecidableEq

/-- The signature whose bytes are `bytes`, zeros past their end. -/
def Signature.ofBytes (bytes : HashInput) : Signature :=
  ⟨Vector.ofFn fun i ↦ bytes.getD i 0⟩

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-! ### Verification -/

/-- One layer of the verifier: the root that the layer's signature `sig` reaches from `M`. -/
def verifyLayer (P : HashInput) (index layer : Nat) (M sig : HashInput) : m (Option HashInput) := do
  let (tree, leaf) := position index layer
  let some pk ← wotsPublicKeyFromSignature π P layer tree leaf M
      (sig.take (4 + chainCount * valueBytes))
    | pure none
  some <$> climb (treeNode π P layer tree) pk leaf
    (chunks (sig.drop (4 + chainCount * valueBytes)) valueBytes)

/-- Verification on bytes: the lengths, the digest, the FORS key, then the layers from the bottom
up, and the top layer's root compared with the public key's. -/
def verifyBytes (pk message sig : HashInput) : m Bool := do
  if pk.length ≠ 2 * valueBytes ∨ message.length ≠ 40 ∨ sig.length ≠ signatureByteCount then
    pure false
  else do
    let P := pk.take valueBytes
    let root := pk.drop valueBytes
    let lower := 4 + chainCount * valueBytes + 5 * valueBytes
    let (index, indices) ← messageDigest π (sig.take valueBytes) P root message
    let (tree, leaf) := position index 0
    let M ← forsPublicKeyFromSignature π P tree leaf indices
      ((sig.drop valueBytes).take (forsTreeCount * (forsTreeHeight + 1) * valueBytes))
    let s0 := sig.drop (valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes)
    let some M ← verifyLayer π P index 0 M (s0.take lower) | pure false
    let s1 := s0.drop lower
    let some M ← verifyLayer π P index 1 M (s1.take lower) | pure false
    let s2 := s1.drop lower
    let some M ← verifyLayer π P index 2 M s2 | pure false
    pure (M == root)

/-- **`Ver(pk, m, σ)`**: `verifyBytes` on the bytes of the key, the message and the signature. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool :=
  verifyBytes π publicKey.bytes.toList message.bytes.toList signature.bytes.toList

end Algorithms

/-- **leanSPHINCS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (verify (m := Id) LeanVM.Semantics.keccakF1600 publicKey message signature)

end Sphincs

end
