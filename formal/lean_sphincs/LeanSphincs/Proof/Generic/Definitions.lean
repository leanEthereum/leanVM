module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import Mathlib.Data.BitVec
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

@[expose] public section

/-!
# The proofs' form of the scheme

The scheme as the proofs use it: typed keys and signatures over a `Params`, the algorithms written
against two hash calls in any monad. The reviewed scheme is `Scheme/Spec.lean`, over the permutation
and on bytes; `Proof/Spec/` bridges the two.

The scheme over its two hashes, Keccak-256 and SHAKE256 read as an extendable-output function.
`Concrete` is the verifier; `Seeded` is key generation and signing from the seed `S`.

Notation: `n = hashBytes = 18`; `h = totalHeight`, the index bits, in `d = numLayers` layers numbered
from the top; `b`, the height of the kept subtree of the top layer; `r = subtreeHeight`, the index
bits of the kept instances (`idx < 2^r`); `k` FORS trees of height `a`; `v = 36` chains of length
`w = 16` (4 bits per digit) with digit sum `T = 340`.

* Tweakable hash: the first `n` bytes of `Keccak256(P ‖ ADRS ‖ payload)`.
* Address `ADRS`, 22 bytes, every field big-endian (FIPS 205's compressed address): layer counted
  from the bottom (1 byte) ‖ tree (8) ‖ type (1) ‖ key pair (4) ‖ `word2` (4) ‖ `word3` (4). Types:
  `WOTS_HASH = 0`, `WOTS_PK = 1`, `TREE = 2`, `FORS_TREE = 3`, `FORS_ROOTS = 4`, `WOTS_PRF = 5`,
  `FORS_PRF = 6`, `WOTS_ENC = 7`, `SURROGATE = 8`, `KEYS = 9`.
* Message frame: `M' = 0x00 ‖ 0x28 ‖ ctx ‖ m`, 78 bytes: the 40-byte context `messageContext` and
  the 36-byte message.
* Digest: the first `DIGEST_BYTES` bytes of `Keccak256(R ‖ P ‖ root ‖ M')` (132 bytes), in FIPS 205's
  order: the `k` leaf indices of `a` bits, most significant bit first, then the tree and the leaf of
  the bottom layer, big-endian.
* Randomizer: `R0` is the first `n` bytes of `Keccak256(SK.prf ‖ P ‖ M')` (128 bytes); the signer
  tries `R0, R0 + 1, …` until the index is a kept instance.
* Secrets: `SHAKE256(P ‖ ADRS ‖ S)` (72 bytes), one call per WOTS+C key (`n v` bytes: chain `c` starts
  at bytes `n c .. n c + n - 1`), one per FORS tree (`n 2^a` bytes), one for the surrogates of a pruned
  top layer. Key derivation: `SHAKE256(T ‖ ADRS ‖ S)` read to 50 bytes, `P` then the 32-byte `SK.prf`.
  The seed enters SHAKE256 only, and the verifier calls Keccak-256 only.
* Signature: `R`, then per FORS tree the secret and its `a` auth nodes, then per layer from the bottom
  up the counter (4 bytes), the `v` chain values and the path.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

/-! ## Parameters and types -/

def hashOutputBits : Nat := 256
def messageBits : Nat := 288
def counterBits : Nat := 32
/-- Randomizers tried per signature. -/
def digestAttemptLimit : Nat := 2 ^ 32
/-- Encoding counters tried per signature. -/
def encodingAttemptLimit : Nat := 2 ^ 32

/-- The shape of a key: `h = totalHeight` index bits in `d = numLayers` layers, every layer below the
top of height `lowerHeight`. Key generation keeps the instances `idx < 2^r`, `r = subtreeHeight`
(`r = h` keeps them all). The key signs at most `signatureLimit` messages. -/
class Params where
  totalHeight : Nat
  numLayers : Nat
  /-- `k`, the number of FORS trees. -/
  forsTrees : Nat
  /-- `a`, the height of a FORS tree. -/
  forsHeight : Nat
  /-- The height of every layer below the top one. -/
  lowerHeight : Nat
  subtreeHeight : Nat
  signatureLimit : Nat
  /-- `n`, the bytes of a hash value: the first 18 of the 32 bytes of a hash output. -/
  hashBytes : Nat
  /-- The bits of a WOTS+C digit, 4: a chain has `w = 16` positions. -/
  winternitzBits : Nat
  /-- `v`, the chains of a WOTS+C key: 36 digits of 4 bits, the 144 bits of a hash value. -/
  numChains : Nat
  /-- `T`, the digit sum of a WOTS+C codeword. -/
  targetSum : Nat
  /-- The hash size and the WOTS+C code. -/
  code : hashBytes = 18 ∧ winternitzBits = 4 ∧ numChains = 36 ∧ targetSum = 340
  numLayers_pos : 0 < numLayers
  lowerHeight_ge : 5 ≤ lowerHeight
  /-- The top layer is at least as tall as the others. -/
  lower_le : lowerHeight * numLayers ≤ totalHeight
  /-- The index has at most 34 bits. -/
  totalHeight_le : totalHeight ≤ 34
  /-- The top layer has at most 32 levels: a key pair fits its 32-bit address word. -/
  topHeight_le : totalHeight ≤ 32 + lowerHeight * (numLayers - 1)
  /-- The kept subtree lies in the top layer. -/
  below_le : lowerHeight * (numLayers - 1) ≤ subtreeHeight
  subtreeHeight_le : subtreeHeight ≤ totalHeight
  forsTrees_pos : 0 < forsTrees
  /-- `T_k` hashes no more bytes than a WOTS+C public key. -/
  forsTrees_le : forsTrees ≤ numChains
  /-- A tree has a level below its root. -/
  forsHeight_ge : 2 ≤ forsHeight
  /-- The FORS tree index `κ 2^a + j` fits `word3`. -/
  forsHeight_le : forsHeight ≤ 13
  /-- The `k` leaf indices fit 26 bytes, so the digest (`DIGEST_BYTES ≤ 32`) is one call. -/
  forsBits_le : forsTrees * forsHeight ≤ 208

export Params (totalHeight numLayers forsTrees forsHeight lowerHeight subtreeHeight signatureLimit
  hashBytes winternitzBits numChains targetSum)

/-- The keys of the library: `H` index bits in `lay` layers, the layers below the top of height
`low`; key generation keeps the first subtree of height `b` of the top layer; FORS with `k` trees of
height `a`; at most `N` signatures. The two profiles use `H = 28`, `lay = 3`, `low = 5`,
`k = 16`, `a = 10`, with `b = 10` (standard users) or `b = 18` (automated users). -/
abbrev Params.hyper18 (H lay low b k a N : Nat) (hlay : 0 < lay := by decide)
    (hlow : 5 ≤ low := by decide) (hle : low * lay ≤ H := by decide) (hH : H ≤ 34 := by decide)
    (htop : H ≤ 32 + low * (lay - 1) := by decide)
    (hb : low * (lay - 1) + b ≤ H := by decide) (hk : 0 < k := by decide) (hk' : k ≤ 32 := by decide)
    (ha : 2 ≤ a := by decide) (ha' : a ≤ 13 := by decide) (hka : k * a ≤ 208 := by decide) :
    Params where
  totalHeight := H
  numLayers := lay
  forsTrees := k
  forsHeight := a
  lowerHeight := low
  subtreeHeight := low * (lay - 1) + b
  signatureLimit := N
  hashBytes := 18
  winternitzBits := 4
  numChains := 36
  targetSum := 340
  code := ⟨rfl, rfl, rfl, rfl⟩
  numLayers_pos := hlay
  lowerHeight_ge := hlow
  lower_le := hle
  totalHeight_le := hH
  topHeight_le := htop
  below_le := Nat.le_add_right _ _
  subtreeHeight_le := hb
  forsTrees_pos := hk
  forsTrees_le := Nat.le_trans hk' (by decide)
  forsHeight_ge := ha
  forsHeight_le := ha'
  forsBits_le := hka

variable [Params]

/-- `8 n = 144`, the bits of a hash value. -/
def digestBits : Nat := 8 * hashBytes

/-- The public parameter `P` has the size of a hash value. -/
def publicParameterBits : Nat := digestBits

/-- The bytes of the longest read of a SHAKE256 call, `n · max(v, 2^a)`: 18,432. -/
def shakeBytes : Nat := hashBytes * max numChains (2 ^ forsHeight)

/-- The bits of an answer of the SHAKE256 oracle. -/
def shakeOutputBits : Nat := 8 * shakeBytes

/-- `w`, the positions of a WOTS+C chain: 16. -/
def chainLength : Nat := 2 ^ winternitzBits

/-- The height of the top layer, the tallest: `h - lowerHeight (d - 1)`. -/
def maxLayerHeight : Nat := totalHeight - lowerHeight * (numLayers - 1)

abbrev MasterSeed := BitVec 256

abbrev Digest := BitVec digestBits
abbrev HashOutput := BitVec hashOutputBits
abbrev Message := BitVec messageBits
abbrev PublicParameter := BitVec publicParameterBits
abbrev Randomness := Digest
abbrev Counter := BitVec counterBits
/-- A layer, `0` being the top one. -/
abbrev Layer := Fin numLayers
/-- `idx`, the bottom leaf and the FORS instance a digest selects. -/
abbrev Index := Fin (2 ^ totalHeight)
/-- `tau`, a tree of a layer. Layer `lay` only uses the values below `2^heightAbove lay`. -/
abbrev TreeIndex := Fin (2 ^ totalHeight)
/-- `e`, a leaf of a tree. Layer `lay` only uses the values below `2^layerHeight lay`. -/
abbrev LeafIndex := Fin (2 ^ maxLayerHeight)
/-- An answer of the SHAKE256 oracle: `shakeBytes` bytes, byte `i` its bits `8 i .. 8 i + 7`. -/
abbrev ShakeOutput := BitVec shakeOutputBits
abbrev ChainIndex := Fin numChains
abbrev Digit := Fin chainLength
abbrev ChainStep := Fin (chainLength - 1)
abbrev Encoding := ChainIndex → Digit
abbrev HashInput := List UInt8

/-! ### FORS types -/

/-- `κ`, a FORS tree. -/
abbrev FTree := Fin forsTrees
/-- A leaf, or a node index at any level, of a FORS tree. -/
abbrev FLeaf := Fin (2 ^ forsHeight)
/-- A level of a FORS tree above the leaves, `1 .. a` (the root), as `level - 1`. -/
abbrev FLevel := Fin forsHeight
/-- The height of a layer: `maxLayerHeight` at the top, `lowerHeight` below. -/
def layerHeight (lay : Layer) : Nat := if lay.val = 0 then maxLayerHeight else lowerHeight

def topLayer : Layer := ⟨0, Params.numLayers_pos⟩

/-- The bottom layer, whose WOTS+C keys sign the FORS keys. -/
def bottomLayer : Layer := ⟨numLayers - 1, Nat.sub_lt Params.numLayers_pos Nat.one_pos⟩

/-- `sum_{j > lay} h_j`, the index bits below layer `lay`. -/
def heightBelow (lay : Layer) : Nat := lowerHeight * (numLayers - 1 - lay.val)

/-- Keep the first `n` output bytes, the low `digestBits` bits of the little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- Bytes `n i .. n i + n - 1` of a SHAKE256 answer: the start of chain `i`, the secret of leaf `i`
or surrogate `i`. -/
def secretOf (i : Nat) (output : ShakeOutput) : Digest :=
  output.extractLsb' (digestBits * i) digestBits

/-! ### What a SHAKE256 call is read to -/

/-- What a SHAKE256 call is read to: `P` and `SK.prf`, the `v` chain starts of a WOTS+C key, the `2^a`
secrets of a FORS tree, or the surrogates of the top layer. -/
inductive ShakeRead where
  | keys
  | chains
  | leaves
  | surrogates
deriving DecidableEq

/-- The bytes read: `n + 32` (50), `n v` (648), `n 2^a` (18,432) and `n (h - r)`, one hash value per
level of the top layer above its kept part (144 for the standard users, none for the automated users). -/
def ShakeRead.bytes : ShakeRead → Nat
  | .keys => hashBytes + 32
  | .chains => hashBytes * numChains
  | .leaves => hashBytes * 2 ^ forsHeight
  | .surrogates => hashBytes * (totalHeight - subtreeHeight)

/-- The blocks of 136 bytes that a read covers. A call costs the permutations of its input and one more
per block after the first. -/
def ShakeRead.blocks (read : ShakeRead) : Nat := (read.bytes - 1) / 136 + 1

/-! ### The message digest

The first `DIGEST_BYTES = MD + TB + LB ≤ 32` bytes of the digest call, in FIPS 205's order: `MD` bytes
of FORS leaf indices, `TB` bytes of the bottom layer's tree, `LB` bytes of its leaf (20, 3 and 1 for
the keys of the two profiles). -/

/-- `h_bottom`, the height of the bottom layer. -/
def bottomHeight : Nat := layerHeight bottomLayer

/-- `MD = ⌈k a / 8⌉`, the bytes of the `k` leaf indices: the first bytes of the digest. -/
def forsMessageBytes : Nat := (forsTrees * forsHeight + 7) / 8

/-- `TB = ⌈(h - h_bottom) / 8⌉`, the bytes of the bottom layer's tree: the bytes after the `MD`. -/
def treeIndexBytes : Nat := (totalHeight - bottomHeight + 7) / 8

/-- `LB = ⌈h_bottom / 8⌉`, the bytes of the bottom layer's leaf: the last bytes of the digest. -/
def leafIndexBytes : Nat := (bottomHeight + 7) / 8

/-- `DIGEST_BYTES = TB + LB + MD`; the bytes lie in the order `MD`, `TB`, `LB`. -/
def digestBytes : Nat := treeIndexBytes + leafIndexBytes + forsMessageBytes

/-- The digest's length in bits. -/
def messageDigestBits : Nat := 8 * digestBytes

/-- The number of digest calls: `⌈DIGEST_BYTES / 32⌉`, one (`digestCalls_eq_one`). -/
def digestCalls : Nat := (digestBytes + 31) / 32

abbrev DigestCall := Fin digestCalls

abbrev MessageDigest := BitVec messageDigestBits

/-- The outputs of the digest calls as one number: byte `j` of call `i` is byte `32 i + j`. -/
def digestValue (outputs : DigestCall → HashOutput) : Nat :=
  ∑ call : DigestCall, (outputs call).toNat * 2 ^ (hashOutputBits * call.val)

/-- The first `DIGEST_BYTES` bytes of the concatenated calls. -/
def truncateMessageDigest (outputs : DigestCall → HashOutput) : MessageDigest :=
  BitVec.ofNat messageDigestBits (digestValue outputs)

/-- The FORS key of an instance: `T_k` of its `k` roots. -/
abbrev ForsKey := Digest

/-- The public key `P ‖ root`: the public parameter and the root of the top layer. -/
structure PublicKey where
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-- A layer's WOTS+C signature (the counter and the chain values) and authentication path. -/
structure LayerSignature (lay : Layer) where
  counter : Counter
  chainValues : ChainIndex → Digest
  path : Fin (layerHeight lay) → Digest
deriving DecidableEq

/-- The opening of one FORS tree: the secret of the selected leaf and its `a` auth nodes. -/
structure TreeOpening where
  secret : Digest
  path : Fin forsHeight → Digest
deriving DecidableEq

/-- A signature: the randomizer, the `k` FORS openings, and per layer the WOTS+C signature and the
path. `n + n k (a + 1) + (4 + n v) d + n h` bytes: 5,646 for the keys of the two profiles. -/
structure Signature where
  randomness : Randomness
  fors : FTree → TreeOpening
  layers : (lay : Layer) → LayerSignature lay
deriving DecidableEq

/-- The bytes of a bit vector, least significant byte first. -/
def bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- The bytes of a bit vector, most significant byte first (FIPS 205's `toByte`). -/
def bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  (bytesLE byteCount value).reverse

/-- The address of a hash call (FIPS 205's compressed address `ADRSc`): the layer counted from the
bottom, the tree, the type, the key pair, `word2` (a chain or a tree height) and `word3` (a chain step
or a node index). -/
structure TweakFields where
  layer : BitVec 8
  tree : BitVec 64
  type : BitVec 8
  keypair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32
deriving DecidableEq

/-- The 22 address bytes `layer (1) ‖ tree (8) ‖ type (1) ‖ keypair (4) ‖ word2 (4) ‖ word3 (4)`,
each field most significant byte first. -/
def fieldBytes (fields : TweakFields) : HashInput :=
  bytesBE 1 fields.layer ++ bytesBE 8 fields.tree ++ bytesBE 1 fields.type ++
    bytesBE 4 fields.keypair ++ bytesBE 4 fields.word2 ++ bytesBE 4 fields.word3

/-- An address outside the hypertree: layer, tree and key pair 0. -/
def globalFields (type word2 word3 : Nat) : TweakFields :=
  ⟨0, 0, BitVec.ofNat 8 type, 0, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

/-- The layer in an address: layers are counted from the bottom there. -/
def layerAddress (lay : Layer) : Nat := numLayers - 1 - lay.val

/-- An address in tree `tree` of layer `lay`. -/
def treeFields (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) : TweakFields :=
  ⟨BitVec.ofNat 8 (layerAddress lay), BitVec.ofNat 64 tree.val, BitVec.ofNat 8 type,
    BitVec.ofNat 32 keypair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

theorem layerHeight_le (lay : Layer) : layerHeight lay ≤ maxLayerHeight := by
  unfold layerHeight
  split
  · exact le_refl _
  · have h1 := Params.lower_le
    have h2 := Params.numLayers_pos
    unfold maxLayerHeight
    have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

/-! ### FORS addresses -/

/-- The tree of the bottom layer whose WOTS+C key signs the key of instance `idx`:
`idx >> h_bottom`. -/
def instanceTree (index : Index) : TreeIndex :=
  ⟨index.val / 2 ^ layerHeight bottomLayer, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- The key pair (leaf) of that tree: `idx mod 2^h_bottom`. -/
def instanceKeypair (index : Index) : LeafIndex :=
  ⟨index.val % 2 ^ layerHeight bottomLayer,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le bottomLayer))⟩

/-- An address of instance `idx`: layer 0, its tree and its key pair. -/
def instanceFields (type : Nat) (index : Index) (word2 word3 : Nat) : TweakFields :=
  treeFields type bottomLayer (instanceTree index) (instanceKeypair index) word2 word3

/-- `κ 2^(a - z) + j`, the tree index of node `j` at height `z` of FORS tree `κ` (a leaf has height
0). -/
def forsTreeIndex (κ : FTree) (height node : Nat) : Nat := κ.val * 2 ^ (forsHeight - height) + node

/-- The tweakable hashes of the scheme. A `forsNode` at `level` is the node at height `level + 1`
(the root at `level = a - 1`); `forsRoots` is `T_k`. -/
inductive HashDomain where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (step : ChainStep)
  | leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | node (lay : Layer) (tree : TreeIndex) (level : Nat) (nodeIdx : Nat)
  | encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf)
  | forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
  | forsRoots (index : Index)
deriving DecidableEq

/-- The address of a tweakable hash:
* `WOTS_HASH = 0`, a chain step: key pair the leaf, `word2` the chain, `word3` the step (`0 .. w - 2`);
* `WOTS_PK = 1`, a WOTS+C public key: key pair the leaf;
* `TREE = 2`, a node of a layer's tree: `word2` its level (from 1), `word3` its index;
* `FORS_TREE = 3`, a FORS leaf or node: `word2` the height `z`, `word3` the tree index `κ 2^(a - z) + j`;
* `FORS_ROOTS = 4`, `T_k`;
* `WOTS_ENC = 7`, the WOTS+C encoding: key pair the leaf. -/
def hashDomainFields : HashDomain → TweakFields
  | .chain lay tree leaf chainIdx step => treeFields 0 lay tree leaf chainIdx step
  | .leaf lay tree leaf => treeFields 1 lay tree leaf 0 0
  | .node lay tree level nodeIdx => treeFields 2 lay tree 0 level nodeIdx
  | .encoding lay tree leaf => treeFields 7 lay tree leaf 0 0
  | .forsLeaf index κ leaf => instanceFields 3 index 0 (forsTreeIndex κ 0 leaf.val)
  | .forsNode index κ level node =>
      instanceFields 3 index (level.val + 1) (forsTreeIndex κ (level.val + 1) node.val)
  | .forsRoots index => instanceFields 4 index 0 0

/-- The 22 address bytes of a tweakable hash. -/
def tweakBytes (domain : HashDomain) : HashInput :=
  fieldBytes (hashDomainFields domain)

/-- `P ‖ ADRS ‖ payload`, the input of a tweakable hash. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (message : HashInput) : HashInput :=
  bytesLE hashBytes parameter ++ tweakBytes domain ++ message

/-! ### The inputs without an address: the randomizer and the digest -/

/-- The 11 ASCII bytes of `leanSPHINCS`: the first bytes of `T` (`keyTag`) and of the message's
context. -/
def seedTag : HashInput := [108, 101, 97, 110, 83, 80, 72, 73, 78, 67, 83]

/-- The context of a message: the 40 ASCII bytes of `leanSPHINCS:n18:h5.5.18:k16a10w16v36T340`. -/
def messageContext : HashInput :=
  seedTag ++ [58, 110, 49, 56, 58, 104, 53, 46, 53, 46, 49, 56, 58, 107, 49, 54, 97, 49, 48,
    119, 49, 54, 118, 51, 54, 84, 51, 52, 48]

/-- `M' = 0x00 ‖ 0x28 ‖ ctx ‖ m`, FIPS 205's framing of the message under the context:
2 + 40 + 36 = 78 bytes. -/
def framedMessage (message : Message) : HashInput :=
  [0, 40] ++ messageContext ++ bytesLE 36 message

/-- `SK.prf ‖ P ‖ M'`, 128 bytes: the input of the randomizer (FIPS 205's `PRF_msg` with
`opt_rand = P`). -/
def randomizerHashInput (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : HashInput :=
  bytesLE 32 prf ++ bytesLE hashBytes parameter ++ framedMessage message

/-- `R ‖ P ‖ root ‖ M'`, 132 bytes: the input of the digest (FIPS 205's `H_msg`). `R` is serialized
most significant byte first. -/
def messageDigestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : HashInput :=
  bytesBE hashBytes randomness ++ bytesLE hashBytes parameter ++ bytesLE hashBytes root ++
    framedMessage message

/-- The SHAKE256 derivations from the seed: the chain starts of a WOTS+C key, the secrets of a FORS
tree, the surrogates of a pruned top layer, and the key derivation. -/
inductive KeygenDomain where
  | ots (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | fors (index : Index) (κ : FTree)
  | surrogates
  | keys
deriving DecidableEq

/-- Their addresses: `WOTS_PRF = 5` (key pair the leaf), `FORS_PRF = 6` (the instance,
`word3 = κ 2^a`), `SURROGATE = 8` (the top layer, tree 0), `KEYS = 9`; every other field is 0. -/
def keygenDomainFields : KeygenDomain → TweakFields
  | .ots lay tree leaf => treeFields 5 lay tree leaf 0 0
  | .fors index κ => instanceFields 6 index 0 (forsTreeIndex κ 0 0)
  | .surrogates => treeFields 8 topLayer ⟨0, Nat.two_pow_pos _⟩ 0 0 0
  | .keys => globalFields 9 0 0

/-- `P ‖ ADRS ‖ S`, 72 bytes: the input of a derivation (FIPS 205's `PRF`). -/
def keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : HashInput :=
  bytesLE hashBytes parameter ++ fieldBytes (keygenDomainFields domain) ++ bytesLE 32 seed

/-! ### The target-sum code

The `v = 36` digits of 4 bits are the first 144 bits of the 32-byte output of the encoding hash, the
most significant digit first. A codeword has digit sum `T`. -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding) : Nat := ∑ i, (x i).val

/-- A codeword: digit sum `T`. -/
def Valid (x : Encoding) : Prop := sum x = targetSum

instance : DecidablePred Valid :=
  fun x => inferInstanceAs (Decidable (sum x = targetSum))

/-- A hash output as a big-endian number: byte `j` has the weight `256^(31 - j)`. -/
def outputValue (output : HashOutput) : Nat :=
  ∑ j ∈ Finset.range 32, (output.toNat / 256 ^ j % 256) * 256 ^ (31 - j)

/-- The digits of a hash output `X` (as a big-endian number), the most significant first: digit `i`
is `(X >> (256 - 4 (i + 1))) mod 16`. -/
def outputEncoding (output : HashOutput) : Encoding :=
  fun i => ⟨outputValue output / 2 ^ (256 - winternitzBits * (i.val + 1)) % chainLength,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A hash output decodes exactly when its `v` digits reach the target sum. -/
def decodeOutput (output : HashOutput) : Option Encoding :=
  if Valid (outputEncoding output) then some (outputEncoding output) else none

end TargetSum

/-! ## The algorithms

`Concrete`: the hashes and the verifier. `Seeded`: key generation and signing from the seed. -/

/-- Keccak-256: a byte string to 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- A SHAKE256 call of the scheme: an input and what the call is read to. Its answer is the first
`read.bytes` bytes of SHAKE256 of the input, the other bytes zero. -/
abbrev ShakeCallSpec := (HashInput × ShakeRead) →ₒ ShakeOutput

/-- The hash calls of the scheme's algorithms: Keccak-256 and SHAKE256 read to a length. -/
abbrev SchemeHashSpec := HashSpec + ShakeCallSpec

namespace Concrete

/-- Run the `n` computations in index order and collect their results. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return Fin.cases head tail

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One Keccak-256 call. -/
def oracleHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, ADRS, M)`: the first `n` bytes of `Keccak256(P ‖ ADRS ‖ M)`. -/
def tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest := do
  let output ← oracleHash (tweakableHashInput parameter domain payload)
  return truncateHash output

/-! ### The index -/

/-- The tree of layer `lay` on the path of `idx`. -/
def treeIndexAt (index : Index) (lay : Layer) : TreeIndex :=
  ⟨index.val / 2 ^ (heightBelow lay + layerHeight lay),
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- The tree below leaf `leaf` of tree `tree` of layer `lay` (at the bottom layer, the FORS
instance): `tree · 2^h_lay + leaf`. -/
def childTree (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : TreeIndex :=
  ⟨(tree.val * 2 ^ layerHeight lay + leaf.val) % 2 ^ totalHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The leaf of that tree on the path of `idx`. -/
def leafIndexAt (index : Index) (lay : Layer) : LeafIndex :=
  ⟨index.val / 2 ^ heightBelow lay % 2 ^ layerHeight lay,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))⟩

/-! ### WOTS+C -/

/-- A node index at level `0` read as a leaf index. -/
def leafOfNat (value : Nat) : LeafIndex :=
  ⟨value % 2 ^ maxLayerHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `steps` chain steps from position `start`: the step that leaves position `p` has `word3 = p`. -/
def chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) : Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← chainWalk parameter lay tree leaf chainIdx start steps value
      if hstep : start + steps < chainLength - 1 then
        tweakableHash parameter (.chain lay tree leaf chainIdx ⟨start + steps, hstep⟩)
          (bytesLE hashBytes previous)
      else
        pure 0

/-- The verifier's part of a chain: the remaining `w - 1 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (digit : Digit) (value : Digest) : m Digest :=
  chainWalk parameter lay tree leaf chainIdx digit.val (chainLength - 1 - digit.val) value

/-- The `v` chain ends, concatenated. -/
def leafPayload (endpoints : ChainIndex → Digest) : HashInput :=
  (List.ofFn endpoints).flatMap (bytesLE hashBytes)

/-- The WOTS+C public key (a leaf of its tree): the hash of the `v` chain ends. -/
def leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.leaf lay tree leaf) (leafPayload endpoints)

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest) : HashInput :=
  bytesLE hashBytes left ++ bytesLE hashBytes right

/-- The `k` FORS roots, concatenated: what `T_k` hashes. -/
def rootsPayload (roots : FTree → Digest) : HashInput :=
  (List.ofFn roots).flatMap (bytesLE hashBytes)

/-- What a layer's WOTS+C key signs, as bytes: the FORS key at the bottom layer, the root of the tree
below at a layer above. -/
def rootPayload (root : Digest) : HashInput := bytesLE hashBytes root

/-- The WOTS+C encoding of a message under a counter: the digits of
`Keccak256(P ‖ ADRS ‖ M ‖ BE32(counter))`, if their sum is `T`. -/
def encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) : m (Option Encoding) := do
  let output ← oracleHash (tweakableHashInput parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 counter))
  return TargetSum.decodeOutput output

/-- The verifier's WOTS+C public key, or nothing if the counter does not encode the message. -/
def otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (values : ChainIndex → Digest) : m (Option Digest) := do
  let some encoding ← encode parameter lay tree leaf message counter | return none
  let endpoints ← sequenceFin fun chainIdx =>
    recoverChain parameter lay tree leaf chainIdx (encoding chainIdx) (values chainIdx)
  let value ← leafHash parameter lay tree leaf endpoints
  return some value

/-! ### The tree -/

/-- The root that a leaf and an authentication path reach. -/
def treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← treeFold parameter lay tree leaf path levels value
      let sibling := path levels
      let nodeIdx := leaf.val / 2 ^ (levels + 1)
      if leaf.val.testBit levels then
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload sibling current)
      else
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload current sibling)

/-! ### FORS -/

/-- A FORS leaf: the hash of its secret. -/
def forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) : m Digest :=
  tweakableHash parameter (.forsLeaf index κ leaf) (bytesLE hashBytes secret)

/-- Fold a FORS leaf and a path over `levels` levels. -/
def forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← forsFold parameter index κ leaf path levels value
      if hlevel : levels < forsHeight then
        let sibling := path ⟨levels, hlevel⟩
        let node : FLeaf := ⟨leaf.val / 2 ^ (levels + 1),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩
        if leaf.val.testBit levels then
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload sibling current)
        else
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload current sibling)
      else
        pure 0

/-- The root of a FORS tree that an opening reaches. -/
def treeRecover (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (opening : TreeOpening) : m Digest := do
  let value ← forsLeafHash parameter index κ leaf opening.secret
  forsFold parameter index κ leaf opening.path forsHeight value

/-- `T_k`: the FORS key of instance `idx`, the hash of its `k` roots. -/
def forsRootsHash (parameter : PublicParameter) (index : Index) (roots : FTree → Digest) : m ForsKey :=
  tweakableHash parameter (.forsRoots index) (rootsPayload roots)

/-- The FORS key that an opening reaches (FIPS 205's `fors_pkFromSig`). -/
def forsRecover (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) : m ForsKey := do
  let roots ← sequenceFin fun κ => treeRecover parameter index κ (leaves κ) (opening κ)
  forsRootsHash parameter index roots

/-! ### The message digest -/

/-- The digest call, `Keccak256(R ‖ P ‖ root ‖ M')`, untruncated. -/
def messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : m HashOutput :=
  oracleHash (messageDigestInput parameter root message randomness)

/-- The digest: the call cut to `DIGEST_BYTES` bytes. -/
def messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : m MessageDigest := do
  let outputs ← sequenceFin fun (_ : DigestCall) => messageDigestCall parameter root message randomness
  return truncateMessageDigest outputs

/-- Byte `i` of the digest. -/
def digestByte (digest : MessageDigest) (i : Nat) : Nat := digest.toNat / 2 ^ (8 * i) % 256

/-- The big-endian integer of the `count` digest bytes from byte `start`. -/
def digestInt (digest : MessageDigest) (start count : Nat) : Nat :=
  ∑ i : Fin count, digestByte digest (start + (count - 1 - i.val)) * 256 ^ i.val

/-- The leaf indices of a digest: the leaf of tree `κ` is bits `a κ .. a κ + a - 1` of its first `MD`
bytes, most significant bit first (FIPS 205's `base_2b`). -/
def digestLeaves (digest : MessageDigest) : FTree → FLeaf := fun κ =>
  ⟨digestInt digest 0 forsMessageBytes /
      2 ^ (8 * forsMessageBytes - forsHeight * (κ.val + 1)) % 2 ^ forsHeight,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The bottom layer's tree: the `TB` bytes after the `MD`, a big-endian integer cut to
`h - h_bottom` bits. -/
def digestTree (digest : MessageDigest) : Nat :=
  digestInt digest forsMessageBytes treeIndexBytes % 2 ^ (totalHeight - bottomHeight)

/-- The bottom layer's leaf: the last `LB` bytes, a big-endian integer cut to `h_bottom` bits. -/
def digestKeypair (digest : MessageDigest) : Nat :=
  digestInt digest (forsMessageBytes + treeIndexBytes) leafIndexBytes % 2 ^ bottomHeight

theorem bottomHeight_le : bottomHeight ≤ totalHeight :=
  (layerHeight_le bottomLayer).trans (Nat.sub_le _ _)

/-- `idx = tree · 2^h_bottom + leaf`. -/
def digestIndex (digest : MessageDigest) : Index :=
  ⟨digestTree digest * 2 ^ bottomHeight + digestKeypair digest, by
    have ht : digestTree digest < 2 ^ (totalHeight - bottomHeight) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hk : digestKeypair digest < 2 ^ bottomHeight := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsplit : (2 : Nat) ^ totalHeight = 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight := by
      rw [← pow_add, Nat.sub_add_cancel bottomHeight_le]
    rw [hsplit]
    calc digestTree digest * 2 ^ bottomHeight + digestKeypair digest
        < digestTree digest * 2 ^ bottomHeight + 2 ^ bottomHeight := by omega
      _ = (digestTree digest + 1) * 2 ^ bottomHeight := by ring
      _ ≤ 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)⟩

/-- The index that the output of a digest call selects: the index of the digest cut from it. -/
def blockIndex (first : HashOutput) : Index :=
  digestIndex (BitVec.ofNat messageDigestBits first.toNat)

/-! ### Verification -/

/-- Read a layer's path, returning zero outside its height. -/
def signaturePath (signature : Signature) (lay : Layer) (level : Nat) : Digest :=
  if hlevel : level < layerHeight lay then (signature.layers lay).path ⟨level, hlevel⟩ else 0

/-- The walk up the layers from layer `remaining`: recover the WOTS+C public key that signs `message`,
fold its path, and pass the root to the layer above. -/
def verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    Nat → HashInput → m (Option Digest)
  | 0, _ => pure none
  | remaining + 1, message => do
      if hlayer : remaining < numLayers then
        let lay : Layer := ⟨remaining, hlayer⟩
        let tree := treeIndexAt index lay
        let leaf := leafIndexAt index lay
        let part := signature.layers lay
        let some value ← otsLeaf parameter lay tree leaf message part.counter part.chainValues
          | return none
        let root ← treeFold parameter lay tree leaf (signaturePath signature lay) (layerHeight lay) value
        if remaining = 0 then
          return some root
        else
          verifyLayers parameter index signature remaining (rootPayload root)
      else
        pure none

/-- Verification: recompute the digest, recover the FORS key, walk the layers and compare with the
root. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool := do
  let digest ← messageDigest publicKey.parameter publicKey.root message signature.randomness
  let index := digestIndex digest
  let forsKey ← forsRecover publicKey.parameter index (digestLeaves digest) signature.fors
  let some root ← verifyLayers publicKey.parameter index signature numLayers (rootPayload forsKey)
    | return false
  return decide (root = publicKey.root)

/-! ### Signing -/

/-- The top layer holds one tree, at index `0`. -/
def rootTree : TreeIndex := ⟨0, Nat.two_pow_pos _⟩

/-- Run the `n` computations from index `0` up, stopping on the first failure. -/
def sequenceDep : {n : Nat} → {α : Fin n → Type} →
    ((i : Fin n) → m (Option (α i))) → m (Option ((i : Fin n) → α i))
  | 0, _, _ => pure (some fun i => Fin.elim0 i)
  | _ + 1, α, computation => do
      let some head ← computation 0 | return none
      let some tail ← sequenceDep (α := fun i => α i.succ) fun i => computation i.succ | return none
      return some (Fin.cases head tail)

/-- Run the layers from the top down, stopping on failure. -/
def sequenceLayers {α : Layer → Type}
    (computation : (lay : Layer) → m (Option (α lay))) : m (Option ((lay : Layer) → α lay)) :=
  sequenceDep computation

attribute [irreducible] verify

end Concrete

/-! ### Pruning -/

section Pruning

/-- The kept instances: `idx < 2^r`, `r = subtreeHeight`. -/
def Landed (index : Index) : Prop :=
  index.val / 2 ^ subtreeHeight = 0

instance (index : Index) : Decidable (Landed index) :=
  inferInstanceAs (Decidable (index.val / 2 ^ subtreeHeight = 0))

/-- The height of the kept part of a layer's tree: `b = r - heightBelow topLayer` at the top layer,
the whole tree below. The kept part is the first subtree of that height. -/
def keptHeight (lay : Layer) : Nat := if lay.val = 0 then subtreeHeight - heightBelow lay else layerHeight lay

end Pruning

/-- A derivation of secrets: `SHAKE256(P ‖ ADRS ‖ S)` read to `read.bytes` bytes, its parts of `n`
bytes in order (`secretOf`). -/
def deriveSecrets {m : Type → Type} [HasQuery ShakeCallSpec m] (read : ShakeRead)
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) : m ShakeOutput :=
  HasQuery.query (spec := ShakeCallSpec) (m := m) (keygenHashInput parameter domain seed, read)

/-- `T`, in the place of `P` in the key derivation: the 11 bytes of `leanSPHINCS`, six zero bytes,
then the byte `b = keptHeight topLayer` (10 or 18). From one seed, keys that keep different subtrees
derive different `P`, `SK.prf` and secrets. -/
def keyTag : PublicParameter :=
  BitVec.ofNat publicParameterBits (0x53434e494850536e61656c + 2 ^ 136 * keptHeight topLayer)

/-- The key derivation: `SHAKE256(T ‖ ADRS ‖ S)` at `KEYS = 9`, read to 50 bytes. -/
def deriveKeys {m : Type → Type} [HasQuery ShakeCallSpec m] (seed : MasterSeed) : m ShakeOutput :=
  deriveSecrets .keys keyTag .keys seed

/-- `P`, the first `n` bytes of the key derivation. -/
def keyParameter (keys : ShakeOutput) : PublicParameter := keys.extractLsb' 0 publicParameterBits

/-- `SK.prf`, its next 32 bytes: the secret of the randomizer. -/
def keyPrf (keys : ShakeOutput) : HashOutput := keys.extractLsb' digestBits hashOutputBits

/-- The first `n` bytes of a hash output, read as a big-endian integer. -/
def truncateHashBE (output : HashOutput) : Digest :=
  BitVec.ofNat digestBits (TargetSum.outputValue output / 2 ^ (hashOutputBits - digestBits))

/-- The base randomizer `R0`: the first `n` bytes of `Keccak256(SK.prf ‖ P ‖ M')`, as a big-endian
integer. -/
def deriveRandomizer {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : m Randomness := do
  return truncateHashBE (← Concrete.oracleHash (randomizerHashInput prf parameter message))

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace Seeded

open Concrete

/-- The secret key: the seed `S` with the public parameter, the root and `SK.prf` derived from it, the
nodes of the kept part of the top tree (`kept z i` is node `i` at height `z`) and the surrogate siblings
above it, by level. -/
structure SecretKey where
  seed : MasterSeed
  parameter : PublicParameter
  root : Digest
  prf : HashOutput
  kept : Nat → Nat → Digest
  surrogates : Nat → Digest

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- The `v` chain starts of a WOTS+C key: one SHAKE256 call read to `n v` bytes. -/
def otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) := do
  let output ← deriveSecrets .chains parameter (.ots lay tree leaf) seed
  return fun chainIdx => secretOf chainIdx.val output

def oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) := do
  let secrets ← otsSecrets parameter lay tree leaf seed
  sequenceFin fun chainIdx =>
    chainWalk parameter lay tree leaf chainIdx 0 (chainLength - 1) (secrets chainIdx)

def otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    Nat → Nat → m (Option (Counter × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, counter => do
      match ← encode parameter lay tree leaf message (BitVec.ofNat counterBits counter) with
      | some encoding => do
          let secrets ← otsSecrets parameter lay tree leaf seed
          let values ← sequenceFin fun chainIdx =>
            chainWalk parameter lay tree leaf chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (BitVec.ofNat counterBits counter, values)
      | none => otsSignFrom parameter lay tree leaf seed message attempts (counter + 1)

/-- The WOTS+C signature: the least counter that encodes the message, then the opened chain values. -/
def otsSign (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    m (Option (Counter × (ChainIndex → Digest))) :=
  otsSignFrom parameter lay tree leaf seed message encodingAttemptLimit 0

/-- A node of the tree, computed from the one-time keys below it. -/
def treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Nat → Nat → m Digest
  | 0, nodeIdx => do
      let leaf := leafOfNat nodeIdx
      let endpoints ← oneTimePublicKey parameter lay tree leaf seed
      leafHash parameter lay tree leaf endpoints
  | level + 1, nodeIdx => do
      let left ← treeNode parameter lay tree seed level (2 * nodeIdx)
      let right ← treeNode parameter lay tree seed level (2 * nodeIdx + 1)
      tweakableHash parameter (.node lay tree (level + 1) nodeIdx) (nodePayload left right)

/-- A node of the tree with every node under it, `(node, fun z i => node i at height z)`: the hash
calls of `treeNode`, in the same order. -/
def treeNodes (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Nat → Nat → m (Digest × (Nat → Nat → Digest))
  | 0, nodeIdx => do
      let leaf := leafOfNat nodeIdx
      let endpoints ← oneTimePublicKey parameter lay tree leaf seed
      let value ← leafHash parameter lay tree leaf endpoints
      return (value, fun _ _ => value)
  | level + 1, nodeIdx => do
      let left ← treeNodes parameter lay tree seed level (2 * nodeIdx)
      let right ← treeNodes parameter lay tree seed level (2 * nodeIdx + 1)
      let value ← tweakableHash parameter (.node lay tree (level + 1) nodeIdx)
        (nodePayload left.1 right.1)
      return (value, fun z i => if z = level + 1 then value
        else if i / 2 ^ (level - z) = 2 * nodeIdx then left.2 z i else right.2 z i)

/-- The surrogate siblings of a layer's tree above its kept part, by level: one SHAKE256 call whose
bytes `n j .. n j + n - 1` are the surrogate at level `keptHeight + j`. A whole layer makes no call. -/
def surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) : m (Nat → Digest) :=
  if keptHeight lay < layerHeight lay then do
    let output ← deriveSecrets .surrogates parameter .surrogates seed
    return fun level => secretOf (level - keptHeight lay) output
  else
    pure fun _ => 0

omit [HasQuery ShakeCallSpec m] in
/-- Node 0 at level `keptHeight + steps`: the root of the kept part folded with the first `steps`
surrogates, each as the right sibling. -/
def spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : Nat → Digest) (keptRoot : Digest) : Nat → m Digest
  | 0 => pure keptRoot
  | steps + 1 => do
      let below ← spineNode parameter lay tree sibling keptRoot steps
      tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) 0)
        (nodePayload below (sibling (keptHeight lay + steps)))

/-- The root of a layer's tree: the root of its kept part, folded with its surrogates to the top. -/
def treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : m Digest := do
  let sibling ← surrogates parameter seed lay
  let keptRoot ← treeNode parameter lay tree seed (keptHeight lay) 0
  spineNode parameter lay tree sibling keptRoot (layerHeight lay - keptHeight lay)

/-- The authentication path of a kept leaf: nodes of the kept part below level `keptHeight`,
surrogates from that level on. -/
def treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) : m (Fin (layerHeight lay) → Digest) := do
  let sibling ← surrogates parameter seed lay
  sequenceFin fun level =>
    if level.val < keptHeight lay then
      treeNode parameter lay tree seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
    else
      pure (sibling level.val)

/-- The authentication path of a kept leaf read from stored nodes: `kept level` at the sibling below
level `keptHeight`, the stored surrogates from that level on. -/
def keptPath (kept : Nat → Nat → Digest) (sibling : Nat → Digest) (lay : Layer) (leaf : LeafIndex) :
    Fin (layerHeight lay) → Digest := fun level =>
  if level.val < keptHeight lay then kept level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
  else sibling level.val

/-- The authentication path the signer attaches: read from the key's kept tree at the top layer,
`treePath` at the other layers. -/
def layerPath (secretKey : SecretKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    m (Fin (layerHeight lay) → Digest) :=
  if lay.val = 0 then
    pure (keptPath secretKey.kept secretKey.surrogates lay leaf)
  else
    treePath secretKey.parameter lay tree secretKey.seed leaf

end Seeded

namespace Seeded

open Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- The `2^a` secrets of a FORS tree: one SHAKE256 call read to `n 2^a` bytes. -/
def forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree)
    (seed : MasterSeed) : m (FLeaf → Digest) := do
  let output ← deriveSecrets .leaves parameter (.fors index κ) seed
  return fun leaf => secretOf leaf.val output

omit [HasQuery ShakeCallSpec m] in
/-- A node of a FORS tree over the secrets of its leaves. -/
def forsNode (parameter : PublicParameter) (index : Index) (κ : FTree) (secrets : FLeaf → Digest) :
    Nat → Nat → m Digest
  | 0, node =>
      let leaf : FLeaf := ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      forsLeafHash parameter index κ leaf (secrets leaf)
  | level + 1, node => do
      let left ← forsNode parameter index κ secrets level (2 * node)
      let right ← forsNode parameter index κ secrets level (2 * node + 1)
      if hlevel : level < forsHeight then
        tweakableHash parameter (.forsNode index κ ⟨level, hlevel⟩
          ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) (nodePayload left right)
      else
        pure 0

/-- The root of one FORS tree: its secrets, then its nodes up to the root. -/
def forsRoot (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    m Digest := do
  let secrets ← forsSecrets parameter index κ seed
  forsNode parameter index κ secrets forsHeight 0

/-- The FORS key of instance `idx`: the root of every tree, then `T_k`. -/
def forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) : m ForsKey := do
  let roots ← sequenceFin fun κ => forsRoot parameter index κ seed
  forsRootsHash parameter index roots

/-- The opening of a FORS tree at a leaf: its secret and the sibling at every height
`0 .. a - 1`. -/
def treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) : m TreeOpening := do
  let secrets ← forsSecrets parameter index κ seed
  let path ← sequenceFin fun level : Fin forsHeight =>
    forsNode parameter index κ secrets level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
  return ⟨secrets leaf, path⟩

/-- The opening of every FORS tree. -/
def forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) : m (FTree → TreeOpening) :=
  sequenceFin fun κ => treeOpen parameter index κ (leaves κ) seed

/-- Key generation from the seed `S`: the key derivation, then the root of the top layer (the hash calls
of `treeRoot`), keeping the nodes of its kept part and its surrogates in the secret key. -/
def keygenFromSeed (seed : MasterSeed) : m (PublicKey × SecretKey) := do
  let keys ← deriveKeys seed
  let parameter := keyParameter keys
  let prf := keyPrf keys
  let sibling ← surrogates parameter seed topLayer
  let nodes ← treeNodes parameter topLayer rootTree seed (keptHeight topLayer) 0
  let root ← spineNode parameter topLayer rootTree sibling nodes.1
    (layerHeight topLayer - keptHeight topLayer)
  return (⟨root, parameter⟩, ⟨seed, parameter, root, prf, nodes.2, sibling⟩)

/-- One attempt of the signer: the digest call of a randomizer, and its index if it is a kept
instance. -/
def signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    m (Option Index) := do
  let first ← messageDigestCall secretKey.parameter secretKey.root message randomness
  if Landed (blockIndex first) then
    return some (blockIndex first)
  else
    return none

/-- What the WOTS+C key at leaf `leaf` of tree `tree` of layer `lay` signs: the root of the tree
below it, or the FORS key of its instance at the bottom layer. -/
def keyMessage (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) : m HashInput :=
  if hbelow : lay.val + 1 < numLayers then do
    let root ← treeRoot parameter ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf) seed
    return rootPayload root
  else do
    let key ← forsKey parameter (childTree lay tree leaf) seed
    return rootPayload key

/-- What the WOTS+C key of layer `lay` on the path of `idx` signs. -/
def layerMessage (secretKey : SecretKey) (index : Index) (lay : Layer) : m HashInput :=
  keyMessage secretKey.parameter secretKey.seed lay (treeIndexAt index lay)
    (leafIndexAt index lay)

def signLayer (secretKey : SecretKey) (index : Index) (lay : Layer) : m (Option (LayerSignature lay)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let message ← layerMessage secretKey index lay
  let some (counter, values) ← otsSign secretKey.parameter lay tree leaf secretKey.seed message
    | return none
  let path ← layerPath secretKey lay tree leaf
  return some ⟨counter, values, path⟩

/-- Try `R, R + 1, R + 2, …` (modulo `2^(8 n)`), stopping at the first whose index is a kept
instance. -/
def signDigestLoop (secretKey : SecretKey) (message : Message) : Nat → Randomness →
    m (Option (Randomness × Index))
  | 0, _ => pure none
  | attempts + 1, randomness => do
      match ← signAttempt secretKey message randomness with
      | some index => return some (randomness, index)
      | none => signDigestLoop secretKey message attempts (randomness + 1)

/-- Signing: derive `R0`, scan `R0, R0 + 1, …` to a kept instance, open FORS, and at every layer sign
the layer's message (the FORS key at the bottom, the root of the tree below above) with WOTS+C and
attach the path. -/
def sign (secretKey : SecretKey) (message : Message) : m (Option Signature) := do
  let base ← deriveRandomizer secretKey.prf secretKey.parameter message
  let some (randomness, _) ← signDigestLoop secretKey message digestAttemptLimit base
    | return none
  let digest ← messageDigest secretKey.parameter secretKey.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen secretKey.parameter index (digestLeaves digest) secretKey.seed
  let some layers ← sequenceLayers (fun lay => signLayer secretKey index lay) | return none
  return some ⟨randomness, opening, layers⟩

end Seeded

end leanSphincs
