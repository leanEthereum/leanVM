module

public import Statement.HashSignatures

/-!
# leanSPHINCS

The scheme specified in `doc/lean_sphincs`: SLH-DSA (FIPS 205) on Keccak-256, with WOTS+C as its
one-time signature and a hypertree of layers of different heights.

* Secret keys, messages, public keys and signatures are 32, 36, 36 and 9930 bytes (`SecretKey`,
  `HashSig.Message`, `PublicKey`, `Signature`); the algorithms read and write the fields
  (`PublicKeyFields`, `SignatureFields`).
* Every hash value (`PK.seed`, `PK.root`, `R`, a node, a chain value, a secret) has `n = 18`
  bytes (`Digest`). Every hash of a tree or a chain is `Trunc_18(H(PK.seed ‖ ADRS ‖ M))`
  (`addressedHash`), `ADRS` FIPS 205's 22-byte compressed address (`Address`, §sec:address)
  and `M` the 18-byte values concatenated, so that value `k` starts at byte `40 + 18 k`
  (§sec:parameters); `H` is Keccak-256.
* The secret key is `SK.seed`, 32 bytes, the only secret: `PK.seed ‖ SK.prf`, `18 + 32` bytes, is
  SHAKE256 of `leanSPHINCS ‖ 0^6 ‖ 10 ‖ ADRS_keys ‖ SK.seed` (§sec:keys). The secrets of a one-time
  key (its chain starts) and of a FORS tree (its leaves') are one SHAKE256 call on `PK.seed ‖ ADRS ‖
  SK.seed` each, read to `18` bytes a secret. Key generation builds the top tree; the public key is
  `(PK.seed, PK.root)`.
* `M' = 0x00 ‖ 40 ‖ ctx ‖ M` is pure SLH-DSA's framing of the message under the fixed 40-byte
  context `ctx` (`framedMessage`). A signature's randomizer is `R = PRF_msg(SK.prf, PK.seed, M')`.
  The digest `H_msg(R, PK.seed, PK.root, M')` is two calls, on `X = R ‖ PK.seed ‖ PK.root ‖ M'`
  (132 bytes) and on `X ‖ 0x01`, whose first 39 bytes FIPS 205's Algorithm 19 reads as the leaves
  of the FORS trees (`base_2b`), the tree index and the bottom leaf (big-endian): an index
  `idx < 2^26` and one leaf in each of 28 FORS trees of height 10.
* FORS (§sec:fts): every tree is hashed to its root, and the FORS public key is `T_k` of the 28
  roots; the bottom one-time key signs it. Its addresses are those of the bottom key of `idx`.
* The hypertree has 3 layers, of heights 8, 8 and 10 from the bottom (§sec:layer). Index `idx`
  names one one-time key on every layer, `K_l(idx) = (l, τ, e)`. The key of each layer above the
  bottom signs the root of the tree below; the top tree's root is `PK.root`.
* A one-time key is WOTS+C (§sec:ots): `v = 72` chains of 4 positions, a codeword of digit sum
  `T = 142` read from the encoding hash by `base_2b`, and the least counter `c < 2^32` whose
  encoding is a codeword; the encoding hash has an address type of its own, `7`.

**The signer** makes the deployed signer's hash calls, call for call (`expandKey`, then
`signWithExpandedKey`): `SK.seed` expanded (`PK.seed` and `SK.prf`), the top tree built level by
level (`keygenInternal`, whose levels the top layer's path is read from), the randomizer, the
digest's two calls, each FORS tree built once (its secrets, its leaves, its levels) and `T_k` of
their roots, then the layers from the bottom up, each a one-time signature (the counter search, the
chain starts, the chains) followed by its tree's levels (the top layer's from key generation). The
deployed signer computes a tree's one-time leaves and the 28 FORS trees in parallel, fixing no
order among those calls: here they run in leaf order and in tree order, with the same calls and
inputs. Every input of a counter search is 62 bytes, one Keccak block, so a search that finishes a
copy of the absorbed `PK.seed ‖ ADRS ‖ M` per counter makes the permutation calls this one
does.

Then the SUF-CMA game of `Statement/SufCma.lean` with that signer, and the end statement
`Sphincs.LeanSphincsStronglyUnforgeable`, proved by `Sphincs.leanSphincsStronglyUnforgeable`
(`lean_sphincs`).
-/

@[expose] public section

namespace Sphincs

open HashSig (Message HashOutput HashInput littleEndianBytes ofLittleEndianBytes bigEndianBytes
  winternitzBits chainLength WinternitzDigit ChainStep digitSum)

attribute [local instance] LeanVM.decEqFinFunction

/-! ### The instance: parameters, types, and hash-input layout -/

/-- `8 n`, the bits of a hash value: `n = 18` bytes. -/
def digestBits : Nat := 144
/-- A hash value: a node, a chain value, a secret, `PK.root` or `R`, `n = 18` bytes read
little-endian (`littleEndianBytes 18`). -/
abbrev Digest := BitVec digestBits
/-- `PK.seed`, `n = 18` bytes, prefixed to every addressed hash. -/
abbrev PublicParameter := BitVec digestBits
/-- The randomizer `R`, `n = 18` bytes. -/
abbrev Randomizer := Digest

/-- `Trunc_18`: the first 18 bytes of a hash output, the low 144 bits of the little-endian bit
vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- `d_0 ‖ ... ‖ d_{k-1}`, 18 bytes each. -/
def digestsPayload {k : Nat} (digests : Fin k → Digest) : HashInput :=
  (List.ofFn digests).flatMap (littleEndianBytes 18)

/-- The `k` hash values `digestsPayload` lays out: value `i` is bytes `18 i` to `18 i + 17`. -/
def digestsOfPayload (k : Nat) (bytes : List UInt8) : Fin k → Digest :=
  fun i ↦ ofLittleEndianBytes 18 ((bytes.drop (18 * i.val)).take 18)

/-- `left ‖ right`, the input of a tree node's hash after its address. -/
def nodePayload (left right : Digest) : HashInput :=
  littleEndianBytes 18 left ++ littleEndianBytes 18 right

def counterBits : Nat := 32
/-- `v`, the chains of a one-time key, `8 n / w = 72`. -/
def chainCount : Nat := 72
/-- `T`, the digit sum of a codeword, `142`. -/
def targetSum : Nat := 142
/-- Encoding counters tried per one-time signature, `C_max`. -/
def encodingAttemptLimit : Nat := 2 ^ 32
/-- `d`, the layers of the hypertree, `3`. -/
def layerCount : Nat := 3
/-- `h`, the bits of an index, `8 + 8 + 10 = 26`. -/
def indexBits : Nat := 26
/-- `k`, the trees of a FORS instance, `28`. -/
def forsTreeCount : Nat := 28
/-- `a`, the height of a FORS tree, `10`. -/
def forsTreeHeight : Nat := 10
/-- `N`, the signatures a key makes at most: the end statement's limit, `1,182,000,000`
(`doc/lean_sphincs` §sec:security, the Lean proof's count; the scheme's key is for `2^30`,
§sec:scheme). -/
def signatureLimit : Nat := 1182000000

/-- `l`, a layer of the hypertree, counted from the bottom. -/
abbrev Layer := Fin layerCount

instance : NeZero layerCount := ⟨by decide⟩

/-- `h_l`, the height of each tree of layer `l`: `8, 8, 10` from the bottom. -/
def layerHeight (layer : Layer) : Nat := if layer.val = 2 then 10 else 8

/-- The top layer, `d - 1`, whose single tree's root is `PK.root`. -/
def topLayer : Layer := ⟨2, by decide⟩

/-- `β_l = h_0 + ... + h_{l-1}`, the index bits below layer `l`. -/
def bitsBelowLayer (layer : Layer) : Nat := 8 * layer.val

/-- `idx`, an index: a bottom leaf, and the FORS instance it carries. -/
abbrev Index := Fin (2 ^ indexBits)
/-- `τ`, a tree of a layer. Layer `l` uses the values below `2^(h - β_l - h_l)`. -/
abbrev TreeIndex := Fin (2 ^ indexBits)
/-- `e`, a leaf of a tree. Layer `l` uses the values below `2^h_l`. -/
abbrev TreeLeafIndex := Fin (2 ^ layerHeight topLayer)
/-- `c`, the WOTS+C encoding counter. -/
abbrev EncodingCounter := BitVec counterBits
/-- `i`, a chain of a one-time key. -/
abbrev ChainIndex := Fin chainCount
/-- The `v` digits a codeword assigns to the chains: how far each chain is opened. -/
abbrev Encoding := ChainIndex → WinternitzDigit

/-- **The secret key** `SK.seed`, 32 bytes. `PK.seed` and `SK.prf` are its hashes, which the signer
derives again at each signature (`expandKey`). -/
structure SecretKey where
  bytes : Vector UInt8 32
deriving DecidableEq

/-- A uniform secret key. -/
def sampleSecretKey : Rpm.Coins SecretKey :=
  SecretKey.mk <$> HashSig.uniformBytes 32

/-- `κ`, a tree of a FORS instance. -/
abbrev ForsTreeIndex := Fin forsTreeCount
/-- `s`, a leaf of a FORS tree. -/
abbrev ForsLeafIndex := Fin (2 ^ forsTreeHeight)

/-- `K_l(idx)`'s tree, `⌊idx / 2^(β_l + h_l)⌋`. -/
def treeOfIndex (layer : Layer) (index : Index) : TreeIndex :=
  ⟨index.val / 2 ^ (bitsBelowLayer layer + layerHeight layer),
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- `K_l(idx)`'s leaf, `⌊idx / 2^β_l⌋ mod 2^h_l`. -/
def leafOfIndex (layer : Layer) (index : Index) : TreeLeafIndex :=
  ⟨index.val / 2 ^ bitsBelowLayer layer % 2 ^ layerHeight layer,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by unfold layerHeight topLayer; split <;> decide))⟩

/-- A number read as a leaf of a tree (below `2^h_l`, its own value). -/
def leafOfNat (value : Nat) : TreeLeafIndex :=
  ⟨value % 2 ^ layerHeight topLayer, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A number read as a leaf of a FORS tree (below `2^a`, its own value). -/
def forsLeafOfNat (value : Nat) : ForsLeafIndex :=
  ⟨value % 2 ^ forsTreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `BE^{-1}`, FIPS 205's `toInt`: the bit vector whose `byteCount` big-endian bytes are `bytes`. -/
def ofBigEndianBytes (byteCount : Nat) (bytes : List UInt8) : BitVec (8 * byteCount) :=
  ofLittleEndianBytes byteCount bytes.reverse

/-! #### Keys and signatures -/

/-- The public key's fields, `PK.seed` then `PK.root`. -/
structure PublicKeyFields where
  /-- `PK.seed`, prefixed to every addressed hash. -/
  publicSeed : PublicParameter
  /-- `PK.root`, the root of the top tree. -/
  root : Digest
deriving DecidableEq

/-- The fields' 36 bytes: `PK.seed`, then `PK.root`. -/
def PublicKeyFields.toBytes (fields : PublicKeyFields) : List UInt8 :=
  littleEndianBytes 18 fields.publicSeed ++ littleEndianBytes 18 fields.root

/-- **The public key**: 36 bytes, read by `PublicKey.fields`, written by
`PublicKeyFields.toPublicKey`. -/
structure PublicKey where
  bytes : Vector UInt8 36
deriving DecidableEq

/-- The public key whose bytes are the fields'. -/
def PublicKeyFields.toPublicKey (fields : PublicKeyFields) : PublicKey :=
  ⟨Vector.ofFn fun i ↦ fields.toBytes.getD i 0⟩

/-- The public key's fields, read where `PublicKeyFields.toBytes` writes them. -/
def PublicKey.fields (publicKey : PublicKey) : PublicKeyFields :=
  ⟨ofLittleEndianBytes 18 (publicKey.bytes.toList.take 18),
    ofLittleEndianBytes 18 (publicKey.bytes.toList.drop 18)⟩

/-- One FORS tree's opening: the selected leaf's secret, and its path from the leaf up to the
root's other child. -/
structure ForsTreeOpening where
  secret : Digest
  /-- The siblings from the leaf up, the sibling at height `z` first for `z = 0, ..., a - 1`. -/
  path : Fin forsTreeHeight → Digest
deriving DecidableEq

/-- What a signature carries for layer `l`: the one-time signature of what the layer below gives,
and the key's authentication path in its tree, from the leaf up. -/
structure LayerSignature (layer : Layer) where
  /-- The WOTS+C counter `c_l`. -/
  counter : EncodingCounter
  /-- Chain `i` opened to its codeword digit. -/
  chainValues : ChainIndex → Digest
  /-- The siblings from the key's leaf up to its tree's root. -/
  authenticationPath : Fin (layerHeight layer) → Digest
deriving DecidableEq

/-- A signature's fields: the randomizer, the FORS opening, and each layer's one-time signature and
path, bottom first. -/
structure SignatureFields where
  /-- The randomizer `R`. -/
  randomizer : Randomizer
  forsOpening : ForsTreeIndex → ForsTreeOpening
  layers : (layer : Layer) → LayerSignature layer
deriving DecidableEq

/-! #### Serialization (`doc/lean_sphincs` §sec:costs) -/

/-- A FORS tree's opening: its secret, then its path from the leaf up. -/
def ForsTreeOpening.toBytes (opening : ForsTreeOpening) : List UInt8 :=
  littleEndianBytes 18 opening.secret ++ digestsPayload opening.path

/-- The bytes of a FORS tree's opening, `18 (1 + a) = 198`. -/
def forsTreeOpeningByteCount : Nat := 18 * (1 + forsTreeHeight)

/-- A FORS tree's opening, read where `ForsTreeOpening.toBytes` writes it. -/
def ForsTreeOpening.ofBytes (bytes : List UInt8) : ForsTreeOpening :=
  ⟨ofLittleEndianBytes 18 (bytes.take 18), digestsOfPayload forsTreeHeight (bytes.drop 18)⟩

/-- Layer `l`'s signature: `BE_32(c_l)`, its chain values in chain order, then its path from the
leaf up. -/
def LayerSignature.toBytes {layer : Layer} (signature : LayerSignature layer) : List UInt8 :=
  bigEndianBytes 4 signature.counter ++ digestsPayload signature.chainValues ++
    digestsPayload signature.authenticationPath

/-- The bytes of layer `l`'s signature, `4 + 18 (v + h_l)`: `1444, 1444, 1480` from the bottom. -/
def layerSignatureByteCount (layer : Layer) : Nat := 4 + 18 * (chainCount + layerHeight layer)

/-- Layer `l`'s signature, read where `LayerSignature.toBytes` writes it. -/
def LayerSignature.ofBytes (layer : Layer) (bytes : List UInt8) : LayerSignature layer :=
  ⟨ofBigEndianBytes 4 (bytes.take 4),
    digestsOfPayload chainCount ((bytes.drop 4).take (18 * chainCount)),
    digestsOfPayload (layerHeight layer) (bytes.drop (4 + 18 * chainCount))⟩

/-- The fields' bytes: `R`, the FORS opening tree by tree, then the layers from the bottom up. -/
def SignatureFields.toBytes (fields : SignatureFields) : List UInt8 :=
  littleEndianBytes 18 fields.randomizer ++
    (List.ofFn fun tree ↦ (fields.forsOpening tree).toBytes).flatten ++
    (List.ofFn fun layer ↦ (fields.layers layer).toBytes).flatten

/-- The FORS opening's bytes, `18 k (1 + a) = 5544`. -/
def forsOpeningByteCount : Nat := forsTreeCount * forsTreeOpeningByteCount

/-- A signature's bytes: `R`, the FORS opening, the layers, `18 + 5544 + 4368 = 9930`. -/
def signatureByteCount : Nat :=
  18 + forsOpeningByteCount + (List.ofFn layerSignatureByteCount).sum

/-- **A signature**: `signatureByteCount` bytes, read by `Signature.fields`, written by
`SignatureFields.toSignature`. -/
structure Signature where
  bytes : Vector UInt8 signatureByteCount
deriving DecidableEq

/-- The signature whose bytes are the fields' (`signatureByteCount` of them). -/
def SignatureFields.toSignature (fields : SignatureFields) : Signature :=
  ⟨Vector.ofFn fun i ↦ fields.toBytes.getD i 0⟩

/-- Where layer `l`'s signature starts among the layers' bytes: after the layers below it. -/
def layerSignatureOffset (layer : Layer) : Nat :=
  ((List.ofFn layerSignatureByteCount).take layer.val).sum

/-- The signature's fields, read where `SignatureFields.toBytes` writes them. -/
def Signature.fields (signature : Signature) : SignatureFields :=
  let bytes := signature.bytes.toList
  let fors := (bytes.drop 18).take forsOpeningByteCount
  let layers := bytes.drop (18 + forsOpeningByteCount)
  ⟨ofLittleEndianBytes 18 (bytes.take 18),
    fun tree ↦ ForsTreeOpening.ofBytes
      ((fors.drop (forsTreeOpeningByteCount * tree.val)).take forsTreeOpeningByteCount),
    fun layer ↦ LayerSignature.ofBytes layer
      ((layers.drop (layerSignatureOffset layer)).take (layerSignatureByteCount layer))⟩

/-! #### Addresses (`doc/lean_sphincs` §sec:address) -/

/-- FIPS 205's address types (§4.2), WOTS+C's encoding, and the key derivation, which FIPS 205 has
none of. -/
inductive AddressType where
  /-- `WOTS_HASH = 0`: a step of a chain. -/
  | wotsHash
  /-- `WOTS_PK = 1`: a one-time key's leaf, the hash of its chain ends. -/
  | wotsPublicKey
  /-- `TREE = 2`: a node of a tree of the hypertree. -/
  | tree
  /-- `FORS_TREE = 3`: a leaf or a node of a FORS tree. -/
  | forsTree
  /-- `FORS_ROOTS = 4`: the FORS public key, the hash of the roots. -/
  | forsRoots
  /-- `WOTS_PRF = 5`: the start of a chain. -/
  | wotsPrf
  /-- `FORS_PRF = 6`: the secret of a FORS leaf. -/
  | forsPrf
  /-- `7`: a WOTS+C encoding. -/
  | wotsEncoding
  /-- `9`: the derivation of `PK.seed` and `SK.prf` from `SK.seed`. -/
  | keys
deriving DecidableEq

def AddressType.word : AddressType → Nat
  | .wotsHash => 0
  | .wotsPublicKey => 1
  | .tree => 2
  | .forsTree => 3
  | .forsRoots => 4
  | .wotsPrf => 5
  | .forsPrf => 6
  | .wotsEncoding => 7
  | .keys => 9

/-- `ADRSc`, FIPS 205's compressed address of its SHA2 sets, 22 bytes: the layer `l`, the tree
`τ`, the type, the key pair `e` and two words, whose meaning the type gives (`hashDomainFields`,
`keygenDomainFields`). -/
structure Address where
  layer : BitVec 8
  tree : BitVec 64
  addressType : AddressType
  keyPair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32
deriving DecidableEq

/-- The 22 address bytes `BE_8(l) ‖ BE_64(τ) ‖ BE_8(type) ‖ BE_32(e) ‖ BE_32(w_2) ‖ BE_32(w_3)`. -/
def Address.toBytes (address : Address) : HashInput :=
  bigEndianBytes 1 address.layer ++ bigEndianBytes 8 address.tree ++
    [UInt8.ofNat address.addressType.word] ++ bigEndianBytes 4 address.keyPair ++
    bigEndianBytes 4 address.word2 ++ bigEndianBytes 4 address.word3

/-- `enc(l, τ, type, e, w_2, w_3)`, an address from its integer fields. -/
def makeAddress (layer tree : Nat) (addressType : AddressType) (keyPair word2 word3 : Nat) :
    Address :=
  ⟨BitVec.ofNat 8 layer, BitVec.ofNat 64 tree, addressType, BitVec.ofNat 32 keyPair,
    BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

/-- The address of the one-time key `(layer, tree, leaf)` of type `addressType`, with its two
words. -/
def keyAddress (addressType : AddressType) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (word2 word3 : Nat) : Address :=
  makeAddress layer.val tree.val addressType leaf.val word2 word3

/-- The address of FORS instance `index`, that of its bottom key `K_0(idx)`, of type
`addressType`, with its two words. -/
def forsAddress (addressType : AddressType) (index : Index) (word2 word3 : Nat) : Address :=
  keyAddress addressType 0 (treeOfIndex 0 index) (leafOfIndex 0 index) word2 word3

/-- The hash domains of `F`, `H` and `T_l`; the secrets' `PRF` calls use `KeygenDomain`. -/
inductive HashDomain where
  /-- The step leaving position `step` of chain `chainIndex` of the one-time key
  `(layer, tree, leaf)`. -/
  | chain (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (chainIndex : ChainIndex)
      (step : ChainStep)
  /-- The one-time key's leaf, the hash of its chain ends. -/
  | leaf (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
  /-- Node `nodeIndex` at height `height` of tree `tree` of layer `layer`. -/
  | node (layer : Layer) (tree : TreeIndex) (height : Nat) (nodeIndex : Nat)
  | encoding (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
  /-- Leaf `forsLeaf` of FORS tree `forsTree` of instance `index`, the hash of its secret. -/
  | forsLeaf (index : Index) (forsTree : ForsTreeIndex) (forsLeaf : ForsLeafIndex)
  /-- Node `node` at height `height` (`1` to `a`, the root) of FORS tree `forsTree` of instance
  `index`. -/
  | forsNode (index : Index) (forsTree : ForsTreeIndex) (height : Nat) (node : Nat)
  /-- The FORS public key of instance `index`, the hash of its trees' roots. -/
  | forsRoots (index : Index)
deriving DecidableEq

/-- The address of node `node` at height `height` of FORS tree `forsTree` of instance `index`,
height `0` its leaves: the height in `w_2`, the node's index among all the instance's nodes of its
height, `2^(a - height) κ + node`, in `w_3`. -/
def forsNodeAddress (index : Index) (forsTree : ForsTreeIndex) (height node : Nat) : Address :=
  forsAddress .forsTree index height (forsTree.val * 2 ^ (forsTreeHeight - height) + node)

/-- The address of a hash domain (§sec:address). A one-time key's: `keyAddress`, a chain step with
its chain in `w_2` and the position it leaves in `w_3`. A node of the hypertree: its layer and
tree, key pair `0`, its height in `w_2` and its index in its tree in `w_3`. FORS:
`forsNodeAddress`, the leaves at height `0`; the roots' hash, type `FORS_ROOTS`. -/
def hashDomainFields : HashDomain → Address
  | .chain layer tree leaf chainIndex step =>
      keyAddress .wotsHash layer tree leaf chainIndex.val step.val
  | .leaf layer tree leaf => keyAddress .wotsPublicKey layer tree leaf 0 0
  | .node layer tree height nodeIndex => makeAddress layer.val tree.val .tree 0 height nodeIndex
  | .encoding layer tree leaf => keyAddress .wotsEncoding layer tree leaf 0 0
  | .forsLeaf index forsTree forsLeaf => forsNodeAddress index forsTree 0 forsLeaf.val
  | .forsNode index forsTree height node => forsNodeAddress index forsTree height node
  | .forsRoots index => forsAddress .forsRoots index 0 0

/-- The secrets, one SHAKE256 call on `SK.seed` each: `oneTimeKey` the starts of the chains of a
one-time key, `forsTree` the secrets of the leaves of a FORS tree. -/
inductive KeygenDomain where
  | oneTimeKey (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
  | forsTree (index : Index) (forsTree : ForsTreeIndex)
deriving DecidableEq

/-- A one-time key's chain starts' address, type `WOTS_PRF`: the key's; a FORS tree's secrets',
type `FORS_PRF`: the instance's, `2^a κ` in `w_3`. -/
def keygenDomainFields : KeygenDomain → Address
  | .oneTimeKey layer tree leaf => keyAddress .wotsPrf layer tree leaf 0 0
  | .forsTree index forsTree => forsAddress .forsPrf index 0 (forsTree.val * 2 ^ forsTreeHeight)

/-- `PK.seed ‖ ADRS ‖ M`, the input of every addressed hash. -/
def addressedHashInput (publicSeed : PublicParameter) (address : Address) (payload : HashInput) :
    HashInput :=
  littleEndianBytes 18 publicSeed ++ address.toBytes ++ payload

/-- The scheme's tag, the 11 ASCII bytes of `leanSPHINCS`. -/
def seedTag : HashInput := [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43, 0x53]

/-- `ctx`, the context string the message is framed under: the 40 ASCII bytes of
`leanSPHINCS:n18:h8.8.10:k28a10:w4v72T142`. -/
def contextString : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43,
    0x53, 0x3a, 0x6e, 0x31, 0x38, 0x3a, 0x68, 0x38, 0x2e, 0x38,
    0x2e, 0x31, 0x30, 0x3a, 0x6b, 0x32, 0x38, 0x61, 0x31, 0x30,
    0x3a, 0x77, 0x34, 0x76, 0x37, 0x32, 0x54, 0x31, 0x34, 0x32]

/-- `M' = 0x00 ‖ len(ctx) ‖ ctx ‖ M`, 78 bytes, pure SLH-DSA's framing, which `PRF_msg` and
`H_msg` hash. -/
def framedMessage (message : Message) : HashInput :=
  [0x00, UInt8.ofNat contextString.length] ++ contextString ++ message.bytes.toList

/-! #### The message digest: two calls, `m = 39` bytes -/

/-- `m`, the bytes of `H_msg`: `35 + 3 + 1 = 39`. -/
def digestByteCount : Nat := 39
/-- `⌈k a / 8⌉ = 35`, the bytes of the FORS message `md`. -/
def forsMessageByteCount : Nat := 35
/-- `⌈(h - h_0) / 8⌉ = 3`, the bytes of the tree index. -/
def treeIndexByteCount : Nat := 3
/-- `⌈h_0 / 8⌉ = 1`, the bytes of the bottom leaf index. -/
def leafIndexByteCount : Nat := 1

/-- The Keccak-256 calls that give them, `⌈39 / 32⌉ = 2`. -/
def digestCallCount : Nat := 2

/-- A digest call `i`, which its counter carries. -/
abbrev DigestCall := Fin digestCallCount

instance : NeZero digestCallCount := ⟨by decide⟩

/-- `H_msg`'s `m` bytes, `g_0` the low byte (little-endian, as `littleEndianBytes` lays them out).
-/
abbrev MessageDigest := BitVec (8 * digestByteCount)

/-- `D_0 ‖ D_1` as one little-endian number, call `0` in the low `256` bits. -/
def digestValue (outputs : DigestCall → HashOutput) : Nat :=
  (List.ofFn fun call : DigestCall ↦ (outputs call).toNat * 2 ^ (256 * call.val)).sum

/-- `Trunc_m(D_0 ‖ D_1)`, the first 39 bytes of the calls. -/
def truncateMessageDigest (outputs : DigestCall → HashOutput) : MessageDigest :=
  BitVec.ofNat (8 * digestByteCount) (digestValue outputs)

def messageDigestByte (digest : MessageDigest) (position : Nat) : Nat :=
  (digest.extractLsb' (8 * position) 8).toNat

/-- Bit `position` of the digest, each byte's most significant bit first: `digest[p / 8] >>
(7 - p % 8) & 1`. -/
def messageDigestBit (digest : MessageDigest) (position : Nat) : Nat :=
  messageDigestByte digest (position / 8) / 2 ^ (7 - position % 8) % 2

/-- `toInt`: the `count` bytes from byte `start`, a big-endian integer. -/
def messageDigestBigEndian (digest : MessageDigest) (start count : Nat) : Nat :=
  (List.range count).foldl (fun value j ↦ 256 * value + messageDigestByte digest (start + j)) 0

/-- `idx`: the tree index, the 3 bytes after `md` cut to `h - h_0 = 18` bits, then the bottom leaf,
the last byte cut to `h_0 = 8` bits (FIPS 205 Algorithm 19). -/
def digestIndex (digest : MessageDigest) : Index :=
  ⟨messageDigestBigEndian digest forsMessageByteCount treeIndexByteCount % 2 ^ 18 * 2 ^ 8 +
      messageDigestBigEndian digest (forsMessageByteCount + treeIndexByteCount)
        leafIndexByteCount % 2 ^ 8, by
    have htree := Nat.mod_lt
      (messageDigestBigEndian digest forsMessageByteCount treeIndexByteCount)
      (show 2 ^ 18 > 0 by decide)
    have hleaf := Nat.mod_lt
      (messageDigestBigEndian digest (forsMessageByteCount + treeIndexByteCount)
        leafIndexByteCount) (show 2 ^ 8 > 0 by decide)
    change _ < 2 ^ 26
    omega⟩

/-- `s_κ`, the `a` bits of `md` from bit `a κ`, most significant first: `base_2b(md, a, k)`
(FIPS 205 Algorithms 4 and 19). -/
def digestForsLeaves (digest : MessageDigest) : ForsTreeIndex → ForsLeafIndex := fun forsTree =>
  forsLeafOfNat ((List.range forsTreeHeight).foldl
    (fun value j ↦ 2 * value + messageDigestBit digest (forsTreeHeight * forsTree.val + j)) 0)

/-! #### The target-sum code

`v = 72` chunks of `w = 2` bits covering the 144 digest bits, read as FIPS 205's `base_2b` reads
them, and the code is the words of digit sum `T = 142`. -/

namespace TargetSum

abbrev Valid (x : Encoding) : Prop := digitSum x = targetSum

/-- `base_2b(D, w, v)` (FIPS 205 Algorithm 4): digit `i` is bits `6 - 2 (i mod 4)` and
`7 - 2 (i mod 4)` of byte `⌊i / 4⌋` of the digest, each byte's most significant bits first. -/
def base2bDigits (digest : Digest) : Encoding := fun i =>
  (digest.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) winternitzBits).toFin

def decodeDigest (digest : Digest) : Option Encoding :=
  if Valid (base2bDigits digest) then some (base2bDigits digest) else none

end TargetSum

/-! ### Hash chains and Merkle paths

leanXMSS's `HashSig.OverPermutation.walkChain` and `HashSig.OverPermutation.foldPath`, on `n`-byte
values. -/

/-- `steps` steps of a hash chain from position `start`: the step leaving position
`t < stepFunctionCount` is `step t`, and a walk past position `stepFunctionCount` gives `0`. -/
def walkChain {m : Type → Type} [Monad m] {stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → Digest → m Digest) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← walkChain step start steps value
      if h : start + steps < stepFunctionCount then step ⟨start + steps, h⟩ previous else pure 0

/-- Fold the leaf at index `leafIndex` and its path, the sibling at level `l` being
`siblingAtLevel l`, up `levels` levels: the node at level `l + 1` is
`node l (leafIndex / 2^(l + 1))` of its children in index order. -/
def foldPath {m : Type → Type} [Monad m] (node : Nat → Nat → HashInput → m Digest)
    (leafIndex : Nat) (siblingAtLevel : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | l + 1, value => do
      let current ← foldPath node leafIndex siblingAtLevel l value
      node l (leafIndex / 2 ^ (l + 1))
        (if leafIndex.testBit l then nodePayload (siblingAtLevel l) current
          else nodePayload current (siblingAtLevel l))

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

namespace Verification

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation (sequenceFin keccakHash)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Trunc_18(H(PK.seed ‖ ADRS ‖ M))` at an address. -/
def addressedHash (publicSeed : PublicParameter) (address : Address) (payload : HashInput) :
    m Digest := do
  return truncateHash (← keccakHash π (addressedHashInput publicSeed address payload))

/-- `F`, `H` and `T_l` at a hash domain's address. -/
abbrev tweakableHash (publicSeed : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest :=
  addressedHash π publicSeed (hashDomainFields domain) payload

/-! #### The one-time signature -/

/-- Chain `i` of the one-time key `(layer, tree, leaf)`: the step onto position `t + 1` carries
step `t` (a step's address carries the position it leaves). -/
def chainWalk (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (chainIndex : ChainIndex) : Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHash π publicSeed (.chain layer tree leaf chainIndex step) (littleEndianBytes 18 value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChain (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (chainIndex : ChainIndex) (digit : WinternitzDigit) (value : Digest) :
    m Digest :=
  chainWalk π publicSeed layer tree leaf chainIndex digit.val (chainLength - 1 - digit.val) value

/-- The one-time leaf: `T_v` of the `v` chain ends. -/
def leafHash (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash π publicSeed (.leaf layer tree leaf) (digestsPayload endpoints)

/-- `Enc(K, M, c)`: `Trunc_18(H(PK.seed ‖ ADRS_enc(K) ‖ M ‖ BE_32(c)))`, 62 bytes, decoded. -/
def encode (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) (counter : EncodingCounter) :
    m (Option Encoding) := do
  let digest ← tweakableHash π publicSeed (.encoding layer tree leaf)
    (littleEndianBytes 18 message ++ bigEndianBytes 4 counter)
  return TargetSum.decodeDigest digest

/-- `Wots.leaf`: the leaf a claimed one-time signature of `M` recovers, or nothing if the counter
does not encode `M`. -/
def otsLeaf (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) (counter : EncodingCounter)
    (values : ChainIndex → Digest) : m (Option Digest) := do
  let some encoding ← encode π publicSeed layer tree leaf message counter | return none
  let endpoints ← sequenceFin fun chainIndex =>
    recoverChain π publicSeed layer tree leaf chainIndex (encoding chainIndex) (values chainIndex)
  let value ← leafHash π publicSeed layer tree leaf endpoints
  return some value

/-! #### The hypertree -/

/-- `Tree.fold`: fold the key's leaf value and a path into its tree's root, the node at height
`z + 1` hashing its children in index order. -/
def treeFold (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (path : Nat → Digest) : Nat → Digest → m Digest :=
  foldPath
    (fun level nodeIndex ↦ tweakableHash π publicSeed (.node layer tree (level + 1) nodeIndex))
    leaf.val path

/-! #### FORS -/

/-- A FORS leaf: `F` of its secret. -/
def forsLeafHash (publicSeed : PublicParameter) (index : Index) (forsTree : ForsTreeIndex)
    (leaf : ForsLeafIndex) (secret : Digest) : m Digest :=
  tweakableHash π publicSeed (.forsLeaf index forsTree leaf) (littleEndianBytes 18 secret)

/-- The root of a FORS tree an opening reaches: the leaf hashed, then folded up its `a` path
nodes, the node at height `z + 1` hashing its children in index order. -/
def forsTreeRecover (publicSeed : PublicParameter) (index : Index) (forsTree : ForsTreeIndex)
    (leaf : ForsLeafIndex) (opening : ForsTreeOpening) : m Digest := do
  let value ← forsLeafHash π publicSeed index forsTree leaf opening.secret
  foldPath
    (fun level node ↦ tweakableHash π publicSeed (.forsNode index forsTree (level + 1) node))
    leaf.val (fun level ↦ if h : level < forsTreeHeight then opening.path ⟨level, h⟩ else 0)
    forsTreeHeight value

/-- `T_k` of the roots: the FORS public key. -/
def forsPublicKey (publicSeed : PublicParameter) (index : Index)
    (roots : ForsTreeIndex → Digest) : m Digest :=
  tweakableHash π publicSeed (.forsRoots index) (digestsPayload roots)

/-- `fors_pkFromSig`: the FORS public key an opening reaches at the digest's leaves, `T_k` of the
roots its trees reach. -/
def forsRecover (publicSeed : PublicParameter) (index : Index)
    (leaves : ForsTreeIndex → ForsLeafIndex) (opening : ForsTreeIndex → ForsTreeOpening) :
    m Digest := do
  let roots ← sequenceFin fun forsTree =>
    forsTreeRecover π publicSeed index forsTree (leaves forsTree) (opening forsTree)
  forsPublicKey π publicSeed index roots

/-! #### The message digest -/

/-- **`X = R ‖ PK.seed ‖ PK.root ‖ M'`**, the 132 bytes `H_msg` hashes, `M'` the framed message
(`framedMessage`). -/
def messageDigestInput (randomizer : Randomizer) (publicSeed : PublicParameter) (root : Digest)
    (message : Message) : HashInput :=
  littleEndianBytes 18 randomizer ++ littleEndianBytes 18 publicSeed ++ littleEndianBytes 18 root ++
    framedMessage message

/-- Digest call `i`, `D_i = H(X ‖ 0x01^i)`, untruncated: `D_0 = H(X)` and `D_1 = H(X ‖ 0x01)`. -/
def messageDigestCall (randomizer : Randomizer) (publicSeed : PublicParameter) (root : Digest)
    (message : Message) (call : DigestCall) : m HashOutput :=
  keccakHash π (messageDigestInput randomizer publicSeed root message ++ List.replicate call.val 1)

/-- `H_msg(R, PK.seed, PK.root, M')`, the key's. -/
def messageDigest (publicKey : PublicKeyFields) (randomizer : Randomizer) (message : Message) :
    m MessageDigest := do
  let outputs ← sequenceFin fun call =>
    messageDigestCall π randomizer publicKey.publicSeed publicKey.root message call
  return truncateMessageDigest outputs

/-! #### Verification -/

def layerPath (signature : SignatureFields) (layer : Layer) (level : Nat) : Digest :=
  if h : level < layerHeight layer then (signature.layers layer).authenticationPath ⟨level, h⟩
  else 0

/-- The walk up the hypertree, `layersLeft + 1` layers from the top: at layer
`l = d - 1 - layersLeft`, whose one-time key `K_l(idx)` signs `message` (the FORS public key at the
bottom, the root of the tree below above it), recover the one-time leaf and fold its path; the top
layer's root is the result. -/
def verifyLayers (publicSeed : PublicParameter) (index : Index) (signature : SignatureFields) :
    Nat → Digest → m (Option Digest)
  | 0, _ => pure none
  | layersLeft + 1, message => do
      if hlayer : layersLeft < layerCount then
        let layer : Layer := ⟨layerCount - 1 - layersLeft, by omega⟩
        let tree := treeOfIndex layer index
        let leaf := leafOfIndex layer index
        let some value ← otsLeaf π publicSeed layer tree leaf message
            (signature.layers layer).counter (signature.layers layer).chainValues
          | return none
        let root ← treeFold π publicSeed layer tree leaf (layerPath signature layer)
          (layerHeight layer) value
        if layersLeft = 0 then
          return some root
        else
          verifyLayers publicSeed index signature layersLeft root
      else
        pure none

/-- `Ver` on the key's and the signature's fields: compute the digest, recover the FORS public key,
walk the layers up (the one-time leaf, the path) and compare with `PK.root`. -/
def verifyFields (publicKey : PublicKeyFields) (message : Message) (signature : SignatureFields) :
    m Bool := do
  let digest ← messageDigest π publicKey signature.randomizer message
  let index := digestIndex digest
  let forsKey ← forsRecover π publicKey.publicSeed index (digestForsLeaves digest)
    signature.forsOpening
  let some root ← verifyLayers π publicKey.publicSeed index signature layerCount forsKey
    | return false
  return decide (root = publicKey.root)

/-- **`Ver(pk, m, σ)`**: `verifyFields` on the key's and the signature's fields. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool :=
  verifyFields π publicKey.fields message signature.fields

end Verification

/-- **leanSPHINCS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (Verification.verify (m := Id) LeanVM.Semantics.keccakF1600 publicKey message signature)

namespace KeyGenerationAndSigning

open Verification
open HashSig.OverPermutation (sequenceFin keccakHash shake256)
open LeanVM.Semantics (KeccakState)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-! #### The key -/

/-- What `slh_keygen_internal` takes. -/
structure ExpandedKey where
  /-- `SK.seed`, the secret key. -/
  secretSeed : SecretKey
  /-- `SK.prf`, 32 bytes. -/
  secretPrfKey : HashOutput
  /-- `PK.seed`. -/
  publicSeed : PublicParameter

/-- `ADRS_keys = enc(0, 0, 9, 0, 0, 0)`, the address of the key derivation. -/
def keysAddress : Address :=
  makeAddress 0 0 .keys 0 0 0

/-- The 18 bytes in the place of `PK.seed` in the key derivation: the scheme's tag, six zeros, and
the height of the subtree the key keeps, its whole top tree, `h_{d-1} = 10`. -/
def keyDerivationPrefix : HashInput :=
  seedTag ++ List.replicate 6 0 ++ [UInt8.ofNat (layerHeight topLayer)]

/-- `leanSPHINCS ‖ 0^6 ‖ 10 ‖ ADRS_keys ‖ SK.seed`, 72 bytes. -/
def keyDerivationInput (secretSeed : SecretKey) : HashInput :=
  keyDerivationPrefix ++ keysAddress.toBytes ++ secretSeed.bytes.toList

/-- The key's expansion: `PK.seed ‖ SK.prf`, the first `18 + 32` bytes of SHAKE256 of
`keyDerivationInput`. -/
def expandKey (secretSeed : SecretKey) : m ExpandedKey := do
  let output ← shake256 π (keyDerivationInput secretSeed) (18 + 32)
  return ⟨secretSeed, ofLittleEndianBytes 32 ((output.drop 18).take 32),
    ofLittleEndianBytes 18 (output.take 18)⟩

/-- `count` secrets, `n` bytes each: SHAKE256 of `PK.seed ‖ ADRS ‖ SK.seed` at their address, read
to `18 count` bytes, secret `i` its bytes `18 i` to `18 i + 17`. -/
def secrets (key : ExpandedKey) (domain : KeygenDomain) (count : Nat) : m (Fin count → Digest) :=
  digestsOfPayload count <$> shake256 π
    (addressedHashInput key.publicSeed (keygenDomainFields domain) key.secretSeed.bytes.toList)
    (18 * count)

/-- `PRF_msg(SK.prf, opt_rand, M') = Trunc_18(H(SK.prf ‖ opt_rand ‖ M'))`, 128 bytes. -/
def prfMessage (secretPrfKey : HashOutput) (optionalRandomness : Digest) (message : Message) :
    m Randomizer := do
  return truncateHash (← keccakHash π (littleEndianBytes 32 secretPrfKey ++
    littleEndianBytes 18 optionalRandomness ++ framedMessage message))

/-! #### Trees -/

def levelNode (levels : List (List Digest)) (level index : Nat) : Digest :=
  (levels.getD level []).getD index 0

/-- The levels from `below`, at height `height`, up `remaining` levels: `below` first, then node
`j` of the level above hashing nodes `2j` and `2j + 1` (`node (height + 1) j children`). -/
def merkleLevelsFrom (node : Nat → Nat → HashInput → m Digest) (height : Nat)
    (below : List Digest) : Nat → m (List (List Digest))
  | 0 => pure [below]
  | remaining + 1 => do
      let above ← (List.range (below.length / 2)).mapM fun j ↦
        node (height + 1) j (nodePayload (below.getD (2 * j) 0) (below.getD (2 * j + 1) 0))
      return below :: (← merkleLevelsFrom node (height + 1) above remaining)

/-- The levels of a tree `height` levels over `leaves`, the leaves first, each level hashed left
to right before the next. -/
def merkleLevels (node : Nat → Nat → HashInput → m Digest) (leaves : List Digest)
    (height : Nat) : m (List (List Digest)) :=
  merkleLevelsFrom node 0 leaves height

/-! #### One-time keys and the hypertree -/

/-- The starts of the 72 chains of the one-time key `(layer, tree, leaf)`, one SHAKE256 call. -/
def otsSecrets (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) :
    m (ChainIndex → Digest) :=
  secrets π key (.oneTimeKey layer tree leaf) chainCount

def otsPublicLeaf (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) :
    m Digest := do
  let secrets ← otsSecrets π key layer tree leaf
  let endpoints ← sequenceFin fun chainIndex =>
    chainWalk π key.publicSeed layer tree leaf chainIndex 0 (chainLength - 1) (secrets chainIndex)
  leafHash π key.publicSeed layer tree leaf endpoints

def otsSignFrom (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (message : Digest) : Nat → Nat → m (Option (EncodingCounter × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, counter => do
      match ← encode π key.publicSeed layer tree leaf message
          (BitVec.ofNat counterBits counter) with
      | some encoding => do
          let secrets ← otsSecrets π key layer tree leaf
          let values ← sequenceFin fun chainIndex =>
            chainWalk π key.publicSeed layer tree leaf chainIndex 0 (encoding chainIndex).val
              (secrets chainIndex)
          return some (BitVec.ofNat counterBits counter, values)
      | none => otsSignFrom key layer tree leaf message attempts (counter + 1)

/-- `Wots.sign`: the least admissible counter below `C_max`, then the opened chain values. -/
def otsSign (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (message : Digest) : m (Option (EncodingCounter × (ChainIndex → Digest))) :=
  otsSignFrom π key layer tree leaf message encodingAttemptLimit 0

/-- The levels of tree `tree` of layer `layer`, its leaves first (each a one-time key's leaf,
computed in leaf order) and its root last. -/
def treeLevels (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) :
    m (List (List Digest)) := do
  let leaves ← (List.range (2 ^ layerHeight layer)).mapM fun leaf ↦
    otsPublicLeaf π key layer tree (leafOfNat leaf)
  merkleLevels
    (fun height nodeIndex ↦ tweakableHash π key.publicSeed (.node layer tree height nodeIndex))
    leaves (layerHeight layer)

/-! #### FORS -/

/-- `fors_skGen`: the secrets of the `2^a` leaves of tree `κ`, one SHAKE256 call. -/
def forsSecrets (key : ExpandedKey) (index : Index) (forsTree : ForsTreeIndex) :
    m (ForsLeafIndex → Digest) :=
  secrets π key (.forsTree index forsTree) (2 ^ forsTreeHeight)

/-- FORS tree `forsTree` of instance `index`, built once: its secrets, its leaves, its levels; its
root, and its opening at `leaf`. -/
def forsTreeOpen (key : ExpandedKey) (index : Index) (forsTree : ForsTreeIndex)
    (leaf : ForsLeafIndex) : m (Digest × ForsTreeOpening) := do
  let secrets ← forsSecrets π key index forsTree
  let leafHashes ← (List.range (2 ^ forsTreeHeight)).mapM fun s ↦
    forsLeafHash π key.publicSeed index forsTree (forsLeafOfNat s) (secrets (forsLeafOfNat s))
  let levels ← merkleLevels
    (fun height node ↦ tweakableHash π key.publicSeed (.forsNode index forsTree height node))
    leafHashes forsTreeHeight
  return (levelNode levels forsTreeHeight 0,
    ⟨secrets leaf, fun z ↦ levelNode levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩)

/-- `fors_sign` and the FORS public key: every tree of instance `index` built once, in tree order,
then `T_k` of their roots; the key and the opening at the digest's leaves. -/
def forsOpen (key : ExpandedKey) (index : Index) (leaves : ForsTreeIndex → ForsLeafIndex) :
    m (Digest × (ForsTreeIndex → ForsTreeOpening)) := do
  let trees ← sequenceFin fun forsTree => forsTreeOpen π key index forsTree (leaves forsTree)
  let forsKey ← forsPublicKey π key.publicSeed index fun forsTree => (trees forsTree).1
  return (forsKey, fun forsTree => (trees forsTree).2)

/-! #### Key generation and signing -/

/-- `slh_keygen_internal`: the public key's fields, `PK.seed` and the root of the top tree (tree
`0` of the top layer, that of `K_{d-1}(0)`), with the top tree's levels, which signing reuses. -/
def keygenInternal (key : ExpandedKey) : m (PublicKeyFields × List (List Digest)) := do
  let top ← treeLevels π key topLayer 0
  return (⟨key.publicSeed, levelNode top (layerHeight topLayer) 0⟩, top)

/-- **`Gen`**: the public key of `SK.seed`, the bytes of `keygenInternal`'s. -/
def keygen (secretKey : SecretKey) : m PublicKey := do
  let key ← expandKey π secretKey
  let (publicKey, _) ← keygenInternal π key
  return publicKey.toPublicKey

/-- Layer `l`'s one-time signature of `message` with `K_l(idx)` (`Wots.sign`), then the key's
tree's levels, built here below the top layer and `top` (key generation's) at it: the layer's
signature with the key's path, and the tree's root, which the layer above signs. -/
def signLayer (key : ExpandedKey) (top : List (List Digest)) (index : Index) (layer : Layer)
    (message : Digest) : m (Option (LayerSignature layer × Digest)) := do
  let tree := treeOfIndex layer index
  let leaf := leafOfIndex layer index
  let some (counter, values) ← otsSign π key layer tree leaf message | return none
  let levels ← if layer = topLayer then pure top else treeLevels π key layer tree
  return some (⟨counter, values, fun z ↦ levelNode levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩,
    levelNode levels (layerHeight layer) 0)

def layerSignatures (bottom : LayerSignature 0) (middle : LayerSignature 1)
    (top : LayerSignature 2) : (layer : Layer) → LayerSignature layer
  | ⟨0, _⟩ => bottom
  | ⟨1, _⟩ => middle
  | ⟨2, _⟩ => top
  | ⟨_ + 3, h⟩ => absurd h (by unfold layerCount; omega)

/-- `slh_sign_internal`, deterministic (`opt_rand = PK.seed`):
key generation's top tree and public key, the randomizer `R = PRF_msg(SK.prf, PK.seed, M')`, the
digest's index and leaves, the FORS instance built once (its key and its opening), then the layers
from the bottom up, each signing what the layer below gives: the FORS public key at the bottom,
the root of the tree below above it. -/
def signWithExpandedKey (key : ExpandedKey) (message : Message) : m (Option SignatureFields) := do
  let (publicKey, top) ← keygenInternal π key
  let randomizer ← prfMessage π key.secretPrfKey key.publicSeed message
  let digest ← messageDigest π publicKey randomizer message
  let index := digestIndex digest
  let (forsKey, forsOpening) ← forsOpen π key index (digestForsLeaves digest)
  let some (bottom, bottomRoot) ← signLayer π key top index 0 forsKey | return none
  let some (middle, middleRoot) ← signLayer π key top index 1 bottomRoot | return none
  let some (topSignature, _) ← signLayer π key top index 2 middleRoot | return none
  return some ⟨randomizer, forsOpening, layerSignatures bottom middle topSignature⟩

/-- `Sign` on the signature's fields: the key's expansion (`expandKey`), then `slh_sign_internal`
(`signWithExpandedKey`). -/
def signFields (secretKey : SecretKey) (message : Message) : m (Option SignatureFields) := do
  let key ← expandKey π secretKey
  signWithExpandedKey π key message

/-- **`Sign`**: the signature is the bytes of its fields. -/
def sign (secretKey : SecretKey) (message : Message) : m (Option Signature) :=
  Option.map SignatureFields.toSignature <$> signFields π secretKey message

end KeyGenerationAndSigning

/-! ## Forgeries -/

structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Rpm Rpm.SufCma

/-- leanSPHINCS in the generic SUF-CMA game, over `π` (`queryPermutation`): a uniform secret key,
its public key, the deterministic signer, the verifier, and the winning condition: a forgery the
signer did not return (`SignerReturnedForgery`). The signature limit is the end statement's bound on
the signing requests. -/
def sufCmaScheme :
    Scheme SecretKey PublicKey SecretKey Message (Option Signature) Forgery where
  sampleSeed := sampleSecretKey
  generateKeys secretKey :=
    (·, secretKey) <$> KeyGenerationAndSigning.keygen queryPermutation secretKey
  sign sk message := KeyGenerationAndSigning.sign queryPermutation sk message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (¬SignerReturnedForgery id log forgery.message forgery.signature)

end RandomPermutationModel

/-! ### The end statement -/

section EndStatement

open Rpm.SufCma

/-- The additive constant of leanSPHINCS's bound, in units of `2^-143`. -/
def securitySlack : Nat := 2 ^ 19

/-- **leanSPHINCS in the random-permutation model**: an adversary that itself makes at most `q`
calls of `π` and `π⁻¹` and at most `N = 1,182,000,000` signing requests forges with probability at
most `(q + 2^19) / 2^143` (`StronglyUnforgeable` at 143 bits). The signer's hashing, its WOTS+C
counter search included, key generation and the forgery's verification are not charged to `q`.
Keys, messages and signatures are bytes, the secret key uniform: a forgery may be any
`signatureByteCount = 9930` bytes the signer did not return for its message. Proved by
`Sphincs.leanSphincsStronglyUnforgeable`. A key past its signature limit, which the signer does not
count, is not covered: keeping within it is the key holder's duty. -/
abbrev LeanSphincsStronglyUnforgeable : Prop :=
  StronglyUnforgeable RandomPermutationModel.sufCmaScheme signatureLimit securitySlack 143

end EndStatement

end Sphincs

end
