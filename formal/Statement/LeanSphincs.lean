module

public import Statement.HashSignatures

/-!
# leanSPHINCS

The scheme specified in `doc/lean_sphincs`: SLH-DSA (FIPS 205) on Keccak-256, with WOTS+C as its
one-time signature, a hypertree of layers of different heights, and a key that keeps a part of its
top tree. Every value is a byte string (`Bytes`) and every hash is Keccak-256 (`keccak`) or SHAKE256
(`shake`) over a permutation `π` of the Keccak state, in any monad.

* `n = 18`: every hash value (`P`, a node, a chain value, a secret, `R`) has 18 bytes. The tweakable
  hash `Th(P, ADRS, x)` is the first 18 bytes of Keccak-256 of `P ‖ ADRS ‖ x` (`tweakableHash`),
  `ADRS` FIPS 205's 22-byte compressed address (`address`) and `x` the 18-byte values concatenated.
* The hypertree has 3 layers, of heights 5, 5 and 18 from the bottom (`layerHeights`): an index has
  28 bits, and names one WOTS+C key on every layer (`position`). FORS has 16 trees of height 10.
  WOTS+C has 36 chains of 16 positions, a codeword's 4-bit digits summing to 340, and a 4-byte
  counter.
* A secret key is the 32-byte seed `S` (`SecretKey`). Key generation for a profile (`Profile`)
  derives `P ‖ SK.prf`, `18 + 32` bytes of SHAKE256, and builds the first `2^b` leaves of the top
  tree with their levels (`b = keptHeight`); the `18 - b` nodes above them are surrogates,
  secrets of `S`, which the root folds in. The public key is `P ‖ root`, 36 bytes, and the signing
  key keeps what signing reads (`SigningKey`).
* A message `m` has 36 bytes and is framed as pure SLH-DSA frames it under the 40-byte context
  `leanSPHINCS:n18:h5.5.18:k16a10w16v36T340` (`messageFrame`). The digest of `m` under the
  randomizer `R` is one Keccak-256 call on `R ‖ P ‖ root ‖ M'`, 132 bytes (`messageDigest`): its
  first 160 bits are the 16 FORS leaf indices, then a 28-bit index. The signer starts the
  randomizer at `PRF_msg = Keccak-256(SK.prf ‖ P ‖ M')` and grinds it until the index lands in the
  kept leaves (`randomizer`).
* A signature, 5646 bytes (`signatureByteCount`), is `R`, then per FORS tree its leaf's secret and
  path, then per layer from the bottom up the WOTS+C counter, the 36 chain values and the path.

**The signer** makes the deployed signer's hash calls, call for call, from a signing key key
generation built once (`keygen`, `sign`): the randomizer search, the digest, each FORS tree in tree
order (its SHAKE256 secrets, its leaves, its levels), the FORS key, then per layer from the bottom up
the counter search, the chain starts, the chains, and for the two lower layers the tree rebuilt
(its leaves' keys in leaf order, then its levels); the top layer's path is read from the kept levels
and the surrogates. The deployed signer may compute independent calls in parallel: here they run in
that order, with the same calls and inputs.

Then the SUF-CMA game of `Statement/SufCma.lean` for each profile, and the end statement
`Sphincs.LeanSphincsStronglyUnforgeable`, proved by `Sphincs.leanSphincsStronglyUnforgeable`
(`lean_sphincs`).
-/

@[expose] public section

namespace Sphincs

open HashSig (Message)
open LeanVM.Semantics (KeccakState)

/-- A byte string. -/
abbrev Bytes := List UInt8

/-! ### Parameters -/

/-- `n`, the bytes of a hash value. -/
def valueBytes : Nat := 18
/-- The heights of the three layers' trees, the bottom layer first: 28 in all. -/
def layerHeights : List Nat := [5, 5, 18]
/-- The top layer, `2`, and its height, `18`. -/
def topLayer : Nat := 2
def topHeight : Nat := 18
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
/-- The bytes of a signature: `n + k (a + 1) n + Σ_l (4 + v n + h_l n) = 5646`. -/
def signatureByteCount : Nat :=
  valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes +
    (layerHeights.map fun h ↦ 4 + chainCount * valueBytes + h * valueBytes).sum
/-- The attempts of each search of the signer: the randomizer and the counter of each of the three
WOTS+C signatures. -/
def attemptLimit : Nat := 2 ^ 32

/-- **A pruning profile**: the signer keeps the first `2^b` leaves of the top tree (hypertree
pruning). -/
inductive Profile where
  /-- `b = 10`, up to 340,000 signatures. -/
  | standard
  /-- `b = 18`, the whole top tree, up to 32,610,000 signatures. -/
  | automated
deriving DecidableEq

/-- `b`, the height of the kept part of the top tree. -/
def Profile.keptHeight : Profile → Nat
  | .standard => 10
  | .automated => 18

/-- The signatures a key makes at most: the end statement's limit on the signing requests. -/
def Profile.signatureLimit : Profile → Nat
  | .standard => 340000
  | .automated => 32610000

/-- The scheme's tag, the 11 ASCII bytes of `leanSPHINCS`. -/
def schemeTag : Bytes := [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43, 0x53]

/-- The context of a message, the 40 ASCII bytes of `leanSPHINCS:n18:h5.5.18:k16a10w16v36T340`: the
parameter set. -/
def contextString : Bytes :=
  [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43,
    0x53, 0x3a, 0x6e, 0x31, 0x38, 0x3a, 0x68, 0x35, 0x2e, 0x35,
    0x2e, 0x31, 0x38, 0x3a, 0x6b, 0x31, 0x36, 0x61, 0x31, 0x30,
    0x77, 0x31, 0x36, 0x76, 0x33, 0x36, 0x54, 0x33, 0x34, 0x30]

/-- FIPS 205's pure framing of a message under the context: `0x00 ‖ len(ctx) ‖ ctx`, the bytes
before the message in `M'`. -/
def messageFrame : Bytes := [0x00, 0x28] ++ contextString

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
/-- `WOTS_PRF`: the starts of a WOTS+C key's chains. -/
def wotsPrf : Nat := 5
/-- `FORS_PRF`: the secrets of a FORS tree's leaves. -/
def forsPrf : Nat := 6
/-- A WOTS+C encoding. -/
def encoding : Nat := 7
/-- The surrogates of the top tree above its kept part. -/
def surrogate : Nat := 8
/-- The derivation of `P` and `SK.prf`. -/
def keys : Nat := 9

end AddressType

/-! ### Bytes -/

/-- `x` on `width` bytes, big-endian (FIPS 205's `toByte`). -/
def bigEndian (width x : Nat) : Bytes :=
  (List.range width).reverse.map fun i ↦ (x / 256 ^ i).toUInt8

/-- The number of a byte string, big-endian (FIPS 205's `toInt`). -/
def toNat (x : Bytes) : Nat := x.foldl (fun value byte ↦ 256 * value + byte.toNat) 0

/-- `x` cut into chunks of `size > 0` bytes, the last one shorter if `size` does not divide its
length: chunk `i` is bytes `size i` to `size i + size - 1`. -/
def chunks (x : Bytes) (size : Nat) : List Bytes :=
  (List.range ((x.length + size - 1) / size)).map fun i ↦ (x.drop (size * i)).take size

/-- FIPS 205's compressed address `ADRSc`, 22 bytes: the layer (1 byte, counted from the bottom), the
tree (8), the type (1), then the key pair and two words (4 each), big-endian. -/
def address (layer tree type : Nat) (keyPair word2 word3 : Nat := 0) : Bytes :=
  bigEndian 1 layer ++ bigEndian 8 tree ++ bigEndian 1 type ++ bigEndian 4 keyPair ++
    bigEndian 4 word2 ++ bigEndian 4 word3

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **Keccak-256** over `π`: the 32 bytes of the digest. -/
def keccak (data : Bytes) : m Bytes :=
  LeanVM.Protocol.KeccakHash.digestBytes <$> LeanVM.Protocol.KeccakHash.keccak256With π data

/-- **SHAKE256** over `π`, read to `length` bytes. -/
def shake (data : Bytes) (length : Nat) : m Bytes :=
  HashSig.OverPermutation.shake256 π data length

/-- `Th(P, ADRS, x)`: the first `n` bytes of Keccak-256 of `P ‖ ADRS ‖ x`. -/
def tweakableHash (P address x : Bytes) : m Bytes :=
  (·.take valueBytes) <$> keccak π (P ++ address ++ x)

/-- `count` secrets from one SHAKE256 call on `P ‖ ADRS ‖ S`, `n` bytes each, in order. -/
def secrets (P S : Bytes) (count : Nat) (address : Bytes) : m (List Bytes) :=
  (chunks · valueBytes) <$> shake π (P ++ address ++ S) (count * valueBytes)

/-- The levels of a tree of height `height`, the leaves first, each level hashed left to right
before the next: `node z i x` hashes the two children `x` of node `i` at height `z`. -/
def merkleLevels (node : Nat → Nat → Bytes → m Bytes) :
    (height : Nat) → List Bytes → m (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkleLevels node height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun i ↦
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      pure (levels ++ [high])

/-- The root a leaf's value and its path reach: the sibling at height `z` first, the node at height
`z + 1` hashing its children in index order. -/
def climb (node : Nat → Nat → Bytes → m Bytes) (value : Bytes) (index : Nat) (path : List Bytes) :
    m Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-! #### WOTS+C: a key of `v` chains, at `(layer, tree, leaf)` -/

/-- Chain `i` of the key from position `start` to `stop`: the step leaving position `j` hashes at the
address carrying the chain `i` and the position `j`. -/
def chain (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat) : m Bytes :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ tweakableHash π P (address layer tree AddressType.chain leaf i j) value) value

/-- The `v` digits of what the key signs under a counter, 4 bits each, the most significant first, of
Keccak-256 of `P ‖ ADRS ‖ M ‖ counter`. -/
def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : m (List Nat) := do
  let h ← toNat <$> keccak π (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter)
  pure ((List.range chainCount).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16)

/-- The starts of the key's `v` chains: one SHAKE256 call. -/
def wotsSecrets (P S : Bytes) (layer tree leaf : Nat) : m (List Bytes) :=
  secrets π P S chainCount (address layer tree AddressType.wotsPrf leaf)

/-- The key's leaf: each chain walked to its end, then the hash of the ends. -/
def wotsPublicKey (P S : Bytes) (layer tree leaf : Nat) : m Bytes := do
  let starts ← wotsSecrets π P S layer tree leaf
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain π P layer tree leaf i x 0 (chainLength - 1)
  tweakableHash π P (address layer tree AddressType.wotsPublicKey leaf) ends.flatten

/-- The least counter from `c` on whose digits sum to `T`, with the digits, in `attempts` tries. -/
def wotsCounter (P : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    (attempts c : Nat) → m (Option (Nat × List Nat))
  | 0, _ => pure none
  | attempts + 1, c => do
      let x ← digits π P layer tree leaf M (bigEndian 4 c)
      if x.sum = targetSum then pure (some (c, x))
      else wotsCounter P layer tree leaf M attempts (c + 1)

/-- WOTS+C's signature of `M`: the counter, then each chain opened to its digit. -/
def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : m (Option Bytes) := do
  let some (c, x) ← wotsCounter π P layer tree leaf M attemptLimit 0 | pure none
  let starts ← wotsSecrets π P S layer tree leaf
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain π P layer tree leaf i start 0 (x.getD i 0)
  pure (some (bigEndian 4 c ++ values.flatten))

/-- The leaf a WOTS+C signature of `M` reaches, or nothing if its counter does not encode `M`. -/
def wotsPublicKeyFromSignature (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) :
    m (Option Bytes) := do
  let x ← digits π P layer tree leaf M (sig.take 4)
  if x.sum ≠ targetSum then pure none else do
    let ends ← (chunks (sig.drop 4) valueBytes).zipIdx.mapM fun (value, i) ↦
      chain π P layer tree leaf i value (x.getD i 0) (chainLength - 1)
    some <$> tweakableHash π P (address layer tree AddressType.wotsPublicKey leaf) ends.flatten

/-- Node `i` at height `z` of tree `tree` of layer `layer`. -/
def treeNode (P : Bytes) (layer tree : Nat) : Nat → Nat → Bytes → m Bytes :=
  fun z i x ↦ tweakableHash π P (address layer tree AddressType.tree 0 z i) x

/-! #### FORS: `k` trees of `2^a` secrets under the leaf `(tree, leaf)` of the bottom layer -/

/-- Node `i` at height `z` of FORS tree `c`, height `0` its leaves: the height in `word2`, the
node's index among the instance's nodes of its height, `2^(a - z) c + i`, in `word3`. -/
def forsNode (P : Bytes) (tree leaf c : Nat) : Nat → Nat → Bytes → m Bytes :=
  fun z i x ↦
    tweakableHash π P (address 0 tree AddressType.forsTree leaf z (c * 2 ^ (forsTreeHeight - z) + i))
      x

/-- The FORS key and its signature: each tree built once, in tree order (its secrets, one SHAKE256
call, its leaves, its levels), opening its secret `indices[c]` with its path; then the hash of the
roots. -/
def forsSign (P S : Bytes) (tree leaf : Nat) (indices : List Nat) : m (Bytes × Bytes) := do
  let (roots, sig) ← indices.zipIdx.foldlM (fun (roots, sig) (s, c) ↦ do
    let node := forsNode π P tree leaf c
    let sk ← secrets π P S (2 ^ forsTreeHeight)
      (address 0 tree AddressType.forsPrf leaf 0 (c * 2 ^ forsTreeHeight))
    let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
    let levels ← merkleLevels node forsTreeHeight leaves
    let path := (List.range forsTreeHeight).map fun z ↦
      (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    pure (roots ++ (levels.getD forsTreeHeight []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten))
    (([] : Bytes), ([] : Bytes))
  let key ← tweakableHash π P (address 0 tree AddressType.forsRoots leaf) roots
  pure (key, sig)

/-- The FORS key a FORS signature reaches at the leaf indices. -/
def forsPublicKeyFromSignature (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) :
    m Bytes := do
  let roots ← (indices.zip (chunks sig ((forsTreeHeight + 1) * valueBytes))).zipIdx.mapM
    fun ((s, opening), c) ↦ do
      let node := forsNode π P tree leaf c
      let leafHash ← node 0 s (opening.take valueBytes)
      climb node leafHash s (chunks (opening.drop valueBytes) valueBytes)
  tweakableHash π P (address 0 tree AddressType.forsRoots leaf) roots.flatten

/-! #### The message digest: FIPS 205's `H_msg`, one call -/

/-- **`R ‖ P ‖ root ‖ M'`**, the 132 bytes the digest hashes, `M'` the framed message. -/
def messageDigestInput (R P root message : Bytes) : Bytes :=
  R ++ P ++ root ++ messageFrame ++ message

/-- The index of the bottom leaf (28 bits: the tree's 23, then the leaf's 5) and the `k` FORS leaf
indices of the digest of `message`: its first 20 bytes are the indices, `a` bits each, the most
significant first; then bytes 20 to 22 and byte 23 give the tree and the leaf, big-endian, as FIPS
205's Algorithm 19 reads them. -/
def messageDigest (R P root message : Bytes) : m (Nat × List Nat) := do
  let d ← keccak π (messageDigestInput R P root message)
  let bits := toNat (d.take 20)
  let index := toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5
  pure (index, (List.range forsTreeCount).map fun c ↦
    bits / 2 ^ (160 - forsTreeHeight * (c + 1)) % 2 ^ forsTreeHeight)

end Algorithms

/-- `(tree, leaf)` of the WOTS+C key that index `index` names at a layer: the index's bits above
the layers below, split at the layer's height. -/
def position (index layer : Nat) : Nat × Nat :=
  let e := index / 2 ^ (layerHeights.take layer).sum
  (e / 2 ^ layerHeights.getD layer 0, e % 2 ^ layerHeights.getD layer 0)

/-! ### Keys and signatures -/

/-- **The secret key**, the 32-byte seed `S`, which every secret derives from. -/
structure SecretKey where
  bytes : Vector UInt8 32
deriving DecidableEq

/-- A uniform secret key. -/
def sampleSecretKey : Rpm.Coins SecretKey :=
  SecretKey.mk <$> HashSig.uniformBytes 32

/-- **The public key**: `P ‖ root`, 36 bytes. -/
structure PublicKey where
  bytes : Vector UInt8 36
deriving DecidableEq

/-- The public key of 36 bytes (zeros past their end). -/
def PublicKey.ofBytes (bytes : Bytes) : PublicKey :=
  ⟨Vector.ofFn fun i ↦ bytes.getD i 0⟩

/-- **A signature**: `signatureByteCount` bytes. -/
structure Signature where
  bytes : Vector UInt8 signatureByteCount
deriving DecidableEq

/-- The signature of `signatureByteCount` bytes (zeros past their end). -/
def Signature.ofBytes (bytes : Bytes) : Signature :=
  ⟨Vector.ofFn fun i ↦ bytes.getD i 0⟩

/-- **The signing key** key generation builds once: the seed, `P`, `SK.prf`, the root, the kept
height `b`, the levels of the top tree's first `2^b` leaves (the leaves first), and the surrogates
above them. -/
structure SigningKey where
  /-- `S`, the seed. -/
  seed : Bytes
  /-- `P`. -/
  publicSeed : Bytes
  /-- `SK.prf`, 32 bytes. -/
  prfKey : Bytes
  /-- The root of the top tree. -/
  root : Bytes
  /-- `b`. -/
  keptHeight : Nat
  kept : List (List Bytes)
  surrogates : List Bytes

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-! ### Key generation, signing, verification -/

/-- **Key generation** of `S` for the kept height `b`: `P ‖ SK.prf`, SHAKE256 of
`leanSPHINCS ‖ 0^6 ‖ b ‖ ADRS_keys ‖ S` read to `n + 32` bytes; the levels of the top tree's first
`2^b` leaves; the `18 - b` surrogates above them, one SHAKE256 call; and the root, the kept part's
top node folded with the surrogates. The public key `P ‖ root` depends on `b`. -/
def keygenBytes (S : Bytes) (b : Nat) : m (Bytes × SigningKey) := do
  let o ← shake π (schemeTag ++ List.replicate 6 0 ++ bigEndian 1 b ++ address 0 0 AddressType.keys ++ S)
    (valueBytes + 32)
  let P := o.take valueBytes
  let prf := o.drop valueBytes
  let node := treeNode π P topLayer 0
  let leaves ← (List.range (2 ^ b)).mapM fun j ↦ wotsPublicKey π P S topLayer 0 j
  let kept ← merkleLevels node b leaves
  let surrogates ← if b < topHeight then
      secrets π P S (topHeight - b) (address topLayer 0 AddressType.surrogate)
    else pure []
  let root ← surrogates.zipIdx.foldlM
    (fun root (surrogate, j) ↦ node (b + j + 1) 0 (root ++ surrogate))
    ((kept.getD b []).getD 0 [])
  pure (P ++ root, ⟨S, P, prf, root, b, kept, surrogates⟩)

/-- **`Gen`**: the public key and the signing key of a secret key, for a profile. -/
def keygen (secretKey : SecretKey) (profile : Profile) : m (PublicKey × SigningKey) := do
  let (publicKey, signingKey) ← keygenBytes π secretKey.bytes.toList profile.keptHeight
  pure (PublicKey.ofBytes publicKey, signingKey)

/-- The first randomizer from `R` on (big-endian, modulo `2^(8 n)`) whose index lands in the kept
leaves, with its index and FORS leaf indices, in `attempts` tries. -/
def randomizer (key : SigningKey) (message : Bytes) :
    (attempts R : Nat) → m (Option (Bytes × Nat × List Nat))
  | 0, _ => pure none
  | attempts + 1, R => do
      let (index, indices) ← messageDigest π (bigEndian valueBytes R) key.publicSeed key.root message
      if (position index topLayer).2 < 2 ^ key.keptHeight then
        pure (some (bigEndian valueBytes R, index, indices))
      else randomizer key message attempts ((R + 1) % 2 ^ (8 * valueBytes))

/-- The signature of one layer, its WOTS+C key signing `M`, and the root of its tree: a lower
layer's tree is rebuilt, the top layer's path read from the kept levels and the surrogates. -/
def signLayer (key : SigningKey) (index layer : Nat) (M : Bytes) : m (Option (Bytes × Bytes)) := do
  let (tree, leaf) := position index layer
  let some wots ← wotsSign π key.publicSeed key.seed layer tree leaf M | pure none
  if layer < topLayer then
    let height := layerHeights.getD layer 0
    let leaves ← (List.range (2 ^ height)).mapM fun j ↦
      wotsPublicKey π key.publicSeed key.seed layer tree j
    let levels ← merkleLevels (treeNode π key.publicSeed layer tree) height leaves
    let path := (List.range height).map fun z ↦ (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten, (levels.getD height []).getD 0 []))
  else
    let path := (List.range key.keptHeight).map fun z ↦
      (key.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten ++ key.surrogates.flatten, key.root))

/-- Signing on bytes: a message of 36 bytes, the randomizer from `PRF_msg`, the FORS key and
signature, then the layers from the bottom up, each signing what the layer below gives. -/
def signBytes (key : SigningKey) (message : Bytes) : m (Option Bytes) := do
  if message.length ≠ 36 then pure none else do
    let o ← keccak π (key.prfKey ++ key.publicSeed ++ messageFrame ++ message)
    let some (R, index, indices) ← randomizer π key message attemptLimit (toNat (o.take valueBytes))
      | pure none
    let (tree, leaf) := position index 0
    let (M, fors) ← forsSign π key.publicSeed key.seed tree leaf indices
    let some (sig0, M) ← signLayer π key index 0 M | pure none
    let some (sig1, M) ← signLayer π key index 1 M | pure none
    let some (sig2, _) ← signLayer π key index 2 M | pure none
    pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))

/-- **`Sign`**: the signature is the signer's bytes, `signatureByteCount` of them. -/
def sign (key : SigningKey) (message : Message) : m (Option Signature) :=
  Option.map Signature.ofBytes <$> signBytes π key message.bytes.toList

/-- One layer of the verifier: the root that the layer's signature `sig` reaches from `M`. -/
def verifyLayer (P : Bytes) (index layer : Nat) (M sig : Bytes) : m (Option Bytes) := do
  let (tree, leaf) := position index layer
  let some pk ← wotsPublicKeyFromSignature π P layer tree leaf M
      (sig.take (4 + chainCount * valueBytes))
    | pure none
  some <$> climb (treeNode π P layer tree) pk leaf
    (chunks (sig.drop (4 + chainCount * valueBytes)) valueBytes)

/-- Verification on bytes: the lengths, the digest, the FORS key, then the layers from the bottom
up, and the top layer's root compared with the public key's. -/
def verifyBytes (pk message sig : Bytes) : m Bool := do
  if pk.length ≠ 2 * valueBytes ∨ message.length ≠ 36 ∨ sig.length ≠ signatureByteCount then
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

/-! ## Forgeries -/

structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Rpm Rpm.SufCma

/-- leanSPHINCS with a profile in the generic SUF-CMA game, over `π` (`queryPermutation`): a uniform
secret key, key generation for the profile, the signer, the verifier, and the winning condition: a
forgery the signer did not return (`SignerReturnedForgery`). -/
def sufCmaScheme (profile : Profile) :
    Scheme SecretKey PublicKey SigningKey Message (Option Signature) Forgery where
  sampleSeed := sampleSecretKey
  generateKeys secretKey := keygen queryPermutation secretKey profile
  sign key message := sign queryPermutation key message
  verify pk forgery := verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (¬SignerReturnedForgery id log forgery.message forgery.signature)

end RandomPermutationModel

/-! ### The end statement -/

section EndStatement

open Rpm.SufCma

/-- The additive constant of leanSPHINCS's bound, in units of `2^-143`: below the 829 calls of `π`
that a verification makes. -/
def securitySlack : Nat := 815

/-- **leanSPHINCS in the random-permutation model**, for a profile: an adversary that itself makes at
most `q` calls of `π` and `π⁻¹` and at most the profile's limit of signing requests (340,000 for
`standard`, 32,610,000 for `automated`) forges with probability at most `(q + 815) / 2^143`
(`StronglyUnforgeable` at 143 bits). Key generation, the signer's hashing, its searches included, and
the forgery's verification are not charged to `q`. Keys, messages and signatures are bytes, the
secret key uniform: a forgery may be any `signatureByteCount = 5646` bytes the signer did not return
for its message. Proved by `Sphincs.leanSphincsStronglyUnforgeable`. A key past its profile's limit,
which the signer does not count, is not covered: keeping within it is the key holder's duty. -/
abbrev LeanSphincsStronglyUnforgeable (profile : Profile) : Prop :=
  StronglyUnforgeable (RandomPermutationModel.sufCmaScheme profile) profile.signatureLimit
    securitySlack 143

end EndStatement

end Sphincs

end
