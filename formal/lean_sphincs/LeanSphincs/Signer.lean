module

public import Statement.LeanSphincs
public import Common.Shake256

/-!
# leanSPHINCS's key generation and signer

What `signature-kat` runs on the crate's known answer, beside the verifier of
`Statement/LeanSphincs.lean`, whose parameters, hashes and helpers it uses. No theorem reads it.

**The signer** makes the deployed signer's hash calls, call for call, from the secret key at each
signature (`sign`): key generation (`keygen`: the key derivation, the kept part of the top tree, the
surrogates), then the call that starts the randomizer, the randomizer search (one digest per
attempt), each FORS tree in tree order (its SHAKE256 secrets, its leaves, its levels), the FORS key,
then per layer from the bottom up the counter search, the chain starts, the chains, and for the two
lower layers the tree rebuilt (its leaves' keys in leaf order, then its levels); the top layer's
path is read from the kept levels and the surrogates. The deployed signer may compute independent
calls in parallel: here they run in that order, with the same calls and inputs.

* A secret key is the 32-byte seed `S` (`SecretKey`). Key generation derives `P ‖ SK.prf`, `20 + 32`
  bytes of SHAKE256, and builds the first `2^b` leaves of the top tree with their levels, `b = 10`
  (`keptHeight`, hypertree pruning); the right siblings of the kept subtree's ancestors at heights
  `b` to `19` are surrogates, secrets of `S`, which the root folds in. The public key is `P ‖ root`,
  40 bytes; what signing reads of key generation is a `SigningKey`.
* The signer starts the randomizer at the first 20 bytes of `Keccak-256(SK.prf ‖ P ‖ M')`, read
  big-endian, and adds 1 modulo `2^160` until the index lands in the kept leaves (`randomizer`).
-/

@[expose] public section

namespace Sphincs

open HashSig (HashInput Message bigEndian address)
open HashSig.OverPermutation (shake256)
open LeanVM.Semantics (KeccakState)

/-! ### Parameters -/

/-- The top layer, `2`. -/
def topLayer : Nat := 2
/-- The top layer's height. -/
def topHeight : Nat := layerHeights.getD topLayer 0

/-- The attempts of each search of the signer: the randomizer and the counter of each of the three
WOTS+C signatures. -/
def attemptLimit : Nat := 2 ^ 32

/-- `b`, the height of the kept part of the top tree: the signer keeps its first `2^b = 1024` leaves
(hypertree pruning). -/
def keptHeight : Nat := 10

/-- The scheme's tag, the 11 ASCII bytes of `leanSPHINCS`. -/
def schemeTag : HashInput := [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43, 0x53]

namespace AddressType

/-- `WOTS_PRF`: the starts of a WOTS+C key's chains. -/
def wotsPrf : Nat := 5
/-- `FORS_PRF`: the secrets of a FORS tree's leaves. -/
def forsPrf : Nat := 6
/-- The surrogates of the top tree above its kept part. -/
def surrogate : Nat := 8
/-- The derivation of `P` and `SK.prf`. -/
def keys : Nat := 9

end AddressType

/-! ### Keys -/

/-- **The secret key**, the 32-byte seed `S`, which every secret derives from. -/
structure SecretKey where
  bytes : Vector UInt8 32
deriving DecidableEq

/-- **The signing key** key generation builds once: the seed, `P`, `SK.prf`, the root, the levels of
the top tree's first `2^b` leaves (the leaves first), and the surrogates, the right siblings of
the kept subtree's ancestors at heights `b` to `19`. -/
structure SigningKey where
  /-- `S`, the seed. -/
  seed : HashInput
  /-- `P`. -/
  publicSeed : HashInput
  /-- `SK.prf`, 32 bytes. -/
  prfKey : HashInput
  /-- The root of the top tree. -/
  root : HashInput
  kept : List (List HashInput)
  surrogates : List HashInput

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-! ### Secrets and trees -/

/-- `count` secrets from one SHAKE256 call on `P ‖ ADRS ‖ S`, `n` bytes each, in order. -/
def secrets (P S : HashInput) (count : Nat) (address : HashInput) : m (List HashInput) :=
  (chunks · valueBytes) <$> shake256 π (P ++ address ++ S) (count * valueBytes)

/-- The levels of a tree of height `height`, the leaves first, each level hashed left to right
before the next: `node z i x` hashes the two children `x` of node `i` at height `z`. -/
def merkleLevels (node : Nat → Nat → HashInput → m HashInput) :
    (height : Nat) → List HashInput → m (List (List HashInput))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkleLevels node height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun i ↦
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      pure (levels ++ [high])

/-! ### WOTS+C -/

/-- The starts of the key's `v` chains: one SHAKE256 call. -/
def wotsSecrets (P S : HashInput) (layer tree leaf : Nat) : m (List HashInput) :=
  secrets π P S chainCount (address layer tree AddressType.wotsPrf leaf)

/-- The key's leaf: each chain walked to its end, then the hash of the ends. -/
def wotsPublicKey (P S : HashInput) (layer tree leaf : Nat) : m HashInput := do
  let starts ← wotsSecrets π P S layer tree leaf
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain π P layer tree leaf i x 0 (chainLength - 1)
  tweakableHash π P (address layer tree AddressType.wotsPublicKey leaf) ends.flatten

/-- The least counter from `c` on whose digits sum to `T`, with the digits, in `attempts` tries. -/
def wotsCounter (P : HashInput) (layer tree leaf : Nat) (M : HashInput) :
    (attempts c : Nat) → m (Option (Nat × List Nat))
  | 0, _ => pure none
  | attempts + 1, c => do
      let x ← digits π P layer tree leaf M (bigEndian 4 c)
      if x.sum = targetSum then pure (some (c, x))
      else wotsCounter P layer tree leaf M attempts (c + 1)

/-- WOTS+C's signature of `M`: the counter, then each chain opened to its digit. -/
def wotsSign (P S : HashInput) (layer tree leaf : Nat) (M : HashInput) : m (Option HashInput) := do
  let some (c, x) ← wotsCounter π P layer tree leaf M attemptLimit 0 | pure none
  let starts ← wotsSecrets π P S layer tree leaf
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain π P layer tree leaf i start 0 (x.getD i 0)
  pure (some (bigEndian 4 c ++ values.flatten))

/-! ### FORS -/

/-- The FORS key and its signature: each tree built once, in tree order (its secrets, one SHAKE256
call, its leaves, its levels), opening its secret `indices[c]` with its path; then the hash of the
roots. -/
def forsSign (P S : HashInput) (tree leaf : Nat) (indices : List Nat) :
    m (HashInput × HashInput) := do
  let (roots, sig) ← indices.zipIdx.foldlM (fun (roots, sig) (s, c) ↦ do
    let node := forsNode π P tree leaf c
    let sk ← secrets π P S (2 ^ forsTreeHeight)
      (address 0 tree AddressType.forsPrf leaf 0 (c * 2 ^ forsTreeHeight))
    let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
    let levels ← merkleLevels node forsTreeHeight leaves
    let path := (List.range forsTreeHeight).map fun z ↦
      (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    pure (roots ++ (levels.getD forsTreeHeight []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten))
    (([] : HashInput), ([] : HashInput))
  let key ← tweakableHash π P (address 0 tree AddressType.forsRoots leaf) roots
  pure (key, sig)

/-! ### Key generation and signing -/

/-- **Key generation** of `S`: `P ‖ SK.prf`, SHAKE256 of `leanSPHINCS ‖ 0^8 ‖ b ‖ ADRS_keys ‖ S`
read to `n + 32` bytes; the levels of the top tree's first `2^b` leaves; the `20 - b` surrogates,
the right siblings of the kept subtree's ancestors at heights `b` to `19`, one SHAKE256 call; and
the root, the kept part's top node folded with the surrogates. -/
def keygenBytes (S : HashInput) : m (HashInput × SigningKey) := do
  let o ← shake256 π (schemeTag ++ List.replicate 8 0 ++ bigEndian 1 keptHeight ++
    address 0 0 AddressType.keys ++ S) (valueBytes + 32)
  let P := o.take valueBytes
  let prf := o.drop valueBytes
  let node := treeNode π P topLayer 0
  let leaves ← (List.range (2 ^ keptHeight)).mapM fun j ↦ wotsPublicKey π P S topLayer 0 j
  let kept ← merkleLevels node keptHeight leaves
  let surrogates ←
    secrets π P S (topHeight - keptHeight) (address topLayer 0 AddressType.surrogate)
  let root ← surrogates.zipIdx.foldlM
    (fun root (surrogate, j) ↦ node (keptHeight + j + 1) 0 (root ++ surrogate))
    ((kept.getD keptHeight []).getD 0 [])
  pure (P ++ root, ⟨S, P, prf, root, kept, surrogates⟩)

/-- **`Gen`**: the public key of a secret key, with what signing reads. -/
def keygen (secretKey : SecretKey) : m (PublicKey × SigningKey) := do
  let (publicKey, signingKey) ← keygenBytes π secretKey.bytes.toList
  pure (PublicKey.ofBytes publicKey, signingKey)

/-- The first randomizer from `R` on (big-endian, modulo `2^(8 n)`) whose index lands in the kept
leaves, with its index and FORS leaf indices, in `attempts` tries. -/
def randomizer (key : SigningKey) (message : HashInput) :
    (attempts R : Nat) → m (Option (HashInput × Nat × List Nat))
  | 0, _ => pure none
  | attempts + 1, R => do
      let (index, indices) ←
        messageDigest π (bigEndian valueBytes R) key.publicSeed key.root message
      if (position index topLayer).2 < 2 ^ keptHeight then
        pure (some (bigEndian valueBytes R, index, indices))
      else randomizer key message attempts ((R + 1) % 2 ^ (8 * valueBytes))

/-- The signature of one layer, its WOTS+C key signing `M`, and the root of its tree: a lower
layer's tree is rebuilt, the top layer's path read from the kept levels and the surrogates. -/
def signLayer (key : SigningKey) (index layer : Nat) (M : HashInput) :
    m (Option (HashInput × HashInput)) := do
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
    let path := (List.range keptHeight).map fun z ↦
      (key.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten ++ key.surrogates.flatten, key.root))

/-- Signing on bytes: a message of 40 bytes, the randomizer from `PRF_msg`, the FORS key and
signature, then the layers from the bottom up, each signing what the layer below gives. -/
def signBytes (key : SigningKey) (message : HashInput) : m (Option HashInput) := do
  if message.length ≠ 40 then pure none else do
    let o ← keccak π (key.prfKey ++ key.publicSeed ++ messageFrame ++ message)
    let some (R, index, indices) ← randomizer π key message attemptLimit (toNat (o.take valueBytes))
      | pure none
    let (tree, leaf) := position index 0
    let (M, fors) ← forsSign π key.publicSeed key.seed tree leaf indices
    let some (sig0, M) ← signLayer π key index 0 M | pure none
    let some (sig1, M) ← signLayer π key index 1 M | pure none
    let some (sig2, _) ← signLayer π key index 2 M | pure none
    pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))

/-- Signing with what key generation built: the signature is the signer's bytes,
`signatureByteCount` of them. -/
def signWithKey (key : SigningKey) (message : Message) : m (Option Signature) :=
  Option.map Signature.ofBytes <$> signBytes π key message.bytes.toList

/-- **`Sign`**: key generation from the secret key, then signing with what it built. -/
def sign (secretKey : SecretKey) (message : Message) : m (Option Signature) := do
  let (_, key) ← keygen π secretKey
  signWithKey π key message

end Algorithms

end Sphincs

end
