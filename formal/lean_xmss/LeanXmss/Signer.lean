module

public import Statement.LeanXmss
public import Common.Shake256

/-!
# leanXMSS's key generation and signer

What `signature-kat` and `scheme-vectors` run on the crate's known answer, beside the verifier of
`Statement/LeanXmss.lean`, whose parameters, hashes and helpers it uses. No theorem reads it.

* The secret key is the 32-byte seed `S` (`SecretKey`). The secrets derive with SHAKE256 over the
  same permutation `π` as the hash (`shake256`). `P || SK.prf = SHAKE256(keysTag || A_keys || S)`
  read to `20 + 32` bytes, `keysTag` the scheme's name and the key's first and last leaf index, `0`
  and `2^32 - 1`; the starts of key `e`'s chains are `SHAKE256(P || A_prf(e) || S)` read to `20 v`
  bytes. Key generation and every signature derive them, and the root, from `S`.
* Signing: `R0 = Truncate_20(H(SK.prf || P || M' || BE_32(e)))`, then the least `c < 2^32` such
  that the message digest under `R0 + c mod 2^160`, both read big endian, is a codeword.
-/

@[expose] public section

namespace HashSig.OverPermutation

/-- Node `index` at level `level` of the Merkle tree over the leaves `leaf i`: the node at level
`l + 1` is `node l index` of its two children. -/
def buildTree {m : Type → Type} [Monad m] (leaf : Nat → m Digest)
    (node : Nat → Nat → HashInput → m Digest) : Nat → Nat → m Digest
  | 0, index => leaf index
  | l + 1, index => do
      let left ← buildTree leaf node l (2 * index)
      let right ← buildTree leaf node l (2 * index + 1)
      node l index (nodePayload left right)

end HashSig.OverPermutation

namespace LeanXmss

open HashSig

/-- Randomizer trials per one-time signature, `A_max`. -/
def randomizerAttemptLimit : Nat := 2 ^ 32

/-- **The secret key** `S`, 32 bytes, which every secret derives from. -/
structure SecretKey where
  bytes : Vector UInt8 32
deriving DecidableEq

/-- `"leanXMSS" || 0^4 || BE_32(first) || BE_32(last)`, the 20 bytes that sit where `P` sits in
the keys' derivation: the scheme's name and the key's first and last leaf index, `0` and
`2^32 - 1`. -/
def keysTag : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0, 0, 0] ++ bigEndian 4 0 ++
    bigEndian 4 (lifetime - 1)

/-- The secret seed's derivations: the keys `P || SK.prf`, and the chain starts of a one-time
key. -/
inductive KeygenDomain where
  | keys
  | oneTimeKey (key : LeafIndex)
deriving DecidableEq

/-- A derivation's address, at layer and tree `0`: type `9` is the keys'; type `5` is FIPS 205's
chain start. -/
def keygenDomainAddress : KeygenDomain → HashInput
  | .keys => address 0 0 9
  | .oneTimeKey key => address 0 0 5 key

section Derivation

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `P || SK.prf = SHAKE256(keysTag || A_keys || S)`, read to `20 + 32` bytes: the public
parameter and the randomizer's key. -/
def deriveKeys (secretKey : SecretKey) : m (PublicParameter × List UInt8) := do
  let bytes ← shake256 π (keysTag ++ keygenDomainAddress .keys ++ secretKey.bytes.toList) (20 + 32)
  return (ofLittleEndianBytes 20 (bytes.take 20), bytes.drop 20)

end Derivation

namespace KeyGenerationAndSigning

open Verification HashSig.OverPermutation
open LeanVM.Semantics (KeccakState)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The starts of the `v` chains of a one-time key, `SHAKE256(P || A_prf(e) || S)` read to `20 v`
bytes: chain `i` starts at bytes `20 i` to `20 i + 19`. -/
def otsSecrets (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    m (ChainIndex → Digest) := do
  let bytes ← shake256 π (hasherInput parameter (keygenDomainAddress (.oneTimeKey key))
    secretKey.bytes.toList) (20 * chainCount)
  return digestsOfPayload chainCount bytes

def oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    m (ChainIndex → Digest) := do
  let secrets ← otsSecrets π parameter key secretKey
  sequenceFin fun chainIndex =>
    chainWalk π parameter key chainIndex 0 (chainLength - 1) (secrets chainIndex)

/-- `R0 + c`, the randomizers read as big-endian numbers, modulo `2^160`. -/
def randomizerTrial (randomizerBase : Randomizer) (trial : Nat) : Randomizer :=
  let reverse (value : Randomizer) : Randomizer :=
    ofLittleEndianBytes 20 (littleEndianBytes 20 value).reverse
  reverse (reverse randomizerBase + BitVec.ofNat digestBits trial)

def otsSignFrom (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (secretKey : SecretKey) (message : Message) (randomizerBase : Randomizer) :
    Nat → Nat → m (Option (Randomizer × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomizer := randomizerTrial randomizerBase trial
      let digest ← messageDigest π parameter root key message randomizer
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecrets π parameter key secretKey
          let values ← sequenceFin fun chainIndex =>
            chainWalk π parameter key chainIndex 0 (encoding chainIndex).val (secrets chainIndex)
          return some (randomizer, values)
      | none => otsSignFrom parameter root key secretKey message randomizerBase attempts (trial + 1)

/-- `R0 = Truncate_20(H(SK.prf || P || M' || BE_32(e)))`, 116 bytes, the first randomizer of a
message at leaf index `e`. -/
def randomizerBaseOf (prfKey : List UInt8) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) : m Randomizer := do
  return truncateHash (← keccakHash π (prfKey ++ littleEndianBytes 20 parameter ++
    framedMessage message ++ bigEndian 4 key.val))

/-- `Ots.sign`: derive `R0`, take the least admissible trial, then open the chains. -/
def otsSign (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest) (key : LeafIndex)
    (secretKey : SecretKey) (message : Message) :
    m (Option (Randomizer × (ChainIndex → Digest))) := do
  let randomizerBase ← randomizerBaseOf π prfKey parameter message key
  otsSignFrom π parameter root key secretKey message randomizerBase randomizerAttemptLimit 0

/-- Node `nodeIndex` at level `level` of the tree, from the one-time keys below it: node `j` of
level `level` is above the leaf indices `idx` with `idx / 2^level = j`. -/
def treeNode (parameter : PublicParameter) (secretKey : SecretKey) : Nat → Nat → m Digest :=
  buildTree (fun nodeIndex ↦ do
      let key : LeafIndex := ⟨nodeIndex % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash π parameter key (← oneTimePublicKey π parameter key secretKey))
    fun level nodeIndex ↦ tweakableHash π parameter (.node (level + 1) nodeIndex)

/-- The path of key `e`: at each level, the sibling of the node above `e`. -/
def treePath (parameter : PublicParameter) (secretKey : SecretKey) (key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    treeNode π parameter secretKey level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- `Gen` on the public key's fields: derive the public parameter and build the tree. -/
def keygenFields (secretKey : SecretKey) : m PublicKeyFields := do
  let (parameter, _) ← deriveKeys π secretKey
  let root ← treeNode π parameter secretKey logLifetime 0
  return ⟨root, parameter⟩

/-- **`Gen`**: the public key of a secret key, the bytes of its fields. -/
def keygen (secretKey : SecretKey) : m PublicKey :=
  PublicKeyFields.toPublicKey <$> keygenFields π secretKey

/-- `Sign` at leaf index `idx` with the secret key, `P`, `SK.prf` and the root: key `idx` signs
`m`, and the signature carries `idx` and the key's path. -/
def signWithKeys (secretKey : SecretKey) (parameter : PublicParameter) (prfKey : List UInt8)
    (root : Digest) (leafIndex : LeafIndex) (message : Message) : m (Option SignatureFields) := do
  let some (randomizer, values) ← otsSign π parameter prfKey root leafIndex secretKey message
    | return none
  let path ← treePath π parameter secretKey leafIndex
  return some ⟨leafIndex, randomizer, values, path⟩

/-- `Sign` at leaf index `idx` on the signature's fields: derive `P`, `SK.prf` and the root as key
generation does, then sign with them. -/
def signFields (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    m (Option SignatureFields) := do
  let (parameter, prfKey) ← deriveKeys π secretKey
  let root ← treeNode π parameter secretKey logLifetime 0
  signWithKeys π secretKey parameter prfKey root leafIndex message

/-- **`Sign`** at leaf index `idx`: the signature is the bytes of its fields. -/
def sign (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    m (Option Signature) :=
  Option.map SignatureFields.toSignature <$> signFields π secretKey leafIndex message

end KeyGenerationAndSigning

end LeanXmss

end
