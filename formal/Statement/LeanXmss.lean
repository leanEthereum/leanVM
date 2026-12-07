module

public import Statement.HashSignatures

/-!
# leanXMSS

The leanXMSS scheme (key generation, signing, verification, hashing with
Keccak-256 over a permutation `π`), on what it shares with leanSPHINCS
(`Statement/HashSignatures.lean`, namespace `HashSig`), the SUF-CMA game of `Statement/SufCma.lean`
instantiated with it, and the end statement
`LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable`, proved by
`XmssSecurity.leanXmss_rpm_security` (`lean_xmss`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

/-!
## leanXMSS

The scheme specified in `doc/lean_xmss`: one Merkle tree of height 32 over the `2^32` WOTS+C
one-time keys. A leaf index `idx < 2^32` signs with key `idx`.

* Secret keys, messages, public keys and signatures are 32, 32, 32 and 1556 bytes (`SecretKey`,
  `Message`, `PublicKey`, `Signature`); the algorithms read and write the fields
  (`PublicKeyFields`, `SignatureFields`).
* WOTS+C: 64 chains of 4 positions. A 16-byte digest is read as 64 base-4 digits, little endian,
  one per chain; it is a codeword when they sum to 133.
* Every hash input is `P || A || payload`: the 16-byte public parameter, leanXMSS's 16-byte address
  `lo (4 bytes) || hi (3 bytes) || (type + 32 step) || 0^64`, then the payload. A chain step's
  address carries the step but not the chain, whose index follows the value in the payload.
* `H` is the leanVM hash, Keccak-256 on the bytes of its input, over a permutation `π` of the Keccak
  state (`keccakHash`): in the end statement (the last section) the random permutation.
* The secret key is the 32-byte seed `S_0`. Every secret derives from `S = H("leanXMSS" || S_0)`,
  all 32 bytes, and `P` from `S` and the key's first and last leaf index, `0` and `2^32 - 1`; key
  generation and every signature derive both from `S_0`.
* Signing a message `M` with key `e`: `R0 = Th(P, A_rnd(e), S || M)`, then the least `c < 2^32`
  such that `Th(P, A_msg(e), M || (R0 + c))` is a codeword.
-/

namespace LeanXmss

open HashSig

/-! ### leanXMSS's parameters, types and hash-input layout -/

/-- `v`, the chains of a one-time key. -/
def chainCount : Nat := 64
/-- `T`, the sum of a codeword's `v` digits. -/
def targetSum : Nat := 133
/-- `h`, the height of the tree. -/
def logLifetime : Nat := 32
def lifetime : Nat := 2 ^ logLifetime
/-- Randomizer trials per one-time signature, `A_max`. -/
def randomizerAttemptLimit : Nat := 2 ^ 32

/-- `idx`, a leaf index: the one-time key that signs at it, and that key's leaf of the tree. -/
abbrev LeafIndex := Fin lifetime
/-- `i`, a chain of a one-time key. -/
abbrev ChainIndex := Fin chainCount
/-- A pair of chains `(2t, 2t + 1)`, `t < 32`: one seed derivation. -/
abbrev ChainPairIndex := Fin (chainCount / 2)
/-- The `v` digits a codeword assigns to the chains: how far each chain is opened. -/
abbrev Encoding := ChainIndex → WinternitzDigit

/-- **The secret key** `S_0`, 32 bytes, which every secret derives from. The deployed key also
holds the public parameter and levels 10 to 32 of the tree, and serializes level 10 (`2^22`
nodes), hashes that this signer computes again. -/
structure SecretKey where
  bytes : Vector UInt8 32
deriving DecidableEq

/-- A uniform secret key. -/
noncomputable def sampleSecretKey : ProbComp SecretKey :=
  SecretKey.mk <$> ($ᵗ Vector UInt8 32)

/-- The public key's fields, the root then `P`. -/
structure PublicKeyFields where
  /-- The Merkle root over the key's one-time public keys. -/
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-- The fields' 32 bytes: the root, then the parameter. -/
def PublicKeyFields.toBytes (fields : PublicKeyFields) : List UInt8 :=
  littleEndianBytes 16 fields.root ++ littleEndianBytes 16 fields.parameter

/-- **The public key**: 32 bytes, read by `PublicKey.fields`, written by
`PublicKeyFields.toPublicKey`. -/
structure PublicKey where
  bytes : Vector UInt8 32
deriving DecidableEq

/-- The public key whose bytes are the fields'. -/
def PublicKeyFields.toPublicKey (fields : PublicKeyFields) : PublicKey :=
  ⟨Vector.ofFn fun i ↦ fields.toBytes.getD i 0⟩

/-- The public key's fields, read where `PublicKeyFields.toBytes` writes them. -/
def PublicKey.fields (publicKey : PublicKey) : PublicKeyFields :=
  ⟨ofLittleEndianBytes 16 (publicKey.bytes.toList.take 16),
    ofLittleEndianBytes 16 (publicKey.bytes.toList.drop 16)⟩

/-- A signature's fields: the leaf index, the randomizer, the chain values, then the path. -/
structure SignatureFields where
  leafIndex : LeafIndex
  /-- The randomizer `R0 + c` that makes the message digest a codeword. -/
  randomizer : Randomizer
  /-- Chain `i` opened to its codeword digit. -/
  chainValues : ChainIndex → Digest
  /-- The siblings from the leaf up to the root, one per level. -/
  authenticationPath : Fin logLifetime → Digest
deriving DecidableEq

/-- The fields' bytes, `LE_32(idx) || rho || y_0 || ... || y_{v-1} || pi_0 || ... || pi_{h-1}`
(`doc/lean_xmss` §sec:scheme). -/
def SignatureFields.toBytes (fields : SignatureFields) : List UInt8 :=
  littleEndianBytes 4 (BitVec.ofNat 32 fields.leafIndex.val) ++
    littleEndianBytes 16 fields.randomizer ++
    digestsPayload fields.chainValues ++ digestsPayload fields.authenticationPath

/-- A signature's bytes, `4 + 16 (1 + v + h) = 1556`. -/
def signatureByteCount : Nat := 4 + 16 * (1 + chainCount + logLifetime)

/-- **A signature**: `signatureByteCount` bytes, read by `Signature.fields`, written by
`SignatureFields.toSignature`. -/
structure Signature where
  bytes : Vector UInt8 signatureByteCount
deriving DecidableEq

/-- The signature whose bytes are the fields' (`signatureByteCount` of them). -/
def SignatureFields.toSignature (fields : SignatureFields) : Signature :=
  ⟨Vector.ofFn fun i ↦ fields.toBytes.getD i 0⟩

/-- The signature's fields, read where `SignatureFields.toBytes` writes them. -/
def Signature.fields (signature : Signature) : SignatureFields :=
  let bytes := signature.bytes.toList
  let leafIndex := ofLittleEndianBytes 4 (bytes.take 4)
  ⟨⟨leafIndex.toNat, leafIndex.isLt⟩, ofLittleEndianBytes 16 ((bytes.drop 4).take 16),
    digestsOfPayload chainCount ((bytes.drop 20).take (16 * chainCount)),
    digestsOfPayload logLifetime (bytes.drop (20 + 16 * chainCount))⟩

/-- A hash call's address `A`, field by field; `addressBytes` lays it out in 16 bytes. -/
structure TweakFields where
  /-- The hash call's type. -/
  tag : BitVec 5
  /-- The chain step, for a chain's hash. -/
  step : BitVec 3
  /-- The high field, `24` bits, which each hash type fills (`hashDomainFields`). -/
  hi : BitVec 24
  /-- The low field, `32` bits, likewise (a key or node index). -/
  lo : BitVec 32
deriving DecidableEq

/-- The 16 address bytes `lo || hi || (tag + 32 * step) || 0^64`, each field little-endian. -/
def addressBytes (fields : TweakFields) : HashInput :=
  littleEndianBytes 4 fields.lo ++ littleEndianBytes 3 fields.hi ++
    littleEndianBytes 1 (fields.step ++ fields.tag) ++ littleEndianBytes 8 0

def tweakFields (tag step hi lo : Nat) : TweakFields :=
  ⟨BitVec.ofNat 5 tag, BitVec.ofNat 3 step, BitVec.ofNat 24 hi, BitVec.ofNat 32 lo⟩

def thInput (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    HashInput :=
  hasherInput parameter (addressBytes fields) payload

/-- The verification hash domains. A node at `level` is node `nodeIndex` of tree level `level`,
above the leaf indices `idx` with `idx / 2^level = nodeIndex`. -/
inductive HashDomain where
  | chain (key : LeafIndex) (step : ChainStep)
  /-- Key `key`'s leaf, the hash of its chain ends. -/
  | leaf (key : LeafIndex)
  | node (level : Nat) (nodeIndex : Nat)
  | message (key : LeafIndex)
deriving DecidableEq

def hashDomainFields : HashDomain → TweakFields
  | .chain key step => tweakFields 1 step 0 key
  | .leaf key => tweakFields 2 0 0 key
  | .node level nodeIndex => tweakFields 3 0 level nodeIndex
  | .message key => tweakFields 12 0 0 key

/-- `leanXMSS`, the 8 ASCII bytes hashed before the secret key. -/
def seedTag : HashInput := [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53]

/-- The seed derivations: the parameter (under `P = 0`), and the starts of chains `2t` and `2t + 1`
of a one-time key, the two halves of one hash. -/
inductive KeygenDomain where
  | parameter
  | oneTimeChainPair (key : LeafIndex) (chainPairIndex : ChainPairIndex)
deriving DecidableEq

def keygenDomainFields : KeygenDomain → TweakFields
  | .parameter => tweakFields 5 0 0 0
  | .oneTimeChainPair key chainPairIndex => tweakFields 0 0 chainPairIndex key

def chainPair (chain : ChainIndex) : ChainPairIndex :=
  ⟨chain.val / 2, by have h : chain.val < 64 := chain.isLt; show chain.val / 2 < 32; omega⟩

/-- The second 16 bytes of a hash output. Only the seed derivations of chain starts use them. -/
def upperHalfOfHash (output : HashOutput) : Digest :=
  output.extractLsb' digestBits digestBits

def hashHalfForChain (chainIndex : Nat) (output : HashOutput) : Digest :=
  if chainIndex % 2 = 0 then truncateHash output else upperHalfOfHash output

section TweakableHash

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Th(P, A, M) = Truncate_16(H(P || A || M))`. -/
def th (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) : m Digest := do
  return truncateHash (← keccakHash π (thInput parameter fields payload))

/-- `H(P || A || M)`, untruncated: two secrets for one hash. -/
def thPair (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    m HashOutput :=
  keccakHash π (thInput parameter fields payload)

/-- `S = H("leanXMSS" || S_0)`, all 32 bytes: the seed the scheme derives every secret from. -/
def schemeSeedOf (secretKey : SecretKey) : m HashOutput :=
  keccakHash π (seedTag ++ secretKey.bytes.toList)

end TweakableHash

/-! #### The codeword -/

namespace Codeword

/-- A codeword: its `v = 64` digits (`digestDigits`), which are all of its bits, sum to `T`. -/
abbrev Valid (digest : Digest) : Prop :=
  digitSum (digestDigits digest : Encoding) = targetSum

def decode (digest : Digest) : Option Encoding :=
  if Valid digest then some (digestDigits digest) else none

end Codeword

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

namespace Verification

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

abbrev tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest :=
  th π parameter (hashDomainFields domain) payload

/-! #### The one-time signature -/

def chainPayload (chainIndex : ChainIndex) (value : Digest) : HashInput :=
  littleEndianBytes 16 value ++ littleEndianBytes 16 (BitVec.ofNat 128 chainIndex.val)

/-- Chain `i` of a one-time key; the step leaving position `s` carries step `s`. -/
def chainWalk (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHash π parameter (.chain key step) (chainPayload chainIndex value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalk π parameter key chainIndex digit.val (chainLength - 1 - digit.val) value

def leafHash (parameter : PublicParameter) (key : LeafIndex) (endpoints : ChainIndex → Digest) :
    m Digest :=
  tweakableHash π parameter (.leaf key) (digestsPayload endpoints)

/-- `D = Th(P, A_msg(e), M || rho)`. -/
def messageDigest (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) : m Digest :=
  tweakableHash π parameter (.message key)
    (message.bytes.toList ++ littleEndianBytes 16 randomizer)

/-- `Ots.leaf`: the leaf a claimed one-time signature recovers, or nothing if its
digest is not a codeword. -/
def otsLeaf (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) (values : ChainIndex → Digest) : m (Option Digest) := do
  let digest ← messageDigest π parameter key message randomizer
  let some encoding := Codeword.decode digest | return none
  let endpoints ← sequenceFin fun chainIndex =>
    recoverChain π parameter key chainIndex (encoding chainIndex) (values chainIndex)
  let value ← leafHash π parameter key endpoints
  return some value

/-! #### The tree -/

/-- `Tree.fold`: fold a key's leaf and path up `levels` levels, into the root at `h`. -/
def treeFold (parameter : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest) :
    Nat → Digest → m Digest :=
  foldPath (fun level nodeIndex ↦ tweakableHash π parameter (.node (level + 1) nodeIndex))
    key.val fun level ↦ if h : level < logLifetime then path ⟨level, h⟩ else 0

/-! #### Verification -/

/-- `Ver` on the key's and the signature's fields: recover the leaf of the signature's key from the
message, fold it and the path into a root, and compare it with the public key's. -/
def verifyFields (publicKey : PublicKeyFields) (message : Message) (signature : SignatureFields) :
    m Bool := do
  let leafIndex := signature.leafIndex
  let some leaf ← otsLeaf π publicKey.parameter leafIndex message signature.randomizer
      signature.chainValues | return false
  let root ← treeFold π publicKey.parameter leafIndex signature.authenticationPath logLifetime leaf
  return decide (root = publicKey.root)

/-- **`Ver(pk, m, sigma)`**: `verifyFields` on the key's and the signature's fields; the leaf
index is the signature's. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool :=
  verifyFields π publicKey.fields message signature.fields

end Verification

/-- **leanXMSS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (Verification.verify (m := Id) LeanVM.Semantics.keccakF1600 publicKey message signature)

namespace KeyGenerationAndSigning

open Verification HashSig.OverPermutation
open LeanVM.Semantics (KeccakState)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The starts of the `v` chains of a one-time key, from 32 seed derivations.
Chains `2t` and `2t + 1` start at the two halves of derivation `t`. -/
def otsSecrets (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput) :
    m (ChainIndex → Digest) := do
  let outputs ← sequenceFin fun chainPairIndex : ChainPairIndex =>
    thPair π parameter (keygenDomainFields (.oneTimeChainPair key chainPairIndex))
      (littleEndianBytes 32 seed)
  return fun chainIndex => hashHalfForChain chainIndex.val (outputs (chainPair chainIndex))

def oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput) :
    m (ChainIndex → Digest) := do
  let secrets ← otsSecrets π parameter key seed
  sequenceFin fun chainIndex =>
    chainWalk π parameter key chainIndex 0 (chainLength - 1) (secrets chainIndex)

def otsSignFrom (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) (randomizerBase : Randomizer) :
    Nat → Nat → m (Option (Randomizer × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomizer := randomizerBase + BitVec.ofNat digestBits trial
      let digest ← messageDigest π parameter key message randomizer
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecrets π parameter key seed
          let values ← sequenceFin fun chainIndex =>
            chainWalk π parameter key chainIndex 0 (encoding chainIndex).val (secrets chainIndex)
          return some (randomizer, values)
      | none => otsSignFrom parameter key seed message randomizerBase attempts (trial + 1)

/-- `Ots.sign`: derive `R0`, take the least admissible trial, then open the chains. -/
def otsSign (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) : m (Option (Randomizer × (ChainIndex → Digest))) := do
  -- `R0`, the randomizer base (type `7`)
  let randomizerBase ← th π parameter (tweakFields 7 0 0 key)
    (littleEndianBytes 32 seed ++ message.bytes.toList)
  otsSignFrom π parameter key seed message randomizerBase randomizerAttemptLimit 0

/-- Node `nodeIndex` at level `level` of the tree, from the one-time keys below it: node `j` of
level `level` is above the leaf indices `idx` with `idx / 2^level = j`. -/
def treeNode (parameter : PublicParameter) (seed : HashOutput) : Nat → Nat → m Digest :=
  buildTree (fun nodeIndex ↦ do
      let key : LeafIndex := ⟨nodeIndex % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash π parameter key (← oneTimePublicKey π parameter key seed))
    fun level nodeIndex ↦ tweakableHash π parameter (.node (level + 1) nodeIndex)

/-- The path of key `e`: at each level, the sibling of the node above `e`. -/
def treePath (parameter : PublicParameter) (seed : HashOutput) (key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    treeNode π parameter seed level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- The public parameter of the scheme seed `S`:
`Th(0^128, A_param, S || LE_32(0) || LE_32(2^32 - 1))`, the seed, then the first and the last leaf
index of the key, which has them all. -/
def publicParameterOf (seed : HashOutput) : m PublicParameter :=
  th π 0 (keygenDomainFields .parameter)
    (littleEndianBytes 32 seed ++ littleEndianBytes 4 (BitVec.ofNat 32 0) ++
      littleEndianBytes 4 (BitVec.ofNat 32 (lifetime - 1)))

/-- `Gen` on the public key's fields: hash the secret key `S_0` into `S`, derive the public
parameter and build the tree. -/
def keygenFields (secretKey : SecretKey) : m PublicKeyFields := do
  let seed ← schemeSeedOf π secretKey
  let parameter ← publicParameterOf π seed
  let root ← treeNode π parameter seed logLifetime 0
  return ⟨root, parameter⟩

/-- **`Gen`**: the public key of a secret key, the bytes of its fields. -/
def keygen (secretKey : SecretKey) : m PublicKey :=
  PublicKeyFields.toPublicKey <$> keygenFields π secretKey

/-- `Sign` at leaf index `idx` with the scheme seed `S` and the public parameter: key `idx` signs
`m`, and the signature carries the key's path. -/
def signWithSchemeSeed (seed : HashOutput) (parameter : PublicParameter) (leafIndex : LeafIndex)
    (message : Message) : m (Option SignatureFields) := do
  let some (randomizer, values) ← otsSign π parameter leafIndex seed message | return none
  let path ← treePath π parameter seed leafIndex
  return some ⟨leafIndex, randomizer, values, path⟩

/-- `Sign` at leaf index `idx` on the signature's fields: derive `S = H(leanXMSS || S_0)` and `P`
as key generation does, then sign with them. -/
def signFields (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    m (Option SignatureFields) := do
  let seed ← schemeSeedOf π secretKey
  let parameter ← publicParameterOf π seed
  signWithSchemeSeed π seed parameter leafIndex message

/-- **`Sign`** at leaf index `idx`: the signature is the bytes of its fields. -/
def sign (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    m (Option Signature) :=
  Option.map SignatureFields.toSignature <$> signFields π secretKey leafIndex message

end KeyGenerationAndSigning

/-! ## Signing requests, forgeries and transcripts -/

structure SigningRequest where
  leafIndex : LeafIndex
  message : Message
deriving DecidableEq

/-- A claimed forgery: a message and a signature, which carries its leaf index. -/
structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

abbrev SigningOracleSpec := SigningRequest →ₒ Option Signature

namespace SigningTranscript

abbrev NoLeafIndexReused (log : QueryLog SigningOracleSpec) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

end SigningTranscript

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Common Common.SufCma

/-- leanXMSS in the generic SUF-CMA game, over `π` (`queryPermutation`): a uniform secret key, its
public key, the signer of a request, the verifier, and the winning condition: a valid transcript
without the forgery (`SignerReturnedForgery`). -/
noncomputable def sufCmaScheme :
    Scheme SecretKey PublicKey SecretKey SigningRequest (Option Signature) Forgery where
  sampleSeed := sampleSecretKey
  generateKeys secretKey :=
    (·, secretKey) <$> KeyGenerationAndSigning.keygen queryPermutation secretKey
  sign sk request :=
    KeyGenerationAndSigning.sign queryPermutation sk request.leafIndex request.message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (SigningTranscript.NoLeafIndexReused log ∧
      ¬SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature)

/-- The additive constant of leanXMSS's bound, in units of `2^-127`. -/
def securitySlack : Nat := 2 ^ 10

/-- **leanXMSS in the random-permutation model**: an adversary that itself makes at most `q` calls
of `π` and `π⁻¹` and at most `lifetime = 2^32` signing requests forges with probability at most
`(q + 2^10) · 2^-127` (`StronglyUnforgeable` at 127 bits). The signer's hashing, its randomizer
grinding included, key generation and the forgery's verification are not charged to `q`. The
adversary chooses each request's leaf index, and a run that requests one twice is a loss
(`NoLeafIndexReused`), which makes the bound of `2^32` requests implied. Keys, messages and
signatures are bytes, the secret key uniform: a forgery may be any `signatureByteCount = 1556`
bytes the signer did not return for its message. -/
abbrev LeanXmssStronglyUnforgeable : Prop :=
  StronglyUnforgeable sufCmaScheme lifetime securitySlack 127

end RandomPermutationModel

end LeanXmss

end
