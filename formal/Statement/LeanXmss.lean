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

/-!
## leanXMSS

The scheme specified in `doc/lean_xmss`: one Merkle tree of height 32 over the `2^32` WOTS+C
one-time keys. A leaf index `idx < 2^32` signs with key `idx`.

* Secret keys, messages, public keys and signatures are 32, 36, 36 and 1894 bytes (`SecretKey`,
  `Message`, `PublicKey`, `Signature`); the algorithms read and write the fields
  (`PublicKeyFields`, `SignatureFields`).
* WOTS+C: 72 chains of 4 positions. An 18-byte digest is read as 72 base-4 digits, as FIPS 205's
  `base_2b` reads them (each byte's most significant digit first), one per chain; it is a codeword
  when they sum to 147.
* Every addressed hash input is `P || A || X`: the 18-byte public parameter, FIPS 205's 22-byte
  compressed address `A` (`addressBytes`: layer and tree zero, then the type, the key pair and two
  words, big endian), then the 18-byte values concatenated, or a seed. A chain step
  carries its key, chain and position, a leaf its key, a node its level and index.
* `H` is the leanVM hash, Keccak-256 on the bytes of its input, over a permutation `π` of the Keccak
  state (`keccakHash`): in the end statement (the last section) the random permutation. The
  secrets derive with SHAKE256 over the same `π` (`shake256`).
* The secret key is the 32-byte seed `S`. `P || SK.prf = SHAKE256(T || A_keys || S)` read to
  `18 + 32` bytes, `T` the scheme's name and the key's first and last leaf index, `0` and
  `2^32 - 1` (`keysTag`); the starts of key `e`'s chains are `SHAKE256(P || A_prf(e) || S)` read
  to `18 v` bytes. Key generation and every signature derive them from `S`, and the signer the
  root too.
* The message digest of `M` at leaf index `e` under the randomizer `R` is the first 18 bytes of
  `H(R || P || root || M' || BE_32(e))`, 122 bytes, `M'` FIPS 205's pure framing of `M` under a
  fixed 26-byte context (`framedMessage`). Signing:
  `R0 = Truncate_18(H(SK.prf || P || M' || BE_32(e)))`, then the least `c < 2^32` such that the
  digest under `R0 + c mod 2^144`, both read big endian, is a codeword.
-/

namespace LeanXmss

open HashSig

attribute [local instance] LeanVM.decEqFinFunction

/-! ### leanXMSS's parameters, types and hash-input layout -/

/-- `v`, the chains of a one-time key. -/
def chainCount : Nat := 72
/-- `T`, the sum of a codeword's `v` digits. -/
def targetSum : Nat := 147
/-- `h`, the height of the tree. -/
def logLifetime : Nat := 32
def lifetime : Nat := 2 ^ logLifetime
/-- Randomizer trials per one-time signature, `A_max`. -/
def randomizerAttemptLimit : Nat := 2 ^ 32

/-- `idx`, a leaf index: the one-time key that signs at it, and that key's leaf of the tree. -/
abbrev LeafIndex := Fin lifetime
/-- `i`, a chain of a one-time key. -/
abbrev ChainIndex := Fin chainCount
/-- The `v` digits a codeword assigns to the chains: how far each chain is opened. -/
abbrev Encoding := ChainIndex → WinternitzDigit

/-- **The secret key** `S`, 32 bytes, which every secret derives from. The deployed key also
holds the public parameter and levels 10 to 32 of the tree, and serializes level 10 (`2^22`
nodes), hashes that this signer computes again. -/
structure SecretKey where
  bytes : Vector UInt8 32
deriving DecidableEq

/-- A uniform secret key. -/
def sampleSecretKey : Rpm.Coins SecretKey :=
  SecretKey.mk <$> uniformBytes 32

/-- The public key's fields, the root then `P`. -/
structure PublicKeyFields where
  /-- The Merkle root over the key's one-time public keys. -/
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-- The fields' 36 bytes: the root, then the parameter. -/
def PublicKeyFields.toBytes (fields : PublicKeyFields) : List UInt8 :=
  littleEndianBytes 18 fields.root ++ littleEndianBytes 18 fields.parameter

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
    littleEndianBytes 18 fields.randomizer ++
    digestsPayload fields.chainValues ++ digestsPayload fields.authenticationPath

/-- A signature's bytes, `4 + 18 (1 + v + h) = 1894`. -/
def signatureByteCount : Nat := 4 + 18 * (1 + chainCount + logLifetime)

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
  ⟨⟨leafIndex.toNat, leafIndex.isLt⟩, ofLittleEndianBytes 18 ((bytes.drop 4).take 18),
    digestsOfPayload chainCount ((bytes.drop 22).take (18 * chainCount)),
    digestsOfPayload logLifetime (bytes.drop (22 + 18 * chainCount))⟩

/-- A hash call's address `A`, field by field: FIPS 205's compressed address at layer `0` and
tree `0`; `addressBytes` lays it out in 22 bytes. -/
structure AddressFields where
  /-- The hash call's type, FIPS 205's numbering. -/
  type : BitVec 8
  /-- The key pair: a one-time key's leaf index. -/
  keyPair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32
deriving DecidableEq

/-- The 22 address bytes
`BE_8(0) || BE_64(0) || BE_8(type) || BE_32(keyPair) || BE_32(word2) || BE_32(word3)`. -/
def addressBytes (fields : AddressFields) : HashInput :=
  bigEndianBytes 1 0 ++ bigEndianBytes 8 0 ++ bigEndianBytes 1 fields.type ++
    bigEndianBytes 4 fields.keyPair ++ bigEndianBytes 4 fields.word2 ++
    bigEndianBytes 4 fields.word3

def addressFields (type keyPair word2 word3 : Nat) : AddressFields :=
  ⟨BitVec.ofNat 8 type, BitVec.ofNat 32 keyPair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

def thInput (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    HashInput :=
  hasherInput parameter (addressBytes fields) payload

/-- The verification's addressed hash domains. A node at `level` is node `nodeIndex` of tree level
`level`, above the leaf indices `idx` with `idx / 2^level = nodeIndex`. -/
inductive HashDomain where
  /-- Chain `chain` of key `key`, the step leaving position `step`. -/
  | chain (key : LeafIndex) (chain : ChainIndex) (step : ChainStep)
  /-- Key `key`'s leaf, the hash of its chain ends. -/
  | leaf (key : LeafIndex)
  | node (level : Nat) (nodeIndex : Nat)
deriving DecidableEq

/-- The types `0`, `1` and `2` are FIPS 205's: a chain step, a one-time key's leaf, a tree node. -/
def hashDomainFields : HashDomain → AddressFields
  | .chain key chain step => addressFields 0 key chain step
  | .leaf key => addressFields 1 key 0 0
  | .node level nodeIndex => addressFields 2 0 level nodeIndex

/-- `"leanXMSS" || 0^2 || BE_32(first) || BE_32(last)`, the 18 bytes that sit where `P` sits in
the keys' derivation: the scheme's name and the key's first and last leaf index, `0` and
`2^32 - 1`. -/
def keysTag : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0] ++ bigEndianBytes 4 (BitVec.ofNat 32 0) ++
    bigEndianBytes 4 (BitVec.ofNat 32 (lifetime - 1))

/-- The secret seed's derivations: the keys `P || SK.prf`, and the chain starts of a one-time
key. -/
inductive KeygenDomain where
  | keys
  | oneTimeKey (key : LeafIndex)
deriving DecidableEq

/-- Type `9` is the keys'; type `5` is FIPS 205's chain start. -/
def keygenDomainFields : KeygenDomain → AddressFields
  | .keys => addressFields 9 0 0 0
  | .oneTimeKey key => addressFields 5 key 0 0

/-- The bytes of `SK.prf`, the key of the randomizer. -/
def prfKeyByteCount : Nat := 32

/-- The signed context `ctx`: the 26 ASCII bytes `leanXMSS:n18:h32:w4v72T147`. -/
def context : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x6e, 0x31, 0x38, 0x3a, 0x68, 0x33, 0x32,
    0x3a, 0x77, 0x34, 0x76, 0x37, 0x32, 0x54, 0x31, 0x34, 0x37]

/-- `M' = BE_8(0) || BE_8(26) || ctx || M`, FIPS 205's pure framing of `M`, 64 bytes. -/
def framedMessage (message : Message) : HashInput :=
  [0, UInt8.ofNat context.length] ++ context ++ message.bytes.toList

/-- The message digest's input `R || P || root || M' || BE_32(e)`, 122 bytes. -/
def digestInput (randomizer : Randomizer) (parameter : PublicParameter) (root : Digest)
    (message : Message) (key : LeafIndex) : HashInput :=
  littleEndianBytes 18 randomizer ++ littleEndianBytes 18 parameter ++ littleEndianBytes 18 root ++
    framedMessage message ++ bigEndianBytes 4 (BitVec.ofNat 32 key.val)

/-- The bytes an aggregate's claim of `(pk, m)` is built from: the digest's input with the
randomizer and the leaf index zero. -/
def claimDigestInput (publicKey : PublicKeyFields) (message : Message) : HashInput :=
  digestInput 0 publicKey.parameter publicKey.root message ⟨0, by decide⟩

section TweakableHash

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Th(P, A, M) = Truncate_18(H(P || A || M))`. -/
def th (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) : m Digest := do
  return truncateHash (← keccakHash π (thInput parameter fields payload))

/-- `P || SK.prf = SHAKE256(keysTag || A_keys || S)`, read to `18 + 32` bytes: the public
parameter and the randomizer's key. -/
def deriveKeys (secretKey : SecretKey) : m (PublicParameter × List UInt8) := do
  let bytes ← shake256 π (keysTag ++ addressBytes (keygenDomainFields .keys) ++
    secretKey.bytes.toList) (18 + prfKeyByteCount)
  return (ofLittleEndianBytes 18 (bytes.take 18), bytes.drop 18)

end TweakableHash

/-! #### The codeword -/

namespace Codeword

/-- A codeword: its `v = 72` digits (`digestDigits`), which are all of its bits, sum to `T`. -/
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

/-- Chain `i` of a one-time key: the step leaving position `s` hashes the value at chain `i`'s
address of step `s`. -/
def chainWalk (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHash π parameter (.chain key chainIndex step) (littleEndianBytes 18 value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalk π parameter key chainIndex digit.val (chainLength - 1 - digit.val) value

def leafHash (parameter : PublicParameter) (key : LeafIndex) (endpoints : ChainIndex → Digest) :
    m Digest :=
  tweakableHash π parameter (.leaf key) (digestsPayload endpoints)

/-- `D`, the first 18 bytes of `H(rho || P || root || M' || BE_32(e))`. -/
def messageDigest (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) : m Digest := do
  return truncateHash (← keccakHash π (digestInput randomizer parameter root message key))

/-- `Ots.leaf`: the leaf a claimed one-time signature recovers, or nothing if its
digest is not a codeword. -/
def otsLeaf (parameter : PublicParameter) (root : Digest) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) (values : ChainIndex → Digest) : m (Option Digest) := do
  let digest ← messageDigest π parameter root key message randomizer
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
  let some leaf ← otsLeaf π publicKey.parameter publicKey.root leafIndex message signature.randomizer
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

/-- The starts of the `v` chains of a one-time key, `SHAKE256(P || A_prf(e) || S)` read to `18 v`
bytes: chain `i` starts at bytes `18 i` to `18 i + 17`. -/
def otsSecrets (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    m (ChainIndex → Digest) := do
  let bytes ← shake256 π (thInput parameter (keygenDomainFields (.oneTimeKey key))
    secretKey.bytes.toList) (18 * chainCount)
  return digestsOfPayload chainCount bytes

def oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    m (ChainIndex → Digest) := do
  let secrets ← otsSecrets π parameter key secretKey
  sequenceFin fun chainIndex =>
    chainWalk π parameter key chainIndex 0 (chainLength - 1) (secrets chainIndex)

/-- `R0 + c`, the randomizers read as big-endian numbers, modulo `2^144`. -/
def randomizerTrial (randomizerBase : Randomizer) (trial : Nat) : Randomizer :=
  let reverse (value : Randomizer) : Randomizer :=
    ofLittleEndianBytes 18 (littleEndianBytes 18 value).reverse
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

/-- `R0 = Truncate_18(H(SK.prf || P || M' || BE_32(e)))`, 118 bytes, the first randomizer of a
message at leaf index `e`. -/
def randomizerBaseOf (prfKey : List UInt8) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) : m Randomizer := do
  return truncateHash (← keccakHash π (prfKey ++ littleEndianBytes 18 parameter ++
    framedMessage message ++ bigEndianBytes 4 (BitVec.ofNat 32 key.val)))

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
`m`, and the signature carries the key's path. -/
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

open LeanVM.Semantics (KeccakState) in
/-- **leanXMSS is correct**: for every function `π` on Keccak states, Keccak-f[1600] among them,
every signature the signer returns for a secret key, a leaf index and a message verifies for that
message under the public key that key generation gives for the same secret key. The signer may
return `none`, when all its randomizer trials miss a codeword. -/
abbrev LeanXmssCorrect : Prop :=
  ∀ (π : KeccakState → KeccakState) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature),
    KeyGenerationAndSigning.sign (m := Id) π secretKey leafIndex message = some signature →
      Verification.verify (m := Id) π (KeyGenerationAndSigning.keygen (m := Id) π secretKey)
        message signature = true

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

namespace SigningTranscript

abbrev NoLeafIndexReused (log : Rpm.SufCma.SigningLog SigningRequest (Option Signature)) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

end SigningTranscript

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Rpm Rpm.SufCma

/-- leanXMSS in the generic SUF-CMA game, over `π` (`queryPermutation`): a uniform secret key, its
public key, the signer of a request, the verifier, and the winning condition: a valid transcript
without the forgery (`SignerReturnedForgery`). -/
def sufCmaScheme :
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

/-- The additive constant of leanXMSS's bound, in units of `2^-143`. -/
def securitySlack : Nat := 2 ^ 32

/-- **leanXMSS in the random-permutation model**: an adversary that itself makes at most `q` calls
of `π` and `π⁻¹` and at most `lifetime = 2^32` signing requests forges with probability at most
`(q + 2^32) / 2^143` (`StronglyUnforgeable` at 143 bits). The signer's hashing, its randomizer
grinding included, key generation and the forgery's verification are not charged to `q`. The
adversary chooses each request's leaf index, and a run that requests one twice is a loss
(`NoLeafIndexReused`), which makes the bound of `2^32` requests implied. Keys, messages and
signatures are bytes, the secret key uniform: a forgery may be any `signatureByteCount = 1894`
bytes the signer did not return for its message. -/
abbrev LeanXmssStronglyUnforgeable : Prop :=
  StronglyUnforgeable sufCmaScheme lifetime securitySlack 143

/-- The full-key forgery bound at a budget of direct permutation queries, including zero. -/
def directForgeryBound (q : Nat) : Rat :=
  ((2 * q + min 173 (2 * q + 38) : Nat) : Rat) / 2 ^ 144 + (q : Rat) / 2 ^ 255 + 1 / 2 ^ 179

/-- Classical strong unforgeability of one full key. Only the adversary's forward and inverse
permutation calls count towards the budget on each path. The game records every signing request
and a repeated leaf loses, including when a signing request failed. -/
abbrev DirectQuerySecurity : Prop :=
  ∀ (q : Nat) (a : Adversary PublicKey SigningRequest (Option Signature) Forgery),
    (∀ pk, (a pk).QueryCostAtMost adversaryPermutationCost q) →
      Pr (run (forgeryGame sufCmaScheme a)) (· = true) ≤ directForgeryBound q

end RandomPermutationModel

end LeanXmss

end
