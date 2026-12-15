module

public import Statement.HashSignatures

/-!
# leanXMSS

The leanXMSS scheme's verification, hashing with Keccak-256 over a permutation `π`, on what it
shares with leanSPHINCS (`Statement/HashSignatures.lean`, namespace `HashSig`). Key generation and
signing are `lean_xmss/LeanXmss/Signer.lean`'s, read by no theorem.
-/

@[expose] public section

/-!
## leanXMSS

One Merkle tree of height 32 over the `2^32` WOTS+C one-time keys. A leaf index `idx < 2^32` signs
with key `idx`.

* Messages, public keys and signatures are 40, 40 and 2264 bytes (`Message`, `PublicKey`,
  `Signature`); the algorithms read and write the fields (`PublicKeyFields`, `SignatureFields`). A
  signature is leanVM's wire form: the leaf index, 4 bytes little-endian, then the
  2260-byte signature of the leanXMSS specification (github.com/ethereum/lean-xmss), so
  `verify pk m (LE_32(e) || σ)` is that specification's `verify pk e m σ`.
* WOTS+C: 80 chains of 4 positions. A 20-byte digest is read as 80 base-4 digits, as FIPS 205's
  `base_2b` reads them (each byte's most significant digit first), one per chain; it is a codeword
  when they sum to 160.
* Every addressed hash input is `P || A || X`: the 20-byte public parameter, FIPS 205's 22-byte
  compressed address `A` at layer and tree zero (`address`), then the 20-byte values concatenated,
  or a seed. A chain step carries its key, chain and position, a leaf its key, a node its level and
  index.
* `H` is the leanVM hash, Keccak-256 on the bytes of its input, over a permutation `π` of the Keccak
  state (`keccakHash`).
* The message digest of `M` at leaf index `e` under the randomizer `R` is the first 20 bytes of
  `H(R || P || root || M' || BE_32(e))`, 124 bytes, `M'` FIPS 205's pure framing of `M` under a
  fixed 18-byte context (`framedMessage`). It is a codeword when its digits sum to 160.
-/

namespace LeanXmss

open HashSig

attribute [local instance] LeanVM.decEqFinFunction

/-! ### leanXMSS's parameters, types and hash-input layout -/

/-- `v`, the chains of a one-time key. -/
def chainCount : Nat := 80
/-- `T`, the sum of a codeword's `v` digits. -/
def targetSum : Nat := 160
/-- `h`, the height of the tree. -/
def logLifetime : Nat := 32
def lifetime : Nat := 2 ^ logLifetime
/-- `idx`, a leaf index: the one-time key that signs at it, and that key's leaf of the tree. -/
abbrev LeafIndex := Fin lifetime
/-- `i`, a chain of a one-time key. -/
abbrev ChainIndex := Fin chainCount
/-- The `v` digits a codeword assigns to the chains: how far each chain is opened. -/
abbrev Encoding := ChainIndex → WinternitzDigit

/-- The public key's fields, the root then `P`. -/
structure PublicKeyFields where
  /-- The Merkle root over the key's one-time public keys. -/
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-- The fields' 40 bytes: the root, then the parameter. -/
def PublicKeyFields.toBytes (fields : PublicKeyFields) : List UInt8 :=
  littleEndianBytes 20 fields.root ++ littleEndianBytes 20 fields.parameter

/-- **The public key**: 40 bytes, read by `PublicKey.fields`, written by
`PublicKeyFields.toPublicKey`. -/
structure PublicKey where
  bytes : Vector UInt8 40
deriving DecidableEq

/-- The public key whose bytes are the fields'. -/
def PublicKeyFields.toPublicKey (fields : PublicKeyFields) : PublicKey :=
  ⟨Vector.ofFn fun i ↦ fields.toBytes.getD i 0⟩

/-- The public key's fields, read where `PublicKeyFields.toBytes` writes them. -/
def PublicKey.fields (publicKey : PublicKey) : PublicKeyFields :=
  ⟨ofLittleEndianBytes 20 (publicKey.bytes.toList.take 20),
    ofLittleEndianBytes 20 (publicKey.bytes.toList.drop 20)⟩

/-- A signature's fields: the leaf index, the randomizer, the chain values, then the path. -/
structure SignatureFields where
  /-- The leaf index `idx`: key `idx` signed. -/
  leafIndex : LeafIndex
  /-- The randomizer `R` the message digest is taken under. -/
  randomizer : Randomizer
  /-- Chain `i` opened to its codeword digit. -/
  chainValues : ChainIndex → Digest
  /-- The siblings from the leaf up to the root, one per level. -/
  authenticationPath : Fin logLifetime → Digest
deriving DecidableEq

/-- The fields' bytes, `LE_32(idx) || rho || y_0 || ... || y_{v-1} || pi_0 || ... || pi_{h-1}`:
leanVM's wire form, the leaf index then the signature of the leanXMSS specification
(github.com/ethereum/lean-xmss). -/
def SignatureFields.toBytes (fields : SignatureFields) : List UInt8 :=
  littleEndianBytes 4 (.ofNat _ fields.leafIndex.val) ++ littleEndianBytes 20 fields.randomizer ++
    digestsPayload fields.chainValues ++ digestsPayload fields.authenticationPath

/-- A signature's bytes, `4 + 20 (1 + v + h) = 2264`. -/
def signatureByteCount : Nat := 4 + 20 * (1 + chainCount + logLifetime)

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
  let bytes := signature.bytes.toList.drop 4
  ⟨⟨(ofLittleEndianBytes 4 (signature.bytes.toList.take 4)).toNat, BitVec.isLt _⟩,
    ofLittleEndianBytes 20 (bytes.take 20),
    digestsOfPayload chainCount ((bytes.drop 20).take (20 * chainCount)),
    digestsOfPayload logLifetime (bytes.drop (20 + 20 * chainCount))⟩

/-- The verification's addressed hash domains. A node at `level` is node `nodeIndex` of tree level
`level`, above the leaf indices `idx` with `idx / 2^level = nodeIndex`. -/
inductive HashDomain where
  /-- Chain `chain` of key `key`, the step leaving position `step`. -/
  | chain (key : LeafIndex) (chain : ChainIndex) (step : ChainStep)
  /-- Key `key`'s leaf, the hash of its chain ends. -/
  | leaf (key : LeafIndex)
  | node (level : Nat) (nodeIndex : Nat)
deriving DecidableEq

/-- A domain's address, at layer and tree `0`: the types `0`, `1` and `2` are FIPS 205's, a chain
step, a one-time key's leaf, a tree node. -/
def hashDomainAddress : HashDomain → HashInput
  | .chain key chain step => address 0 0 0 key chain step
  | .leaf key => address 0 0 1 key
  | .node level nodeIndex => address 0 0 2 0 level nodeIndex

/-- The signed context `ctx`: the 18 ASCII bytes `leanXMSS:h32w4T160`. -/
def context : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x68, 0x33, 0x32, 0x77, 0x34, 0x54, 0x31,
    0x36, 0x30]

/-- `M' = BE_8(0) || BE_8(18) || ctx || M`, FIPS 205's pure framing of `M`, 60 bytes. -/
def framedMessage (message : Message) : HashInput :=
  [0, UInt8.ofNat context.length] ++ context ++ message.bytes.toList

/-- The message digest's input `R || P || root || M' || BE_32(e)`, 124 bytes. -/
def digestInput (randomizer : Randomizer) (parameter : PublicParameter) (root : Digest)
    (message : Message) (key : LeafIndex) : HashInput :=
  littleEndianBytes 20 randomizer ++ littleEndianBytes 20 parameter ++ littleEndianBytes 20 root ++
    framedMessage message ++ bigEndian 4 key.val

section TweakableHash

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Th(P, A, M) = Truncate_20(H(P || A || M))`. -/
def th (parameter : PublicParameter) (address payload : HashInput) : m Digest := do
  return truncateHash (← keccakHash π (hasherInput parameter address payload))

end TweakableHash

/-! #### The codeword -/

namespace Codeword

/-- A codeword: its `v = 80` digits (`digestDigits`), which are all of its bits, sum to `T`. -/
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
  th π parameter (hashDomainAddress domain) payload

/-! #### The one-time signature -/

/-- Chain `i` of a one-time key: the step leaving position `s` hashes the value at chain `i`'s
address of step `s`. -/
def chainWalk (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHash π parameter (.chain key chainIndex step) (littleEndianBytes 20 value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalk π parameter key chainIndex digit.val (chainLength - 1 - digit.val) value

def leafHash (parameter : PublicParameter) (key : LeafIndex) (endpoints : ChainIndex → Digest) :
    m Digest :=
  tweakableHash π parameter (.leaf key) (digestsPayload endpoints)

/-- `D`, the first 20 bytes of `H(R || P || root || M' || BE_32(e))`. -/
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

/-- `Ver` on the key's and the signature's fields: recover the leaf of the signature's key `idx`
from the message, fold it and the path into a root, and compare it with the public key's. -/
def verifyFields (publicKey : PublicKeyFields) (message : Message) (signature : SignatureFields) :
    m Bool := do
  let some leaf ← otsLeaf π publicKey.parameter publicKey.root signature.leafIndex message
      signature.randomizer signature.chainValues | return false
  let root ← treeFold π publicKey.parameter signature.leafIndex signature.authenticationPath
    logLifetime leaf
  return decide (root = publicKey.root)

/-- **`Ver(pk, m, sigma)`**: `verifyFields` on the key's and the signature's fields. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool :=
  verifyFields π publicKey.fields message signature.fields

end Verification

/-- **leanXMSS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (Verification.verify (m := Id) LeanVM.Semantics.keccakF1600 publicKey message signature)

end LeanXmss

end
