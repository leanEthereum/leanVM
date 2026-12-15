module

public import Spec.Schemes.LeanXmss
public import Common.MessageValue

/-!
# leanXMSS's verifier on its fields, over a permutation

The statement's leanXMSS verifier (`Spec/Schemes/LeanXmss.lean`, `LeanXmss.verify`) reads byte strings and
hashes with Keccak-256. The guest's proofs read it in this form: the key's and the signature's
fields as bit vectors (`PublicKeyFields`, `SignatureFields`, each value the little-endian number
of its 20 bytes), every routine over a permutation `π` of the Keccak state in any monad
(`LeanXmss.Fields`), so that a rewrite through a hash never evaluates Keccak-f, and
`LeanXmss.verifyWithKeccak` at Keccak-f[1600] in `Id`. `Common.LeanXmss.Bridge` proves it the
statement's verifier (`LeanXmss.verify_eq_verifyWithKeccak`).
-/

@[expose] public section

namespace HashSig

/-! ## Sizes and types -/

/-- `8 n`: a digest's bits (`160`, `n = 20` bytes), leanXMSS's. -/
def digestBits : Nat := 160
/-- The bits of a Winternitz digit (`2`). -/
def winternitzBits : Nat := 2
/-- `w`: a chain's positions (`4`). -/
def chainLength : Nat := 2 ^ winternitzBits
/-- A digest: a tweakable hash's output, `8 n` bits (a chain value, a Merkle node, a root). -/
abbrev Digest := BitVec digestBits
/-- The hash `H`'s output, `256` bits, before truncation to a digest. -/
abbrev HashOutput := BitVec 256
/-- The public parameter `P`, `160` bits, prefixed to every addressed (tweakable) hash call. -/
abbrev PublicParameter := BitVec 160
/-- A randomizer, a digest's size. -/
abbrev Randomizer := Digest
/-- A Winternitz digit: a position on a hash chain. -/
abbrev WinternitzDigit := Fin chainLength
/-- A step along a chain, from position `t` to `t + 1`: `0` to `chainLength - 2`. -/
abbrev ChainStep := Fin (chainLength - 1)
abbrev HashInput := List UInt8

/-- `Truncate_20`: keep the first 20 bytes of a hash output, the low 160 bits of the
little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- `d_0 || ... || d_{n-1}`, 20 bytes each: a one-time key's chain ends, which its leaf hashes. -/
def digestsPayload {n : Nat} (digests : Fin n → Digest) : HashInput :=
  (List.ofFn digests).flatMap (littleEndianBytes 20)

/-- The `n` digests `digestsPayload` lays out: digest `i` is bytes `20 i` to `20 i + 19`. -/
def digestsOfPayload (n : Nat) (bytes : List UInt8) : Fin n → Digest :=
  fun i ↦ ofLittleEndianBytes 20 ((bytes.drop (20 * i.val)).take 20)

/-- The first `n` base-`w` digits of a digest, as FIPS 205's `base_2b` reads them: digit `i` is
bits `6 - 2 (i mod 4)` to `7 - 2 (i mod 4)` of byte `⌊i / 4⌋`; how far a WOTS+C signature opens
chain `i`. -/
def digestDigits {n : Nat} (digest : Digest) (i : Fin n) : WinternitzDigit :=
  (digest.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) winternitzBits).toFin

def digitSum {n : Nat} (word : Fin n → WinternitzDigit) : Nat :=
  (List.ofFn fun i ↦ (word i).val).sum

/-- `prefix || address || payload`: the input of leanXMSS's tweakable hash
`Truncate_20(H(prefix || address || payload))`, the prefix its 20-byte public parameter `P`. -/
def hasherInput (hashPrefix : PublicParameter) (address payload : HashInput) : HashInput :=
  littleEndianBytes 20 hashPrefix ++ address ++ payload

/-- Keccak-256's digest has `32` bytes. -/
theorem length_keccak (x : List UInt8) : (keccak x).length = 32 := by
  unfold keccak LeanVM.Protocol.KeccakHash.digestBytes
  generalize LeanVM.Protocol.KeccakHash.keccak256 x = v
  obtain ⟨⟨l⟩, h⟩ := v
  match l, h with
  | [_, _, _, _], _ => rfl

namespace OverPermutation

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (digestBytes keccak256With)

/-! ## Chains, Merkle paths and trees, and the hash, over a permutation `π` -/

/-- Run the `n` computations in index order and collect their results. Index `i` reads the first
result or the rest's at `i - 1` directly, as `Fin.cases` would, whose compiled form evaluates
every index below `i`. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return fun i => if h : i.val = 0 then head else tail ⟨i.val - 1, by omega⟩

/-- `steps` steps of a hash chain from position `start`: the step leaving position
`t < stepFunctionCount` is `step t`, and a walk past position `stepFunctionCount` gives `0`. -/
def walkChain {m : Type → Type} [Monad m] {stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → Digest → m Digest) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← walkChain step start steps value
      if h : start + steps < stepFunctionCount then step ⟨start + steps, h⟩ previous else pure 0

def nodePayload (left right : Digest) : HashInput :=
  littleEndianBytes 20 left ++ littleEndianBytes 20 right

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

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The hash `H`**: Keccak-256 over the permutation `π` (`keccak256With`), its digest's 32 bytes
(`digestBytes`) read as a little-endian number. -/
def keccakHash (input : HashInput) : m HashOutput :=
  (fun digest ↦ BitVec.ofNat 256 ((digestBytes digest).foldr (fun b acc ↦ b.toNat + 256 * acc) 0))
    <$> keccak256With π input

end OverPermutation

end HashSig

namespace LeanXmss

open HashSig

attribute [local instance] LeanVM.decEqFinFunction

/-! ### Types and fields -/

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
(`ethereum/lean-xmss`). -/
def SignatureFields.toBytes (fields : SignatureFields) : List UInt8 :=
  littleEndianBytes 4 (.ofNat _ fields.leafIndex.val) ++ littleEndianBytes 20 fields.randomizer ++
    digestsPayload fields.chainValues ++ digestsPayload fields.authenticationPath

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

/-- `M' = BE_8(0) || BE_8(18) || ctx || M`, FIPS 205's pure framing of `M`, 60 bytes. -/
def framedMessage (message : Message) : HashInput :=
  [0, UInt8.ofNat context.length] ++ context ++ message.bytes.toList

/-- The message digest's input `R || P || root || M' || BE_32(e)`, 124 bytes. -/
def digestInputFields (randomizer : Randomizer) (parameter : PublicParameter) (root : Digest)
    (message : Message) (key : LeafIndex) : HashInput :=
  littleEndianBytes 20 randomizer ++ littleEndianBytes 20 parameter ++ littleEndianBytes 20 root ++
    framedMessage message ++ bigEndian 4 key.val

/-! #### The codeword -/

namespace Codeword

/-- A codeword: its `v = 80` digits (`digestDigits`), which are all of its bits, sum to `T`. -/
abbrev Valid (digest : Digest) : Prop :=
  digitSum (digestDigits digest : Encoding) = targetSum

def decode (digest : Digest) : Option Encoding :=
  if Valid digest then some (digestDigits digest) else none

end Codeword

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

namespace Fields

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Th(P, A, M) = Truncate_20(H(P || A || M))`. -/
def th (parameter : PublicParameter) (address payload : HashInput) : m Digest := do
  return truncateHash (← keccakHash π (hasherInput parameter address payload))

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
  return truncateHash (← keccakHash π (digestInputFields randomizer parameter root message key))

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
  let some leaf ← otsLeaf π publicKey.parameter publicKey.root signature.leafIndex message
      signature.randomizer signature.chainValues | return false
  let root ← treeFold π publicKey.parameter signature.leafIndex signature.authenticationPath
    logLifetime leaf
  return decide (root = publicKey.root)

/-- **`Ver(pk, m, sigma)`**: `verifyFields` on the key's and the signature's fields; the leaf
index is the signature's. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool :=
  verifyFields π publicKey.fields message signature.fields

end Fields

/-- **leanXMSS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (Fields.verify (m := Id) LeanVM.Semantics.keccakF1600 publicKey message signature)

end LeanXmss
