module

public import Statement.LeanXmss
public import Common.Defs

/-!
# Keccak-256 and leanXMSS's verifier with a hash oracle

The statement's leanXMSS is over the permutation `π` alone (`Statement/LeanXmss.lean`): every hash is
Keccak-256 over `π`. The proofs reason with the hash a query of its own (`LeanXmss.HashSpec`), which
a random oracle answers in the random-oracle steps and Keccak-256 over `π` in the random-permutation
model (`Common.keccak256OverPermutation`). These are those forms, each the statement's definition
with the hash a query: leanXMSS's verifier (`LeanXmss.Verification`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **Keccak-256 in the model**: the sponge over `π` (`keccak256With`), one call of `π` per block
of the padded message (`⌊n / 136⌋ + 1` for `n` bytes), its digest's 32 bytes. -/
def keccak256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles DigestBytes :=
  Digest256.toBytes <$> keccak256With queryPermutation m

end Common

namespace LeanXmss

open HashSig

/-- A hash query takes an arbitrary byte string and returns 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

namespace Verification

open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]


/-- One query to the hash `H` (`HashSpec`), which the model answers. -/
def oracleHashWithHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, A, M) = Truncate_n(H(P || A || M))` (`th`, `lean_xmss/hash.rs`). -/
def thWithHash (parameter : PublicParameter) (address payload : HashInput) : m Digest := do
  return truncateHash (← oracleHashWithHash (hasherInput parameter address payload))

/-- The tweakable hash at a hash domain's address. -/
abbrev tweakableHashWithHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    m Digest :=
  thWithHash parameter (hashDomainAddress domain) payload

/-- Chain `i` of a one-time key; the step leaving position `s` hashes at chain `i`'s address of
step `s`. -/
def chainWalkWithHash (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHashWithHash parameter (.chain key chainIdx step) (littleEndianBytes 20 value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChainWithHash (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalkWithHash parameter key chainIdx digit.val (chainLength - 1 - digit.val) value

/-- The one-time leaf: the hash of the `v` chain ends, concatenated (`wots_pk`). -/
def leafHashWithHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHashWithHash parameter (.leaf key) (digestsPayload endpoints)

/-- `D`, the first 20 bytes of `H(rho || P || root || M' || BE_32(e))` (`message_digest`). -/
def messageDigestWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) : m Digest := do
  return truncateHash (← oracleHashWithHash (digestInput randomness parameter root message key))

/-- `Ots.leaf` (`wots_leaf`): the leaf a claimed one-time signature recovers, or nothing if its
digest is not a codeword. -/
def otsLeafWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) (values : ChainIndex → Digest) :
    m (Option Digest) := do
  let digest ← messageDigestWithHash parameter root key message randomness
  let some encoding := Codeword.decode digest | return none
  let endpoints ← sequenceFin fun chainIdx =>
    recoverChainWithHash parameter key chainIdx (encoding chainIdx) (values chainIdx)
  let value ← leafHashWithHash parameter key endpoints
  return some value

/-- `Tree.fold`: fold a key's leaf and path into the root. -/
def treeFoldWithHash (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) : Nat → Digest → m Digest :=
  foldPath (fun level nodeIdx ↦ tweakableHashWithHash parameter (.node (level + 1) nodeIdx))
    key.val
    fun level ↦ if h : level < logLifetime then path ⟨level, h⟩ else 0

/-- `Ver(pk, m, sigma)`: recover the leaf of the signature's key `idx` from the message, fold it
and the path into a root, and compare it with the public key. -/
def verifyWithHash (publicKey : PublicKeyFields) (message : Message)
    (signature : SignatureFields) : m Bool := do
  let some leaf ← otsLeafWithHash publicKey.parameter publicKey.root signature.leafIndex message
      signature.randomizer
      signature.chainValues | return false
  let root ← treeFoldWithHash publicKey.parameter signature.leafIndex signature.authenticationPath
    logLifetime leaf
  return decide (root = publicKey.root)

end Verification

end LeanXmss

end
