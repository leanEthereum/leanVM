module

public import Statement.LeanXmss
public import Common.SufCma
public import Common.Defs

/-!
# The SUF-CMA game and leanXMSS with a hash oracle

The SUF-CMA game in VCVio (`Common/SufCma.lean`) and leanXMSS are over the permutation `π` alone
(`Statement/LeanXmss.lean`): every hash is Keccak-256 over `π`.
The proofs reason with the hash a query of its own (`LeanXmss.HashSpec`, the game's
`SufCma.SchemeHashSpec`), which a random oracle answers in the random-oracle steps and Keccak-256
over `π` in the random-permutation model (`SufCma.schemeHashOverPermutation`). These are those
forms, each the statement's definition with the hash a query: the game (`SufCma.SchemeWithHash`,
`forgeryGameWithHash`) and leanXMSS's algorithms
(`LeanXmss.Verification`, `LeanXmss.KeyGenerationAndSigning`, the scheme
`LeanXmss.RandomPermutationModel.schemeWithHash`).
`Common.AdvBudget` proves the statement's the hash-query forms with the hash Keccak-256 over
`π`.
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

namespace SufCma


/-- The hash of a signature scheme, `H : List UInt8 → BitVec 256`: in the model Keccak-256, its
digest read as a little-endian number (`digestBytesEquivBitVec`). -/
abbrev SchemeHashSpec := List UInt8 →ₒ BitVec 256

/-- **A signature scheme** with the hash `H` (`SchemeHashSpec`): a seed sampler, key generation from
a seed, the signer answering a request `Req` with `Resp`, the verifier of a claimed forgery `F`, and
the winning condition on the signing transcript and the forgery. -/
structure SchemeWithHash (Seed PK SK Req Resp F : Type) where
  /-- Sample the secret seed. -/
  sample : ProbComp Seed
  /-- Generate the keys from the seed. -/
  keygen : Seed → OracleComp SchemeHashSpec (PK × SK)
  /-- Answer a signing request. -/
  sign : SK → Req → OracleComp SchemeHashSpec Resp
  /-- Verify a claimed forgery. -/
  verify : PK → F → OracleComp SchemeHashSpec Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  win : QueryLog (Req →ₒ Resp) → F → Bool

variable {Seed PK SK Req Resp F : Type}

/-- **A kept-key form of a scheme**: key generation derives `D` from the seed (`derive`, hash
queries only) and continues (`rest`), but the secret key keeps `keep seed d` (leanXMSS's keeps
the seed), from which the signer derives the rest again (`rederive`) and signs as `signWith` of the
derived value. (`Common.StaticSwap` shows the two have the same success when `rederive` reruns
queries of `derive`.) -/
structure KeptKey (S : SchemeWithHash Seed PK SK Req Resp F) (D SK' : Type) where
  /-- What the signer needs, derived from the seed. -/
  derive : Seed → OracleComp SchemeHashSpec D
  /-- The rest of key generation. -/
  rest : Seed → D → OracleComp SchemeHashSpec (PK × SK)
  /-- The signer, from the derived value. -/
  signWith : D → Req → OracleComp SchemeHashSpec Resp
  /-- The secret key kept, from the seed and the derived value. -/
  keep : Seed → D → SK'
  /-- What the signer derives again from the kept key. -/
  rederive : SK' → OracleComp SchemeHashSpec D
  keygen_eq : ∀ seed, S.keygen seed = derive seed >>= rest seed
  sign_eq : ∀ seed d, ∀ keys ∈ support (rest seed d), S.sign keys.2 = signWith d

/-- The scheme with the kept key: key generation as `S`'s, keeping `keep seed d` as the key, the
signer deriving its value from the kept key first. -/
def KeptKey.scheme {S : SchemeWithHash Seed PK SK Req Resp F} {D SK' : Type}
    (K : KeptKey S D SK') : SchemeWithHash Seed PK SK' Req Resp F where
  sample := S.sample
  keygen seed := K.derive seed >>= fun d ↦ (fun keys ↦ (keys.1, K.keep seed d)) <$> K.rest seed d
  sign key request := K.rederive key >>= fun d ↦ K.signWith d request
  verify := S.verify
  win := S.win

/-- The hash in the random-permutation model: Keccak-256 over `π` (`keccak256OverPermutation`), its
digest read as a bit vector (`digestBytesEquivBitVec`). -/
def schemeHashOverPermutation : QueryImpl SchemeHashSpec (OracleComp RandomPermutationOracles) :=
  fun m ↦ digestBytesEquivBitVec <$> keccak256OverPermutation m

/-- The signing oracle in the random-permutation model. -/
def loggedSigningOracleWithHash (S : SchemeWithHash Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) :=
  QueryImpl.withLogging fun r ↦ simulateQ schemeHashOverPermutation (S.sign sk r)

/-- **The RPM game**: the game with `H` Keccak-256 over the permutation, and an adversary that
also queries `π` and `π⁻¹`. -/
noncomputable def forgeryGameWithHash (S : SchemeWithHash Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ schemeHashOverPermutation (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
      loggedSigningOracleWithHash S sk) (main pk)).run
  let verified ← simulateQ schemeHashOverPermutation (S.verify pk forgery)
  return S.win log forgery && verified


end SufCma

end Common

namespace LeanXmss

open HashSig

/-- What leanXMSS's signer derives from the secret key `S_0` and signs with: the scheme seed
`S = H(leanXMSS ‖ S_0)` and the public parameter of `S`; the secret key of the proofs' game. -/
structure SchemeSeedKey where
  /-- `S`, the scheme seed. -/
  schemeSeed : HashOutput
  /-- The public parameter `P`. -/
  parameter : PublicParameter

/-- A hash query takes an arbitrary byte string and returns 32 bytes (the SUF-CMA game's
`Common.SufCma.SchemeHashSpec`). -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- A claimed forgery with the signature's fields, the forgery of the proofs' game. -/
structure ForgeryFields where
  message : Message
  signature : SignatureFields
deriving DecidableEq

/-- A uniform secret key, in VCVio. -/
noncomputable def sampleSecretKeyVcv : ProbComp SecretKey :=
  SecretKey.mk <$> ($ᵗ Vector UInt8 32)

/-- The proofs' signing oracle, answering with the signature's fields. -/
abbrev SigningOracleSpecFields := SigningRequest →ₒ Option SignatureFields

/-- No leaf index requested twice, in a log of the proofs' signing oracle. -/
abbrev SigningTranscript.NoLeafIndexReusedFields (log : QueryLog SigningOracleSpecFields) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

namespace Verification

open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]


/-- One query to the hash `H` (`HashSpec`), which the model answers. -/
def oracleHashWithHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, A, M) = Truncate_n(H(P || A || M))` (`th`, `lean_xmss/hash.rs`). -/
def thWithHash (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    m Digest := do
  return truncateHash (← oracleHashWithHash (thInput parameter fields payload))

/-- `S = H(leanXMSS || S_0)`, all 32 bytes: the scheme seed of the secret key (`scheme_seed`). -/
def schemeSeedWithHash (secretKey : SecretKey) : m HashOutput :=
  oracleHashWithHash (seedTag ++ secretKey.bytes.toList)

/-- The tweakable hash at a hash domain's address. -/
abbrev tweakableHashWithHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    m Digest :=
  thWithHash parameter (hashDomainFields domain) payload

/-- Chain `i` of a one-time key; the step leaving position `s` hashes at chain `i`'s address of
step `s`. -/
def chainWalkWithHash (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHashWithHash parameter (.chain key chainIdx step) (littleEndianBytes 18 value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChainWithHash (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalkWithHash parameter key chainIdx digit.val (chainLength - 1 - digit.val) value

/-- The one-time leaf: the hash of the `v` chain ends (`wots_leaf_hash`). -/
def leafHashWithHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHashWithHash parameter (.leaf key) (digestsPayload endpoints)

/-- `D = Th(P, A_msg(e), M || rho)` (`message_digest`). -/
def messageDigestWithHash (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomness : Randomizer) : m Digest :=
  tweakableHashWithHash parameter (.message key)
    (message.bytes.toList ++ littleEndianBytes 18 randomness)

/-- `Ots.leaf` (`wots_leaf`): the leaf a claimed one-time signature recovers, or nothing if its
digest is not a codeword. -/
def otsLeafWithHash (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomness : Randomizer) (values : ChainIndex → Digest) : m (Option Digest) := do
  let digest ← messageDigestWithHash parameter key message randomness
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

/-- `Ver(pk, m, sigma)`: recover the leaf of the signature's key from the message, fold it and the
path into a root, and compare it with the public key. -/
def verifyWithHash (publicKey : PublicKeyFields) (message : Message) (signature : SignatureFields) :
    m Bool := do
  let index := signature.leafIndex
  let some leaf ← otsLeafWithHash publicKey.parameter index message signature.randomizer
      signature.chainValues | return false
  let root ← treeFoldWithHash publicKey.parameter index signature.authenticationPath logLifetime
    leaf
  return decide (root = publicKey.root)

end Verification

namespace KeyGenerationAndSigning

open Verification HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]


/-- `wots_secrets`: the starts of the `v` chains of a one-time key, one seed derivation each. -/
def otsSecretsWithHash (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chainIdx =>
    thWithHash parameter (keygenDomainFields (.oneTimeChain key chainIdx)) (littleEndianBytes 32 seed)

/-- The chain ends of a one-time key. -/
def oneTimePublicKeyWithHash (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput) :
    m (ChainIndex → Digest) := do
  let secrets ← otsSecretsWithHash parameter key seed
  sequenceFin fun chainIdx =>
    chainWalkWithHash parameter key chainIdx 0 (chainLength - 1) (secrets chainIdx)

/-- The randomizer trials `R0 + c, R0 + c + 1, ...`, stopping at the first codeword. -/
def otsSignFromWithHash (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) (base : Randomizer) :
    Nat → Nat → m (Option (Randomizer × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomness := base + BitVec.ofNat digestBits trial
      let digest ← messageDigestWithHash parameter key message randomness
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecretsWithHash parameter key seed
          let values ← sequenceFin fun chainIdx =>
            chainWalkWithHash parameter key chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (randomness, values)
      | none => otsSignFromWithHash parameter key seed message base attempts (trial + 1)

/-- `wots_sign`: derive `R0`, take the least admissible trial, then open the chains. -/
def otsSignWithHash (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) : m (Option (Randomizer × (ChainIndex → Digest))) := do
  -- `R0`, the randomizer base (`TWEAK_RANDOMIZER = 7`)
  let base ← thWithHash parameter (tweakFields 7 0 0 key)
    (littleEndianBytes 32 seed ++ message.bytes.toList)
  otsSignFromWithHash parameter key seed message base randomizerAttemptLimit 0

/-- `S || LE_32(0) || LE_32(2^32 - 1)`: what the public parameter hashes (`public_param`), the
scheme seed, then the first and the last leaf index of the key. -/
def parameterPayload (seed : HashOutput) : HashInput :=
  littleEndianBytes 32 seed ++ littleEndianBytes 4 (BitVec.ofNat 32 0) ++
    littleEndianBytes 4 (BitVec.ofNat 32 (lifetime - 1))

/-- Node `nodeIdx` at tree level `level`, from the one-time keys below it: node `j` of level
`level` is above the leaf indices `idx` with `idx / 2^level = j`. -/
def treeNodeWithHash (parameter : PublicParameter) (seed : HashOutput) :
    Nat → Nat → m Digest :=
  buildTree (fun nodeIdx ↦ do
      let key : LeafIndex := ⟨nodeIdx % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHashWithHash parameter key (← oneTimePublicKeyWithHash parameter key seed))
    fun level nodeIdx ↦ tweakableHashWithHash parameter (.node (level + 1) nodeIdx)

/-- The authentication path of key `e`: at level `level`, the sibling of `e / 2^level`. -/
def treePathWithHash (parameter : PublicParameter) (seed : HashOutput) (key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    treeNodeWithHash parameter seed level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- `Gen` (`key_gen`): hash the secret key `S_0` into `S`, derive the public parameter and build
the tree. -/
def keygenWithHash (secretKey : SecretKey) :
    OracleComp HashSpec (PublicKeyFields × SchemeSeedKey) :=
  do
  let seed ← schemeSeedWithHash secretKey
  let parameter ← thWithHash 0 (keygenDomainFields .parameter) (parameterPayload seed)
  let root ← treeNodeWithHash parameter seed logLifetime 0
  return (⟨root, parameter⟩, ⟨seed, parameter⟩)

/-- `Sign` at leaf index `idx`: key `idx` signs `m`, and the signature carries the key's path. -/
def signWithHash (secretKey : SchemeSeedKey) (index : LeafIndex) (message : Message) :
    m (Option SignatureFields) := do
  let some (randomness, values) ← otsSignWithHash secretKey.parameter index secretKey.schemeSeed
      message
    | return none
  let path ← treePathWithHash secretKey.parameter secretKey.schemeSeed index
  return some ⟨index, randomness, values, path⟩

/-- `S` and `P` from the secret key `S_0`, as key generation and the signer derive them. -/
def deriveSchemeSeedKey (secretKey : SecretKey) : OracleComp HashSpec SchemeSeedKey := do
  let seed ← schemeSeedWithHash secretKey
  let parameter ← thWithHash 0 (keygenDomainFields .parameter) (parameterPayload seed)
  return ⟨seed, parameter⟩

/-! ### The randomizer trials, step by step

Lean derives a recursive definition's equations by splitting on its `match`, here on a decoded digest,
whose test sums the `v = 72` digits: the elaborator runs out of recursion depth evaluating it. These
are the equations of both signers' trials, proved with the decoding kept opaque. -/

section Trials

attribute [local irreducible] Codeword.decode

variable {m : Type → Type} [Monad m] (parameter : PublicParameter) (key : LeafIndex)
  (seed : HashOutput) (message : Message) (base : Randomizer)

theorem otsSignFromWithHash_zero [HasQuery HashSpec m] (trial : Nat) :
    otsSignFromWithHash (m := m) parameter key seed message base 0 trial = pure none := rfl

theorem otsSignFromWithHash_succ [HasQuery HashSpec m] (attempts trial : Nat) :
    otsSignFromWithHash (m := m) parameter key seed message base (attempts + 1) trial = (do
      let randomness := base + BitVec.ofNat digestBits trial
      let digest ← messageDigestWithHash parameter key message randomness
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecretsWithHash parameter key seed
          let values ← sequenceFin fun chainIdx =>
            chainWalkWithHash parameter key chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (randomness, values)
      | none => otsSignFromWithHash parameter key seed message base attempts (trial + 1)) := rfl

variable (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

theorem otsSignFrom_zero (trial : Nat) :
    otsSignFrom π parameter key seed message base 0 trial = pure none := rfl

theorem otsSignFrom_succ (attempts trial : Nat) :
    otsSignFrom π parameter key seed message base (attempts + 1) trial = (do
      let randomizer := base + BitVec.ofNat digestBits trial
      let digest ← messageDigest π parameter key message randomizer
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecrets π parameter key seed
          let values ← sequenceFin fun chainIndex =>
            chainWalk π parameter key chainIndex 0 (encoding chainIndex).val (secrets chainIndex)
          return some (randomizer, values)
      | none => otsSignFrom π parameter key seed message base attempts (trial + 1)) := rfl

end Trials

end KeyGenerationAndSigning

namespace RandomPermutationModel

open Common Common.SufCma


/-- leanXMSS in the generic SUF-CMA game: the secret key, key generation, the signer of a request,
the verifier, and the winning condition: a valid transcript without the forgery
(`SignerReturnedForgery`). -/
noncomputable def schemeWithHash :
    SchemeWithHash SecretKey PublicKeyFields SchemeSeedKey SigningRequest
      (Option SignatureFields) ForgeryFields where
  sample := sampleSecretKeyVcv
  keygen := KeyGenerationAndSigning.keygenWithHash
  sign sk request :=
    KeyGenerationAndSigning.signWithHash (m := OracleComp HashSpec) sk request.leafIndex
        request.message
  verify pk forgery :=
    Verification.verifyWithHash (m := OracleComp HashSpec) pk forgery.message forgery.signature
  win log forgery :=
    decide (SigningTranscript.NoLeafIndexReusedFields log ∧
      ¬SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature)

attribute [local irreducible] KeyGenerationAndSigning.treeNodeWithHash
  KeyGenerationAndSigning.signWithHash

/-- The rest of leanXMSS's key generation once `S` and `P` are derived: the tree's root. Its
spec is `KeptKey`'s, `SufCma.SchemeHashSpec`: with the equal `HashSpec`, the kernel would unfold
the computation's `support` before the specs when it checks `keptKey`. -/
def keygenRest (key : SchemeSeedKey) :
    OracleComp SufCma.SchemeHashSpec (PublicKeyFields × SchemeSeedKey) := do
  let root ← KeyGenerationAndSigning.treeNodeWithHash key.parameter key.schemeSeed
    logLifetime 0
  return (⟨root, key.parameter⟩, key)

theorem keygen_eq_derive (secretKey : SecretKey) :
    schemeWithHash.keygen secretKey =
      KeyGenerationAndSigning.deriveSchemeSeedKey secretKey >>= keygenRest := by
  simp only [schemeWithHash, KeyGenerationAndSigning.keygenWithHash,
    KeyGenerationAndSigning.deriveSchemeSeedKey, keygenRest, bind_assoc, pure_bind]

theorem keygenRest_key (key : SchemeSeedKey) :
    ∀ keys ∈ support (keygenRest key), keys.2 = key := by
  intro keys hkeys
  simp only [keygenRest, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hkeys
  obtain ⟨_, _, rfl⟩ := hkeys
  rfl

/-- leanXMSS's key generation derives `S` and `P` first and keeps the secret key `S_0`; its signer
derives `S` and `P` again and signs with them. -/
noncomputable def keptKey : KeptKey schemeWithHash SchemeSeedKey SecretKey where
  derive := KeyGenerationAndSigning.deriveSchemeSeedKey
  rest _ := keygenRest
  signWith key request := schemeWithHash.sign key request
  keep secretKey _ := secretKey
  rederive := KeyGenerationAndSigning.deriveSchemeSeedKey
  keygen_eq := keygen_eq_derive
  sign_eq _ key keys hkeys := by rw [keygenRest_key key keys hkeys]

/-- leanXMSS with the statement's secret key, the seed `S_0`: the signer derives `S` and `P`
first. -/
noncomputable abbrev schemeWithHashFromSeed :
    SchemeWithHash SecretKey PublicKeyFields SecretKey SigningRequest (Option SignatureFields)
      ForgeryFields :=
  keptKey.scheme

end RandomPermutationModel

end LeanXmss

end
