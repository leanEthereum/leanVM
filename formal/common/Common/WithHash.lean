module

public import Statement.LeanXmss
public import Common.SufCma
public import Common.Defs
public import Common.TwoHash.Scheme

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

/-- What leanXMSS's signer signs with: the secret key `S` (the chain starts derive from it), the
public parameter, `SK.prf` and the tree's root; the secret key of the proofs' game. -/
structure SignerKey where
  /-- `S`, the 32-byte secret key. -/
  secretKey : SecretKey
  /-- The public parameter `P`. -/
  parameter : PublicParameter
  /-- `SK.prf`, the key of the randomizer. -/
  prfKey : List UInt8
  /-- The root of the tree, which the message digest hashes. -/
  root : Digest

/-- A hash query takes an arbitrary byte string and returns 32 bytes (the SUF-CMA game's
`Common.SufCma.SchemeHashSpec`). -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- How a SHAKE256 call reads its output: the keys `P || SK.prf`, or the chain starts of a one-time
key. -/
inductive ShakeRead where
  | keys
  | oneTimeKey
deriving DecidableEq

/-- The bytes a SHAKE256 call reads. -/
def ShakeRead.bytes : ShakeRead → Nat
  | .keys => 18 + prfKeyByteCount
  | .oneTimeKey => 18 * chainCount

/-- A SHAKE256 answer: the longest read's bytes. -/
abbrev ShakeOutput := Vector UInt8 (18 * chainCount)

/-- A SHAKE256 answer from the bytes read, zeros after them. -/
def shakeOutputOf (_ : ShakeRead) (bytes : List UInt8) : ShakeOutput :=
  Vector.ofFn fun i ↦ bytes.getD i 0

/-- A SHAKE256 query takes a byte string and the call's reading. -/
abbrev ShakeCallSpec := (HashInput × ShakeRead) →ₒ ShakeOutput

/-- Keccak-256 and SHAKE256, the hashes of key generation and the signer. -/
abbrev TwoHash := Common.TwoHash.TwoHashSpec HashOutput ShakeOutput ShakeRead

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
def thWithHash (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    m Digest := do
  return truncateHash (← oracleHashWithHash (thInput parameter fields payload))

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

/-- The one-time leaf: the hash of the `v` chain ends, concatenated (`wots_pk`). -/
def leafHashWithHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHashWithHash parameter (.leaf key) (digestsPayload endpoints)

/-- `D`, the first 18 bytes of `H(rho || P || root || M' || BE_32(e))` (`message_digest`). -/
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

/-- `Ver(pk, m, sigma)`: recover the leaf of the signature's key from the message, fold it and the
path into a root, and compare it with the public key. -/
def verifyWithHash (publicKey : PublicKeyFields) (message : Message) (signature : SignatureFields) :
    m Bool := do
  let index := signature.leafIndex
  let some leaf ← otsLeafWithHash publicKey.parameter publicKey.root index message
      signature.randomizer
      signature.chainValues | return false
  let root ← treeFoldWithHash publicKey.parameter index signature.authenticationPath logLifetime
    leaf
  return decide (root = publicKey.root)

end Verification

namespace KeyGenerationAndSigning

open HashSig.OverPermutation

/-! ### SHAKE256's output length -/

section ShakeLength

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

theorem length_rateBytes (state : LeanVM.Semantics.KeccakState) : (rateBytes state).length = 136 := by
  simp [rateBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_flatMap]

/-- Two readings that agree on `136 (more + 1)` bytes agree on the squeeze. -/
theorem squeezeWith_map_congr {α : Type} :
    ∀ (more : ℕ) (state : LeanVM.Semantics.KeccakState) (F G : List UInt8 → α),
      (∀ r : List UInt8, r.length = 136 * (more + 1) → F r = G r) →
        F <$> squeezeWith π more state = G <$> squeezeWith π more state
  | 0, state, F, G, h => by
    simp only [squeezeWith, map_pure]
    rw [h _ (by rw [length_rateBytes])]
  | more + 1, state, F, G, h => by
    simp only [squeezeWith, map_bind, map_pure]
    refine bind_congr fun next ↦ ?_
    have := squeezeWith_map_congr more next (fun rest ↦ F (rateBytes state ++ rest))
      (fun rest ↦ G (rateBytes state ++ rest))
      fun r hr ↦ h _ (by rw [List.length_append, length_rateBytes, hr]; ring)
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using this

/-- Two readings that agree on `L` bytes agree on SHAKE256 read to `L` bytes. -/
theorem shake256_map_congr {α : Type} (input : HashInput) (L : ℕ) (F G : List UInt8 → α)
    (h : ∀ r : List UInt8, r.length = L → F r = G r) :
    F <$> shake256 π input L = G <$> shake256 π input L := by
  simp only [shake256, map_bind, map_pure]
  refine bind_congr fun state ↦ ?_
  have := squeezeWith_map_congr π ((L - 1) / LeanVM.Protocol.KeccakHash.rate) state
    (fun r ↦ F (r.take L)) (fun r ↦ G (r.take L))
    fun r hr ↦ h _ (by rw [List.length_take, hr]; simp only [LeanVM.Protocol.KeccakHash.rate]; omega)
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using this

end ShakeLength

theorem take_toList_shakeOutputOf (read : ShakeRead) (bytes : List UInt8)
    (h : bytes.length ≤ 18 * chainCount) :
    (shakeOutputOf read bytes).toList.take bytes.length = bytes := by
  apply List.ext_getElem
  · simp only [List.length_take, Vector.length_toList]; omega
  · intro i hi _
    simp only [shakeOutputOf, List.getElem_take, Vector.getElem_toList, Vector.getElem_ofFn]
    simp only [List.length_take, Vector.length_toList] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem toList_shakeOutputOf_of_length (read : ShakeRead) (bytes : List UInt8)
    (h : bytes.length = 18 * chainCount) : (shakeOutputOf read bytes).toList = bytes := by
  have := take_toList_shakeOutputOf read bytes h.le
  rwa [h, List.take_of_length_le (by simp)] at this

/-- A Keccak-256 query of a two-hash computation is the first oracle's. -/
theorem simulateQ_hashQuery {r : Type → Type} [Monad r] [LawfulMonad r] (τ : QueryImpl TwoHash r)
    (input : HashInput) :
    simulateQ τ (HasQuery.query (spec := HashSpec) (m := OracleComp TwoHash) input) =
      τ (.inl input) := by
  rw [HasQuery.instOfMonadLift_query]
  exact simulateQ_spec_query τ (.inl input)

/-- A SHAKE256 query of a two-hash computation is the second oracle's. -/
theorem simulateQ_shakeQuery {r : Type → Type} [Monad r] [LawfulMonad r] (τ : QueryImpl TwoHash r)
    (call : HashInput × ShakeRead) :
    simulateQ τ (HasQuery.query (spec := ShakeCallSpec) (m := OracleComp TwoHash) call) =
      τ (.inr call) := by
  rw [HasQuery.instOfMonadLift_query]
  exact simulateQ_spec_query τ (.inr call)

end KeyGenerationAndSigning

namespace KeyGenerationAndSigning

open Verification HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- One SHAKE256 query, read as `read` reads it. -/
def shakeWithHash (input : HashInput) (read : ShakeRead) : m ShakeOutput :=
  HasQuery.query (spec := ShakeCallSpec) (m := m) (input, read)

/-- The keys' SHAKE256 input `keysTag || A_keys || S`. -/
def keysInput (secretKey : SecretKey) : HashInput :=
  keysTag ++ addressBytes (keygenDomainFields .keys) ++ secretKey.bytes.toList

/-- One-time key `e`'s SHAKE256 input `P || A_prf(e) || S`. -/
def otsInput (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) : HashInput :=
  thInput parameter (keygenDomainFields (.oneTimeKey key)) secretKey.bytes.toList

/-- `P || SK.prf`, the first `18 + 32` bytes of `SHAKE256(keysTag || A_keys || S)`. -/
def keysOfOutput (output : ShakeOutput) : PublicParameter × List UInt8 :=
  let bytes := output.toList.take ShakeRead.keys.bytes
  (ofLittleEndianBytes 18 (bytes.take 18), bytes.drop 18)

/-- `P || SK.prf` from the secret key (`deriveKeys`). -/
def deriveKeysWithHash (secretKey : SecretKey) : m (PublicParameter × List UInt8) :=
  keysOfOutput <$> shakeWithHash (keysInput secretKey) .keys

/-- The starts of the `v` chains of a one-time key, `SHAKE256(P || A_prf(e) || S)` read to `18 v`
bytes (`otsSecrets`). -/
def otsSecretsWithHash (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    m (ChainIndex → Digest) :=
  (fun output : ShakeOutput ↦ digestsOfPayload chainCount output.toList) <$>
    shakeWithHash (otsInput parameter key secretKey) .oneTimeKey

/-- The chain ends of a one-time key. -/
def oneTimePublicKeyWithHash (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) : m (ChainIndex → Digest) := do
  let secrets ← otsSecretsWithHash parameter key secretKey
  sequenceFin fun chainIdx =>
    chainWalkWithHash parameter key chainIdx 0 (chainLength - 1) (secrets chainIdx)

/-- The randomizer trials `R0 + c, R0 + c + 1, ...`, stopping at the first codeword. -/
def otsSignFromWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (secretKey : SecretKey) (message : Message) (base : Randomizer) :
    Nat → Nat → m (Option (Randomizer × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomness := randomizerTrial base trial
      let digest ← messageDigestWithHash parameter root key message randomness
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecretsWithHash parameter key secretKey
          let values ← sequenceFin fun chainIdx =>
            chainWalkWithHash parameter key chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (randomness, values)
      | none => otsSignFromWithHash parameter root key secretKey message base attempts (trial + 1)

/-- `R0`'s Keccak-256 input `SK.prf || P || M' || BE_32(e)`, 118 bytes. -/
def randomizerInput (prfKey : List UInt8) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) : HashInput :=
  prfKey ++ littleEndianBytes 18 parameter ++ framedMessage message ++
    bigEndianBytes 4 (BitVec.ofNat 32 key.val)

/-- `R0 = Truncate_18(H(SK.prf || P || M' || BE_32(e)))` (`randomizerBaseOf`). -/
def randomizerBaseWithHash (prfKey : List UInt8) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) : m Randomizer := do
  return truncateHash (← oracleHashWithHash (randomizerInput prfKey parameter message key))

/-- `wots_sign`: derive `R0`, take the least admissible trial, then open the chains. -/
def otsSignWithHash (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest)
    (key : LeafIndex) (secretKey : SecretKey) (message : Message) :
    m (Option (Randomizer × (ChainIndex → Digest))) := do
  let base ← randomizerBaseWithHash prfKey parameter message key
  otsSignFromWithHash parameter root key secretKey message base randomizerAttemptLimit 0

/-- Node `nodeIdx` at tree level `level`, from the one-time keys below it: node `j` of level
`level` is above the leaf indices `idx` with `idx / 2^level = j`. -/
def treeNodeWithHash (parameter : PublicParameter) (secretKey : SecretKey) :
    Nat → Nat → m Digest :=
  buildTree (fun nodeIdx ↦ do
      let key : LeafIndex := ⟨nodeIdx % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHashWithHash parameter key (← oneTimePublicKeyWithHash parameter key secretKey))
    fun level nodeIdx ↦ tweakableHashWithHash parameter (.node (level + 1) nodeIdx)

/-- The authentication path of key `e`: at level `level`, the sibling of `e / 2^level`. -/
def treePathWithHash (parameter : PublicParameter) (secretKey : SecretKey) (key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    treeNodeWithHash parameter secretKey level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- `P`, `SK.prf` and the root from the secret key `S`, as key generation and the signer derive
them. -/
def deriveSignerKey (secretKey : SecretKey) : m SignerKey := do
  let (parameter, prfKey) ← deriveKeysWithHash secretKey
  let root ← treeNodeWithHash parameter secretKey logLifetime 0
  return ⟨secretKey, parameter, prfKey, root⟩

/-- `Gen` (`key_gen`): derive `P` and `SK.prf`, then build the tree. -/
def keygenWithHash (secretKey : SecretKey) : m (PublicKeyFields × SignerKey) := do
  let key ← deriveSignerKey secretKey
  return (⟨key.root, key.parameter⟩, key)

/-- `Sign` at leaf index `idx`: key `idx` signs `m`, and the signature carries the key's path. -/
def signWithHash (key : SignerKey) (index : LeafIndex) (message : Message) :
    m (Option SignatureFields) := do
  let some (randomness, values) ← otsSignWithHash key.parameter key.prfKey key.root index
      key.secretKey message
    | return none
  let path ← treePathWithHash key.parameter key.secretKey index
  return some ⟨index, randomness, values, path⟩

/-! ### The randomizer trials, step by step

Lean derives a recursive definition's equations by splitting on its `match`, here on a decoded digest,
whose test sums the `v = 72` digits: the elaborator runs out of recursion depth evaluating it. These
are the equations of both signers' trials, proved with the decoding kept opaque. -/

section Trials

attribute [local irreducible] Codeword.decode

variable (parameter : PublicParameter) (root : Digest) (key : LeafIndex) (secretKey : SecretKey)
  (message : Message) (base : Randomizer)

theorem otsSignFromWithHash_zero (trial : Nat) :
    otsSignFromWithHash (m := m) parameter root key secretKey message base 0 trial = pure none :=
  rfl

theorem otsSignFromWithHash_succ (attempts trial : Nat) :
    otsSignFromWithHash (m := m) parameter root key secretKey message base (attempts + 1) trial =
      (do
        let randomness := randomizerTrial base trial
        let digest ← messageDigestWithHash parameter root key message randomness
        match Codeword.decode digest with
        | some encoding => do
            let secrets ← otsSecretsWithHash parameter key secretKey
            let values ← sequenceFin fun chainIdx =>
              chainWalkWithHash parameter key chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
            return some (randomness, values)
        | none =>
            otsSignFromWithHash parameter root key secretKey message base attempts (trial + 1)) :=
  rfl

variable {m' : Type → Type} [Monad m'] (π : LeanVM.Semantics.KeccakState → m' LeanVM.Semantics.KeccakState)

theorem otsSignFrom_zero (trial : Nat) :
    otsSignFrom π parameter root key secretKey message base 0 trial = pure none := rfl

theorem otsSignFrom_succ (attempts trial : Nat) :
    otsSignFrom π parameter root key secretKey message base (attempts + 1) trial = (do
      let randomizer := randomizerTrial base trial
      let digest ← messageDigest π parameter root key message randomizer
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecrets π parameter key secretKey
          let values ← sequenceFin fun chainIndex =>
            chainWalk π parameter key chainIndex 0 (encoding chainIndex).val (secrets chainIndex)
          return some (randomizer, values)
      | none => otsSignFrom π parameter root key secretKey message base attempts (trial + 1)) :=
  rfl

end Trials

end KeyGenerationAndSigning

namespace RandomPermutationModel

open Common Common.TwoHash

/-- leanXMSS in the generic SUF-CMA game with its two hashes: the secret key, key generation, the
signer of a request, the verifier (Keccak-256 alone), and the winning condition: a valid
transcript without the forgery (`SignerReturnedForgery`). -/
noncomputable def schemeWithHash :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead SecretKey PublicKeyFields SignerKey
      SigningRequest (Option SignatureFields) ForgeryFields where
  sample := sampleSecretKeyVcv
  keygen := KeyGenerationAndSigning.keygenWithHash (m := OracleComp TwoHash)
  sign sk request :=
    KeyGenerationAndSigning.signWithHash (m := OracleComp TwoHash) sk request.leafIndex
      request.message
  verify pk forgery :=
    Verification.verifyWithHash (m := OracleComp TwoHash) pk forgery.message forgery.signature
  win log forgery :=
    decide (SigningTranscript.NoLeafIndexReusedFields log ∧
      ¬Common.SufCma.SignerReturnedForgery SigningRequest.message log forgery.message
        forgery.signature)

attribute [local irreducible] KeyGenerationAndSigning.treeNodeWithHash
  KeyGenerationAndSigning.signWithHash

/-- The rest of leanXMSS's key generation once `P`, `SK.prf` and the root are derived: the public
key. -/
def keygenRest (key : SignerKey) : OracleComp TwoHash (PublicKeyFields × SignerKey) :=
  pure (⟨key.root, key.parameter⟩, key)

theorem keygen_eq_derive (secretKey : SecretKey) :
    schemeWithHash.keygen secretKey =
      KeyGenerationAndSigning.deriveSignerKey secretKey >>= keygenRest := rfl

theorem keygenRest_key (key : SignerKey) :
    ∀ keys ∈ support (keygenRest key), keys.2 = key := by
  intro keys hkeys
  simp only [keygenRest, support_pure, Set.mem_singleton_iff] at hkeys
  rw [hkeys]

/-- leanXMSS's key generation derives `P`, `SK.prf` and the root first and keeps the secret key
`S`; its signer derives them again and signs with them. -/
noncomputable def keptKey : KeptKey schemeWithHash SignerKey SecretKey where
  derive := KeyGenerationAndSigning.deriveSignerKey
  rest _ := keygenRest
  signWith key request := schemeWithHash.sign key request
  keep secretKey _ := secretKey
  rederive := KeyGenerationAndSigning.deriveSignerKey
  keygen_eq := keygen_eq_derive
  sign_eq _ key keys hkeys := by rw [keygenRest_key key keys hkeys]

/-- leanXMSS with the statement's secret key `S`: the signer derives `P`, `SK.prf` and the root
first. -/
noncomputable abbrev schemeWithHashFromSeed :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead SecretKey PublicKeyFields SecretKey
      SigningRequest (Option SignatureFields) ForgeryFields :=
  keptKey.scheme

end RandomPermutationModel

end LeanXmss

end
