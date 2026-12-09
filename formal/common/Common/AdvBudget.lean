module

public import Common.WithHash
public import Common.SchemeNaturality
public import Common.PiOnly
public import Common.Linear
public import Common.StaticSwap

/-!
# Adv budget

In parts:

* The statement's SUF-CMA game and leanXMSS are the hash-query forms, the hash over `π`
* SUF-CMA security at the adversary's own count
-/

@[expose] public section

/-!
## The SUF-CMA game in VCVio and leanXMSS are the hash-query forms, the hash over `π`

The statement's signature schemes hash with Keccak-256 over the permutation they are given
(`HashSig.OverPermutation.keccakHash`); the proofs' forms query a hash (`Common.WithHash`). With the
model's permutation `π`, the statement's algorithms are the hash-query ones with each query
answered by Keccak-256 over `π` (`SufCma.schemeHashOverPermutation`):

* `SufCma.SchemeWithHash.overPermutation`: a hash-query scheme with its queries so answered, a
  scheme of VCVio's game (`Common.SufCma`), whose game is the hash-query one
  (`SufCma.forgeryGame_overPermutation`);
* `LeanXmss.RandomPermutationModel.overPermutation_generateKeys`, `overPermutation_sign`,
  `overPermutation_verify`: `schemeWithHashFromSeed` (`schemeWithHash` with the seed as the key) so
  answered generates, signs and verifies on the fields as the statement does.
-/

open OracleComp OracleSpec

namespace Common.SufCma

variable {Seed PK SK Req Resp F : Type}

/-- **A hash-query scheme over `π`**: its algorithms with each hash query answered by Keccak-256
over `π` (`schemeHashOverPermutation`). -/
def SchemeWithHash.overPermutation (S : SchemeWithHash Seed PK SK Req Resp F) :
    Scheme Seed PK SK Req Resp F where
  sampleSeed := S.sample
  generateKeys seed := simulateQ schemeHashOverPermutation (S.keygen seed)
  sign sk r := simulateQ schemeHashOverPermutation (S.sign sk r)
  verify pk f := simulateQ schemeHashOverPermutation (S.verify pk f)
  winningCondition := S.win

/-- VCVio's game of a hash-query scheme over `π` is its hash-query game. -/
theorem forgeryGame_overPermutation (S : SchemeWithHash Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    forgeryGame S.overPermutation main = forgeryGameWithHash S main := rfl

end Common.SufCma

namespace LeanXmss

open HashSig

open Common Common.SufCma

/-! ## The combinators commute with a simulation -/

section Combinators

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  (impl : QueryImpl spec (OracleComp spec'))

open Verification HashSig.OverPermutation

theorem simulateQ_sequenceFin {α : Type} {n : ℕ} (c : Fin n → OracleComp spec α) :
    simulateQ impl (sequenceFin c) = sequenceFin fun i ↦ simulateQ impl (c i) :=
  sequenceFin_natural (fun x ↦ simulateQ impl x) (fun _ ↦ simulateQ_pure ..)
    (fun _ _ ↦ simulateQ_bind ..) c

theorem simulateQ_walkChain {top : ℕ} (step : Fin top → Digest → OracleComp spec Digest)
    (start steps : ℕ) (value : Digest) :
    simulateQ impl (walkChain step start steps value) =
      walkChain (fun t v ↦ simulateQ impl (step t v)) start steps value :=
  walkChain_natural (fun x ↦ simulateQ impl x) (fun _ ↦ simulateQ_pure ..)
    (fun _ _ ↦ simulateQ_bind ..) step start steps value

theorem simulateQ_foldPath (node : ℕ → ℕ → HashInput → OracleComp spec Digest) (idx : ℕ)
    (path : ℕ → Digest) (levels : ℕ) (value : Digest) :
    simulateQ impl (foldPath node idx path levels value) =
      foldPath (fun l i x ↦ simulateQ impl (node l i x)) idx path levels value :=
  foldPath_natural (fun x ↦ simulateQ impl x) (fun _ ↦ simulateQ_pure ..)
    (fun _ _ ↦ simulateQ_bind ..) node idx path levels value

theorem simulateQ_buildTree (leaf : ℕ → OracleComp spec Digest)
    (node : ℕ → ℕ → HashInput → OracleComp spec Digest) (level index : ℕ) :
    simulateQ impl (buildTree leaf node level index) =
      buildTree (fun i ↦ simulateQ impl (leaf i)) (fun l i x ↦ simulateQ impl (node l i x))
        level index :=
  buildTree_natural (fun x ↦ simulateQ impl x) (fun _ _ ↦ simulateQ_bind ..) leaf node level
    index

end Combinators

/-! ## leanXMSS's algorithms -/

local notation "σ" => Common.TwoHash.twoHashOverPermutation digestBytesEquivBitVec
  ShakeRead.bytes shakeOutputOf

-- The elaborator would otherwise evaluate the digit sum of `Codeword.Valid` when it reduces a
-- `match` on a decoded digest.
attribute [local irreducible] Codeword.decode

namespace Verification

open HashSig.OverPermutation

theorem simulateQ_oracleHashWithHash (input : HashInput) :
    simulateQ σ (oracleHashWithHash (m := OracleComp TwoHash) input) =
      keccakHash queryPermutation input := by
  rw [oracleHashWithHash, KeyGenerationAndSigning.simulateQ_hashQuery, keccakHash]
  refine congrArg (· <$> _) (funext fun digest ↦ ?_)
  simp only [digestBytesEquivBitVec_apply, LeanVM.Protocol.Digest256.toBytes,
    Vector.toList]

theorem simulateQ_thWithHash (parameter : PublicParameter) (fields : AddressFields)
    (payload : HashInput) :
    simulateQ σ (thWithHash (m := OracleComp TwoHash) parameter fields payload) =
      th queryPermutation parameter fields payload := by
  simp only [thWithHash, th, simulateQ_bind, simulateQ_pure, simulateQ_oracleHashWithHash]

theorem simulateQ_tweakableHashWithHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    simulateQ σ (tweakableHashWithHash (m := OracleComp TwoHash) parameter domain payload) =
      tweakableHash queryPermutation parameter domain payload :=
  simulateQ_thWithHash _ _ _

theorem simulateQ_chainWalkWithHash (parameter : PublicParameter) (key : LeafIndex)
    (chainIdx : ChainIndex) (start steps : ℕ) (value : Digest) :
    simulateQ σ (chainWalkWithHash (m := OracleComp TwoHash) parameter key chainIdx start steps
      value) = chainWalk queryPermutation parameter key chainIdx start steps value := by
  simp only [chainWalkWithHash, chainWalk, simulateQ_walkChain, simulateQ_tweakableHashWithHash]

theorem simulateQ_recoverChainWithHash (parameter : PublicParameter) (key : LeafIndex)
    (chainIdx : ChainIndex) (digit : WinternitzDigit) (value : Digest) :
    simulateQ σ (recoverChainWithHash (m := OracleComp TwoHash) parameter key chainIdx digit
      value) = recoverChain queryPermutation parameter key chainIdx digit value :=
  simulateQ_chainWalkWithHash _ _ _ _ _ _

theorem simulateQ_leafHashWithHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    simulateQ σ (leafHashWithHash (m := OracleComp TwoHash) parameter key endpoints) =
      leafHash queryPermutation parameter key endpoints :=
  simulateQ_tweakableHashWithHash _ _ _

theorem simulateQ_messageDigestWithHash (parameter : PublicParameter) (root : Digest)
    (key : LeafIndex) (message : Message) (randomness : Randomizer) :
    simulateQ σ (messageDigestWithHash (m := OracleComp TwoHash) parameter root key message
      randomness) = messageDigest queryPermutation parameter root key message randomness := by
  simp only [messageDigestWithHash, messageDigest, simulateQ_bind, simulateQ_pure,
    simulateQ_oracleHashWithHash]

theorem simulateQ_otsLeafWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) (values : ChainIndex → Digest) :
    simulateQ σ (otsLeafWithHash (m := OracleComp TwoHash) parameter root key message randomness
      values) = otsLeaf queryPermutation parameter root key message randomness values := by
  simp only [otsLeafWithHash, otsLeaf, simulateQ_bind, simulateQ_messageDigestWithHash]
  congr 1; funext digest
  rcases Codeword.decode digest with _ | encoding
  · simp
  · simp only [simulateQ_bind, simulateQ_sequenceFin, simulateQ_recoverChainWithHash,
      simulateQ_leafHashWithHash, simulateQ_pure]

theorem simulateQ_treeFoldWithHash (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (value : Digest) :
    simulateQ σ (treeFoldWithHash (m := OracleComp TwoHash) parameter key path levels value) =
      treeFold queryPermutation parameter key path levels value := by
  simp only [treeFoldWithHash, treeFold, simulateQ_foldPath, simulateQ_tweakableHashWithHash]

theorem simulateQ_verifyWithHash (publicKey : PublicKeyFields) (message : Message)
    (signature : SignatureFields) :
    simulateQ σ (verifyWithHash (m := OracleComp TwoHash) publicKey message signature) =
      verifyFields queryPermutation publicKey message signature := by
  simp only [verifyWithHash, verifyFields, simulateQ_bind, simulateQ_otsLeafWithHash]
  congr 1; funext leaf
  rcases leaf with _ | leaf
  · simp
  · simp only [simulateQ_bind, simulateQ_treeFoldWithHash, simulateQ_pure]

end Verification

namespace KeyGenerationAndSigning

open Verification HashSig.OverPermutation


theorem simulateQ_shakeWithHash (input : HashInput) (read : ShakeRead) :
    simulateQ σ (shakeWithHash (m := OracleComp TwoHash) input read) =
      shakeOutputOf read <$> shake256 queryPermutation input read.bytes := by
  rw [shakeWithHash, simulateQ_shakeQuery]
  rfl

theorem simulateQ_deriveKeysWithHash (secretKey : SecretKey) :
    simulateQ σ (deriveKeysWithHash (m := OracleComp TwoHash) secretKey) =
      deriveKeys queryPermutation secretKey := by
  simp only [deriveKeysWithHash, deriveKeys, simulateQ_map, simulateQ_shakeWithHash,
    Functor.map_map, bind_pure_comp]
  refine shake256_map_congr _ _ _ _ _ fun bytes hbytes ↦ ?_
  have h := take_toList_shakeOutputOf ShakeRead.keys bytes (by
    rw [hbytes]; simp [ShakeRead.bytes, prfKeyByteCount, chainCount])
  simp only [keysOfOutput, ← hbytes, h]

theorem simulateQ_otsSecretsWithHash (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) :
    simulateQ σ (otsSecretsWithHash (m := OracleComp TwoHash) parameter key secretKey) =
      otsSecrets queryPermutation parameter key secretKey := by
  simp only [otsSecretsWithHash, otsSecrets, simulateQ_map, simulateQ_shakeWithHash,
    Functor.map_map, bind_pure_comp]
  refine shake256_map_congr _ _ _ _ _ fun bytes hbytes ↦ ?_
  show digestsOfPayload chainCount (shakeOutputOf _ bytes).toList = digestsOfPayload chainCount bytes
  rw [toList_shakeOutputOf_of_length _ _ hbytes]

theorem simulateQ_oneTimePublicKeyWithHash (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) :
    simulateQ σ (oneTimePublicKeyWithHash (m := OracleComp TwoHash) parameter key secretKey) =
      oneTimePublicKey queryPermutation parameter key secretKey := by
  simp only [oneTimePublicKeyWithHash, oneTimePublicKey, simulateQ_bind, simulateQ_sequenceFin,
    simulateQ_otsSecretsWithHash, simulateQ_chainWalkWithHash]

theorem simulateQ_otsSignFromWithHash (parameter : PublicParameter) (root : Digest)
    (key : LeafIndex) (secretKey : SecretKey) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      simulateQ σ (otsSignFromWithHash (m := OracleComp TwoHash) parameter root key secretKey
        message base attempts trial) =
        otsSignFrom queryPermutation parameter root key secretKey message base attempts trial
  | 0, _ => by simp [otsSignFromWithHash_zero, otsSignFrom_zero]
  | attempts + 1, trial => by
    simp only [otsSignFromWithHash_succ, otsSignFrom_succ, simulateQ_bind,
      simulateQ_messageDigestWithHash]
    congr 1; funext digest
    rcases Codeword.decode digest with _ | encoding
    · exact simulateQ_otsSignFromWithHash parameter root key secretKey message base attempts _
    · simp only [simulateQ_bind, simulateQ_pure, simulateQ_otsSecretsWithHash,
        simulateQ_sequenceFin, simulateQ_chainWalkWithHash]

theorem simulateQ_randomizerBaseWithHash (prfKey : List UInt8) (parameter : PublicParameter)
    (message : Message) (key : LeafIndex) :
    simulateQ σ (randomizerBaseWithHash (m := OracleComp TwoHash) prfKey parameter message key) =
      randomizerBaseOf queryPermutation prfKey parameter message key := by
  simp only [randomizerBaseWithHash, randomizerBaseOf, randomizerInput, simulateQ_bind,
    simulateQ_pure, simulateQ_oracleHashWithHash]

theorem simulateQ_otsSignWithHash (parameter : PublicParameter) (prfKey : List UInt8)
    (root : Digest) (key : LeafIndex) (secretKey : SecretKey) (message : Message) :
    simulateQ σ (otsSignWithHash (m := OracleComp TwoHash) parameter prfKey root key secretKey
      message) = otsSign queryPermutation parameter prfKey root key secretKey message := by
  simp only [otsSignWithHash, otsSign, simulateQ_bind, simulateQ_randomizerBaseWithHash,
    simulateQ_otsSignFromWithHash]

theorem simulateQ_treeNodeWithHash (parameter : PublicParameter) (secretKey : SecretKey)
    (level index : ℕ) :
    simulateQ σ (treeNodeWithHash (m := OracleComp TwoHash) parameter secretKey level index) =
      treeNode queryPermutation parameter secretKey level index := by
  simp only [treeNodeWithHash, treeNode, simulateQ_buildTree, simulateQ_bind,
    simulateQ_oneTimePublicKeyWithHash, simulateQ_leafHashWithHash,
    simulateQ_tweakableHashWithHash]

theorem simulateQ_treePathWithHash (parameter : PublicParameter) (secretKey : SecretKey)
    (key : LeafIndex) :
    simulateQ σ (treePathWithHash (m := OracleComp TwoHash) parameter secretKey key) =
      treePath queryPermutation parameter secretKey key := by
  simp only [treePathWithHash, treePath, simulateQ_sequenceFin, simulateQ_treeNodeWithHash]

theorem simulateQ_deriveSignerKey (secretKey : SecretKey) :
    simulateQ σ (deriveSignerKey (m := OracleComp TwoHash) secretKey) = (do
      let (parameter, prfKey) ← deriveKeys queryPermutation secretKey
      let root ← treeNode queryPermutation parameter secretKey logLifetime 0
      return (⟨secretKey, parameter, prfKey, root⟩ : SignerKey)) := by
  simp only [deriveSignerKey, simulateQ_bind, simulateQ_pure, simulateQ_deriveKeysWithHash,
    simulateQ_treeNodeWithHash]

theorem simulateQ_signWithHash (key : SignerKey) (index : LeafIndex) (message : Message) :
    simulateQ σ (signWithHash (m := OracleComp TwoHash) key index message) =
      signWithKeys queryPermutation key.secretKey key.parameter key.prfKey key.root index
        message := by
  simp only [signWithHash, signWithKeys, simulateQ_bind, simulateQ_otsSignWithHash]
  congr 1; funext signed
  rcases signed with _ | ⟨randomness, values⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_treePathWithHash]

end KeyGenerationAndSigning

namespace RandomPermutationModel

open Common.TwoHash

/-- The two-hash scheme with the statement's secret key, both hashes over `π`. -/
noncomputable abbrev schemeOverPermutation :=
  schemeWithHashFromSeed.overPermutation digestBytesEquivBitVec ShakeRead.bytes shakeOutputOf

/-- The two-hash scheme's key generation over `π` is the statement's of the fields, beside the
secret key. -/
theorem overPermutation_generateKeys (secretKey : SecretKey) :
    schemeOverPermutation.generateKeys secretKey =
      (·, secretKey) <$> KeyGenerationAndSigning.keygenFields queryPermutation secretKey := by
  simp only [schemeOverPermutation, schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme, keptKey,
    SchemeWithTwoHashes.overPermutation]
  rw [simulateQ_bind, KeyGenerationAndSigning.simulateQ_deriveSignerKey]
  simp only [KeyGenerationAndSigning.keygenFields, keygenRest, bind_assoc, pure_bind,
    map_bind, simulateQ_pure, map_pure]

/-- The two-hash scheme's signer over `π` is the statement's signer of the fields. -/
theorem overPermutation_sign (secretKey : SecretKey) (request : SigningRequest) :
    schemeOverPermutation.sign secretKey request =
      KeyGenerationAndSigning.signFields queryPermutation secretKey request.leafIndex
        request.message := by
  simp only [schemeOverPermutation, schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme, keptKey,
    SchemeWithTwoHashes.overPermutation, simulateQ_bind,
    KeyGenerationAndSigning.simulateQ_deriveSignerKey, KeyGenerationAndSigning.signFields,
    bind_assoc, pure_bind, schemeWithHash, KeyGenerationAndSigning.simulateQ_signWithHash]

/-- The two-hash scheme's verifier over `π` is the statement's verifier of the fields. -/
theorem overPermutation_verify (publicKey : PublicKeyFields) (forgery : ForgeryFields) :
    schemeOverPermutation.verify publicKey forgery =
      Verification.verifyFields queryPermutation publicKey forgery.message forgery.signature := by
  simp only [schemeOverPermutation, schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme,
    SchemeWithTwoHashes.overPermutation, schemeWithHash, Verification.simulateQ_verifyWithHash]

end RandomPermutationModel

end LeanXmss
end

@[expose] public section

/-!
## SUF-CMA security at the adversary's own count

`StronglyUnforgeable` (the statement's, in VCVio) charges an adversary for its own calls of `π`
and `π⁻¹` only: key generation, the signer's answers and the forgery's verification are the game's.
This file moves a random-oracle bound of the same shape (`RomBoundAdv`: at most `q` hash calls of
the adversary itself and at most `maxRequests` signing requests, success at most
`(q + slack) / 2^bits`) to the random-permutation model:

* the kept-key and static-swap forms of a scheme win as often as the scheme against
  every adversary (`KeptKey.prob_romExperiment_eq`, `StaticSwap.success_eq`), so the bound passes
  to them unchanged (`KeptKey.romBoundAdv`, `StaticSwap.romBoundAdv`);
* `stronglyUnforgeable_of_romBoundAdv`: the statement's adversary, read with the Keccak-256 oracle
  (`embedS`), on bytes (`relabelS`) and with its permutation queries answered by the
  indifferentiability simulator (`romAdv`), is a ROM adversary with the same own calls and the
  same requests (`romAdvOf_advHashCalls`, `romAdvOf_requestCalls`); the sponge's indifferentiability
  costs `Q² / 2^509` for the game's total `Q` of permutation calls, which worst-case bounds on key
  generation, the signer and the verifier (`forgeryGame_cost`) keep below `2^161` once the
  adversary's own calls are at most `2^bits`, so that term is less than one unit `2^-bits`.
-/

open OracleComp OracleSpec MeasureTheory
open LeanVM.RpmVcv
open scoped ENNReal

namespace Common

section Weight

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {α : Type}

/-- **A weight's bound scales.** -/
theorem QueryCostAtMost.mul_weight {oa : OracleComp spec α} {w : ι → ℕ} {a : ℕ} (k : ℕ)
    (h : QueryCostAtMost oa w a) : QueryCostAtMost oa (fun t ↦ k * w t) (k * a) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => trivial
  | query_bind t k' ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    refine ⟨Nat.mul_le_mul_left k h.1, fun u ↦ ?_⟩
    rw [← Nat.mul_sub]
    exact ih u (h.2 u)

/-- **Weight bounds through a writer simulation.** -/
theorem isWeightBound_run_simulateQ_writer {L : Type} [EmptyCollection L] [Append L]
    [LawfulAppend L] (impl : QueryImpl spec (WriterT L (OracleComp spec'))) (w : ι → ℕ)
    (w' : ι' → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t).run w' (w t))
    {oa : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost oa w Q) :
    QueryCostAtMost (simulateQ impl oa).run w' Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, WriterT.run_bind']
    exact ((hstep t).bind fun z ↦ isWeightBound_map _ (ih z.1 (h.2 z.1))).mono (by omega)

end Weight

namespace SufCma

variable {Seed PK SK Req Resp F : Type}

/-! ## The bound at the adversary's own count, in the random-oracle model -/

/-- An adversary's own hash calls: a call of `H` one; a coin and a signing request nothing. -/
def advHashCalls : World.Domain ⊕ Req → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- An adversary's signing requests: one each. -/
def requestCalls : World.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- **A random-oracle bound at the adversary's own count**: every ROM adversary that itself makes
at most `q` hash calls and at most `maxRequests` signing requests on every path, whatever the
answers, wins with probability at most `(q + slack) / 2^bits`. Key generation, the signer's
answers and the forgery's verification are not charged to `q`. -/
def RomBoundAdv (S : SchemeWithHash Seed PK SK Req Resp F) (bits slack maxRequests : ℕ) : Prop :=
  ∀ q (main : PK → OracleComp (World + (Req →ₒ Resp)) F),
    (∀ pk, QueryCostAtMost (main pk) advHashCalls q) →
    (∀ pk, QueryCostAtMost (main pk) requestCalls maxRequests) →
      Pr{let r ← romExperiment S main}[r.1 = true] ≤
        ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞)

/-- **The bound passes to the kept-key scheme**, which wins as often against every adversary. -/
theorem KeptKey.romBoundAdv {D SK' : Type} {S : SchemeWithHash Seed PK SK Req Resp F}
    (K : KeptKey S D SK') (hK : K.Reruns) {bits slack maxRequests : ℕ}
    (h : RomBoundAdv S bits slack maxRequests) : RomBoundAdv K.scheme bits slack maxRequests := by
  intro q main hq hr
  rw [K.prob_romExperiment_eq hK main]
  exact h q main hq hr

/-- **The bound passes through a static swap**, whose two schemes win as often against every
adversary. -/
theorem StaticSwap.romBoundAdv {SK₁ SK₂ : Type} {S₁ : SchemeWithHash Seed PK SK₁ Req Resp F}
    {S₂ : SchemeWithHash Seed PK SK₂ Req Resp F} (K : StaticSwap S₁ S₂) (P : List UInt8 → Prop)
    [DecidablePred P] [Fintype {d // P d}] (hk₁ : ∀ seed, QueriesIn P (S₁.keygen seed))
    (hk₂ : ∀ seed, QueriesIn P (S₂.keygen seed)) (hs₁ : ∀ sk r, QueriesIn P (S₁.sign sk r))
    (hs₂ : ∀ seed r, QueriesIn P (S₂.sign (K.keep seed) r)) {bits slack maxRequests : ℕ}
    (h : RomBoundAdv S₁ bits slack maxRequests) : RomBoundAdv S₂ bits slack maxRequests := by
  intro q main hq hr
  rw [K.success_eq P hk₁ hk₂ hs₁ hs₂ main]
  exact h q main hq hr

/-! ## The adversary's calls through its readings -/

/-- The adversary's own calls with the hash oracle: `H`, `π` and `π⁻¹` one each. -/
def advCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl t => oracleCalls t
  | .inr _ => 0

/-- Its signing requests with the hash oracle. -/
def requestCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The adversary's own calls on bytes. -/
def advCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl t => oracleCallsB t
  | .inr _ => 0

/-- Its signing requests on bytes. -/
def requestCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem embedS_advCalls (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) advCallsH (adversaryPermutationCost t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by
      simp [advCallsH, oracleCalls, adversaryPermutationCost, permutationCallCost])

theorem embedS_requests (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) requestCallsH (signingRequestCost t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by simp [requestCallsH, signingRequestCost])

theorem relabelS_advCalls (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) advCallsB (advCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, oracleCallsB, advCallsH, oracleCalls])
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, oracleCallsB, advCallsH, oracleCalls])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [advCallsB, oracleCallsB, advCallsH, oracleCalls]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, advCallsH])

theorem relabelS_requests (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) requestCallsB (requestCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsB, requestCallsH]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])

variable (e : DigestBytes ≃ BitVec 256)

/-- The transfer's oracles read in the scheme's: a hash call is an own hash call. -/
theorem ofKS_advHashCalls (t : KRom.Domain) :
    QueryCostAtMost (ofKS (Req := Req) (Resp := Resp) e t) advHashCalls (romCalls t) := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [advHashCalls, romCalls])
  · simp only [ofKS]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advHashCalls, romCalls]))

/-- The transfer's oracles make no signing request. -/
theorem ofKS_requestCalls (t : KRom.Domain) :
    QueryCostAtMost (ofKS (Req := Req) (Resp := Resp) e t) requestCalls 0 := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [requestCalls])
  · simp only [ofKS]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [requestCalls]))

theorem simAdv_advHashCalls (t : KSpecB.Domain ⊕ Req) (s : SimState DigestBytes KRest KCap) :
    QueryCostAtMost ((simAdv (Req := Req) (Resp := Resp) e t).run s) advHashCalls (advCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ _ _ (ofKS_advHashCalls e) (isWeightBound_idealImpl t s)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((World + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advHashCalls, advCallsB]))

theorem simAdv_requestCalls (t : KSpecB.Domain ⊕ Req) (s : SimState DigestBytes KRest KCap) :
    QueryCostAtMost ((simAdv (Req := Req) (Resp := Resp) e t).run s) requestCalls
      (requestCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ (fun _ ↦ 0) _ (ofKS_requestCalls e)
      (QueryCostAtMost.zero_weight _)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((World + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCalls, requestCallsB]))

/-- The statement's adversary read as a ROM adversary. -/
noncomputable def romAdvOf (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    PK → OracleComp (World + (Req →ₒ Resp)) F :=
  romAdv e fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))

/-- **The ROM adversary makes the statement adversary's own calls.** -/
theorem romAdvOf_advHashCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (q : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) adversaryPermutationCost q) :
    QueryCostAtMost (romAdvOf e main pk) advHashCalls q := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_advCalls h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_advCalls h1
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (simAdv_advHashCalls e) h2 _)

/-- **The ROM adversary makes the statement adversary's signing requests.** -/
theorem romAdvOf_requestCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (n : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) signingRequestCost n) :
    QueryCostAtMost (romAdvOf e main pk) requestCalls n := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_requests h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_requests h1
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (simAdv_requestCalls e) h2 _)

/-! ## The game's total permutation calls -/

/-- **The game's permutation calls**: key generation's, the adversary's own, its requests' and the
verification's, from worst-case bounds on each. -/
theorem forgeryGame_cost (scheme : Scheme Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) {K s V q n : ℕ}
    (hK : ∀ seed, QueryCostAtMost (scheme.generateKeys seed) permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost (scheme.sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost (scheme.verify pk f) permutationCallCost V)
    (hq : ∀ pk, QueryCostAtMost (main pk) adversaryPermutationCost q)
    (hn : ∀ pk, QueryCostAtMost (main pk) signingRequestCost n) :
    QueryCostAtMost (forgeryGame scheme main) permutationCallCost (K + (q + s * n) + V) := by
  unfold forgeryGame
  have h0 := isWeightBound_liftM_probComp permutationCallCost (fun _ ↦ rfl) scheme.sampleSeed
  have hrest : ∀ keys : PK × SK, QueryCostAtMost (do
      let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
        (simulateQ
          (QueryImpl.ofLift RandomPermutationOracles
            (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign keys.2)) (main keys.1)).run
      let verified ← scheme.verify keys.1 forgery
      return scheme.winningCondition log forgery && verified) permutationCallCost
        ((q + s * n) + V) := by
    rintro ⟨pk, sk⟩
    have hw : QueryCostAtMost (main pk)
        (fun t ↦ adversaryPermutationCost t + s * signingRequestCost t) (q + s * n) :=
      (hq pk).add_weight ((hn pk).mul_weight s)
    have hphase := isWeightBound_run_simulateQ_writer
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
        QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign sk))
      (fun t ↦ adversaryPermutationCost t + s * signingRequestCost t) permutationCallCost
      (fun t ↦ by
        rcases t with t | r
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog (Req →ₒ Resp)))) <$>
            (liftM (RandomPermutationOracles.query t) : OracleComp _ _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
            simp [adversaryPermutationCost, signingRequestCost]))
        · have h := isWeightBound_map (fun u ↦ (u, [(⟨r, u⟩ : (_ : Req) × Resp)])) (hs sk r)
          simpa [adversaryPermutationCost, signingRequestCost] using h) hw
    exact hphase.bind fun z ↦ (hV pk z.1).bind fun _ ↦ isWeightBound_pure _ _ 0
  have := h0.bind fun seed ↦ (hK seed).bind hrest
  refine this.mono (by omega)

/-! ## The end theorem -/

/-- `(q + slack) / 2^bits + Q² / 2^509 ≤ (q + slack + 1) · 2^-bits` for `Q ≤ 2^161`,
`bits ≤ 160`. -/
theorem add_sq_le_succ {q slack Q bits : ℕ} (hQ : Q ≤ 2 ^ 161) (hb : bits ≤ 160) :
    ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤
      ((q : ℝ≥0∞) + ((slack + 1 : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  have h1 : ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞) =
      ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have h2 : (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (2 : ℝ≥0∞)⁻¹ ^ bits :=
    calc (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 348 :=
          sq_div_le_mul_inv_pow (k := 161) 348 hQ
      _ ≤ (2 : ℝ≥0∞) ^ 161 * (2 : ℝ≥0∞)⁻¹ ^ 348 := by
          gcongr
          exact_mod_cast hQ
      _ = (2 : ℝ≥0∞)⁻¹ ^ 187 := two_pow_mul_inv_pow 161 187
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ bits := inv_two_pow_le_of_le (by omega)
  rw [h1]
  calc ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509
      ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits + (2 : ℝ≥0∞)⁻¹ ^ bits := by gcongr
    _ = ((q : ℝ≥0∞) + ((slack + 1 : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
        push_cast
        ring

/-- **SUF-CMA security at the adversary's own count, from the random-oracle bound.** A scheme with
the hash a query whose ROM experiment is won with probability at most `(q + slack) / 2^bits` by
every adversary making `q` hash calls itself and `maxRequests` signing requests, and whose key
generation, signer and verifier over `π` make at most `K`, `s` per request and `V` permutation
calls on every path, with `K + maxRequests · s + V ≤ 2^128`, is strongly unforgeable over `π` at
`bits ≤ 160` bits with the constant `slack + 1`: the adversary itself makes `q` calls of `π` and
`π⁻¹`. -/
theorem stronglyUnforgeable_of_romBoundAdv (S : SchemeWithHash Seed PK SK Req Resp F)
    {bits slack maxRequests K s V : ℕ} (hbits : bits ≤ 160)
    (hrom : RomBoundAdv S bits slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost (S.overPermutation.generateKeys seed) permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost (S.overPermutation.sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost (S.overPermutation.verify pk f) permutationCallCost V)
    (hsmall : K + maxRequests * s + V ≤ 2 ^ 128) :
    StronglyUnforgeable S.overPermutation maxRequests (slack + 1) bits := by
  intro q main hq hn
  rcases le_or_gt q (2 ^ bits) with hcap | hcap
  · set Q := K + (q + s * maxRequests) + V
    have hQ : QueryCostAtMost (forgeryGame S.overPermutation main) permutationCallCost Q :=
      forgeryGame_cost _ main hK hs hV hq hn
    have hQle : Q ≤ 2 ^ 161 := by
      have : s * maxRequests = maxRequests * s := Nat.mul_comm _ _
      have : 2 ^ bits ≤ 2 ^ 160 := Nat.pow_le_pow_right (by norm_num) hbits
      omega
    -- the game with the hash oracle, then on bytes
    let mainH : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F := fun pk ↦ simulateQ embedS (main pk)
    let mainB : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F :=
      fun pk ↦ simulateQ relabelS (mainH pk)
    have hQH : QueryCostAtMost (rpmGameH S mainH) permCallsH Q := by
      have h := hQ
      rw [forgeryGame_overPermutation, rpmGame_eq_expand, isWeightBound_expand_iff] at h
      exact h
    have hQB : QueryCostAtMost (rpmGameB digestBytesEquivBitVec S mainB) permCallsB Q := by
      have h := isWeightBound_relabel hQH
      rwa [rpmGame_relabel] at h
    have hprob : Pr{let b ← runWithRandomPermutation (forgeryGame S.overPermutation main)}[b = true]
        = Pr{let b ← rpmExperimentB digestBytesEquivBitVec S mainB}[b = true] := by
      rw [forgeryGame_overPermutation, rpmGame_eq_expand, runK_expand]
      exact (rpmExperiment_relabel S mainH).prEvent_eq _
    obtain ⟨h1, -⟩ := rpm_le_romB digestBytesEquivBitVec S mainB Q Q
      (hQB.mono_weight oracleCallsB_le_permCallsB) hQB
    have hrom' := hrom q (romAdvOf digestBytesEquivBitVec main)
      (fun pk ↦ romAdvOf_advHashCalls _ main q pk (hq pk))
      (fun pk ↦ romAdvOf_requestCalls _ main maxRequests pk (hn pk))
    rw [hprob]
    refine (h1.trans (add_le_add hrom' le_rfl)).trans ?_
    exact add_sq_le_succ hQle hbits
  · have := Common.le_succ_mul_inv_two_pow_of_lt (p :=
      Pr{let b ← runWithRandomPermutation (forgeryGame S.overPermutation main)}[b = true])
      (prEvent_le_one _) (Q := q + slack) (bits := bits) (by omega)
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end SufCma

end Common
end
