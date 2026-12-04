module

public import XmssSecurity.Proof.ConsistentQueryBound
public import Mathlib.Data.Set.Card.Arithmetic
import all Init.Data.Sum.Basic

-- XmssSecurity/Proof/Execution.lean
section

@[expose] public section

/-!
# The security game with its final cache

Under `romImpl` a lifted probabilistic computation leaves the cache unchanged
(`xmssRom_lift_probComp_cache_eq`) and every computation's final cache extends its initial one
(`xmssRom_cache_le`). `gameWithCache` runs the security game from the empty cache and keeps its
final cache, with the same winning probability (`forgeAdvantage_eq_gameWithCache`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

theorem xmssRom_lift_probComp_cache_eq {α : Type} (computation : ProbComp α)
    (initialCache : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (hmem : result ∈ support
      ((simulateQ romImpl (liftM computation)).run initialCache)) :
    result.2 = initialCache := by
  have hsupport := roSim.run_liftM_support
    (hashSpec := HashSpec)
    (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
    computation initialCache
  rw [show support ((simulateQ romImpl (liftM computation)).run initialCache) =
      (fun output => (output, initialCache)) '' support computation by
    simpa [romImpl] using hsupport] at hmem
  obtain ⟨output, _houtput, heq⟩ := hmem
  exact (congrArg Prod.snd heq).symm

theorem romImpl_query_cache_le
    (input : OracleWorld.Domain) (initialCache : QueryCache HashSpec)
    (result : OracleWorld.Range input × QueryCache HashSpec)
    (hmem : result ∈ support ((romImpl input).run initialCache)) :
    initialCache ≤ result.2 := by
  cases input with
  | inl uniformInput =>
      obtain ⟨output, finalCache⟩ := result
      change unifSpec.Range uniformInput at output
      have hrun :
          (unifFwdImpl HashSpec uniformInput).run initialCache =
            (fun sample => (sample, initialCache)) <$>
              (liftM (unifSpec.query uniformInput) : ProbComp _) := by
        simpa [simulateQ_query] using
          (unifFwdImpl.simulateQ_run
            (hashSpec := HashSpec)
            (liftM (unifSpec.query uniformInput) : ProbComp _) initialCache)
      simp only [romImpl, QueryImpl.add_apply] at hmem
      have hmem' : (output, finalCache) ∈ support
          ((unifFwdImpl HashSpec uniformInput).run initialCache) := hmem
      rw [hrun, support_map] at hmem'
      obtain ⟨sample, _hsample, heq⟩ := hmem'
      exact le_of_eq (congrArg Prod.snd heq)
  | inr hashInput =>
      exact QueryImpl.withCaching_cache_le uniformSampleImpl hashInput initialCache
        result hmem

theorem xmssRom_cache_le {α : Type} (computation : OracleComp OracleWorld α)
    (initialCache : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (hmem : result ∈ support ((simulateQ romImpl computation).run initialCache)) :
    initialCache ≤ result.2 :=
  OracleComp.simulateQ_run_preservesInv romImpl
    (fun cache => initialCache ≤ cache)
    (by
      intro input cache hcache queryResult hquery
      exact hcache.trans (romImpl_query_cache_le input cache queryResult hquery))
    computation initialCache le_rfl result hmem

/-- The full security game with the final lazy random-oracle cache kept in its output. -/
noncomputable def gameWithCache (scheme : Scheme SecretKey) (adversary : Adversary) :
    ProbComp (Bool × QueryCache HashSpec) :=
  (simulateQ romImpl (gameCore scheme adversary)).run ∅

/-- Keeping the final cache does not change the winning probability. -/
theorem forgeAdvantage_eq_gameWithCache (scheme : Scheme SecretKey) (adversary : Adversary) :
    forgeAdvantage scheme adversary =
      Pr{let outcome ← gameWithCache scheme adversary}[outcome.1 = true] := by
  unfold forgeAdvantage gameWithCache
  rw [StateT.run'_eq, prEvent_map]

end XmssSecurity
end

end

-- XmssSecurity/Proof/DetailedExecution.lean
section

@[expose] public section

/-!
# The security game with its full outcome

`detailedGameCore` runs the security game keeping the keys, the forgery, the signing log and the
verification bit (`GameOutcome`), and `GameOutcome.won` maps it to the game's result
(`gameCore_eq_map_detailedGameCore`). Run from the empty cache with its final cache kept
(`detailedGameWithCache`), it gives the forging advantage
(`forgeAdvantage_eq_detailedGameWithCache`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

structure GameOutcome where
  publicKey : PublicKey
  secretKey : SecretKey
  forgery : Forgery
  signingLog : QueryLog SigningSpec
  verified : Bool

def GameOutcome.won (outcome : GameOutcome) : Bool :=
  decide (SigningTranscript.Valid outcome.signingLog ∧
    ¬SigningTranscript.Contains outcome.signingLog outcome.forgery) && outcome.verified

theorem GameOutcome.won_eq_true_iff (outcome : GameOutcome) :
    outcome.won = true ↔
      SigningTranscript.Valid outcome.signingLog ∧
      ¬SigningTranscript.Contains outcome.signingLog outcome.forgery ∧
      outcome.verified = true := by
  classical
  simp [GameOutcome.won, and_assoc]

noncomputable def detailedGameAfterKeygen (scheme : Scheme SecretKey) (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey) : OracleComp OracleWorld GameOutcome := do
  let ((forgery, signingLog) : Forgery × QueryLog SigningSpec) ←
    (simulateQ (forwardOracles + signingOracle scheme secretKey)
      (adversary.main publicKey)).run
  let verified ← scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature
  return ⟨publicKey, secretKey, forgery, signingLog, verified⟩

noncomputable def detailedGameCore (scheme : Scheme SecretKey) (adversary : Adversary) :
    OracleComp OracleWorld GameOutcome := do
  let (publicKey, secretKey) ← scheme.keygen
  detailedGameAfterKeygen scheme adversary publicKey secretKey

theorem gameCore_eq_map_detailedGameCore (scheme : Scheme SecretKey) (adversary : Adversary) :
    gameCore scheme adversary = GameOutcome.won <$> detailedGameCore scheme adversary := by
  classical
  simp [gameCore, Seeded.gameRest, detailedGameCore, detailedGameAfterKeygen, GameOutcome.won]

noncomputable def detailedGameWithCache (scheme : Scheme SecretKey) (adversary : Adversary) :
    ProbComp (GameOutcome × QueryCache HashSpec) :=
  (simulateQ romImpl (detailedGameCore scheme adversary)).run ∅

theorem gameWithCache_eq_map_detailedGameWithCache
    (scheme : Scheme SecretKey) (adversary : Adversary) :
    gameWithCache scheme adversary =
      (fun outcome : GameOutcome × QueryCache HashSpec =>
        (outcome.1.won, outcome.2)) <$> detailedGameWithCache scheme adversary := by
  unfold gameWithCache detailedGameWithCache
  rw [gameCore_eq_map_detailedGameCore, simulateQ_map, StateT.run_map]

theorem forgeAdvantage_eq_detailedGameWithCache
    (scheme : Scheme SecretKey) (adversary : Adversary) :
    forgeAdvantage scheme adversary =
      Pr{let outcome ← detailedGameWithCache scheme adversary}[outcome.1.won = true] := by
  rw [forgeAdvantage_eq_gameWithCache, gameWithCache_eq_map_detailedGameWithCache,
    prEvent_map]


end XmssSecurity
end

end

-- XmssSecurity/Proof/IdealStatement.lean
section

@[expose] public section

/-!
# The model's scheme

`Concrete.scheme` is the scheme the model's game runs: `Concrete.precomputedKeygen` samples the
parameter, the secrets and the top randomizer bases, computes the root through the oracle and
stores the logged cache in the secret key; `Concrete.precomputedCappedSign` draws a uniform base and
tries at most `signingAttemptLimit` randomizers `base + trial`, stopping at the first that encodes;
verification is `Concrete.verify`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

namespace Concrete

noncomputable local instance : SampleableType Randomness :=
  SampleableType.ofFintype Randomness

/-- `rho`, fresh per attempt. -/
noncomputable def signingRandomness : ProbComp Randomness :=
  $ᵗ Randomness

/-- At most `attempts` attempts with the randomizers `base + trial, base + trial + 1, ...`, stopping
at the first that encodes. -/
def precomputedSignBoundedAttempts (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) :
    Nat → Nat → OracleComp OracleWorld (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let result ← liftM
        (precomputedSignAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
          OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => precomputedSignBoundedAttempts secretKey leafIndex message base attempts (trial + 1)

/-- `Sig(sk, idx, m)`: a uniform randomizer base `R0`, then at most `A_max` trials `R0 + c`. The
once-per-leaf-index discipline is the game's, in `SigningTranscript.Valid`. -/
noncomputable def precomputedCappedSign (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    OracleComp OracleWorld (Option Signature) := do
  let base ← liftM signingRandomness
  let result ← precomputedSignBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0
  return if topSignedAt secretKey leafIndex then result else none

attribute [irreducible] signingRandomness precomputedCappedSign

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

noncomputable local instance : SampleableType PublicParameter :=
  SampleableType.ofFintype PublicParameter

noncomputable local instance : SampleableType (LeafIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (LeafIndex → ChainIndex → Digest)

noncomputable def samplePublicParameter : ProbComp PublicParameter :=
  $ᵗ PublicParameter

noncomputable def sampleSecret : ProbComp (LeafIndex → ChainIndex → Digest) :=
  $ᵗ (LeafIndex → ChainIndex → Digest)

noncomputable local instance : SampleableType (TopIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (TopIndex → ChainIndex → Digest)

noncomputable local instance : SampleableType (TopIndex → Randomness) :=
  SampleableType.ofFintype (TopIndex → Randomness)

noncomputable def sampleTopSecret : ProbComp (TopIndex → ChainIndex → Digest) :=
  $ᵗ (TopIndex → ChainIndex → Digest)

/-- The top randomizer bases `R0_top(b)`, uniform once the seed is eliminated. -/
noncomputable def sampleTopBase : ProbComp (TopIndex → Randomness) :=
  $ᵗ (TopIndex → Randomness)

/-- `Gen`: sample the parameter and the secrets, compute the root through the oracle, and store every chain value and node as the replay of that computation. -/
noncomputable def precomputedKeygen :
    OracleComp OracleWorld (PublicKey × SecretKey) := do
  let parameter ← liftM samplePublicParameter
  let secret ← liftM sampleSecret
  let topSecret ← liftM sampleTopSecret
  let topBase ← liftM sampleTopBase
  let result ← liftM
    (honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).withQueryLog
  let cache := hashCacheOfLog result.2
  return (⟨result.1.1, parameter⟩, precomputedSecretKey parameter secret topSecret result.1.2 cache)

attribute [irreducible] samplePublicParameter sampleSecret sampleTopSecret sampleTopBase
  precomputedKeygen

end Concrete

/-- The concrete XMSS scheme: the precomputed key generation, the capped retry signer, and the ordinary verifier defined above. -/
noncomputable def Concrete.scheme : Scheme SecretKey where
  keygen := Concrete.precomputedKeygen
  sign := Concrete.precomputedCappedSign
  verify := fun publicKey leafIndex message signature =>
    liftM (Concrete.verify publicKey leafIndex message signature : OracleComp HashSpec Bool)

end XmssSecurity
end

end

-- XmssSecurity/Proof/LazyScheme.lean
section

@[expose] public section

/-!
# The scheme without precomputation

`Concrete.keygen` keeps only the parameter, the chain starts and the top signatures
(`SecretKey.withoutPrecomputation`), and `Concrete.cappedSign` recomputes the chain values, the
authentication path and the top signature through the oracle at each signing. Erasing the stored
values of the precomputed key generation gives the lazy one (`erasePrecomputedKeygen_eq_keygen`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- A key with its secrets and top signatures but no stored chain values or nodes. -/
def SecretKey.withoutPrecomputation
    (parameter : PublicParameter) (chainStart : LeafIndex → ChainIndex → Digest)
    (topChainStart : TopIndex → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) : SecretKey :=
  ⟨parameter, chainStart, fun _ _ _ => 0, fun _ _ => 0, topChainStart, fun _ _ _ => 0, fun _ _ => 0,
    topSigned⟩

namespace Concrete

noncomputable def keygen : OracleComp OracleWorld (PublicKey × SecretKey) := do
  let parameter ← liftM samplePublicParameter
  let secret ← liftM sampleSecret
  let topSecret ← liftM sampleTopSecret
  let topBase ← liftM sampleTopBase
  let result ← liftM
    (honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _)
  return (⟨result.1, parameter⟩,
    SecretKey.withoutPrecomputation parameter secret topSecret result.2)

attribute [irreducible] keygen

def signedChainValues {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (encoding : Encoding) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    chainWalk secretKey.parameter leafIndex chain 0 (encoding chain).val
      (secretKey.chainStart leafIndex chain)

def authenticationPath {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) : m (Fin treeHeight → Digest) :=
  sequenceFin fun level =>
    treeNode secretKey.parameter secretKey.chainStart level.val
      (authenticationPathNode leafIndex level)

/-- The top layer's signature of bottom tree `b`, its values and path through the oracle. -/
def topSignature {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (key : TopIndex) : m LayerSignature :=
  match secretKey.topSigned key with
  | some (randomness, encoding) => do
      let chainValue ← sequenceFin fun chain =>
        topChainWalk secretKey.parameter key chain 0 (encoding chain).val
          (secretKey.topChainStart key chain)
      let authPath ← sequenceFin fun level : Fin treeHeight =>
        topTreeNode secretKey.parameter secretKey.topChainStart level.val (topPathNode key level)
      return ⟨randomness, chainValue, authPath⟩
  | none => pure ⟨0, fun _ => 0, fun _ => 0⟩

def signWithEncoding {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) : m Signature := do
  let chainValue ← signedChainValues secretKey leafIndex encoding
  let authPath ← authenticationPath secretKey leafIndex
  let top ← topSignature secretKey (topKeyOf leafIndex)
  return ⟨randomness, chainValue, authPath, top⟩

noncomputable def signAttempt {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) : m (Option Signature) := do
  let digest ← encodingHash secretKey.parameter leafIndex message randomness
  match TargetSum.decodeDigest digest with
  | none => pure none
  | some encoding => some <$> signWithEncoding secretKey leafIndex randomness encoding

noncomputable def signBoundedAttempts (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) : Nat → Nat → OracleComp OracleWorld (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let result ← liftM (signAttempt secretKey leafIndex message
        (base + BitVec.ofNat randomnessBits trial) : OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => signBoundedAttempts secretKey leafIndex message base attempts (trial + 1)

noncomputable def cappedSign (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) : OracleComp OracleWorld (Option Signature) := do
  let base ← liftM signingRandomness
  let result ← signBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0
  return if topSignedAt secretKey leafIndex then result else none

theorem cappedSign_eq (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    cappedSign secretKey leafIndex message = (do
      let base ← liftM signingRandomness
      let result ← signBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0
      return if topSignedAt secretKey leafIndex then result else none) := rfl

attribute [irreducible] cappedSign

def erasePrecomputation (secretKey : SecretKey) : SecretKey :=
  SecretKey.withoutPrecomputation secretKey.parameter secretKey.chainStart secretKey.topChainStart
    secretKey.topSigned

def erasePrecomputedKeyResult (result : PublicKey × SecretKey) :
    PublicKey × SecretKey :=
  (result.1, erasePrecomputation result.2)

theorem erasePrecomputedKeygen_eq_keygen :
    erasePrecomputedKeyResult <$> precomputedKeygen = keygen := by
  unfold precomputedKeygen keygen
  simp only [erasePrecomputedKeyResult, erasePrecomputation,
    precomputedSecretKey, map_bind, map_pure]
  refine bind_congr fun parameter => bind_congr fun secret => bind_congr fun topSecret =>
    bind_congr fun topBase => ?_
  rw [bind_pure_comp, bind_pure_comp, ← liftM_map, ← liftM_map]
  apply congrArg (fun computation : OracleComp HashSpec (PublicKey × SecretKey) =>
    (liftM computation : OracleComp OracleWorld (PublicKey × SecretKey)))
  have hlog := loggingOracle.fst_map_run_simulateQ
    (honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))))
  conv_rhs => rw [← hlog, Functor.map_map]
  rfl

end Concrete

end XmssSecurity
end

end

-- XmssSecurity/Proof/BoundedSignProbability.lean
section

@[expose] public section

/-!
# One attempt of the bounded signer

Under the lazy random oracle, `attempts + 1` signing attempts run one `Concrete.signAttempt`, then
`Concrete.signBoundedAttemptsContinuation`, which keeps a signature found and otherwise runs the
remaining attempts (`Concrete.signBoundedAttempts_run_succ_eq`). `CausalSigningKeygenCoupling` and
`CappedGlobalChainHighSetup` use this unfolding to couple the signer.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

noncomputable def Concrete.signBoundedAttemptsContinuation
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness) (result : Option Signature × QueryCache HashSpec) :
    ProbComp (Option Signature × QueryCache HashSpec) :=
  match result.1 with
  | some signature => pure (some signature, result.2)
  | none => (simulateQ romImpl
      (Concrete.signBoundedAttempts secretKey leafIndex message base attempts trial)).run result.2

attribute [irreducible] Concrete.signBoundedAttemptsContinuation

theorem Concrete.signBoundedAttempts_run_succ_eq
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness) (cache : QueryCache HashSpec) :
    (simulateQ romImpl
      (Concrete.signBoundedAttempts secretKey leafIndex message base (attempts + 1) trial)).run cache =
      ((simulateQ randomOracle
          (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature))).run cache >>=
          Concrete.signBoundedAttemptsContinuation attempts (trial + 1) secretKey leafIndex
            message base) := by
  rw [Concrete.signBoundedAttempts, simulateQ_bind, StateT.run_bind]
  have hroute :
      simulateQ romImpl
          (liftM (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature))) =
        simulateQ randomOracle
          (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature)) := by
    change simulateQ (unifFwdImpl HashSpec + randomOracle)
        (liftM (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
          OracleComp HashSpec (Option Signature))) = _
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
        OracleComp HashSpec (Option Signature))
  rw [hroute]
  apply bind_congr
  intro result
  rcases result with ⟨result, resultCache⟩
  cases result <;> simp [Concrete.signBoundedAttemptsContinuation]

end XmssSecurity
end

end

-- XmssSecurity/Proof/OwnBudget.lean
section

@[expose] public section

/-!
# The adversary's own budget

The pieces for bounding the forgery probability by the adversary's own hash calls rather than by
the whole game's: a static bound on a computation's hash queries (`IsQueryBoundP`) bounds its calls
in the random-oracle simulation (`hashQueryBound_of_isQueryBoundP`), and the verifier makes at most
`verifyHashCalls` of them (`verify_hashQueryBound`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- A hash query of the game's world. -/
def IsWorldHashQuery : OracleWorld.Domain → Prop := fun input => input matches .inr _

instance : DecidablePred IsWorldHashQuery := fun input => by
  unfold IsWorldHashQuery; infer_instance

/-- A static bound on a computation's hash queries bounds its calls from every cache. -/
theorem hashQueryBound_of_isQueryBoundP {α : Type} (computation : OracleComp OracleWorld α)
    (n : Nat) (hbound : IsQueryBoundP computation IsWorldHashQuery n) (cache : QueryCache HashSpec) :
    HashQueryBound computation cache n := by
  rw [hashQueryBound_iff_run]
  induction computation using OracleComp.inductionOn generalizing cache n with
  | pure value =>
      intro result hresult
      simp [countHashQueries_pure] at hresult
      rw [hresult]; exact Nat.zero_le _
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at hbound
      obtain ⟨hcan, hnext⟩ := hbound
      intro result hresult
      rw [countHashQueries_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hresult
      obtain ⟨step, hstep, hrest⟩ := hresult
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
      obtain ⟨inner, hinner, hlast⟩ := hrest
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hlast
      subst hlast
      have hcount := ih step.1 (if IsWorldHashQuery input then n - 1 else n) (hnext step.1) step.2
        inner hinner
      cases input with
      | inl _ => simpa [IsWorldHashQuery] using hcount
      | inr _ =>
          simp only [IsWorldHashQuery] at hcount hcan ⊢
          simp at hcan hcount ⊢
          omega

/-- A model adversary's own hash query: uniform samples and signing requests are free. -/
def IsAdvHashAction : (OracleWorld + SigningSpec).Domain → Prop := fun input => input matches .inl (.inr _)

instance : DecidablePred IsAdvHashAction := fun input => by
  unfold IsAdvHashAction; infer_instance

/-- A model adversary's own hash queries are at most `q` on every path. -/
def OwnHashBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ publicKey, IsQueryBoundP (adversary.main publicKey) IsAdvHashAction q

/-! ## The verifier's hash calls -/

section VerifyBound

open Concrete

local notation "HC" => OracleComp HashSpec

theorem total_pure {α : Type} (value : α) (n : Nat) : IsTotalQueryBound (pure value : HC α) n :=
  isQueryBound_pure _ _ _ _

theorem total_oracleHash (input : HashInput) :
    IsTotalQueryBound (Concrete.oracleHash input : HC HashOutput) 1 := by
  rw [Concrete.oracleHash, HasQuery.instOfMonadLift_query, ← bind_pure (liftM _),
    isTotalQueryBound_query_bind_iff]
  exact ⟨Nat.one_pos, fun _ => total_pure _ _⟩

theorem total_tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    IsTotalQueryBound (Concrete.tweakableHash parameter domain payload : HC Digest) 1 := by
  unfold Concrete.tweakableHash
  exact isTotalQueryBound_bind (total_oracleHash _) fun _ => total_pure _ 0

theorem total_chainWalk (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex) :
    ∀ (position steps : Nat) (value : Digest),
      IsTotalQueryBound (Concrete.chainWalk parameter leafIndex chain position steps value : HC Digest) steps
  | _, 0, _ => total_pure _ _
  | position, steps + 1, value => by
      rw [Concrete.chainWalk]
      refine isTotalQueryBound_bind (total_chainWalk parameter leafIndex chain position steps value)
        fun previous => ?_
      split
      · exact total_tweakableHash _ _ _
      · exact total_pure _ _

theorem total_topChainWalk (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex) :
    ∀ (position steps : Nat) (value : Digest),
      IsTotalQueryBound (Concrete.topChainWalk parameter key chain position steps value : HC Digest) steps
  | _, 0, _ => total_pure _ _
  | position, steps + 1, value => by
      rw [Concrete.topChainWalk]
      refine isTotalQueryBound_bind (total_topChainWalk parameter key chain position steps value)
        fun previous => ?_
      split
      · exact total_tweakableHash _ _ _
      · exact total_pure _ _

private theorem total_sequenceFin_sum {α : Type} :
    ∀ {n : Nat} (cost : Fin n → Nat) (computation : Fin n → HC α),
      (∀ i, IsTotalQueryBound (computation i) (cost i)) →
      IsTotalQueryBound (Concrete.sequenceFin computation) (∑ i, cost i)
  | 0, _, _, _ => total_pure _ _
  | n + 1, cost, computation, h => by
      rw [Concrete.sequenceFin, Fin.sum_univ_succ]
      have rest := total_sequenceFin_sum (fun i : Fin n => cost i.succ)
        (fun i => computation i.succ) (fun i => h i.succ)
      exact isTotalQueryBound_bind (h 0) fun _ =>
        (isTotalQueryBound_bind rest fun _ => total_pure _ 0).mono (Nat.le_of_eq (Nat.add_zero _))

theorem total_sequenceFin {α : Type} (b : Nat) {n : Nat} (computation : Fin n → HC α)
    (h : ∀ i, IsTotalQueryBound (computation i) b) :
    IsTotalQueryBound (Concrete.sequenceFin computation) (n * b) := by
  simpa using total_sequenceFin_sum (fun _ => b) computation h

theorem total_authenticationRoot (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) :
    ∀ (levels : Nat) (leaf : Digest),
      IsTotalQueryBound (Concrete.authenticationRoot parameter leafIndex signature levels leaf : HC Digest)
        levels
  | 0, _ => total_pure _ _
  | levels + 1, leaf => by
      rw [Concrete.authenticationRoot]
      refine isTotalQueryBound_bind (total_authenticationRoot parameter leafIndex signature levels leaf)
        fun current => ?_
      unfold Concrete.authenticationNodeHash
      split
      · split
        · exact total_tweakableHash _ _ _
        · exact total_tweakableHash _ _ _
      · exact (total_pure _ 0).mono (Nat.zero_le _)

theorem total_topAuthenticationRoot (parameter : PublicParameter) (key : TopIndex)
    (path : Fin treeHeight → Digest) :
    ∀ (levels : Nat) (leaf : Digest),
      IsTotalQueryBound (Concrete.topAuthenticationRoot parameter key path levels leaf : HC Digest) levels
  | 0, _ => total_pure _ _
  | levels + 1, leaf => by
      rw [Concrete.topAuthenticationRoot]
      refine isTotalQueryBound_bind (total_topAuthenticationRoot parameter key path levels leaf)
        fun current => ?_
      split
      · split
        · exact total_tweakableHash _ _ _
        · exact total_tweakableHash _ _ _
      · exact (total_pure _ 0).mono (Nat.zero_le _)

theorem total_topAuthenticationRoot_tree (parameter : PublicParameter) (key : TopIndex)
    (path : Fin treeHeight → Digest) (leaf : Digest) :
    IsTotalQueryBound (Concrete.topAuthenticationRoot parameter key path treeHeight leaf : HC Digest)
      treeHeight := by
  have h := total_topAuthenticationRoot parameter key path
  exact h _ _

theorem total_authenticationRoot_tree (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) (leaf : Digest) :
    IsTotalQueryBound (Concrete.authenticationRoot parameter leafIndex signature treeHeight leaf : HC Digest)
      treeHeight := by
  have h := total_authenticationRoot parameter leafIndex signature
  exact h _ _

/-- One layer's hash calls: the digest, the chains' remaining steps, the leaf and the path. -/
def layerVerifyHashCalls : Nat := 1 + (verificationChainHashes + (1 + treeHeight))

/-- The verifier's hash calls: two layers. -/
def verifyHashCalls : Nat := layerVerifyHashCalls + layerVerifyHashCalls

theorem total_bind_le {α β : Type} {first : HC α} {next : α → HC β} {a b n : Nat}
    (h1 : IsTotalQueryBound first a) (h2 : ∀ value, IsTotalQueryBound (next value) b) (h : a + b ≤ n) :
    IsTotalQueryBound (first >>= next) n :=
  (isTotalQueryBound_bind h1 h2).mono h

theorem total_bind_pure {α β : Type} {first : HC α} {a : Nat} (f : α → β) (h : IsTotalQueryBound first a) :
    IsTotalQueryBound (first >>= fun value => pure (f value)) a :=
  (isTotalQueryBound_bind h fun _ => total_pure _ 0).mono (Nat.le_of_eq (Nat.add_zero _))

/- The tree's height and the chain count, unfolded to literals, unroll the verifier under `whnf`. -/
attribute [local irreducible] treeHeight numChains in
theorem total_verifyTop (publicKey : PublicKey) (key : TopIndex) (root : Digest) (part : LayerSignature) :
    IsTotalQueryBound (Concrete.verifyTop publicKey key root part : HC Bool) layerVerifyHashCalls := by
  unfold Concrete.verifyTop
  refine total_bind_le (by unfold Concrete.topEncodingHash; exact total_tweakableHash _ _ _)
    (b := verificationChainHashes + (1 + treeHeight)) (fun digest => ?_) (by simp [layerVerifyHashCalls])
  split
  · rename_i encoding hdecode
    have work := TargetSum.verificationWork_eq encoding
      (TargetSum.decodeDigest_eq_some_iff.mp hdecode).2
    refine total_bind_le ((total_sequenceFin_sum
      (fun chain : ChainIndex => chainLength - 1 - (encoding chain).val) _
      (fun chain => total_topChainWalk _ _ chain _ _ _)).mono work.le)
      (b := 1 + treeHeight) (fun _ => ?_) (Nat.le_refl _)
    refine total_bind_le (by unfold Concrete.topLeafHash; exact total_tweakableHash _ _ _)
      (b := treeHeight) (fun _ => ?_) (Nat.le_refl _)
    exact total_bind_pure _ (total_topAuthenticationRoot_tree _ _ _ _)
  · exact total_pure _ _

attribute [local irreducible] treeHeight numChains in
theorem total_verify (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    IsTotalQueryBound (Concrete.verify publicKey leafIndex message signature : HC Bool) verifyHashCalls := by
  unfold Concrete.verify
  refine total_bind_le (by unfold Concrete.encodingHash; exact total_tweakableHash _ _ _)
    (b := verificationChainHashes + (1 + (treeHeight + layerVerifyHashCalls))) (fun digest => ?_)
    (by simp [verifyHashCalls, layerVerifyHashCalls]; omega)
  split
  · rename_i encoding hdecode
    have work := TargetSum.verificationWork_eq encoding
      (TargetSum.decodeDigest_eq_some_iff.mp hdecode).2
    refine total_bind_le ((total_sequenceFin_sum
      (fun chain : ChainIndex => chainLength - 1 - (encoding chain).val) _
      (fun chain => total_chainWalk _ _ chain _ _ _)).mono work.le)
      (b := 1 + (treeHeight + layerVerifyHashCalls)) (fun _ => ?_) (Nat.le_refl _)
    refine total_bind_le (by unfold Concrete.leafHash; exact total_tweakableHash _ _ _)
      (b := treeHeight + layerVerifyHashCalls) (fun _ => ?_) (Nat.le_refl _)
    unfold Concrete.verifyAfterLeaf
    exact total_bind_le (total_authenticationRoot_tree _ _ _ _) (fun _ => total_verifyTop _ _ _ _) (Nat.le_refl _)
  · exact total_pure _ _

/-- A hash-only computation's queries, lifted into the game's world, are all hash queries. -/
theorem isQueryBoundP_liftM_of_total {α : Type} (computation : HC α) (n : Nat)
    (h : IsTotalQueryBound computation n) :
    IsQueryBoundP (liftM computation : OracleComp OracleWorld α) IsWorldHashQuery n := by
  have hall : IsQueryBoundP computation (fun _ => True) n :=
    (isQueryBound_congr (fun _ _ => by simp) (fun _ _ => by simp)).mp h
  exact IsQueryBoundP.liftComp_subSpec (q := IsWorldHashQuery) (fun _ => iff_of_true trivial (by rfl)) hall

theorem verify_hashQueryBound (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) (cache : QueryCache HashSpec) :
    HashQueryBound (Concrete.scheme.verify publicKey leafIndex message signature) cache verifyHashCalls :=
  hashQueryBound_of_isQueryBoundP _ _
    (isQueryBoundP_liftM_of_total _ _ (total_verify publicKey leafIndex message signature)) cache

end VerifyBound

end XmssSecurity
end

end

-- XmssSecurity/Proof/OwnTotal.lean
section

@[expose] public section

/-!
# The whole game's hash calls from the adversary's own

A static bound on the adversary's own hash calls and on its signing requests bounds the hash calls of
its run against a signing oracle, each request charged the signer's worst case (`OwnSecondLane.lean` applies
it to the real game).
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- The world queries of a computation that also asks a second oracle. -/
def OnWorld {ιW ιS : Type} (pW : ιW → Prop) : ιW ⊕ ιS → Prop
  | .inl w => pW w
  | .inr _ => False

instance {ιW ιS : Type} (pW : ιW → Prop) [DecidablePred pW] : DecidablePred (OnWorld (ιS := ιS) pW) :=
  fun t => match t with
    | .inl w => inferInstanceAs (Decidable (pW w))
    | .inr _ => isFalse id

/-- The requests to the second oracle. -/
def OnSecond {ιW ιS : Type} : ιW ⊕ ιS → Prop := fun t => t matches .inr _

instance {ιW ιS : Type} : DecidablePred (OnSecond (ιW := ιW) (ιS := ιS)) := fun t => by
  unfold OnSecond; infer_instance

theorem onWorld_inl {ιW ιS : Type} (pW : ιW → Prop) (w : ιW) : OnWorld (ιS := ιS) pW (.inl w) ↔ pW w :=
  Iff.rfl

theorem not_onWorld_inr {ιW ιS : Type} (pW : ιW → Prop) (r : ιS) : ¬OnWorld pW (.inr r : ιW ⊕ ιS) := id

theorem not_onSecond_inl {ιW ιS : Type} (w : ιW) : ¬OnSecond (.inl w : ιW ⊕ ιS) := by
  simp [OnSecond]

theorem onSecond_inr {ιW ιS : Type} (r : ιS) : OnSecond (.inr r : ιW ⊕ ιS) := by
  simp [OnSecond]

/-- **Static composition.** A computation making at most `q` world queries in `pW` and `s` requests,
run against a handler that forwards world queries and answers a request with at most `B` queries in
`pW`, makes at most `q + s * B` of them. -/
theorem isQueryBoundP_simulateQ_writer_run {ιW ιS : Type} {W : OracleSpec ιW} {S : OracleSpec ιS}
    (pW : ιW → Prop) [DecidablePred pW] {ι₀ : Type} {S₀ : OracleSpec ι₀}
    (so : QueryImpl (W + S) (WriterT (QueryLog S₀) (OracleComp W))) (B : ℕ)
    (hfwd : ∀ t, IsQueryBoundP (so (.inl t)).run pW (if pW t then 1 else 0))
    (hsign : ∀ t, IsQueryBoundP (so (.inr t)).run pW B) {α : Type} (comp : OracleComp (W + S) α) :
    ∀ (q s : ℕ), IsQueryBoundP comp (OnWorld pW) q → IsQueryBoundP comp OnSecond s →
      IsQueryBoundP (simulateQ so comp).run pW (q + s * B) := by
  induction comp using OracleComp.inductionOn with
  | pure value =>
      intro q s _ _
      exact isQueryBoundP_pure (p := pW) _ _
  | query_bind t next ih =>
      intro q s hq hs
      rw [isQueryBoundP_query_bind_iff] at hq hs
      rw [simulateQ_query_bind]
      change IsQueryBoundP ((so t).run >>= fun x => (fun y => (y.1, x.2 ++ y.2)) <$>
        (simulateQ so (next x.1)).run) pW _
      cases t with
      | inl w =>
          rw [ite_eq_right (not_onSecond_inl w)] at hs
          by_cases hw : pW w
          · rw [ite_eq_left ((onWorld_inl pW w).2 hw)] at hq
            have hq1 := hq.1.resolve_left (not_not.2 ((onWorld_inl pW w).2 hw))
            refine (isQueryBoundP_bind (ob := fun x => (fun y => (y.1, x.2 ++ y.2)) <$>
              (simulateQ so (next x.1)).run) (hfwd w) fun x _ =>
                (isQueryBoundP_map_iff _ _ _).2 (ih x.1 _ _ (hq.2 x.1) (hs.2 x.1))).mono ?_
            rw [ite_eq_left hw]
            omega
          · rw [ite_eq_right (fun h => hw ((onWorld_inl pW w).1 h))] at hq
            refine (isQueryBoundP_bind (ob := fun x => (fun y => (y.1, x.2 ++ y.2)) <$>
              (simulateQ so (next x.1)).run) (hfwd w) fun x _ =>
                (isQueryBoundP_map_iff _ _ _).2 (ih x.1 _ _ (hq.2 x.1) (hs.2 x.1))).mono ?_
            rw [ite_eq_right hw]
            omega
      | inr r =>
          rw [ite_eq_right (not_onWorld_inr pW r)] at hq
          rw [ite_eq_left (onSecond_inr r)] at hs
          have hs1 := hs.1.resolve_left (not_not.2 (onSecond_inr r))
          refine (isQueryBoundP_bind (ob := fun x => (fun y => (y.1, x.2 ++ y.2)) <$>
            (simulateQ so (next x.1)).run) (hsign r) fun x _ =>
              (isQueryBoundP_map_iff _ _ _).2 (ih x.1 _ _ (hq.2 x.1) (hs.2 x.1))).mono ?_
          obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
          simp only [Nat.add_sub_cancel, Nat.add_mul, one_mul]
          omega

/-! ## Lifted computations -/

theorem isQueryBoundP_liftM_probComp {α : Type} (computation : ProbComp α) (n : ℕ) :
    IsQueryBoundP (liftM computation : OracleComp OracleWorld α) IsWorldHashQuery n := by
  have hall : IsQueryBoundP computation (fun _ => False) n :=
    ((isQueryBoundP_congr_pred (fun _ => by simp)).mp ((isQueryBoundP_zero_iff computation (fun _ => True)).2
      (allQueriesSatisfy_of_forall (fun _ => trivial) _))).mono
      (Nat.zero_le _)
  exact IsQueryBoundP.liftComp_subSpec (q := IsWorldHashQuery) (fun _ => iff_of_false not_false
    (by simp [IsWorldHashQuery])) hall

theorem isAdvHashAction_iff (t : (OracleWorld + SigningSpec).Domain) :
    IsAdvHashAction t ↔ OnWorld IsWorldHashQuery t := by
  rcases t with (_ | _) | _ <;> simp [IsAdvHashAction, OnWorld, IsWorldHashQuery]

end XmssSecurity
end

end

-- XmssSecurity/Proof/PrecomputedKeygenCache.lean
section

@[expose] public section

/-!
# The precomputed key read from the key generation cache

The values `Concrete.precomputedKeygen` stores in the secret key are read from its final cache
(`Concrete.precomputedKeygen_support_secretKey_uses_finalCache`, through
`Concrete.materializePrecomputation`), so running the lazy `Concrete.keygen` and filling the key
from its cache gives the precomputed key generation in distribution
(`Concrete.evalDist_materialized_keygen_eq_precomputedKeygen`). The logging lemmas before it say
that a logged run's final cache is its initial cache extended by the log
(`withQueryLog_finalCache_eq_extendHashCacheWithLog`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem randomOracle_query_result_cache_eq_cacheQuery
    (input : HashInput) (initialCache middleCache : QueryCache HashSpec)
    (output : HashOutput)
    (hmem : (output, middleCache) ∈ support
      ((randomOracle (spec := HashSpec) input).run initialCache)) :
    middleCache = initialCache.cacheQuery input output := by
  cases hcached : initialCache input with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hcached, support_map,
        Set.mem_image] at hmem
      obtain ⟨sampled, _hsampled, heq⟩ := hmem
      cases heq
      rfl
  | some cached =>
      rw [QueryImpl.withCaching_run_some _ hcached, support_pure,
        Set.mem_singleton_iff] at hmem
      cases hmem
      apply QueryCache.ext
      intro candidate
      by_cases heq : candidate = input
      · subst candidate
        rw [QueryCache.cacheQuery_self, hcached]
      · rw [QueryCache.cacheQuery_of_ne _ _ heq]

theorem withQueryLog_finalCache_eq_extendHashCacheWithLog {alpha : Type}
    (computation : OracleComp HashSpec alpha)
    (initialCache : QueryCache HashSpec)
    (result : (alpha × QueryLog HashSpec) × QueryCache HashSpec)
    (hmem : result ∈ support
      ((simulateQ randomOracle computation.withQueryLog).run initialCache)) :
    result.2 = extendHashCacheWithLog initialCache result.1.2 := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache result with
  | pure value =>
      simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hmem
      subst result
      rfl
  | query_bind input next ih =>
      change result ∈ support ((simulateQ randomOracle
        ((simulateQ loggingOracle
          (liftM (OracleSpec.query input) >>= next)).run)).run initialCache) at hmem
      rw [OracleComp.run_simulateQ_loggingOracle_query_bind,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      rw [simulateQ_map, StateT.run_map, support_map] at hrest
      obtain ⟨continuationResult, hcontinuation, rfl⟩ := hrest
      rw [extendHashCacheWithLog]
      rw [← randomOracle_query_result_cache_eq_cacheQuery input initialCache
        middleCache output (by simpa only [simulateQ_spec_query] using hquery)]
      exact ih output middleCache continuationResult hcontinuation

theorem hashCacheOfLog_eq_finalCache_of_empty {alpha : Type}
    (computation : OracleComp HashSpec alpha)
    (result : (alpha × QueryLog HashSpec) × QueryCache HashSpec)
    (hmem : result ∈ support
      ((simulateQ randomOracle computation.withQueryLog).run ∅)) :
    hashCacheOfLog result.1.2 = result.2 := by
  rw [hashCacheOfLog]
  exact (withQueryLog_finalCache_eq_extendHashCacheWithLog
    computation ∅ result hmem).symm

theorem withQueryLog_cache_projection {alpha : Type}
    (computation : OracleComp HashSpec alpha)
    (initialCache : QueryCache HashSpec) :
    Prod.map Prod.fst id <$>
        (simulateQ randomOracle computation.withQueryLog).run initialCache =
      (simulateQ randomOracle computation).run initialCache := by
  change (fun result : (alpha × QueryLog HashSpec) × QueryCache HashSpec =>
    (result.1.1, result.2)) <$>
      (simulateQ randomOracle computation.withQueryLog).run initialCache = _
  rw [← StateT.run_map, ← simulateQ_map,
    show Prod.fst <$> computation.withQueryLog = computation from
      loggingOracle.fst_map_run_simulateQ computation]

namespace Concrete

def materializePrecomputation (cache : QueryCache HashSpec)
    (secretKey : SecretKey) : SecretKey :=
  precomputedSecretKey secretKey.parameter secretKey.chainStart secretKey.topChainStart
    secretKey.topSigned cache

def materializeCachedKeyResult
    (result : (PublicKey × SecretKey) × QueryCache HashSpec) :
    (PublicKey × SecretKey) × QueryCache HashSpec :=
  ((result.1.1, materializePrecomputation result.2 result.1.2), result.2)

theorem precomputedKeygen_support_secretKey_uses_finalCache
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl precomputedKeygen).run ∅)) :
    keyResult.1.2 = materializePrecomputation keyResult.2 keyResult.1.2 := by
  unfold precomputedKeygen at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨parameter, parameterCache⟩, hparameter, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨secret, secretCache⟩, hsecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨topSecret, topSecretCache⟩, htopSecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨topBase, topBaseCache⟩, htopBase, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨treeResult, rootCache⟩, hroot, hout⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hout
  subst keyResult
  have h1 : parameterCache = ∅ :=
    xmssRom_lift_probComp_cache_eq samplePublicParameter ∅ (parameter, parameterCache) hparameter
  have h2 : secretCache = parameterCache :=
    xmssRom_lift_probComp_cache_eq sampleSecret parameterCache (secret, secretCache) hsecret
  have h3 : topSecretCache = secretCache :=
    xmssRom_lift_probComp_cache_eq sampleTopSecret secretCache (topSecret, topSecretCache) htopSecret
  have h4 : topBaseCache = topSecretCache :=
    xmssRom_lift_probComp_cache_eq sampleTopBase topSecretCache (topBase, topBaseCache) htopBase
  have hcache0 : topBaseCache = ∅ := h4.trans (h3.trans (h2.trans h1))
  let honest : OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
    honestKeygen parameter secret topSecret (fun key _ => pure (topBase key))
  have hroute :
      simulateQ romImpl (liftM honest.withQueryLog) = simulateQ randomOracle honest.withQueryLog := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest.withQueryLog
  rw [hroute, hcache0] at hroot
  have hcache := hashCacheOfLog_eq_finalCache_of_empty honest (treeResult, rootCache) hroot
  simp only [materializePrecomputation, precomputedSecretKey]
  rw [hcache]

theorem evalDist_materialized_keygen_eq_precomputedKeygen :
    (materializeCachedKeyResult <$>
      (simulateQ romImpl keygen).run ∅) =ᵈ
      ((simulateQ romImpl precomputedKeygen).run ∅) := by
  rw [← erasePrecomputedKeygen_eq_keygen, simulateQ_map, StateT.run_map]
  simp only [Functor.map_map]
  rw [map_eq_bind_pure_comp]
  conv_rhs => rw [← bind_pure
    ((simulateQ romImpl precomputedKeygen).run ∅)]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro keyResult hmem
  apply EvalDistEq.of_eq
  apply congrArg pure

  simp only [materializeCachedKeyResult,
    erasePrecomputedKeyResult, erasePrecomputation]
  change ((keyResult.1.1,
    materializePrecomputation keyResult.2 keyResult.1.2), keyResult.2) = keyResult
  rw [← precomputedKeygen_support_secretKey_uses_finalCache keyResult hmem]

end Concrete

end XmssSecurity
end

end

-- XmssSecurity/Proof/RevealProbeOracleSimulation.lean
section

@[expose] public section

/-!
# An oracle of hidden values, probed and revealed

`RevealProbeOracleSimulation.World` is an oracle over hidden digests indexed by `Index`: a probe
guesses a target at an index, a reveal returns the hidden value, and uniform queries forward
`ProbComp` sampling (`liftProbComp`). `eagerTraceImpl` answers reveals from a table sampled up front
and logs every probe and reveal as an `ActionTrace`. `runObserved` replays that trace with the
`AdaptiveRevealMonitor` state: it hits when a reveal's value was probed before at its index, or at
the end when an unrevealed index's value was probed. Over a uniform table the final check hits with
probability at most the pending probe count over `2^digestBits`
(`eagerFinalize_true_probability_le`).
-/

open OracleComp OracleSpec ENNReal

namespace QueryImpl

@[simp] theorem run_simulateQ_withTraceAppend_const_empty {ι : Type _} {α : Type _}
    {spec : OracleSpec ι} {m : Type → Type*} [Monad m] [LawfulMonad m] {Log : Type}
    [EmptyCollection Log] [Append Log] [LawfulAppend Log]
    (impl : QueryImpl spec m) (computation : OracleComp spec α) :
    (simulateQ (impl.withTraceAppend (fun _ _ => (∅ : Log))) computation).run =
      (fun result => (result, ∅)) <$> simulateQ impl computation := by
  induction computation using OracleComp.inductionOn <;> simp [*]

theorem mapLog_run_simulateQ_of_query {ι : Type _} {spec : OracleSpec ι} {α : Type _}
    {SourceLog TargetLog : Type}
    [EmptyCollection SourceLog] [Append SourceLog] [LawfulAppend SourceLog]
    [EmptyCollection TargetLog] [Append TargetLog] [LawfulAppend TargetLog]
    (source : QueryImpl spec (WriterT SourceLog ProbComp))
    (target : QueryImpl spec (WriterT TargetLog ProbComp))
    (project : SourceLog → TargetLog)
    (h_empty : project ∅ = ∅)
    (h_append : ∀ left right,
      project (left ++ right) = project left ++ project right)
    (hquery : ∀ input,
      Prod.map id project <$> (source input).run = (target input).run)
    (computation : OracleComp spec α) :
    Prod.map id project <$> (simulateQ source computation).run =
      (simulateQ target computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure result => simp [h_empty]
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, WriterT.run_bind', map_bind]
      rw [← hquery input, bind_map_left]
      apply bind_congr
      intro result
      simp only [Prod.map, id_eq]
      rw [← ih result.1]
      simp [h_append, Prod.map]

end QueryImpl

namespace XmssSecurity.RevealProbeOracleSimulation

variable {Index : Type} [Fintype Index] [DecidableEq Index]

inductive Query (Index : Type) where
  | uniform (n : Nat)
  | probe (index : Index) (target : Digest)
  | reveal (index : Index)

@[reducible]
def World (Index : Type) : OracleSpec (Query Index) :=
  OracleSpec.ofFn fun
  | .uniform n => Fin (n + 1)
  | .probe _ _ => Unit
  | .reveal _ => Digest

def probeQuery (index : Index) (target : Digest) :
    OracleComp (World Index) Unit :=
  liftM ((World Index).query (.probe index target))

def revealQuery (index : Index) : OracleComp (World Index) Digest :=
  liftM ((World Index).query (.reveal index))

def uniformQuery (n : Nat) : OracleComp (World Index) (Fin (n + 1)) :=
  liftM ((World Index).query (.uniform n))

def uniformForwardImpl : QueryImpl unifSpec (OracleComp (World Index)) :=
  fun n => uniformQuery n

def liftProbComp {α : Type _} (computation : ProbComp α) :
    OracleComp (World Index) α :=
  simulateQ uniformForwardImpl computation

def IsProbeQuery : (World Index).Domain → Prop
  | .uniform _ => False
  | .probe _ _ => True
  | .reveal _ => False

noncomputable instance : DecidablePred (IsProbeQuery (Index := Index)) :=
  fun input => match input with
  | .uniform _ => isFalse (by simp [IsProbeQuery])
  | .probe _ _ => isTrue (by simp [IsProbeQuery])
  | .reveal _ => isFalse (by simp [IsProbeQuery])

omit [Fintype Index] [DecidableEq Index] in
theorem liftProbComp_isProbeQueryBoundP {α : Type _}
    (computation : ProbComp α) (probes : Nat) :
    (liftProbComp (Index := Index) computation).IsQueryBoundP
      IsProbeQuery probes := by
  induction computation using OracleComp.inductionOn with
  | pure result => trivial
  | query_bind n next ih =>
      rw [liftProbComp, simulateQ_query_bind]
      change (uniformQuery n >>= fun output =>
        liftProbComp (next output)).IsQueryBoundP IsProbeQuery probes
      rw [uniformQuery, OracleComp.isQueryBoundP_query_bind_iff]
      constructor
      · simp [IsProbeQuery]
      · intro output
        simpa [IsProbeQuery] using ih output

omit [Fintype Index] [DecidableEq Index] in
theorem probeQuery_isProbeQueryBoundP
    (index : Index) (target : Digest) :
    (probeQuery index target).IsQueryBoundP IsProbeQuery 1 := by
  rw [probeQuery, OracleComp.isQueryBoundP_query_iff]
  simp [IsProbeQuery]

omit [Fintype Index] [DecidableEq Index] in
theorem revealQuery_isProbeQueryBoundP (index : Index) (probes : Nat) :
    (revealQuery index).IsQueryBoundP IsProbeQuery probes := by
  rw [revealQuery, OracleComp.isQueryBoundP_query_iff]
  simp [IsProbeQuery]

inductive ObservedAction (Index : Type) where
  | probe (index : Index) (target : Digest)
  | reveal (index : Index) (value : Digest)

abbrev ActionTrace (Index : Type) := List (ObservedAction Index)

noncomputable def eagerImpl (table : Index → Digest) :
    QueryImpl (World Index) ProbComp := fun input =>
  match input with
  | .uniform n => liftM (unifSpec.query n)
  | .probe _ _ => pure ()
  | .reveal index => pure (table index)

def traceFragment
    (input : (World Index).Domain) (output : (World Index).Range input) :
    ActionTrace Index :=
  match input with
  | .uniform _ => []
  | .probe index target => [.probe index target]
  | .reveal index => [.reveal index output]

noncomputable def eagerTraceImpl (table : Index → Digest) :
    QueryImpl (World Index) (WriterT (ActionTrace Index) ProbComp) :=
  (eagerImpl table).withTraceAppend traceFragment

omit [Fintype Index] [DecidableEq Index] in
@[simp]
theorem simulate_eagerTrace_revealQuery
    (table : Index → Digest) (index : Index) :
    (simulateQ (eagerTraceImpl table) (revealQuery index)).run =
      pure (table index, [.reveal index (table index)]) := by
  simp [revealQuery, eagerTraceImpl, eagerImpl, traceFragment,
    WriterT.run_tell]

noncomputable local instance sampleableTable :
    SampleableType (Index → Digest) :=
  SampleableType.ofFintype (Index → Digest)

noncomputable def eagerTableSample : ProbComp (Index → Digest) :=
  $ᵗ (Index → Digest)

def StateValid
    (state : AdaptiveRevealMonitor.State Index) : Prop :=
  ∀ index value, state.revealed index = some value → state.pending index = ∅

def StateAgrees
    (table : Index → Digest) (state : AdaptiveRevealMonitor.State Index) : Prop :=
  ∀ index value, state.revealed index = some value → table index = value

omit [Fintype Index] [DecidableEq Index] in
theorem stateValid_empty :
    StateValid (AdaptiveRevealMonitor.State.empty :
      AdaptiveRevealMonitor.State Index) := by
  intro index value hvalue
  simp [AdaptiveRevealMonitor.State.empty] at hvalue

omit [Fintype Index] [DecidableEq Index] in
theorem stateAgrees_empty (table : Index → Digest) :
    StateAgrees table (AdaptiveRevealMonitor.State.empty :
      AdaptiveRevealMonitor.State Index) := by
  intro index value hvalue
  simp [AdaptiveRevealMonitor.State.empty] at hvalue

omit [Fintype Index] in
theorem StateValid.addPending
    {state : AdaptiveRevealMonitor.State Index} (hvalid : StateValid state)
    (index : Index) (target : Digest)
    (hhidden : state.revealed index = none) :
    StateValid (state.addPending index target) := by
  intro candidate value hvalue
  by_cases heq : candidate = index
  · subst candidate
    simp [AdaptiveRevealMonitor.State.addPending, hhidden] at hvalue
  · simpa [AdaptiveRevealMonitor.State.addPending,
      Function.update_of_ne heq] using hvalid candidate value hvalue

omit [Fintype Index] in
theorem StateAgrees.addPending
    {table : Index → Digest} {state : AdaptiveRevealMonitor.State Index}
    (hagrees : StateAgrees table state) (index : Index) (target : Digest) :
    StateAgrees table (state.addPending index target) :=
  hagrees

omit [Fintype Index] in
theorem StateValid.install
    {state : AdaptiveRevealMonitor.State Index} (hvalid : StateValid state)
    (index : Index) (value : Digest) :
    StateValid (state.install index value) := by
  intro candidate candidateValue hvalue
  by_cases heq : candidate = index
  · subst candidate
    simp [AdaptiveRevealMonitor.State.install]
  · have hvalue' : state.revealed candidate = some candidateValue := by
      simpa [AdaptiveRevealMonitor.State.install,
        Function.update_of_ne heq] using hvalue
    have hpending := hvalid candidate candidateValue hvalue'
    simpa [AdaptiveRevealMonitor.State.install,
      Function.update_of_ne heq] using hpending

omit [Fintype Index] in
theorem StateAgrees.install
    {table : Index → Digest} {state : AdaptiveRevealMonitor.State Index}
    (hagrees : StateAgrees table state) (index : Index) :
    StateAgrees table (state.install index (table index)) := by
  intro candidate value hvalue
  by_cases heq : candidate = index
  · subst candidate
    simpa [AdaptiveRevealMonitor.State.install] using hvalue
  · have hvalue' : state.revealed candidate = some value := by
      simpa [AdaptiveRevealMonitor.State.install,
        Function.update_of_ne heq] using hvalue
    exact hagrees candidate value hvalue'

def extendTable
    (state : AdaptiveRevealMonitor.State Index)
    (base : Index → Digest) : Index → Digest :=
  fun index => (state.revealed index).getD (base index)

omit [Fintype Index] in
theorem extendTable_update_eq_install
    (state : AdaptiveRevealMonitor.State Index)
    (index : Index) (value : Digest) (base : Index → Digest)
    (hhidden : state.revealed index = none) :
    extendTable state (Function.update base index value) =
      extendTable (state.install index value) base := by
  funext candidate
  by_cases heq : candidate = index
  · subst candidate
    simp [extendTable, AdaptiveRevealMonitor.State.install, hhidden]
  · simp [extendTable, AdaptiveRevealMonitor.State.install,
      Function.update_of_ne heq]

def tableHits
    (state : AdaptiveRevealMonitor.State Index)
    (table : Index → Digest) : Bool :=
  decide (∃ index, table index ∈ state.pending index)

def runObserved
    (table : Index → Digest) :
    AdaptiveRevealMonitor.State Index → ActionTrace Index → Bool
  | state, [] => tableHits state table
  | state, .probe index target :: rest =>
      match state.revealed index with
      | some _ => runObserved table state rest
      | none => runObserved table (state.addPending index target) rest
  | state, .reveal index _ :: rest =>
      match state.revealed index with
      | some _ => runObserved table state rest
      | none =>
          let value := table index
          if value ∈ state.pending index then true
          else runObserved table (state.install index value) rest

def ObservedHit {α : Type _}
    (result : (Index → Digest) × (α × ActionTrace Index)) : Prop :=
  runObserved result.1 AdaptiveRevealMonitor.State.empty result.2.2 = true

omit [DecidableEq Index] in
theorem tableHits_extendTable_eq_true_iff
    (state : AdaptiveRevealMonitor.State Index) (hvalid : StateValid state)
    (base : Index → Digest) :
    tableHits state (extendTable state base) = true ↔
      ∃ index ∈ (Finset.univ : Finset Index),
        ∃ target ∈ state.pending index, base index = target := by
  simp only [tableHits, decide_eq_true_eq, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨index, hmem⟩
    have hhidden : state.revealed index = none := by
      cases hvalue : state.revealed index with
      | none => rfl
      | some value =>
          have hempty := hvalid index value hvalue
          rw [hempty] at hmem
          simp at hmem
    refine ⟨index, ⟨extendTable state base index, hmem, ?_⟩⟩
    simp [extendTable, hhidden]
  · rintro ⟨index, target, htarget, heq⟩
    have hhidden : state.revealed index = none := by
      cases hvalue : state.revealed index with
      | none => rfl
      | some value =>
          have hempty := hvalid index value hvalue
          rw [hempty] at htarget
          simp at htarget
    exact ⟨index, by simpa [extendTable, hhidden, heq] using htarget⟩

theorem eagerFinalize_true_probability_le
    (state : AdaptiveRevealMonitor.State Index) (hvalid : StateValid state) :
    Pr{let hit ← ((fun base : Index → Digest => tableHits state (extendTable state base)) <$>
        ($ᵗ (Index → Digest)))}[hit = true] ≤
      (state.pendingCount : ℝ≥0∞) *
        ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  rw [prEvent_map]
  change Pr{let base ← $ᵗ (Index → Digest)}[tableHits state (extendTable state base) = true] ≤ _
  have hevent :
      (fun base : Index → Digest =>
        tableHits state (extendTable state base) = true) =
      (fun base : Index → Digest =>
        ∃ index ∈ (Finset.univ : Finset Index),
          ∃ target ∈ state.pending index, base index = target) := by
    funext base
    exact propext (tableHits_extendTable_eq_true_iff state hvalid base)
  rw [hevent]
  calc
    Pr{let base ← $ᵗ (Index → Digest)}[∃ index ∈ (Finset.univ : Finset Index),
            ∃ target ∈ state.pending index, base index = target] ≤
      ∑ index ∈ (Finset.univ : Finset Index),
        Pr{let base ← $ᵗ (Index → Digest)}[∃ target ∈ state.pending index, base index = target] :=
        prEvent_exists_finset_le Finset.univ ($ᵗ (Index → Digest))
          (fun index base =>
            ∃ target ∈ state.pending index, base index = target)
    _ ≤ ∑ index ∈ (Finset.univ : Finset Index),
        ((state.pending index).card : ℝ≥0∞) *
          ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_le_sum
      intro index _hindex
      calc
        Pr{let base ← $ᵗ (Index → Digest)}[∃ target ∈ state.pending index, base index = target] ≤
          ∑ target ∈ state.pending index,
            Pr{let base ← $ᵗ (Index → Digest)}[base index = target] :=
            prEvent_exists_finset_le (state.pending index)
              ($ᵗ (Index → Digest))
              (fun target base => base index = target)
        _ = ∑ _target ∈ state.pending index,
            ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
          apply Finset.sum_congr rfl
          intro target _htarget
          exact IndexedHiddenValue.uniform_table_coordinate_probability index target
        _ = ((state.pending index).card : ℝ≥0∞) *
            ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (state.pendingCount : ℝ≥0∞) *
        ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_mul]
      congr 1
      simp [AdaptiveRevealMonitor.State.pendingCount]

theorem uniformDigest_mem_finset_le (targets : Finset Digest) :
    Pr{let value ← $ᵗ Digest}[value ∈ targets] ≤
      (targets.card : ℝ≥0∞) *
        ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  calc
    Pr{let value ← $ᵗ Digest}[value ∈ targets] =
      Pr{let value ← $ᵗ Digest}[∃ target ∈ targets, value = target] :=
      prEvent_congr _ _ _ fun value => by simp
    _ ≤ ∑ target ∈ targets,
        Pr{let value ← $ᵗ Digest}[value = target] :=
      prEvent_exists_finset_le targets ($ᵗ Digest)
        (fun target value => value = target)
    _ = ∑ _target ∈ targets,
        ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro target _htarget
      rw [SampleableType.prEvent_uniformSample]
      have hfilter :
          (Finset.univ.filter (fun value : Digest => value = target)) =
            {target} := by
        ext value
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
      rw [hfilter, Finset.card_singleton, HiddenValue.card_digest]
      simp only [Nat.cast_one, one_div]
    _ = (targets.card : ℝ≥0∞) *
        ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]

theorem evalDist_uniformTable_eq_bind_update {α : Type _}
    (index : Index) (continuation : (Index → Digest) → ProbComp α) :
    (($ᵗ (Index → Digest)) >>= continuation) =ᵈ (do
        let value ← $ᵗ Digest
        let base ← $ᵗ (Index → Digest)
        continuation (Function.update base index value)) := by
  calc
    (($ᵗ (Index → Digest)) >>= continuation) =ᵈ
        ((do
          let value ← $ᵗ Digest
          let base ← $ᵗ (Index → Digest)
          pure (Function.update base index value)) >>= continuation) := by
      simpa only [bind_assoc, pure_bind] using
        (evalDistEq_uniformSample_bind_update index continuation).symm
    _ = _ := by simp [bind_assoc]

def observedProbeCount : ActionTrace Index → Nat
  | [] => 0
  | .probe _ _ :: rest => (observedProbeCount rest).succ
  | .reveal _ _ :: rest => observedProbeCount rest

def emitObservedTrace : ActionTrace Index → OracleComp (World Index) Unit
  | [] => pure ()
  | .probe index target :: rest => do
      probeQuery index target
      emitObservedTrace rest
  | .reveal index _value :: rest => do
      let _actualValue ← revealQuery index
      emitObservedTrace rest

def TraceAgrees (table : Index → Digest) : ActionTrace Index → Prop
  | [] => True
  | .probe _ _ :: rest => TraceAgrees table rest
  | .reveal index value :: rest => table index = value ∧ TraceAgrees table rest

omit [Fintype Index] [DecidableEq Index] in
theorem simulate_eagerTrace_liftProbComp {α : Type _}
    (table : Index → Digest) (computation : ProbComp α) :
    (simulateQ (eagerTraceImpl table)
      (liftProbComp (Index := Index) computation)).run =
        (fun result => (result, ([] : ActionTrace Index))) <$> computation := by
  unfold liftProbComp
  rw [← QueryImpl.simulateQ_compose]
  have himpl : eagerTraceImpl table ∘ₛ uniformForwardImpl =
      (QueryImpl.id' unifSpec).withTraceAppend (fun _ _ => ([] : ActionTrace Index)) := by
    funext n
    simp [eagerTraceImpl, uniformForwardImpl, uniformQuery, QueryImpl.apply_compose, eagerImpl,
      traceFragment]
  rw [himpl]
  simpa using QueryImpl.run_simulateQ_withTraceAppend_const_empty
    (Log := ActionTrace Index) (QueryImpl.id' unifSpec) computation

end XmssSecurity.RevealProbeOracleSimulation
end

end

-- XmssSecurity/Proof/RevealTraceReplay.lean
section

@[expose] public section

/-!
# Replaying the reveals of an action trace

`ReplaysCausalReveals initial trace final` says that the reveals of `trace`, applied from `initial`,
set each revealed index to its value and change no other (`CausalRevealTransition`), probes change
nothing, and the result is `final`. It composes over appended traces
(`ReplaysCausalReveals.append`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

def CausalRevealTransition {Index : Type}
    (before : Index → Option Digest) (index : Index) (value : Digest)
    (after : Index → Option Digest) : Prop :=
  after index = some value ∧
    ∀ candidate, candidate ≠ index → after candidate = before candidate

inductive ReplaysCausalReveals {Index : Type} :
    (Index → Option Digest) →
      RevealProbeOracleSimulation.ActionTrace Index →
        (Index → Option Digest) → Prop
  | nil (revealed) : ReplaysCausalReveals revealed [] revealed
  | probe (initial final) (index : Index) (target : Digest) (trace)
      (hrest : ReplaysCausalReveals initial trace final) :
      ReplaysCausalReveals initial
        (.probe index target :: trace) final
  | reveal (initial final) (index : Index) (value : Digest) (trace)
      (changed : Index → Option Digest)
      (hchange : CausalRevealTransition initial index value changed)
      (hrest : ReplaysCausalReveals changed trace final) :
      ReplaysCausalReveals initial
        (.reveal index value :: trace) final

theorem ReplaysCausalReveals.append
    {Index : Type}
    {initial middle final : Index → Option Digest}
    {left right : RevealProbeOracleSimulation.ActionTrace Index}
    (hleft : ReplaysCausalReveals initial left middle)
    (hright : ReplaysCausalReveals middle right final) :
    ReplaysCausalReveals initial (left ++ right) final := by
  induction hleft with
  | nil => exact hright
  | probe initial middle index target trace _ ih =>
      exact .probe initial final index target (trace ++ right) (ih hright)
  | reveal initial middle index value trace changed hchange _ ih =>
      exact .reveal initial final index value (trace ++ right) changed hchange
        (ih hright)

end XmssSecurity
end

end

-- XmssSecurity/Proof/RunObservedAppend.lean
section

@[expose] public section

/-!
# A monitor hit persists

`runObserved` hits on every trace once the state's final table check hits
(`runObserved_eq_true_of_initial_tableHit`), so a hit on a trace persists on every extension of it
(`runObserved_append_eq_true_of_prefix`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.RevealProbeOracleSimulation

variable {Index : Type} [Fintype Index] [DecidableEq Index]

theorem runObserved_eq_true_of_initial_tableHit
    (table : Index → Digest) (state : AdaptiveRevealMonitor.State Index)
    (trace : ActionTrace Index)
    (hhit : tableHits state table = true) :
    runObserved table state trace = true := by
  unfold tableHits at hhit
  simp only [decide_eq_true_eq] at hhit
  obtain ⟨index, hindex⟩ := hhit
  induction trace generalizing state index with
  | nil =>
      simp only [runObserved]
      unfold tableHits
      simp only [decide_eq_true_eq]
      exact ⟨index, hindex⟩
  | cons action trace ih =>
      cases action with
      | probe probeIndex target =>
          cases hrevealed : state.revealed probeIndex with
          | none =>
              rw [runObserved, hrevealed]
              apply ih (state.addPending probeIndex target) index
              by_cases heq : index = probeIndex
              · subst index
                simp [AdaptiveRevealMonitor.State.addPending, hindex]
              · simpa [AdaptiveRevealMonitor.State.addPending,
                  Function.update_of_ne heq] using hindex
          | some value =>
              rw [runObserved, hrevealed]
              exact ih state index hindex
      | reveal revealIndex value =>
          cases hrevealed : state.revealed revealIndex with
          | some revealedValue =>
              rw [runObserved, hrevealed]
              exact ih state index hindex
          | none =>
              rw [runObserved, hrevealed]
              by_cases hcontains : table revealIndex ∈ state.pending revealIndex
              · simp [hcontains]
              · rw [ite_eq_right hcontains]
                apply ih (state.install revealIndex (table revealIndex)) index
                by_cases heq : index = revealIndex
                · subst index
                  exact False.elim (hcontains hindex)
                · simpa [AdaptiveRevealMonitor.State.install,
                    Function.update_of_ne heq] using hindex

theorem runObserved_append_eq_true_of_prefix
    (table : Index → Digest) (state : AdaptiveRevealMonitor.State Index)
    (trace suffix : ActionTrace Index)
    (hhit : runObserved table state trace = true) :
    runObserved table state (trace ++ suffix) = true := by
  induction trace generalizing state with
  | nil =>
      exact runObserved_eq_true_of_initial_tableHit table state suffix hhit
  | cons action trace ih =>
      cases action with
      | probe index target =>
          cases hrevealed : state.revealed index with
          | none =>
              rw [runObserved, hrevealed] at hhit
              rw [List.cons_append, runObserved, hrevealed]
              exact ih (state.addPending index target) hhit
          | some value =>
              rw [runObserved, hrevealed] at hhit
              rw [List.cons_append, runObserved, hrevealed]
              exact ih state hhit
      | reveal index value =>
          cases hrevealed : state.revealed index with
          | some revealedValue =>
              rw [runObserved, hrevealed] at hhit
              rw [List.cons_append, runObserved, hrevealed]
              exact ih state hhit
          | none =>
              rw [runObserved, hrevealed] at hhit
              rw [List.cons_append, runObserved, hrevealed]
              by_cases hcontains : table index ∈ state.pending index
              · simp [hcontains]
              · rw [ite_eq_right hcontains] at hhit ⊢
                exact ih (state.install index (table index)) hhit


end XmssSecurity.RevealProbeOracleSimulation
end

end

-- XmssSecurity/Proof/ObservedTraceMonitor.lean
section

@[expose] public section

/-!
# The reveal-probe monitor, step by step

`advanceObserved` runs the reveal-probe monitor over a trace and returns its final state, or `none`
on a hit: it fails exactly when `runObserved` hits
(`advanceObserved_eq_none_iff_runObserved_eq_true`) and composes over appended traces
(`advanceObserved_append`). Over a trace the eager simulation emits (one that agrees with the table,
`simulate_eagerTrace_support_traceAgrees`), the monitor's revealed values stay the table's and
follow the trace's causal reveals (`advanceObserved_preserves_stateAgrees`,
`advanceObserved_preserves_replayed_reveals`). `CappedGlobalChainHighReplay` uses it.
-/

open OracleComp OracleSpec

namespace XmssSecurity
namespace RevealProbeOracleSimulation

variable {Index : Type} [Fintype Index] [DecidableEq Index]

omit [Fintype Index] [DecidableEq Index] in
theorem simulate_eagerTrace_support_traceAgrees {α : Type _}
    (table : Index → Digest) (computation : OracleComp (World Index) α)
    (result : α × ActionTrace Index)
    (hresult : result ∈ support
      ((simulateQ (eagerTraceImpl table) computation).run)) :
    TraceAgrees table result.2 := by
  induction computation using OracleComp.inductionOn generalizing result with
  | pure value =>
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      trivial
  | query_bind input next ih =>
      rw [simulateQ_query_bind, WriterT.run_bind',
        mem_support_bind_iff] at hresult
      obtain ⟨head, hhead, htail⟩ := hresult
      cases input with
      | uniform n =>
          simp [eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell] at hhead
          obtain ⟨output, rfl⟩ := hhead
          rw [support_map] at htail
          obtain ⟨tail, htail, rfl⟩ := htail
          exact ih output tail htail
      | probe index target =>
          simp [eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell] at hhead
          subst head
          rw [support_map] at htail
          obtain ⟨tail, htail, rfl⟩ := htail
          simp only [List.cons_append]
          exact ih () tail htail
      | reveal index =>
          simp [eagerTraceImpl, eagerImpl, traceFragment,
            WriterT.run_tell] at hhead
          subst head
          rw [support_map] at htail
          obtain ⟨tail, htail, rfl⟩ := htail
          simp only [List.cons_append]
          exact ⟨rfl, ih (table index) tail htail⟩

def advanceObserved
    (table : Index → Digest) :
    AdaptiveRevealMonitor.State Index → ActionTrace Index →
      Option (AdaptiveRevealMonitor.State Index)
  | state, [] =>
      if tableHits state table then none else some state
  | state, .probe index target :: rest =>
      match state.revealed index with
      | some _ => advanceObserved table state rest
      | none => advanceObserved table (state.addPending index target) rest
  | state, .reveal index _ :: rest =>
      match state.revealed index with
      | some _ => advanceObserved table state rest
      | none =>
          if table index ∈ state.pending index then none
          else advanceObserved table (state.install index (table index)) rest

theorem advanceObserved_eq_none_iff_runObserved_eq_true
    (table : Index → Digest) (state : AdaptiveRevealMonitor.State Index)
    (trace : ActionTrace Index) :
    advanceObserved table state trace = none ↔
      runObserved table state trace = true := by
  induction trace generalizing state with
  | nil =>
      by_cases hhit : tableHits state table <;>
        simp [advanceObserved, runObserved, hhit]
  | cons action rest ih =>
      cases action with
      | probe index target =>
          simp only [advanceObserved, runObserved]
          cases hrevealed : state.revealed index <;> simp [ih]
      | reveal index value =>
          simp only [advanceObserved, runObserved]
          cases hrevealed : state.revealed index with
          | some previous => simp [ih]
          | none =>
              by_cases hhit : table index ∈ state.pending index
              · simp [hhit]
              · simp [hhit, ih]

theorem advanceObserved_eq_none_append
    (table : Index → Digest) (state : AdaptiveRevealMonitor.State Index)
    (left right : ActionTrace Index)
    (hleft : advanceObserved table state left = none) :
    advanceObserved table state (left ++ right) = none := by
  apply (advanceObserved_eq_none_iff_runObserved_eq_true
    table state (left ++ right)).2
  apply runObserved_append_eq_true_of_prefix table state left right
  exact (advanceObserved_eq_none_iff_runObserved_eq_true
    table state left).1 hleft

theorem advanceObserved_append_of_some
    (table : Index → Digest) (state final : AdaptiveRevealMonitor.State Index)
    (left right : ActionTrace Index)
    (hleft : advanceObserved table state left = some final) :
    advanceObserved table state (left ++ right) =
      advanceObserved table final right := by
  induction left generalizing state final with
  | nil =>
      by_cases hhit : tableHits state table
      · simp [advanceObserved, hhit] at hleft
      · simp [advanceObserved, hhit] at hleft
        subst final
        rfl
  | cons action left ih =>
      cases action with
      | probe index target =>
          simp only [List.cons_append, advanceObserved] at hleft ⊢
          cases hrevealed : state.revealed index with
          | none =>
              rw [hrevealed] at hleft
              simp only at hleft ⊢
              exact ih (state.addPending index target) final hleft
          | some value =>
              rw [hrevealed] at hleft
              simp only at hleft ⊢
              exact ih state final hleft
      | reveal index value =>
          simp only [List.cons_append, advanceObserved] at hleft ⊢
          cases hrevealed : state.revealed index with
          | some previous =>
              rw [hrevealed] at hleft
              simp only at hleft ⊢
              exact ih state final hleft
          | none =>
              rw [hrevealed] at hleft
              simp only at hleft ⊢
              by_cases hhit : table index ∈ state.pending index
              · simp [hhit] at hleft ⊢
              · rw [ite_eq_right hhit] at hleft ⊢
                exact ih (state.install index (table index)) final hleft

theorem advanceObserved_append
    (table : Index → Digest) (state : AdaptiveRevealMonitor.State Index)
    (left right : ActionTrace Index) :
    advanceObserved table state (left ++ right) =
      (advanceObserved table state left).bind fun middle =>
        advanceObserved table middle right := by
  cases hleft : advanceObserved table state left with
  | none =>
      rw [advanceObserved_eq_none_append table state left right hleft]
      simp
  | some final =>
      rw [advanceObserved_append_of_some table state final left right hleft]
      simp

theorem advanceObserved_preserves_stateAgrees
    (table : Index → Digest)
    (monitor finalMonitor : AdaptiveRevealMonitor.State Index)
    (trace : ActionTrace Index)
    (hadvance : advanceObserved table monitor trace = some finalMonitor)
    (hagrees : StateAgrees table monitor) :
    StateAgrees table finalMonitor := by
  induction trace generalizing monitor finalMonitor with
  | nil =>
      simp only [advanceObserved] at hadvance
      split at hadvance
      · contradiction
      · exact Option.some.inj hadvance ▸ hagrees
  | cons action rest ih =>
      cases action with
      | probe index target =>
          simp only [advanceObserved] at hadvance
          cases hrevealed : monitor.revealed index with
          | some value =>
              rw [hrevealed] at hadvance
              exact ih monitor finalMonitor hadvance hagrees
          | none =>
              rw [hrevealed] at hadvance
              exact ih (monitor.addPending index target) finalMonitor hadvance
                (hagrees.addPending index target)
      | reveal index value =>
          simp only [advanceObserved] at hadvance
          cases hrevealed : monitor.revealed index with
          | some previous =>
              rw [hrevealed] at hadvance
              exact ih monitor finalMonitor hadvance hagrees
          | none =>
              rw [hrevealed] at hadvance
              by_cases hhit : table index ∈ monitor.pending index
              · simp [hhit] at hadvance
              · apply ih (monitor.install index (table index)) finalMonitor
                  (by simpa [hhit] using hadvance)
                  (hagrees.install index)

theorem advanceObserved_preserves_replayed_reveals
    (table : Index → Digest)
    (monitor finalMonitor : AdaptiveRevealMonitor.State Index)
    (before after : Index → Option Digest) (trace : ActionTrace Index)
    (hadvance : advanceObserved table monitor trace = some finalMonitor)
    (hmonitor : StateAgrees table monitor)
    (hinitial : monitor.revealed = before)
    (hagrees : TraceAgrees table trace)
    (hreplay : ReplaysCausalReveals before trace after) :
    finalMonitor.revealed = after := by
  induction hreplay generalizing monitor finalMonitor with
  | nil revealed =>
      simp only [advanceObserved] at hadvance
      split at hadvance
      · contradiction
      · exact Option.some.inj hadvance |>.symm ▸ hinitial
  | probe initial final index target trace hrest ih =>
      simp only [advanceObserved] at hadvance
      simp only [TraceAgrees] at hagrees
      cases hrevealed : monitor.revealed index with
      | some value =>
          rw [hrevealed] at hadvance
          exact ih monitor finalMonitor hadvance hmonitor hinitial hagrees
      | none =>
          rw [hrevealed] at hadvance
          apply ih (monitor.addPending index target) finalMonitor hadvance
            (hmonitor.addPending index target)
          · simpa [AdaptiveRevealMonitor.State.addPending] using hinitial
          · exact hagrees
  | reveal initial final index value trace changed hchange hrest ih =>
      simp only [advanceObserved] at hadvance
      simp only [TraceAgrees] at hagrees
      cases hrevealed : monitor.revealed index with
      | some previous =>
          rw [hrevealed] at hadvance
          apply ih monitor finalMonitor hadvance hmonitor
          · funext candidate
            by_cases heq : candidate = index
            · subst candidate
              have hprevious := hmonitor index previous hrevealed
              rw [hagrees.1] at hprevious
              rw [hchange.1]
              exact hrevealed.trans (congrArg some hprevious.symm)
            · rw [hchange.2 candidate heq, ← hinitial]
          · exact hagrees.2
      | none =>
          rw [hrevealed] at hadvance
          by_cases hhit : table index ∈ monitor.pending index
          · simp [hhit] at hadvance
          · apply ih (monitor.install index (table index)) finalMonitor
              (by simpa [hrevealed, hhit] using hadvance)
              (hmonitor.install index)
            · funext candidate
              by_cases heq : candidate = index
              · subst candidate
                rw [hchange.1]
                simp [AdaptiveRevealMonitor.State.install, hagrees.1]
              · rw [hchange.2 candidate heq, ← hinitial]
                simp [AdaptiveRevealMonitor.State.install,
                  Function.update_of_ne heq]
            · exact hagrees.2

end RevealProbeOracleSimulation

end XmssSecurity
end

end

-- XmssSecurity/Proof/StatementLemmas.lean
section

@[expose] public section

/-!
Proof-side mirrors of the sealed statement definitions, and rewrite lemmas restating them so proofs can unfold them without unsealing.

The statement stores the precomputed secret key as `evalWithAnswerFn (replayHash cache)` runs of its own oracle algorithms. `Wots.walk`, `CacheView`, and `CacheReplay` are the equivalent first-order forms of those replays that the proof works with; `Proof.CacheReplayEval` bridges the two.
-/

open OracleComp OracleSpec

namespace XmssSecurity

@[simp]
theorem truncateHash_zero : truncateHash 0 = 0 := by decide

namespace Concrete

namespace CacheView

def digestAt (cache : QueryCache HashSpec) (input : HashInput) : Digest :=
  match cache input with
  | some output => truncateHash output
  | none => 0

def tweakableHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (domain : HashDomain) (payload : HashInput) : Digest :=
  digestAt cache (XmssSecurity.tweakableHashInput parameter domain payload)

def encodingInput (parameter : PublicParameter) (leafIndex : LeafIndex)
    (input : Message × Randomness) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.encoding leafIndex)
    (Concrete.encodingPayload input.1 input.2)

def chainInput (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position : ChainStep) (value : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.chain leafIndex chain position)
    (Concrete.digestBytes value)

def leafInput (parameter : PublicParameter) (leafIndex : LeafIndex)
    (endpoints : ChainIndex → Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.leaf leafIndex)
    (Concrete.leafPayload endpoints)

def merkleInput (parameter : PublicParameter) (level : MerkleLevel)
    (node : MerkleNode) (left right : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.merkle level node)
    (Concrete.nodePayload left right)

def encodingHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (input : Message × Randomness) : Digest :=
  digestAt cache (encodingInput parameter leafIndex input)

def chainStep (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (chain : ChainIndex) (position : Nat) (value : Digest) : Digest :=
  if hposition : position < chainLength - 1 then
    digestAt cache (chainInput parameter leafIndex chain ⟨position, hposition⟩ value)
  else
    0

def leafHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) : Digest :=
  digestAt cache (leafInput parameter leafIndex endpoints)

def merkleHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) : Digest :=
  digestAt cache (merkleInput parameter level node left right)

abbrev nodeIndex (leafIndex : LeafIndex) (level : Nat) : MerkleNode :=
  Concrete.nodeIndex leafIndex level

def authenticationNodePayload (leafIndex : LeafIndex) (level : Nat)
    (current sibling : Digest) : HashInput :=
  if leafIndex.val.testBit level then
    Concrete.nodePayload sibling current
  else
    Concrete.nodePayload current sibling

def nodeInput (parameter : PublicParameter) (leafIndex : LeafIndex) (level : MerkleLevel)
    (current sibling : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.merkle level (nodeIndex leafIndex level.val))
    (authenticationNodePayload leafIndex level.val current sibling)

def nodeHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (level : Nat) (left right : Digest) : Digest :=
  if hlevel : level < treeHeight then
    digestAt cache (nodeInput parameter leafIndex ⟨level, hlevel⟩ left right)
  else
    0

/-! The top layer's cache view. -/

def topEncodingInput (parameter : PublicParameter) (key : TopIndex)
    (input : Digest × Randomness) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.topEncoding key)
    (Concrete.topEncodingPayload input.1 input.2)

def topChainInput (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (position : ChainStep) (value : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.topChain key chain position)
    (Concrete.digestBytes value)

def topLeafInput (parameter : PublicParameter) (key : TopIndex)
    (endpoints : ChainIndex → Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.topLeaf key) (Concrete.leafPayload endpoints)

def topMerkleInput (parameter : PublicParameter) (level : MerkleLevel)
    (node : TopNode) (left right : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.topMerkle level node)
    (Concrete.nodePayload left right)

def topEncodingHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : TopIndex) (input : Digest × Randomness) : Digest :=
  digestAt cache (topEncodingInput parameter key input)

def topChainStep (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : TopIndex) (chain : ChainIndex) (position : Nat) (value : Digest) : Digest :=
  if hposition : position < chainLength - 1 then
    digestAt cache (topChainInput parameter key chain ⟨position, hposition⟩ value)
  else
    0

def topLeafHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : TopIndex) (endpoints : ChainIndex → Digest) : Digest :=
  digestAt cache (topLeafInput parameter key endpoints)

def topMerkleHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (level : MerkleLevel) (node : TopNode) (left right : Digest) : Digest :=
  digestAt cache (topMerkleInput parameter level node left right)

def topAuthenticationNodePayload (key : TopIndex) (level : Nat) (current sibling : Digest) :
    HashInput :=
  if key.val.testBit level then
    Concrete.nodePayload sibling current
  else
    Concrete.nodePayload current sibling

def topNodeInput (parameter : PublicParameter) (key : TopIndex) (level : MerkleLevel)
    (current sibling : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.topMerkle level (Concrete.topNodeIndex key level.val))
    (topAuthenticationNodePayload key level.val current sibling)

def topNodeHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : TopIndex) (level : Nat) (left right : Digest) : Digest :=
  if hlevel : level < treeHeight then
    digestAt cache (topNodeInput parameter key ⟨level, hlevel⟩ left right)
  else
    0

end CacheView

namespace CacheReplay

def oneTimePublicKey (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex) : ChainIndex → Digest :=
  fun chain => Wots.walk (CacheView.chainStep cache parameter leafIndex chain) 0
    (chainLength - 1) (secret leafIndex chain)

def leafAt (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex) : Digest :=
  CacheView.leafHash cache parameter leafIndex
    (oneTimePublicKey cache parameter secret leafIndex)

def treeNode (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) : Nat → MerkleNode → Digest
  | 0, node => leafAt cache parameter secret node
  | levels + 1, node =>
      if hlevel : levels < treeHeight then
        CacheView.merkleHash cache parameter ⟨levels, hlevel⟩ node
          (treeNode cache parameter secret levels (Concrete.childNode node false))
          (treeNode cache parameter secret levels (Concrete.childNode node true))
      else
        0

attribute [irreducible] treeNode

def topOneTimePublicKey (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (topSecret : TopIndex → ChainIndex → Digest) (key : TopIndex) : ChainIndex → Digest :=
  fun chain => Wots.walk (CacheView.topChainStep cache parameter key chain) 0
    (chainLength - 1) (topSecret key chain)

def topLeafAt (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (topSecret : TopIndex → ChainIndex → Digest) (key : TopIndex) : Digest :=
  CacheView.topLeafHash cache parameter key (topOneTimePublicKey cache parameter topSecret key)

def topTreeNode (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (topSecret : TopIndex → ChainIndex → Digest) : Nat → TopNode → Digest
  | 0, node => topLeafAt cache parameter topSecret node
  | levels + 1, node =>
      if hlevel : levels < treeHeight then
        CacheView.topMerkleHash cache parameter ⟨levels, hlevel⟩ node
          (topTreeNode cache parameter topSecret levels (Concrete.topChildNode node false))
          (topTreeNode cache parameter topSecret levels (Concrete.topChildNode node true))
      else
        0

attribute [irreducible] topTreeNode

end CacheReplay

attribute [local semireducible] treeNode CacheReplay.treeNode sampleSecret signingRandomness

noncomputable local instance : SampleableType (LeafIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (LeafIndex → ChainIndex → Digest)

noncomputable local instance : SampleableType Randomness :=
  SampleableType.ofFintype Randomness

@[simp]
theorem treeNode_zero_eq {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (node : MerkleNode) :
    treeNode (m := m) parameter secret 0 node =
      leafAt (m := m) parameter secret node := rfl

theorem treeNode_succ_eq {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    treeNode (m := m) parameter secret (levels + 1) node = (do
      let left ← treeNode (m := m) parameter secret levels (childNode node false)
      let right ← treeNode (m := m) parameter secret levels (childNode node true)
      if hlevel : levels < treeHeight then
        nodeHash (m := m) parameter ⟨levels, hlevel⟩ node left right
      else
        pure 0) := rfl

theorem sampleSecret_eq : sampleSecret = $ᵗ (LeafIndex → ChainIndex → Digest) := rfl

theorem signingRandomness_eq : signingRandomness = $ᵗ Randomness := rfl

namespace CacheReplay

@[simp]
theorem treeNode_zero_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (node : MerkleNode) :
    treeNode cache parameter secret 0 node = leafAt cache parameter secret node := by
  with_unfolding_all rfl

theorem treeNode_succ_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (levels : Nat) (node : MerkleNode) :
    treeNode cache parameter secret (levels + 1) node =
      if hlevel : levels < treeHeight then
        CacheView.merkleHash cache parameter ⟨levels, hlevel⟩ node
          (treeNode cache parameter secret levels (Concrete.childNode node false))
          (treeNode cache parameter secret levels (Concrete.childNode node true))
      else
        0 := by
  with_unfolding_all rfl

theorem topTreeNode_zero_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (topSecret : TopIndex → ChainIndex → Digest) (node : TopNode) :
    topTreeNode cache parameter topSecret 0 node = topLeafAt cache parameter topSecret node := by
  with_unfolding_all rfl

theorem topTreeNode_succ_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (topSecret : TopIndex → ChainIndex → Digest) (levels : Nat) (node : TopNode) :
    topTreeNode cache parameter topSecret (levels + 1) node =
      if hlevel : levels < treeHeight then
        CacheView.topMerkleHash cache parameter ⟨levels, hlevel⟩ node
          (topTreeNode cache parameter topSecret levels (Concrete.topChildNode node false))
          (topTreeNode cache parameter topSecret levels (Concrete.topChildNode node true))
      else
        0 := by
  with_unfolding_all rfl

end CacheReplay

end Concrete

end XmssSecurity
end

end

-- XmssSecurity/Proof/AdaptiveFreshTarget.lean
section

@[expose] public section

/-!
# Truncated outputs and adaptive fresh-target collisions

A uniform hash output truncates to any fixed digest with probability `(2 ^ digestBits)⁻¹`
(`uniform_truncate_probability`). `AdaptiveFreshDigestCollisionWith` is the event that an input
absent from an initial cache gets the digest of its target input, which that cache already holds;
`ExpectedAdaptiveFreshTarget` bounds it.
-/

open OracleComp ENNReal

namespace XmssSecurity.Rom

/-- A uniform 256-bit oracle output has any fixed 128-bit truncation with probability exactly `2^-128`. -/
theorem uniform_truncate_probability (target : Digest) :
    Pr{let output ← $ᵗ HashOutput}[truncateHash output = target] =
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  change ((matchingOutputs target).card : ℝ≥0∞) /
      (Fintype.card HashOutput : ℝ≥0∞) = _
  rw [card_matchingOutputs, card_hashOutput, hashOutputBits_eq, Nat.pow_add,
    Nat.cast_mul, div_eq_mul_inv]
  have hzero : ((2 ^ digestBits : Nat) : ℝ≥0∞) ≠ 0 := by positivity
  have htop : ((2 ^ digestBits : Nat) : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.mul_inv (Or.inl hzero) (Or.inl htop)]
  calc
    ((2 ^ digestBits : Nat) : ℝ≥0∞) *
        (((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ *
          ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹) =
      (((2 ^ digestBits : Nat) : ℝ≥0∞) *
        ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹) *
        ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by ac_rfl
    _ = ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.mul_inv_cancel hzero htop, one_mul]

open OracleSpec

/-- Each fresh query may select its own target digest without adding an index-set loss. The outputs
are `HashOutput`s, not `HashSpec.Range input`: a witness read off another input's cache entry then
checks without the kernel comparing the two inputs. -/
def AdaptiveFreshDigestCollisionWith (initialCache finalCache : QueryCache HashSpec)
    (targetInput : HashInput → HashInput) : Prop :=
  ∃ (input : HashInput) (output targetOutput : HashOutput),
    finalCache input = some output ∧ initialCache input = none ∧
      initialCache (targetInput input) = some targetOutput ∧
      Concrete.CacheView.digestAt finalCache input =
        Concrete.CacheView.digestAt finalCache (targetInput input)

end XmssSecurity.Rom
end

end

-- XmssSecurity/Proof/HashInputLemmas.lean
section

@[expose] public section

/-!
# Hash inputs determine their domain and payload

The byte layout of a tweakable hash input is injective: equal inputs under one parameter have the
same domain (`domain_eq_of_tweakableHashInput_eq`, through the address fields `hashDomainFields` and
the domain suffix) and the same payload (`payload_eq_of_tweakableHashInput_eq`), and the encoding,
leaf and node payloads are injective. The `CacheView` input builders inherit this:
`encodingInput_eq_iff` separates encoding inputs by leaf index, message and randomness.
-/

open OracleSpec

namespace XmssSecurity

def hashDomainTag : HashDomain → Nat
  | .chain .. => 1
  | .leaf .. => 2
  | .merkle .. => 3
  | .encoding .. => 12
  | .topChain .. => 1
  | .topLeaf .. => 2
  | .topMerkle .. => 3
  | .topEncoding .. => 12

/-- The step, `hi` and `lo` fields of a domain, as naturals. -/
def hashDomainNats : HashDomain → Nat × Nat × Nat
  | .chain leafIndex _ step => (step, 0, leafIndex)
  | .leaf leafIndex => (0, 0, leafIndex)
  | .merkle level node => (0, level.val + 1, node)
  | .encoding leafIndex => (0, 0, leafIndex)
  | .topChain key _ step => (step, topFlag, key)
  | .topLeaf key => (0, topFlag, key)
  | .topMerkle level node => (0, topFlag + level.val + 1, node)
  | .topEncoding key => (0, topFlag, key)

@[simp]
theorem length_bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    (bytesLE byteCount value).length = byteCount := by
  simp [bytesLE]

@[simp]
theorem length_bytesLE_digest (value : Digest) : (bytesLE 16 value).length = 16 :=
  length_bytesLE 16 value

@[simp]
theorem length_bytesLE_publicParameter (value : PublicParameter) :
    (bytesLE 16 value).length = 16 :=
  length_bytesLE 16 value


theorem bytesLE_injective (byteCount : Nat) : Function.Injective (bytesLE byteCount) := by
  intro left right heq
  have hbytes :
      (fun index : Fin byteCount => UInt8.ofBitVec (left.extractLsb' (8 * index.val) 8)) =
        (fun index : Fin byteCount => UInt8.ofBitVec (right.extractLsb' (8 * index.val) 8)) :=
    List.ofFn_injective heq
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  let byte : Fin byteCount := ⟨bit / 8, by omega⟩
  have hbyte := congrFun hbytes byte
  have hbyteBits := congrArg UInt8.toBitVec hbyte
  have hlocal := congrArg (fun value => value.getLsbD (bit % 8)) hbyteBits
  have hmod : bit % 8 < 8 := Nat.mod_lt bit (by omega)
  have hposition : 8 * (bit / 8) + bit % 8 = bit := by
    omega
  simpa [byte, BitVec.getLsbD_extractLsb', hmod, hposition] using hlocal

@[simp]
theorem length_fieldBytes (fields : TweakFields) : (fieldBytes fields).length = 16 := by
  simp [fieldBytes]

/-- A concatenation determines its two halves. -/
theorem bitVec_append_inj {n m : Nat} {a a' : BitVec n} {b b' : BitVec m}
    (h : a ++ b = a' ++ b') : a = a' ∧ b = b' := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun v : BitVec (n + m) => v.getLsbD (m + i)) h
    simpa [BitVec.getLsbD_append] using this
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun v : BitVec (n + m) => v.getLsbD i) h
    simpa [BitVec.getLsbD_append, hi] using this

theorem fieldBytes_injective' {t1 t2 : TweakFields} (h : fieldBytes t1 = fieldBytes t2) :
    t1 = t2 := by
  obtain ⟨tag1, step1, hi1, lo1⟩ := t1
  obtain ⟨tag2, step2, hi2, lo2⟩ := t2
  simp only [fieldBytes] at h
  obtain ⟨h, _⟩ := List.append_inj' h (by simp [length_bytesLE])
  obtain ⟨h, htag⟩ := List.append_inj' h (by simp [length_bytesLE])
  obtain ⟨hlo, hhi⟩ := List.append_inj' h (by simp [length_bytesLE])
  have hb : (step1 ++ tag1 : BitVec 8) = step2 ++ tag2 := bytesLE_injective 1 htag
  obtain ⟨hstep, htag⟩ := bitVec_append_inj hb
  simp only [bytesLE_injective 4 hlo, bytesLE_injective 3 hhi, hstep, htag]

theorem fieldBytes_injective : Function.Injective fieldBytes :=
  fun _ _ h => fieldBytes_injective' h

@[simp]
theorem hashDomainFields_tag (domain : HashDomain) :
    (hashDomainFields domain).tag = BitVec.ofNat 5 (hashDomainTag domain) := by
  cases domain <;> rfl

private theorem ofNat_eq_of_lt {w left right : Nat}
    (hleft : left < 2 ^ w) (hright : right < 2 ^ w)
    (heq : BitVec.ofNat w left = BitVec.ofNat w right) : left = right := by
  have := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hleft,
    Nat.mod_eq_of_lt hright] at this

private theorem hashDomainTag_lt (domain : HashDomain) : hashDomainTag domain < 2 ^ 5 := by
  cases domain <;> norm_num [hashDomainTag]

theorem hashDomainFields_eq (domain : HashDomain) :
    hashDomainFields domain = tweakFields (hashDomainTag domain) (hashDomainNats domain).1
      (hashDomainNats domain).2.1 (hashDomainNats domain).2.2 := by
  cases domain <;> rfl

private theorem hashDomainNats_lt (domain : HashDomain) :
    (hashDomainNats domain).1 < 2 ^ 3 ∧ (hashDomainNats domain).2.1 < 2 ^ 24 ∧
      (hashDomainNats domain).2.2 < 2 ^ 32 := by
  cases domain with
  | chain leafIndex _ step =>
      have := leafIndex.isLt; have := step.isLt
      simp only [lifetime, treeHeight, chainLength, winternitzBits] at *
      simp [hashDomainNats]; omega
  | leaf leafIndex => have := leafIndex.isLt; simp only [lifetime, treeHeight] at *; simp [hashDomainNats]; omega
  | merkle level node =>
      have := level.isLt; have := node.isLt
      simp only [lifetime, treeHeight] at *; simp [hashDomainNats]; omega
  | encoding leafIndex => have := leafIndex.isLt; simp only [lifetime, treeHeight] at *; simp [hashDomainNats]; omega
  | topChain key _ step =>
      have := key.isLt; have := step.isLt
      simp only [topLifetime, treeHeight, chainLength, winternitzBits] at *
      simp [hashDomainNats, topFlag]; omega
  | topLeaf key => have := key.isLt; simp only [topLifetime, treeHeight] at *; simp [hashDomainNats, topFlag]; omega
  | topMerkle level node =>
      have := level.isLt; have := node.isLt
      simp only [topLifetime, treeHeight] at *; simp [hashDomainNats, topFlag]; omega
  | topEncoding key => have := key.isLt; simp only [topLifetime, treeHeight] at *; simp [hashDomainNats, topFlag]; omega

/-- The top layer's domains. -/
def HashDomain.isTop : HashDomain → Bool
  | .topChain .. | .topLeaf .. | .topMerkle .. | .topEncoding .. => true
  | _ => false

private theorem hashDomainNats_hi_lt_iff (domain : HashDomain) :
    (hashDomainNats domain).2.1 < topFlag ↔ domain.isTop = false := by
  cases domain with
  | merkle level _ => have := level.isLt; simp only [treeHeight] at this; simp [hashDomainNats, HashDomain.isTop, topFlag]; omega
  | topMerkle level _ => simp [hashDomainNats, HashDomain.isTop, topFlag]; omega
  | _ => simp [hashDomainNats, HashDomain.isTop, topFlag]

/-- The address fixes a domain up to its chain index: domains with equal address fields have suffixes
of equal length, and are equal once their suffixes are. -/
theorem domain_eq_of_hashDomainFields_eq {left right : HashDomain}
    (heq : hashDomainFields left = hashDomainFields right) :
    (domainSuffix left).length = (domainSuffix right).length ∧
      (domainSuffix left = domainSuffix right → left = right) := by
  have htagBits := congrArg TweakFields.tag heq
  rw [hashDomainFields_tag, hashDomainFields_tag] at htagBits
  have htag := ofNat_eq_of_lt (hashDomainTag_lt left) (hashDomainTag_lt right) htagBits
  rw [hashDomainFields_eq, hashDomainFields_eq] at heq
  obtain ⟨hls, hlh, hll⟩ := hashDomainNats_lt left
  obtain ⟨hrs, hrh, hrl⟩ := hashDomainNats_lt right
  have hstep := ofNat_eq_of_lt hls hrs (congrArg TweakFields.step heq)
  have hhi := ofNat_eq_of_lt hlh hrh (congrArg TweakFields.hi heq)
  have hlo := ofNat_eq_of_lt hll hrl (congrArg TweakFields.lo heq)
  have chain_eq : ∀ left right : ChainIndex,
      bytesLE 16 (BitVec.ofNat 128 left.val) = bytesLE 16 (BitVec.ofNat 128 right.val) →
        left = right := by
    intro left right h
    have := congrArg BitVec.toNat (bytesLE_injective 16 h)
    have hl := left.isLt; have hr := right.isLt
    norm_num [numChains] at this hl hr
    exact Fin.ext (by omega)
  have hlayer := (hashDomainNats_hi_lt_iff left).symm.trans (hhi ▸ hashDomainNats_hi_lt_iff right)
  cases left <;> cases right <;> simp only [HashDomain.isTop] at hlayer <;> (try simp at hlayer) <;>
    simp only [hashDomainTag, hashDomainNats, topFlag] at htag hstep hhi hlo hll hrl hlh hrh <;>
    (try omega) <;>
    refine ⟨by simp [domainSuffix], fun hsuffix => ?_⟩ <;>
    simp only [domainSuffix] at hsuffix
  all_goals (try obtain rfl := chain_eq _ _ hsuffix)
  all_goals (congr 1 <;> apply Fin.ext <;> omega)

theorem domain_eq_of_tweakableHashInput_eq (parameter : PublicParameter)
    {leftDomain rightDomain : HashDomain} {leftMessage rightMessage : HashInput}
    (heq : tweakableHashInput parameter leftDomain leftMessage =
      tweakableHashInput parameter rightDomain rightMessage) :
    leftDomain = rightDomain := by
  have hfront :
      (bytesLE 16 parameter ++ tweakBytes leftDomain) ++ (leftMessage ++ domainSuffix leftDomain) =
        (bytesLE 16 parameter ++ tweakBytes rightDomain) ++
          (rightMessage ++ domainSuffix rightDomain) := by
    simpa [tweakableHashInput, List.append_assoc] using heq
  have hprefix := (List.append_inj hfront (by simp [tweakBytes])).1
  obtain ⟨hlength, hdomain⟩ := domain_eq_of_hashDomainFields_eq
    (fieldBytes_injective (List.append_right_injective (bytesLE 16 parameter) hprefix))
  unfold tweakableHashInput at heq
  exact hdomain (List.append_inj' heq hlength).2

theorem payload_eq_of_tweakableHashInput_eq (parameter : PublicParameter)
    (domain : HashDomain) {left right : HashInput}
    (heq : tweakableHashInput parameter domain left =
      tweakableHashInput parameter domain right) :
    left = right := by
  unfold tweakableHashInput at heq
  exact List.append_right_injective (bytesLE 16 parameter ++ tweakBytes domain)
    (List.append_left_injective (domainSuffix domain) heq)

namespace Concrete

theorem digestBytes_injective : Function.Injective digestBytes :=
  bytesLE_injective 16

theorem messageBytes_injective : Function.Injective messageBytes :=
  bytesLE_injective 32

theorem randomnessBytes_injective : Function.Injective randomnessBytes :=
  bytesLE_injective 16

private theorem flatMap_injective_of_eq_length {α β : Type}
    (encode : α → List β) (hinjective : Function.Injective encode)
    (encodedLength : Nat) (hlength : ∀ value, (encode value).length = encodedLength)
    {left right : List α} (hsameLength : left.length = right.length)
    (heq : left.flatMap encode = right.flatMap encode) : left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons => simp at hsameLength
  | cons head tail ih =>
      cases right with
      | nil => simp at hsameLength
      | cons rightHead rightTail =>
          simp only [List.flatMap_cons] at heq
          obtain ⟨hhead, htail⟩ := List.append_inj heq (by simp [hlength])
          congr
          · exact hinjective hhead
          · apply ih
            · simpa using Nat.succ.inj hsameLength
            · exact htail

theorem encodingPayload_injective :
    Function.Injective fun input : Message × Randomness => encodingPayload input.1 input.2 := by
  rintro ⟨leftMessage, leftRandomness⟩ ⟨rightMessage, rightRandomness⟩ heq
  have hpairs :
      messageBytes leftMessage ++ randomnessBytes leftRandomness =
        messageBytes rightMessage ++ randomnessBytes rightRandomness := heq
  obtain ⟨hmessage, hrandomness⟩ := List.append_inj hpairs
    ((length_bytesLE 32 leftMessage).trans (length_bytesLE 32 rightMessage).symm)
  exact Prod.ext (messageBytes_injective hmessage) (randomnessBytes_injective hrandomness)

theorem leafPayload_injective : Function.Injective leafPayload := by
  intro left right heq
  apply List.ofFn_injective
  exact flatMap_injective_of_eq_length digestBytes digestBytes_injective 16
    (fun value => length_bytesLE 16 value) (by simp) heq

theorem nodePayload_injective :
    Function.Injective fun input : Digest × Digest => nodePayload input.1 input.2 := by
  rintro ⟨leftFirst, leftSecond⟩ ⟨rightFirst, rightSecond⟩ heq
  obtain ⟨hfirst, hsecond⟩ := List.append_inj heq
    ((length_bytesLE 16 leftFirst).trans (length_bytesLE 16 rightFirst).symm)
  exact Prod.ext (digestBytes_injective hfirst) (digestBytes_injective hsecond)

namespace CacheView

theorem digestAt_eq_of_cache_eq_some {cache : QueryCache HashSpec} {input : HashInput}
    {output : HashOutput} (hcache : cache input = some output) :
    digestAt cache input = truncateHash output := by
  simp [digestAt, hcache]

theorem encodingInput_cached_of_decode_some
    (cache : QueryCache HashSpec) (parameter : PublicParameter) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (encodingHash cache parameter leafIndex (message, randomness)) = some encoding) :
    ∃ output, cache (encodingInput parameter leafIndex (message, randomness)) = some output := by
  cases hcache : cache (encodingInput parameter leafIndex (message, randomness)) with
  | some output => exact ⟨output, rfl⟩
  | none =>
      rw [encodingHash, digestAt, hcache, TargetSum.decodeDigest_zero_eq_none] at hdecode
      contradiction

@[simp]
theorem chainStep_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (chain : ChainIndex) (position : Nat) (value : Digest)
    (hposition : position < chainLength - 1) :
    chainStep cache parameter leafIndex chain position value =
      digestAt cache (chainInput parameter leafIndex chain ⟨position, hposition⟩ value) := by
  simp [chainStep, hposition]

@[simp]
theorem nodeHash_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (level : Nat) (left right : Digest)
    (hlevel : level < treeHeight) :
    nodeHash cache parameter leafIndex level left right =
      digestAt cache (nodeInput parameter leafIndex ⟨level, hlevel⟩ left right) := by
  simp [nodeHash, hlevel]

theorem encodingInput_injective (parameter : PublicParameter) (leafIndex : LeafIndex) :
    Function.Injective (encodingInput parameter leafIndex) := by
  intro left right heq
  apply Concrete.encodingPayload_injective
  exact payload_eq_of_tweakableHashInput_eq parameter (.encoding leafIndex) heq

/-- Serialized encoding inputs are separated by leaf index as well as by message and randomness. -/
theorem encodingInput_eq_iff (parameter : PublicParameter)
    (leftLeafIndex rightLeafIndex : LeafIndex) (left right : Message × Randomness) :
    encodingInput parameter leftLeafIndex left =
        encodingInput parameter rightLeafIndex right ↔
      leftLeafIndex = rightLeafIndex ∧ left = right := by
  constructor
  · intro heq
    have hdomain : HashDomain.encoding leftLeafIndex = .encoding rightLeafIndex :=
      domain_eq_of_tweakableHashInput_eq parameter heq
    have hleafIndex : leftLeafIndex = rightLeafIndex := HashDomain.encoding.inj hdomain
    subst rightLeafIndex
    exact ⟨rfl, encodingInput_injective parameter leftLeafIndex heq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem leafIndex_eq_of_encodingInput_eq (parameter : PublicParameter)
    {leftLeafIndex rightLeafIndex : LeafIndex} {left right : Message × Randomness}
    (heq : encodingInput parameter leftLeafIndex left =
      encodingInput parameter rightLeafIndex right) :
    leftLeafIndex = rightLeafIndex :=
  (encodingInput_eq_iff parameter leftLeafIndex rightLeafIndex left right).mp heq |>.1

theorem chainInput_injective (parameter : PublicParameter) (leafIndex : LeafIndex)
    (chain : ChainIndex) (position : ChainStep) :
    Function.Injective (chainInput parameter leafIndex chain position) := by
  intro left right heq
  apply Concrete.digestBytes_injective
  exact payload_eq_of_tweakableHashInput_eq parameter (.chain leafIndex chain position) heq

theorem leafInput_injective (parameter : PublicParameter) (leafIndex : LeafIndex) :
    Function.Injective (leafInput parameter leafIndex) := by
  intro left right heq
  apply Concrete.leafPayload_injective
  exact payload_eq_of_tweakableHashInput_eq parameter (.leaf leafIndex) heq

end CacheView

end Concrete

end XmssSecurity
end

end

-- XmssSecurity/Proof/ChainTargetInput.lean
section

@[expose] public section

/-!
# Chain inputs retargeted to key generation's chain values

`keygenChainTargetInput` maps a chain hash input at a leaf index, chain and step to the input at the
same position whose value is the honest one, walked from the chain's start through the cache
(`keygenChainTargetInput_chainInput`), and leaves every other input unchanged. It is the target map
of the suffix-collision orientation (`globalSuffixCollision_event_afterKeygen_orientation`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

noncomputable def keygenChainTargetInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (input : HashInput) : HashInput :=
  if h : ∃ address : LeafIndex × ChainIndex × ChainStep, ∃ value,
      input = Concrete.CacheView.chainInput secretKey.parameter address.1
        address.2.1 address.2.2 value then
    let address := h.choose
    Concrete.CacheView.chainInput secretKey.parameter address.1 address.2.1 address.2.2
      (Wots.walk
        (Concrete.CacheView.chainStep cache secretKey.parameter address.1 address.2.1)
        0 address.2.2.val (secretKey.chainStart address.1 address.2.1))
  else input

@[simp]
theorem keygenChainTargetInput_chainInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
      Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step
        (Wots.walk (Concrete.CacheView.chainStep cache secretKey.parameter leafIndex chain)
          0 step.val (secretKey.chainStart leafIndex chain)) := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨chosenValue, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      (hinput.trans rfl)
    simp only [HashDomain.chain.injEq] at hdomain
    rcases hdomain with ⟨hleafIndex, hchain, hstep⟩
    dsimp only
    rw [← hleafIndex, ← hchain, ← hstep]
  · rename_i h
    exfalso
    exact h ⟨(leafIndex, chain, step), value, rfl⟩

attribute [irreducible] keygenChainTargetInput

end XmssSecurity
end

end

-- XmssSecurity/Proof/EncodingTargetMap.lean
section

@[expose] public section

/-!
# The leaf index of an encoding input

`encodingInputLeafIndex?` returns the leaf index of an encoding input and `none` on every other
input. It reads back the leaf index of `Concrete.CacheView.encodingInput`
(`encodingInputLeafIndex?_encodingInput`), and a `some` comes from an encoding input at that index
(`exists_encodingInput_of_encodingInputLeafIndex?_eq_some`).
-/

open OracleSpec

namespace XmssSecurity

/-- Recover the leaf index tag from a well-formed serialized encoding input. Inputs outside the encoding domain return `none`. -/
noncomputable def encodingInputLeafIndex? (parameter : PublicParameter)
    (candidate : HashInput) : Option LeafIndex :=
  if h : ∃ leafIndex input,
      Concrete.CacheView.encodingInput parameter leafIndex input = candidate then
    some (Classical.choose h)
  else
    none

@[simp]
theorem encodingInputLeafIndex?_encodingInput (parameter : PublicParameter)
    (leafIndex : LeafIndex) (input : Message × Randomness) :
    encodingInputLeafIndex? parameter
      (Concrete.CacheView.encodingInput parameter leafIndex input) = some leafIndex := by
  unfold encodingInputLeafIndex?
  split <;> rename_i h
  · obtain ⟨chosenInput, hchosen⟩ := Classical.choose_spec h
    have hleafIndex : Classical.choose h = leafIndex :=
      Concrete.CacheView.leafIndex_eq_of_encodingInput_eq parameter hchosen
    rw [hleafIndex]
  · exfalso
    exact h ⟨leafIndex, input, rfl⟩

theorem exists_encodingInput_of_encodingInputLeafIndex?_eq_some
    (parameter : PublicParameter) (candidate : HashInput) (leafIndex : LeafIndex)
    (hleafIndex : encodingInputLeafIndex? parameter candidate = some leafIndex) :
    ∃ input : Message × Randomness,
      Concrete.CacheView.encodingInput parameter leafIndex input = candidate := by
  unfold encodingInputLeafIndex? at hleafIndex
  split at hleafIndex <;> rename_i h
  · obtain ⟨input, hinput⟩ := Classical.choose_spec h
    have heq : Classical.choose h = leafIndex := Option.some.inj hleafIndex
    rw [heq] at hinput
    exact ⟨input, hinput⟩
  · contradiction

end XmssSecurity
end

end

-- XmssSecurity/Proof/ExpectedAdaptiveFreshTarget.lean
section

@[expose] public section

/-!
# Fresh-target collisions in expectation

In the lazy random oracle, the probability that a fresh query at a relevant input lands on a target
digest fixed by its input is at most the expected number of relevant queries over `2^digestBits`
(`mixed_adaptive_truncated_output_fresh_relevant_hit_from_cache_le_expected`). An adaptive
fresh-target collision is therefore charged only to queries at inputs its target map moves
(`mixed_adaptiveFreshDigestCollisionWith_le_expected_moved`), also when a randomized prefix chooses
the cache and the map
(`mixed_adaptiveFreshDigestCollision_after_prefix_le_expectedMovedContinuation`, which
`CappedGlobalCollisionProbability` uses).
-/

open OracleComp ENNReal

namespace XmssSecurity.Rom

open OracleSpec

def IsRelevantHashQuery (relevant : HashInput → Prop) : OracleWorld.Domain → Prop
  | .inr input => relevant input
  | .inl _ => False

noncomputable instance (relevant : HashInput → Prop) :
    DecidablePred (IsRelevantHashQuery relevant) :=
  Classical.decPred _

/-- Only fresh hits at relevant hash inputs are charged, so unrelated hash domains consume no
collision budget. -/
theorem mixed_adaptive_truncated_output_fresh_relevant_hit_from_cache_le_expected
    {α : Type} (computation : OracleComp OracleWorld α)
    (relevant : HashInput → Prop) (target : HashInput → Digest)
    (cache : QueryCache HashSpec) :
    Pr{let result ← (simulateQ romImpl computation).run cache}[∃ input output,
        result.2 input = some output ∧ cache input = none ∧ relevant input ∧
          truncateHash output = target input] ≤
      expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
        computation cache / ((2 ^ digestBits : Nat) : ENNReal) := by
  classical
  let digestCard : ENNReal := ((2 ^ digestBits : Nat) : ENNReal)
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      refine le_of_eq_of_le (b := 0) ?_ zero_le
      rw [simulateQ_pure]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun result hresult hhit => ?_
      change result ∈ support (pure (value, cache) : ProbComp _) at hresult
      rw [support_pure, Set.mem_singleton_iff] at hresult
      subst result
      obtain ⟨input, output, hcache, hnone, _⟩ := hhit
      simp [hnone] at hcache
  | query_bind query next ih =>
      rcases query with uniformIndex | hashInput
      · change Fin (uniformIndex + 1) → OracleComp OracleWorld α at next
        have hrun :
            (simulateQ romImpl
              (liftM (OracleWorld.query (.inl uniformIndex)) >>= next)).run cache =
            ((unifSpec.query uniformIndex : ProbComp _) >>= fun sampled =>
              (simulateQ romImpl (next sampled)).run cache) := by
          simp [StateT.run_bind, romImpl, unifFwdImpl]
        have hcount :
            expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                (liftM (OracleWorld.query (.inl uniformIndex)) >>= next) cache =
              ∑' sampled, Pr{let x ← (unifSpec.query uniformIndex : ProbComp _)}[x = sampled] *
                expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (next sampled) cache := by
          rw [expectedSimulatedQueryCount_query_bind_tsum]
          simp only [IsRelevantHashQuery, ↓reduceIte, zero_add]
          change (∑' result, Pr{let x ← ((fun sampled => (sampled, cache)) <$>
                (unifSpec.query uniformIndex : ProbComp _))}[x = result] *
                expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (next result.1) result.2) = _
          rw [OracleComp.tsum_prEvent_map_mul]
        rw [hrun, OracleComp.prEvent_bind_eq_tsum, hcount, div_eq_mul_inv,
          ← ENNReal.tsum_mul_right]
        apply tsum_le_tsum
        intro sampled
        beta_reduce
        rw [mul_assoc]
        gcongr
        exact ih sampled cache
      · change HashOutput → OracleComp OracleWorld α at next
        by_cases hcached : ∃ output, cache hashInput = some output
        · obtain ⟨output, houtput⟩ := hcached
          have hquery :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)))).run cache =
              pure ((show OracleWorld.Range (.inr hashInput) from output), cache) := by
            rw [simulateQ_spec_query]
            change (randomOracle (spec := HashSpec) hashInput).run cache = pure (output, cache)
            rw [QueryImpl.withCaching_run_some _ houtput]
          have hrun :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)) >>= next)).run cache =
              (simulateQ romImpl (next output)).run cache := by
            rw [simulateQ_bind, StateT.run_bind, hquery, pure_bind]
          have hcount :
              expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache =
                (if relevant hashInput then 1 else 0) +
                  expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant) (next output) cache := by
            rw [expectedSimulatedQueryCount_query_bind_tsum]
            simp only [IsRelevantHashQuery]
            have hhandler :
                (romImpl (.inr hashInput)).run cache =
                  pure ((show OracleWorld.Range (.inr hashInput) from output), cache) := by
              change (randomOracle (spec := HashSpec) hashInput).run cache = _
              rw [QueryImpl.withCaching_run_some _ houtput]
            rw [hhandler, OracleComp.tsum_prEvent_pure_mul]
            convert rfl
            by_cases hrel : relevant hashInput <;> simp [hrel]
          rw [hrun, hcount]
          by_cases hrelevant : relevant hashInput
          · simp only [hrelevant, ite_true]
            exact (ih output cache).trans (by gcongr; exact le_add_left le_rfl)
          · simpa only [hrelevant, ite_false, zero_add] using ih output cache
        · push Not at hcached
          have hnone : cache hashInput = none := Option.eq_none_iff_forall_ne_some.mpr hcached
          have hquery :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)))).run cache =
              (($ᵗ HashOutput) >>= fun output =>
                pure (output, cache.cacheQuery hashInput output) : ProbComp _) := by
            rw [simulateQ_spec_query]
            change (randomOracle (spec := HashSpec) hashInput).run cache = _
            rw [QueryImpl.withCaching_run_none _ hnone]
            simp [uniformSampleImpl, map_eq_bind_pure_comp]
          have hrun :
              (simulateQ romImpl
                (liftM (OracleWorld.query (.inr hashInput)) >>= next)).run cache =
              (($ᵗ HashOutput) >>= fun output =>
                (simulateQ romImpl (next output)).run
                  (cache.cacheQuery hashInput output)) := by
            rw [simulateQ_bind, StateT.run_bind, hquery]
            simp [monad_norm]
          have hcount :
              expectedSimulatedQueryCount romImpl (IsRelevantHashQuery relevant)
                  (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache =
                (if relevant hashInput then 1 else 0) +
                  ∑' output, Pr{let x ← $ᵗ HashOutput}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) := by
            rw [expectedSimulatedQueryCount_query_bind_tsum]
            simp only [IsRelevantHashQuery]
            have hhandler : (romImpl (.inr hashInput)).run cache =
                (fun output : HashOutput =>
                  ((show OracleWorld.Range (.inr hashInput) from output),
                    cache.cacheQuery hashInput output)) <$>
                  ($ᵗ HashOutput) := by
              change (randomOracle (spec := HashSpec) hashInput).run cache = _
              rw [QueryImpl.withCaching_run_none _ hnone]
              simp [uniformSampleImpl]
            rw [hhandler, OracleComp.tsum_prEvent_map_mul]
            convert rfl
            by_cases hrel : relevant hashInput <;> simp [hrel]
          rw [hrun, OracleComp.prEvent_bind_eq_tsum]
          by_cases hrelevant : relevant hashInput
          · have hrest : ∀ output : HashOutput,
                truncateHash output ≠ target hashInput →
                Pr{let result ← ((simulateQ romImpl (next output)).run
                    (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] ≤
                  expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) / digestCard := by
              intro output hmiss
              calc
                Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] ≤
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧
                        (cache.cacheQuery hashInput output) input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] := by
                    apply prEvent_mono_of_support
                    intro result hresult
                    rintro ⟨input, candidateOutput, hfinal, hinitial,
                      hinputRelevant, htarget⟩
                    by_cases heq : input = hashInput
                    · subst input
                      have hle := xmssRom_cache_le (next output)
                        (cache.cacheQuery hashInput output) result hresult
                      have hcurrent := hle
                        (QueryCache.cacheQuery_self cache hashInput output)
                      rw [hcurrent] at hfinal
                      cases hfinal
                      exact (hmiss htarget).elim
                    · exact ⟨input, candidateOutput, hfinal, by
                        rw [QueryCache.cacheQuery_of_ne _ _ heq]
                        exact hinitial, hinputRelevant, htarget⟩
                _ ≤ _ := ih output (cache.cacheQuery hashInput output)
            calc
              ∑' output, Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] ≤
                ∑' output, ((if truncateHash output = target hashInput then
                    Pr{let x ← ($ᵗ HashOutput)}[x = output] else 0) +
                  Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                    (expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) / digestCard)) := by
                  apply tsum_le_tsum
                  intro output
                  by_cases heq : truncateHash output = target hashInput
                  · simp only [heq, ite_true]
                    calc
                      Pr{let x ← ($ᵗ HashOutput)}[x = output] * _ ≤
                          Pr{let x ← ($ᵗ HashOutput)}[x = output] * 1 :=
                        mul_le_mul' le_rfl (prEvent_le_one _)
                      _ = Pr{let x ← ($ᵗ HashOutput)}[x = output] := mul_one _
                      _ ≤ Pr{let x ← ($ᵗ HashOutput)}[x = output] + _ := le_add_right le_rfl
                  · simp only [heq, ite_false, zero_add]
                    exact mul_le_mul' le_rfl (hrest output heq)
              _ = (∑' output : HashOutput,
                    if truncateHash output = target hashInput then
                      Pr{let x ← ($ᵗ HashOutput)}[x = output] else 0) +
                  (∑' output, Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                rw [tsum_add]
                congr 1
                rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
                apply tsum_congr
                intro output
                rw [div_eq_mul_inv, mul_assoc]
              _ ≤ digestCard⁻¹ +
                  (∑' output, Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                gcongr
                rw [← OracleComp.prEvent_eq_tsum_ite]
                exact (uniform_truncate_probability (target hashInput)).le
              _ = (1 + ∑' output, Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                rw [ENNReal.add_div, one_div]

              _ = expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant)
                    (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache /
                  ((2 ^ digestBits : Nat) : ENNReal) := by
                rw [hcount, ite_eq_left hrelevant]
          · have hcontinue : ∀ output : HashOutput,
                Pr{let result ← ((simulateQ romImpl (next output)).run
                    (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] ≤
                  expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output) / digestCard := by
              intro output
              calc
                Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] ≤
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧
                        (cache.cacheQuery hashInput output) input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] := by
                    apply prEvent_mono_of_support
                    intro result _hresult
                    rintro ⟨input, candidateOutput, hfinal, hinitial,
                      hinputRelevant, htarget⟩
                    have hne : input ≠ hashInput := by
                      intro heq
                      subst input
                      exact hrelevant hinputRelevant
                    exact ⟨input, candidateOutput, hfinal, by
                      rw [QueryCache.cacheQuery_of_ne _ _ hne]
                      exact hinitial, hinputRelevant, htarget⟩
                _ ≤ _ := ih output (cache.cacheQuery hashInput output)
            calc
              ∑' output, Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                  Pr{let result ← ((simulateQ romImpl (next output)).run
                      (cache.cacheQuery hashInput output))}[∃ input candidateOutput,
                      result.2 input = some candidateOutput ∧ cache input = none ∧
                        relevant input ∧ truncateHash candidateOutput = target input] ≤
                ∑' output, Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                  (expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant) (next output)
                      (cache.cacheQuery hashInput output) / digestCard) := by
                    apply tsum_le_tsum
                    intro output
                    exact mul_le_mul' le_rfl (hcontinue output)
              _ = (∑' output, Pr{let x ← ($ᵗ HashOutput)}[x = output] *
                    expectedSimulatedQueryCount romImpl
                      (IsRelevantHashQuery relevant) (next output)
                        (cache.cacheQuery hashInput output)) / digestCard := by
                rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
                apply tsum_congr
                intro output
                rw [div_eq_mul_inv, mul_assoc]
              _ = expectedSimulatedQueryCount romImpl
                    (IsRelevantHashQuery relevant)
                    (liftM (OracleWorld.query (.inr hashInput)) >>= next) cache /
                  ((2 ^ digestBits : Nat) : ENNReal) := by
                rw [hcount, ite_eq_right hrelevant, zero_add]

/-- An adaptive fresh-target collision is charged only to source queries at inputs moved by the
target map. -/
theorem mixed_adaptiveFreshDigestCollisionWith_le_expected_moved
    {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (targetInput : HashInput → HashInput)
    (win : α × QueryCache HashSpec → Prop)
    (hwin : ∀ result ∈ support ((simulateQ romImpl computation).run cache),
      win result → AdaptiveFreshDigestCollisionWith cache result.2 targetInput) :
    Pr{let x ← (simulateQ romImpl computation).run cache}[win x] ≤
      expectedSimulatedQueryCount romImpl
          (IsRelevantHashQuery fun input => targetInput input ≠ input)
        computation cache / ((2 ^ digestBits : Nat) : ENNReal) := by
  let experiment := (simulateQ romImpl computation).run cache
  let target : HashInput → Digest := fun input =>
    Concrete.CacheView.digestAt cache (targetInput input)
  calc
    Pr{let x ← experiment}[win x] ≤
        Pr{let result ← experiment}[∃ input output,
          result.2 input = some output ∧ cache input = none ∧
            targetInput input ≠ input ∧ truncateHash output = target input] := by
      apply prEvent_mono_of_support
      intro result hresult hresultWin
      obtain ⟨input, output, targetOutput, houtput, hfresh, htarget, hcollision⟩ :=
        hwin result hresult hresultWin
      have hcacheLe := xmssRom_cache_le computation cache result hresult
      have htargetFinal := hcacheLe htarget
      have hmoved : targetInput input ≠ input := by
        intro heq
        have htargetSelf := htarget
        rw [heq] at htargetSelf
        rw [hfresh] at htargetSelf
        cases htargetSelf
      refine ⟨input, output, houtput, hfresh, hmoved, ?_⟩
      calc
        truncateHash output = Concrete.CacheView.digestAt result.2 input :=
          (Concrete.CacheView.digestAt_eq_of_cache_eq_some houtput).symm
        _ = Concrete.CacheView.digestAt result.2 (targetInput input) := hcollision
        _ = truncateHash targetOutput :=
          Concrete.CacheView.digestAt_eq_of_cache_eq_some htargetFinal
        _ = Concrete.CacheView.digestAt cache (targetInput input) :=
          (Concrete.CacheView.digestAt_eq_of_cache_eq_some htarget).symm
    _ ≤ _ := mixed_adaptive_truncated_output_fresh_relevant_hit_from_cache_le_expected
      computation (fun input => targetInput input ≠ input) target cache

/-- A randomized prefix may choose the initial cache and target map. The collision is charged
only to continuation queries at inputs moved by the chosen map. -/
theorem mixed_adaptiveFreshDigestCollision_after_prefix_le_expectedMovedContinuation
    {α β : Type}
    (head : OracleComp OracleWorld β)
    (continuation : β → OracleComp OracleWorld α)
    (initialCache : QueryCache HashSpec)
    (targetInput : β → QueryCache HashSpec → HashInput → HashInput)
    (win : α × QueryCache HashSpec → Prop)
    (hwin : ∀ prefixResult ∈ support ((simulateQ romImpl head).run initialCache),
      ∀ result ∈ support
        ((simulateQ romImpl (continuation prefixResult.1)).run prefixResult.2),
        win result → AdaptiveFreshDigestCollisionWith prefixResult.2 result.2
          (targetInput prefixResult.1 prefixResult.2)) :
    Pr{let x ← (simulateQ romImpl (head >>= continuation)).run initialCache}[win x] ≤
      (∑' prefixResult,
        Pr{let x ← (simulateQ romImpl head).run initialCache}[x = prefixResult] *
          expectedSimulatedQueryCount romImpl
            (IsRelevantHashQuery fun input =>
              targetInput prefixResult.1 prefixResult.2 input ≠ input)
            (continuation prefixResult.1) prefixResult.2) /
        ((2 ^ digestBits : Nat) : ENNReal) := by
  rw [simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
  calc
    ∑' prefixResult,
        Pr{let x ← (simulateQ romImpl head).run initialCache}[x = prefixResult] *
          Pr{let x ← ((simulateQ romImpl
            (continuation prefixResult.1)).run prefixResult.2)}[win x] ≤
      ∑' prefixResult,
        Pr{let x ← (simulateQ romImpl head).run initialCache}[x = prefixResult] *
          (expectedSimulatedQueryCount romImpl
            (IsRelevantHashQuery fun input =>
              targetInput prefixResult.1 prefixResult.2 input ≠ input)
            (continuation prefixResult.1) prefixResult.2 /
              ((2 ^ digestBits : Nat) : ENNReal)) := by
      apply tsum_le_tsum
      intro prefixResult
      beta_reduce
      by_cases hprefix : prefixResult ∈
          support ((simulateQ romImpl head).run initialCache)
      · gcongr
        exact mixed_adaptiveFreshDigestCollisionWith_le_expected_moved
          (continuation prefixResult.1) prefixResult.2
          (targetInput prefixResult.1 prefixResult.2) win
          (hwin prefixResult hprefix)
      · rw [(prEvent_eq_zero_of_not_mem_support _) hprefix, zero_mul, zero_mul]
    _ = _ := by
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro prefixResult
      rw [div_eq_mul_inv, mul_assoc]

end XmssSecurity.Rom
end

end

-- XmssSecurity/Proof/HashAddress.lean
section

@[expose] public section

/-!
# Hash addresses

`AtHashAddress parameter domain` holds of the inputs whose 32-byte prefix is the parameter and the
domain's tweak and which end with the domain's suffix. An input lies at one address at most
(`atHashAddress_unique`), a tweakable hash input at its own domain's, so one tweakable-hash call
makes one query at its address and none at any other.
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- Inputs of one concrete hash address: the 32-byte prefix `P || A`, ending with the domain's suffix. -/
def AtHashAddress (parameter : PublicParameter) (domain : HashDomain)
    (input : HashInput) : Prop :=
  input.take 32 = bytesLE 16 parameter ++ tweakBytes domain ∧ domainSuffix domain <:+ input

noncomputable instance (parameter : PublicParameter) (domain : HashDomain) :
    DecidablePred (AtHashAddress parameter domain) :=
  Classical.decPred _

private theorem suffix_eq_of_length_eq {left right input : HashInput}
    (hleft : left <:+ input) (hright : right <:+ input) (hlength : left.length = right.length) :
    left = right :=
  (List.suffix_of_suffix_length_le hleft hright hlength.le).eq_of_length hlength

theorem atHashAddress_unique
    (parameter : PublicParameter) (left right : HashDomain)
    (input : HashInput)
    (hleft : AtHashAddress parameter left input)
    (hright : AtHashAddress parameter right input) :
    left = right := by
  have htweaks : tweakBytes left = tweakBytes right :=
    List.append_right_injective (bytesLE 16 parameter)
      (hleft.1.symm.trans hright.1)
  obtain ⟨hlength, hdomain⟩ := domain_eq_of_hashDomainFields_eq (fieldBytes_injective htweaks)
  exact hdomain (suffix_eq_of_length_eq hleft.2 hright.2 hlength)

@[simp]
theorem atHashAddress_tweakableHashInput_iff (parameter : PublicParameter)
    (targetDomain calledDomain : HashDomain) (payload : HashInput) :
    AtHashAddress parameter targetDomain
      (tweakableHashInput parameter calledDomain payload) ↔
      calledDomain = targetDomain := by
  have hcalled : AtHashAddress parameter calledDomain
      (tweakableHashInput parameter calledDomain payload) := by
    have hprefix : (bytesLE 16 parameter ++ tweakBytes calledDomain).length = 32 := by
      simp [tweakBytes]
    refine ⟨?_, List.suffix_append _ _⟩
    rw [tweakableHashInput, List.append_assoc, List.append_assoc,
      ← List.append_assoc (bytesLE 16 parameter),
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact ⟨fun htarget => atHashAddress_unique parameter _ _ _ hcalled htarget,
    fun h => h ▸ hcalled⟩

/-- One tweakable-hash call makes exactly one query in its own address class. -/
theorem Concrete.tweakableHash_queryBound_atAddress
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter domain) 1 := by
  simp [Concrete.tweakableHash, Concrete.oracleHash]

/-- One tweakable-hash call makes no query in a distinct address class. -/
theorem Concrete.tweakableHash_queryBound_atOtherAddress
    (parameter : PublicParameter) (targetDomain calledDomain : HashDomain)
    (payload : HashInput) (hne : calledDomain ≠ targetDomain) :
    (Concrete.tweakableHash parameter calledDomain payload :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter targetDomain) 0 := by
  simp [Concrete.tweakableHash, Concrete.oracleHash, hne]

end XmssSecurity
end

end

-- XmssSecurity/Proof/ChainKey.lean
section

@[expose] public section

/-!
# One-time keys of either layer

Lane 1 presamples the hidden chain values of both layers in one table. A `ChainKey` is a bottom leaf
index or a top key; its chain steps differ only in their address.
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- A one-time key of either layer: a bottom leaf index or a top key. -/
abbrev ChainKey := LeafIndex ⊕ TopIndex

instance : LawfulBEq ChainKey where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp_all [BEq.beq, Sum.instBEq.beq]
  rfl {a} := by cases a <;> simp [BEq.beq, Sum.instBEq.beq]

/-- The address of a chain step of a key of either layer. -/
def ChainKey.chainDomain : ChainKey → ChainIndex → ChainStep → HashDomain
  | .inl leafIndex, chain, step => .chain leafIndex chain step
  | .inr key, chain, step => .topChain key chain step

/-- The address of a key's leaf. -/
def ChainKey.leafDomain : ChainKey → HashDomain
  | .inl leafIndex => .leaf leafIndex
  | .inr key => .topLeaf key

@[simp] theorem ChainKey.chainDomain_inl (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) : ChainKey.chainDomain (.inl leafIndex) chain step =
      .chain leafIndex chain step := rfl

@[simp] theorem ChainKey.chainDomain_inr (key : TopIndex) (chain : ChainIndex)
    (step : ChainStep) : ChainKey.chainDomain (.inr key) chain step =
      .topChain key chain step := rfl

theorem ChainKey.chainDomain_injective {leftKey rightKey : ChainKey}
    {leftChain rightChain : ChainIndex} {leftStep rightStep : ChainStep}
    (heq : leftKey.chainDomain leftChain leftStep = rightKey.chainDomain rightChain rightStep) :
    leftKey = rightKey ∧ leftChain = rightChain ∧ leftStep = rightStep := by
  cases leftKey <;> cases rightKey <;> simp_all [ChainKey.chainDomain]

/-- The chain starts of a key of either layer. -/
def SecretKey.keyChainStart (secretKey : SecretKey) : ChainKey → ChainIndex → Digest :=
  Sum.elim secretKey.chainStart secretKey.topChainStart

@[simp] theorem SecretKey.keyChainStart_inl (secretKey : SecretKey) (leafIndex : LeafIndex) :
    secretKey.keyChainStart (.inl leafIndex) = secretKey.chainStart leafIndex := rfl

@[simp] theorem SecretKey.keyChainStart_inr (secretKey : SecretKey) (key : TopIndex) :
    secretKey.keyChainStart (.inr key) = secretKey.topChainStart key := rfl

namespace Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One chain step of a key of either layer. -/
def keyChainHash (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) : m Digest :=
  tweakableHash parameter (key.chainDomain chain step) (bytesLE 16 value)

/-- A chain walk of a key of either layer, as `chainWalk`. -/
def keyChainWalk (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | position, steps + 1, value => do
      let previous ← keyChainWalk parameter key chain position steps value
      if hposition : position + steps < chainLength - 1 then
        keyChainHash parameter key chain ⟨position + steps, hposition⟩ previous
      else
        pure 0

theorem keyChainWalk_inl (parameter : PublicParameter) (leafIndex : LeafIndex)
    (chain : ChainIndex) (position steps : Nat) (value : Digest) :
    keyChainWalk (m := m) parameter (.inl leafIndex) chain position steps value =
      chainWalk parameter leafIndex chain position steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [keyChainWalk, chainWalk, ih]; rfl

theorem keyChainWalk_inr (parameter : PublicParameter) (key : TopIndex)
    (chain : ChainIndex) (position steps : Nat) (value : Digest) :
    keyChainWalk (m := m) parameter (.inr key) chain position steps value =
      topChainWalk parameter key chain position steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [keyChainWalk, topChainWalk, ih]; rfl

namespace CacheView

/-- The input of a chain step of a key of either layer. -/
def keyChainInput (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : ChainStep) (value : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (key.chainDomain chain position)
    (Concrete.digestBytes value)

theorem keyChainInput_eq_iff (parameter : PublicParameter)
    (leftKey rightKey : ChainKey) (leftChain rightChain : ChainIndex)
    (leftStep rightStep : ChainStep) (leftValue rightValue : Digest) :
    keyChainInput parameter leftKey leftChain leftStep leftValue =
        keyChainInput parameter rightKey rightChain rightStep rightValue ↔
      leftKey = rightKey ∧ leftChain = rightChain ∧ leftStep = rightStep ∧
        leftValue = rightValue := by
  constructor
  · intro heq
    obtain ⟨hkey, hchain, hstep⟩ :=
      ChainKey.chainDomain_injective (domain_eq_of_tweakableHashInput_eq parameter heq)
    subst hkey hchain hstep
    exact ⟨rfl, rfl, rfl, Concrete.digestBytes_injective
      (payload_eq_of_tweakableHashInput_eq parameter _ heq)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem keyChainInput_atHashAddress (parameter : PublicParameter) (key : ChainKey)
    (chain : ChainIndex) (step : ChainStep) (value : Digest) :
    AtHashAddress parameter (key.chainDomain chain step)
      (keyChainInput parameter key chain step value) :=
  (atHashAddress_tweakableHashInput_iff parameter _ _ _).mpr rfl

/-- A chain step of a key of either layer, read from a cache. -/
def keyChainStep (cache : QueryCache HashSpec) (parameter : PublicParameter) (key : ChainKey)
    (chain : ChainIndex) (position : Nat) (value : Digest) : Digest :=
  if hposition : position < chainLength - 1 then
    digestAt cache (keyChainInput parameter key chain ⟨position, hposition⟩ value)
  else
    0

@[simp] theorem keyChainStep_inl (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) :
    keyChainStep cache parameter (.inl leafIndex) = chainStep cache parameter leafIndex := rfl

@[simp] theorem keyChainStep_inr (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : TopIndex) :
    keyChainStep cache parameter (.inr key) = topChainStep cache parameter key := rfl

theorem keyChainStep_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : ChainKey) (chain : ChainIndex) (position : Nat) (value : Digest)
    (hposition : position < chainLength - 1) :
    keyChainStep cache parameter key chain position value =
      digestAt cache (keyChainInput parameter key chain ⟨position, hposition⟩ value) := by
  simp [keyChainStep, hposition]

/-- The leaf input of a key of either layer. -/
def keyLeafInput (parameter : PublicParameter) (key : ChainKey)
    (endpoints : ChainIndex → Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter key.leafDomain (Concrete.leafPayload endpoints)

theorem keyLeafInput_eq_iff (parameter : PublicParameter) (leftKey rightKey : ChainKey)
    (left right : ChainIndex → Digest) :
    keyLeafInput parameter leftKey left = keyLeafInput parameter rightKey right ↔
      leftKey = rightKey ∧ left = right := by
  constructor
  · intro heq
    have hdomain := domain_eq_of_tweakableHashInput_eq parameter heq
    have hkey : leftKey = rightKey := by
      cases leftKey <;> cases rightKey <;> simp_all [ChainKey.leafDomain]
    subst hkey
    exact ⟨rfl, Concrete.leafPayload_injective
      (payload_eq_of_tweakableHashInput_eq parameter _ heq)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end CacheView

namespace CacheReplay

/-- The public chain ends of a key of either layer, replayed from a cache. -/
def keyOneTimePublicKey (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (key : ChainKey) : ChainIndex → Digest :=
  fun chain => Wots.walk (CacheView.keyChainStep cache parameter key chain) 0
    (chainLength - 1) (start key chain)

end CacheReplay

end Concrete

end XmssSecurity
end

end

-- XmssSecurity/Proof/TreeCacheVocabulary.lean
section

@[expose] public section

/-!
# Vocabulary for coupling key-generation caches

Definitions the coupling of two key generations over different chain tables reads.
`MerkleHashInput` marks the inputs whose key-generation entries agree when the tree values do
(Merkle nodes of both layers and the top message digests, `HashDomain.Retained`), and no such input
is a leaf input (`merkleHashInput_ne_keyLeafInput`). `LeafCacheOutputsCorrespond`,
`LeafReplayOutputsCorrespond` and `ReplayEndpointsMatch` relate two caches' leaf entries, and
`keygenKeyLeafTargetInput` maps a leaf input to the honest leaf input at its address.
-/

open OracleComp OracleSpec

namespace XmssSecurity

def hashCacheLookup (cache : QueryCache HashSpec) (input : HashInput) :
    Option HashOutput :=
  cache input

/-- The domains whose key-generation entries agree between two key generations with the same tree
values: Merkle nodes of both layers and the top message digests. -/
def HashDomain.Retained : HashDomain → Prop
  | .merkle .. => True
  | .topMerkle .. => True
  | .topEncoding .. => True
  | _ => False

def MerkleHashInput
    (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ domain, domain.Retained ∧ AtHashAddress parameter domain input

theorem merkleHashInput_merkleInput (parameter : PublicParameter) (level : MerkleLevel)
    (node : MerkleNode) (left right : Digest) :
    MerkleHashInput parameter (Concrete.CacheView.merkleInput parameter level node left right) :=
  ⟨.merkle level node, trivial, (atHashAddress_tweakableHashInput_iff parameter _ _ _).2 rfl⟩

theorem merkleHashInput_topMerkleInput (parameter : PublicParameter) (level : MerkleLevel)
    (node : TopNode) (left right : Digest) :
    MerkleHashInput parameter
      (Concrete.CacheView.topMerkleInput parameter level node left right) :=
  ⟨.topMerkle level node, trivial, (atHashAddress_tweakableHashInput_iff parameter _ _ _).2 rfl⟩

theorem not_merkleHashInput_of_atHashAddress (parameter : PublicParameter) (domain : HashDomain)
    (input : HashInput) (haddress : AtHashAddress parameter domain input)
    (hdomain : ¬ domain.Retained) : ¬ MerkleHashInput parameter input := by
  rintro ⟨candidate, hretained, hcandidate⟩
  rw [atHashAddress_unique parameter _ _ input hcandidate haddress] at hretained
  exact hdomain hretained

def LeafCacheOutputsCorrespond
    (parameter : PublicParameter)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (left right : QueryCache HashSpec) : Prop :=
  ∀ key,
    hashCacheLookup left (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key)) =
    hashCacheLookup right (Concrete.CacheView.keyLeafInput parameter key (rightEndpoints key))

def LeafReplayOutputsCorrespond
    (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftCache rightCache : QueryCache HashSpec) : Prop :=
  ∀ key,
    hashCacheLookup leftCache (Concrete.CacheView.keyLeafInput parameter key
      (Concrete.CacheReplay.keyOneTimePublicKey leftCache parameter leftStart key)) =
    hashCacheLookup rightCache (Concrete.CacheView.keyLeafInput parameter key
      (Concrete.CacheReplay.keyOneTimePublicKey rightCache parameter rightStart key))

def ReplayEndpointsMatch
    (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest)
    (endpoints : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) : Prop :=
  ∀ key,
    endpoints key = Concrete.CacheReplay.keyOneTimePublicKey cache parameter start key

theorem merkleHashInput_ne_keyLeafInput
    (parameter : PublicParameter) (key : ChainKey)
    (endpoints : ChainIndex → Digest) (input : HashInput)
    (hinput : MerkleHashInput parameter input) :
    input ≠ Concrete.CacheView.keyLeafInput parameter key endpoints := by
  obtain ⟨domain, hretained, haddress⟩ := hinput
  intro heq
  subst input
  have hdomain := atHashAddress_unique parameter _ _ _ haddress
    ((atHashAddress_tweakableHashInput_iff parameter key.leafDomain key.leafDomain _).2 rfl)
  subst domain
  cases key <;> exact hretained

theorem LeafCacheOutputsCorrespond.cacheQuery_distinct
    (parameter : PublicParameter)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (left right : QueryCache HashSpec)
    (hrel : LeafCacheOutputsCorrespond parameter leftEndpoints rightEndpoints
      left right)
    (leftInput rightInput : HashInput) (output : HashOutput)
    (hleft : ∀ key, leftInput ≠ Concrete.CacheView.keyLeafInput parameter
      key (leftEndpoints key))
    (hright : ∀ key, rightInput ≠ Concrete.CacheView.keyLeafInput parameter
      key (rightEndpoints key)) :
    LeafCacheOutputsCorrespond parameter leftEndpoints rightEndpoints
      (left.cacheQuery leftInput output) (right.cacheQuery rightInput output) := by
  intro key
  unfold hashCacheLookup
  rw [QueryCache.cacheQuery_of_ne left output (hleft key).symm,
    QueryCache.cacheQuery_of_ne right output (hright key).symm]
  exact hrel key

theorem LeafCacheOutputsCorrespond.cacheQuery_pair
    (parameter : PublicParameter)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (left right : QueryCache HashSpec)
    (hrel : LeafCacheOutputsCorrespond parameter leftEndpoints rightEndpoints
      left right)
    (key : ChainKey) (output : HashOutput) :
    LeafCacheOutputsCorrespond parameter leftEndpoints rightEndpoints
      (left.cacheQuery
        (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key)) output)
      (right.cacheQuery
        (Concrete.CacheView.keyLeafInput parameter key (rightEndpoints key)) output) := by
  intro candidate
  unfold hashCacheLookup
  by_cases hkey : candidate = key
  · subst candidate
    simp only [QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne left output (by
        intro heq
        exact hkey ((Concrete.CacheView.keyLeafInput_eq_iff parameter candidate
          key (leftEndpoints candidate) (leftEndpoints key)).mp heq).1),
      QueryCache.cacheQuery_of_ne right output (by
        intro heq
        exact hkey ((Concrete.CacheView.keyLeafInput_eq_iff parameter candidate
          key (rightEndpoints candidate) (rightEndpoints key)).mp heq).1)]
    exact hrel candidate

/-- Map a leaf input of either layer to the honest leaf input key generation fixed at its address. -/
noncomputable def keygenKeyLeafTargetInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (input : HashInput) : HashInput :=
  if h : ∃ key endpoints,
      input = Concrete.CacheView.keyLeafInput secretKey.parameter key endpoints then
    Concrete.CacheView.keyLeafInput secretKey.parameter h.choose
      (Concrete.CacheReplay.keyOneTimePublicKey cache secretKey.parameter
        secretKey.keyChainStart h.choose)
  else input

@[simp]
theorem keygenKeyLeafTargetInput_keyLeafInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (key : ChainKey) (endpoints : ChainIndex → Digest) :
    keygenKeyLeafTargetInput secretKey cache
      (Concrete.CacheView.keyLeafInput secretKey.parameter key endpoints) =
      Concrete.CacheView.keyLeafInput secretKey.parameter key
        (Concrete.CacheReplay.keyOneTimePublicKey cache secretKey.parameter
          secretKey.keyChainStart key) := by
  unfold keygenKeyLeafTargetInput
  split
  · rename_i h
    obtain ⟨chosenEndpoints, hinput⟩ := h.choose_spec
    have hkey : h.choose = key :=
      ((Concrete.CacheView.keyLeafInput_eq_iff _ _ _ _ _).mp hinput.symm).1
    rw [hkey]
  · rename_i h
    exact (h ⟨key, endpoints, rfl⟩).elim

def chainEndpointDigit : Digit :=
  ⟨chainLength - 1, by decide⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/ValidDigests.lean
section

@[expose] public section

/-!
# Valid digests exist

`TargetSum.ValidDigest` holds the digests that decode to an encoding (`TargetSum.decodeDigest`), the
only ones the capped signer installs, and `TargetSum.validDigests` collects them. They are not empty
(`TargetSum.validDigests_card_pos`): `TargetSum.digestView` is onto and
`TargetSum.exampleValidEncoding` meets the target sum. `CappedEncodingMonitor` charges each pending
digest one over their number.
-/

open OracleComp ENNReal

namespace XmssSecurity

namespace TargetSum

def ValidDigest (digest : Digest) : Prop :=
  ∃ encoding, decodeDigest digest = some encoding

noncomputable instance : DecidablePred ValidDigest :=
  Classical.decPred _

noncomputable def validDigests : Finset Digest :=
  Finset.univ.filter ValidDigest

def exampleValidEncoding : Encoding := fun chain =>
  if chain.val < 35 then ⟨3, by decide⟩
  else if chain.val = 35 then ⟨1, by decide⟩
  else ⟨0, by decide⟩

theorem exampleValidEncoding_valid : Valid exampleValidEncoding := by
  unfold Valid sum
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [exampleValidEncoding, targetSum, numChains, chainLength,
    Finset.sum_range_succ]

theorem card_digest_eq_card_encodingView :
    Fintype.card Digest = Fintype.card EncodingView := by
  simp [EncodingView]
  norm_num [zeroBits, digestBits, chainLength, winternitzBits, numChains]

theorem digestView_surjective : Function.Surjective digestView :=
  ((Fintype.bijective_iff_injective_and_card digestView).2
    ⟨digestView_injective, card_digest_eq_card_encodingView⟩).2

theorem validDigests_nonempty : validDigests.Nonempty := by
  obtain ⟨digest, hdigest⟩ := digestView_surjective (exampleValidEncoding, 0)
  refine ⟨digest, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  refine ⟨exampleValidEncoding, decodeDigest_eq_some_iff.mpr ?_⟩
  exact ⟨hdigest, exampleValidEncoding_valid⟩

theorem validDigests_card_pos : 0 < validDigests.card :=
  Finset.card_pos.mpr validDigests_nonempty

end TargetSum

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedEncodingMonitor.lean
section

@[expose] public section

/-!
# The encoding monitor for the capped signer

The capped signer installs only digests that decode (`TargetSum.ValidDigest`), so this monitor
(`CappedEncodingMonitor.runObserved`) is the encoding monitor of `EncodingMonitor` restricted to
valid digests: it equals that monitor on `validActions` (`runObserved_eq_standard_validActions`) and
inherits its monotonicity in sublists (`runObserved_empty_eq_true_mono_sublist`). Its probability
bound is a potential argument: `State.pendingRisk` charges each pending digest one over the number
of valid digests. Under the bound `fuel · (Fintype.card Digest)⁻¹ + State.pendingRisk`, a uniform
query (`applyUniformQueryMonitor`) costs one unit of fuel and a uniform signing attempt
(`applyUniformSignAttemptMonitor`) none, its hit paid by the risk it removes
(`applyUniformQueryMonitor_true_probability_le`,
`applyUniformSignAttemptMonitor_true_probability_le`); the programmed and hash-output forms reduce
to these.
-/

open OracleComp ENNReal

namespace XmssSecurity.CappedEncodingMonitor

noncomputable def State.pendingRisk
    (state : EncodingMonitor.State) : ℝ≥0∞ :=
  (state.pendingCount : ℝ≥0∞) *
    (TargetSum.validDigests.card : ℝ≥0∞)⁻¹

theorem State.pendingRisk_empty :
    State.pendingRisk EncodingMonitor.State.empty = 0 := by
  unfold State.pendingRisk
  rw [EncodingMonitor.State.pendingCount_empty, Nat.cast_zero, zero_mul]

theorem State.pendingRisk_install_add
    (state : EncodingMonitor.State) (leafIndex : LeafIndex) (digest : Digest) :
    State.pendingRisk (state.install leafIndex digest) +
        (state.pending leafIndex).card *
          (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ =
      State.pendingRisk state := by
  unfold State.pendingRisk
  rw [← add_mul, ← Nat.cast_add,
    EncodingMonitor.State.pendingCount_install_add]

theorem State.pendingRisk_addPending_le
    (state : EncodingMonitor.State) (leafIndex : LeafIndex) (digest : Digest) :
    State.pendingRisk (state.addPending leafIndex digest) ≤
      State.pendingRisk state +
        (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ := by
  unfold State.pendingRisk
  calc
    ((state.addPending leafIndex digest).pendingCount : ℝ≥0∞) *
        (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ ≤
      ((state.pendingCount + 1 : Nat) : ℝ≥0∞) *
        (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast state.pendingCount_addPending_le leafIndex digest
    _ = (state.pendingCount : ℝ≥0∞) *
          (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ +
        (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ := by
          push_cast
          rw [add_mul, one_mul]

private theorem sum_uniformDigest_eq_one :
    ∑ digest : Digest, Pr{let x ← $ᵗ Digest}[x = digest] = 1 := by
  rw [← OracleComp.tsum_prEvent_eq_one ($ᵗ Digest), tsum_fintype]

theorem uniformDigest_if_eq_probability_le
    (target : Digest) (resume : Digest → ProbComp Bool) (ε : ℝ≥0∞)
    (hresume : ∀ digest, digest ≠ target →
      Pr{let x ← resume digest}[x = true] ≤ ε) :
    Pr{let x ← (do
      let digest ← $ᵗ Digest
      if digest = target then pure true else resume digest)}[x = true] ≤
      (Fintype.card Digest : ℝ≥0∞)⁻¹ + ε := by
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun digest : Digest => digest = target) _ (ε := ε) ?_).trans ?_
  · intro digest _hdigest hmiss
    simpa [hmiss] using hresume digest hmiss
  · rw [SampleableType.prEvent_uniformSample_eq_singleton]

theorem uniformDigest_valid_bonus_sum_eq :
    ∑ digest : Digest,
        Pr{let x ← $ᵗ Digest}[x = digest] *
          (if TargetSum.ValidDigest digest then
            (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ else 0) =
      (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  change (TargetSum.validDigests.card : ℝ≥0∞) *
      ((Fintype.card Digest : ℝ≥0∞)⁻¹ *
        (TargetSum.validDigests.card : ℝ≥0∞)⁻¹) = _
  calc
    _ = (Fintype.card Digest : ℝ≥0∞)⁻¹ *
        ((TargetSum.validDigests.card : ℝ≥0∞) *
          (TargetSum.validDigests.card : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = (Fintype.card Digest : ℝ≥0∞)⁻¹ * 1 := by
      rw [ENNReal.mul_inv_cancel]
      · exact_mod_cast Nat.ne_of_gt TargetSum.validDigests_card_pos
      · exact ENNReal.natCast_ne_top _
    _ = _ := mul_one _

theorem uniformDigest_mem_bonus_sum_eq (targets : Finset Digest) :
    ∑ digest : Digest,
        Pr{let x ← $ᵗ Digest}[x = digest] *
          (if digest ∈ targets then 1 else 0) =
      (targets.card : ℝ≥0∞) *
        (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp_rw [mul_ite, mul_one, mul_zero]
  have hfilter : Finset.univ.filter (fun digest : Digest => digest ∈ targets) =
      targets := by
    ext digest
    simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, hfilter]

theorem uniformDigest_valid_scaled_bonus_sum_eq (scale : Nat) :
    ∑ digest : Digest,
        Pr{let x ← $ᵗ Digest}[x = digest] *
          (if TargetSum.ValidDigest digest then
            (scale : ℝ≥0∞) *
              (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ else 0) =
      (scale : ℝ≥0∞) *
        (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
  calc
    _ = (scale : ℝ≥0∞) *
        (∑ digest : Digest,
          Pr{let x ← $ᵗ Digest}[x = digest] *
            (if TargetSum.ValidDigest digest then
              (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro digest _hdigest
          by_cases hvalid : TargetSum.ValidDigest digest
          · simp only [hvalid, ↓reduceIte]
            ac_rfl
          · simp only [hvalid, ↓reduceIte, mul_zero]
    _ = _ := by rw [uniformDigest_valid_bonus_sum_eq]

theorem uniformDigest_sign_bonus_sum_le (targets : Finset Digest) :
    ∑ digest : Digest,
        Pr{let x ← $ᵗ Digest}[x = digest] *
          (if TargetSum.ValidDigest digest then
            if digest ∈ targets then 1 else 0
          else
            (targets.card : ℝ≥0∞) *
              (TargetSum.validDigests.card : ℝ≥0∞)⁻¹) ≤
      (targets.card : ℝ≥0∞) *
        (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ := by
  let removed := (targets.card : ℝ≥0∞) *
    (TargetSum.validDigests.card : ℝ≥0∞)⁻¹
  calc
    _ ≤ ∑ digest : Digest,
        Pr{let x ← $ᵗ Digest}[x = digest] *
          ((if digest ∈ targets then 1 else 0) +
            if TargetSum.ValidDigest digest then 0 else removed) := by
          apply Finset.sum_le_sum
          intro digest _hdigest
          apply mul_le_mul_right
          by_cases hvalid : TargetSum.ValidDigest digest
          · by_cases hmem : digest ∈ targets <;>
              simp only [hvalid, hmem, ↓reduceIte, add_zero, le_refl]
          · by_cases hmem : digest ∈ targets
            · simp only [hvalid, hmem, ↓reduceIte]
              exact le_add_left le_rfl
            · simp only [hvalid, hmem, ↓reduceIte, zero_add]
              exact le_rfl
    _ = (∑ digest : Digest,
          Pr{let x ← $ᵗ Digest}[x = digest] *
            (if digest ∈ targets then 1 else 0)) +
        ∑ digest : Digest,
          Pr{let x ← $ᵗ Digest}[x = digest] *
            (if TargetSum.ValidDigest digest then 0 else removed) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib]
    _ = (∑ digest : Digest,
          Pr{let x ← $ᵗ Digest}[x = digest] *
            (if TargetSum.ValidDigest digest then removed else 0)) +
        ∑ digest : Digest,
          Pr{let x ← $ᵗ Digest}[x = digest] *
            (if TargetSum.ValidDigest digest then 0 else removed) := by
              have hfirst :
                ∑ digest : Digest,
                    Pr{let x ← $ᵗ Digest}[x = digest] *
                      (if digest ∈ targets then 1 else 0) =
                  ∑ digest : Digest,
                    Pr{let x ← $ᵗ Digest}[x = digest] *
                      (if TargetSum.ValidDigest digest then removed else 0) := by
                calc
                  _ = (targets.card : ℝ≥0∞) *
                        (Fintype.card Digest : ℝ≥0∞)⁻¹ :=
                    uniformDigest_mem_bonus_sum_eq targets
                  _ = _ := by
                    dsimp only [removed]
                    exact (uniformDigest_valid_scaled_bonus_sum_eq targets.card).symm
              rw [hfirst]
    _ = ∑ digest : Digest,
        Pr{let x ← $ᵗ Digest}[x = digest] * removed := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro digest _hdigest
          by_cases hvalid : TargetSum.ValidDigest digest <;>
            simp only [hvalid, ↓reduceIte, mul_zero, add_zero, zero_add]
    _ = removed := by
          rw [← Finset.sum_mul]
          have hmass : ∑ digest : Digest, Pr{let x ← $ᵗ Digest}[x = digest] = 1 :=
            sum_uniformDigest_eq_one
          rw [hmass, one_mul]

noncomputable def applyUniformSignAttemptMonitor
    (leafIndex : LeafIndex)
    (resume : Digest → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) : ProbComp Bool := do
  let digest ← $ᵗ Digest
  if TargetSum.ValidDigest digest then
    match state.signed leafIndex with
    | some _ => pure false
    | none =>
        if digest ∈ state.pending leafIndex then pure true
        else resume digest (state.install leafIndex digest)
  else resume digest state

theorem applyUniformSignAttemptMonitor_true_probability_le
    (leafIndex : LeafIndex)
    (resume : Digest → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) (fuel : Nat)
    (hresume : ∀ digest nextState,
      Pr{let x ← resume digest nextState}[x = true] ≤
        (fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
          State.pendingRisk nextState) :
    Pr{let x ← applyUniformSignAttemptMonitor leafIndex resume state}[x = true] ≤
      (fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
        State.pendingRisk state := by
  cases hsigned : state.signed leafIndex with
  | some target =>
      unfold applyUniformSignAttemptMonitor
      rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
      calc
        _ ≤ ∑ digest : Digest,
            Pr{let x ← $ᵗ Digest}[x = digest] *
              ((fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
                State.pendingRisk state) := by
                  apply Finset.sum_le_sum
                  intro digest _hdigest
                  apply mul_le_mul_right
                  by_cases hvalid : TargetSum.ValidDigest digest
                  · simp [hvalid, hsigned]
                  · simpa [hvalid] using hresume digest state
        _ = _ := by
              rw [← Finset.sum_mul]
              have hmass : ∑ digest : Digest, Pr{let x ← $ᵗ Digest}[x = digest] = 1 :=
                sum_uniformDigest_eq_one
              rw [hmass, one_mul]
  | none =>
      let base := (fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹
      let remaining := State.pendingRisk (state.install leafIndex 0)
      let removed := ((state.pending leafIndex).card : ℝ≥0∞) *
        (TargetSum.validDigests.card : ℝ≥0∞)⁻¹
      have hrisk : remaining + removed = State.pendingRisk state :=
        State.pendingRisk_install_add state leafIndex 0
      unfold applyUniformSignAttemptMonitor
      rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
      calc
        _ ≤ ∑ digest : Digest,
            Pr{let x ← $ᵗ Digest}[x = digest] *
              (base + remaining +
                if TargetSum.ValidDigest digest then
                  if digest ∈ state.pending leafIndex then 1 else 0
                else removed) := by
                  apply Finset.sum_le_sum
                  intro digest _hdigest
                  apply mul_le_mul_right
                  by_cases hvalid : TargetSum.ValidDigest digest
                  · simp only [hvalid, ↓reduceIte, hsigned]
                    by_cases hmem : digest ∈ state.pending leafIndex
                    · simp [hmem]
                    · simp only [hmem, ↓reduceIte, add_zero]
                      have hriskEq :
                          State.pendingRisk (state.install leafIndex digest) = remaining := by
                        unfold remaining State.pendingRisk
                        rw [EncodingMonitor.State.pendingCount_install_eq state leafIndex digest 0]
                      simpa [base, hriskEq] using
                        hresume digest (state.install leafIndex digest)
                  · simp only [hvalid, ↓reduceIte]
                    calc
                      Pr{let x ← resume digest state}[x = true] ≤
                          base + State.pendingRisk state := by
                            simpa [base] using hresume digest state
                      _ = base + remaining + removed := by rw [← hrisk]; ac_rfl
        _ = (base + remaining) +
            ∑ digest : Digest,
              Pr{let x ← $ᵗ Digest}[x = digest] *
                (if TargetSum.ValidDigest digest then
                  if digest ∈ state.pending leafIndex then 1 else 0
                else removed) := by
                  rw [show (∑ digest : Digest,
                      Pr{let x ← $ᵗ Digest}[x = digest] *
                        (base + remaining +
                          (if TargetSum.ValidDigest digest then
                            if digest ∈ state.pending leafIndex then 1 else 0
                          else removed))) =
                      (∑ digest : Digest,
                        Pr{let x ← $ᵗ Digest}[x = digest] * (base + remaining)) +
                      ∑ digest : Digest,
                        Pr{let x ← $ᵗ Digest}[x = digest] *
                          (if TargetSum.ValidDigest digest then
                            if digest ∈ state.pending leafIndex then 1 else 0
                          else removed) by
                            rw [← Finset.sum_add_distrib]
                            apply Finset.sum_congr rfl
                            intro digest _hdigest
                            rw [mul_add]]
                  rw [← Finset.sum_mul]
                  have hmass : ∑ digest : Digest, Pr{let x ← $ᵗ Digest}[x = digest] = 1 :=
                    sum_uniformDigest_eq_one
                  rw [hmass, one_mul]
        _ ≤ (base + remaining) + removed := by
              gcongr
              exact uniformDigest_sign_bonus_sum_le (state.pending leafIndex)
        _ = base + State.pendingRisk state := by rw [← hrisk]; ac_rfl

noncomputable def applyUniformQueryMonitor
    (leafIndex : LeafIndex)
    (resume : Digest → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) : ProbComp Bool := do
  let digest ← $ᵗ Digest
  match state.signed leafIndex with
  | some target =>
      if digest = target then pure true else resume digest state
  | none =>
      if TargetSum.ValidDigest digest then
        resume digest (state.addPending leafIndex digest)
      else resume digest state

theorem applyUniformQueryMonitor_true_probability_le
    (leafIndex : LeafIndex)
    (resume : Digest → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) (fuel : Nat)
    (hresume : ∀ digest nextState,
      Pr{let x ← resume digest nextState}[x = true] ≤
        (fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
          State.pendingRisk nextState) :
    Pr{let x ← applyUniformQueryMonitor leafIndex resume state}[x = true] ≤
      (fuel.succ : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
        State.pendingRisk state := by
  cases hsigned : state.signed leafIndex with
  | some target =>
      unfold applyUniformQueryMonitor
      rw [hsigned]
      refine (uniformDigest_if_eq_probability_le target
        (fun digest => resume digest state)
        ((fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
          State.pendingRisk state) ?_).trans_eq ?_
      · intro digest _hne
        exact hresume digest state
      · rw [Nat.cast_succ, add_mul, one_mul]
        ac_rfl
  | none =>
      unfold applyUniformQueryMonitor
      rw [hsigned, OracleComp.prEvent_bind_eq_tsum, tsum_fintype]
      calc
        ∑ digest : Digest,
            Pr{let x ← $ᵗ Digest}[x = digest] *
              Pr{let x ← (if TargetSum.ValidDigest digest then
                  resume digest (state.addPending leafIndex digest)
                else resume digest state)}[x = true] ≤
          ∑ digest : Digest,
            Pr{let x ← $ᵗ Digest}[x = digest] *
              ((fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
                State.pendingRisk state +
                if TargetSum.ValidDigest digest then
                  (TargetSum.validDigests.card : ℝ≥0∞)⁻¹ else 0) := by
                    apply Finset.sum_le_sum
                    intro digest _hdigest
                    apply mul_le_mul_right
                    by_cases hvalid : TargetSum.ValidDigest digest
                    · simp only [hvalid, ↓reduceIte]
                      calc
                        Pr{let x ← resume digest (state.addPending leafIndex digest)}[x = true] ≤
                          (fuel : ℝ≥0∞) *
                              (Fintype.card Digest : ℝ≥0∞)⁻¹ +
                            State.pendingRisk (state.addPending leafIndex digest) :=
                              hresume digest (state.addPending leafIndex digest)
                        _ ≤ (fuel : ℝ≥0∞) *
                              (Fintype.card Digest : ℝ≥0∞)⁻¹ +
                            (State.pendingRisk state +
                              (TargetSum.validDigests.card : ℝ≥0∞)⁻¹) := by
                                gcongr
                                exact State.pendingRisk_addPending_le state leafIndex digest
                        _ = _ := by ac_rfl
                    · simpa only [hvalid, ↓reduceIte, add_zero] using
                        hresume digest state
        _ = ((fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
              State.pendingRisk state) +
            (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.sum_mul, ← Finset.sum_mul]
              have hmass : ∑ digest : Digest, Pr{let x ← $ᵗ Digest}[x = digest] = 1 :=
                sum_uniformDigest_eq_one
              rw [hmass, one_mul, uniformDigest_valid_bonus_sum_eq, one_mul]
        _ = (fuel.succ : ℝ≥0∞) *
              (Fintype.card Digest : ℝ≥0∞)⁻¹ +
            State.pendingRisk state := by
              rw [Nat.cast_succ, add_mul, one_mul]
              ac_rfl

noncomputable def applyProgrammedQueryMonitor
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) : ProbComp Bool :=
  applyUniformQueryMonitor leafIndex
    (fun digest nextState =>
      Rom.sampleHashOutputWithDigest digest >>= fun output =>
        resume output nextState)
    state

theorem applyProgrammedQueryMonitor_true_probability_le
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) (fuel : Nat)
    (hresume : ∀ output nextState,
      Pr{let x ← resume output nextState}[x = true] ≤
        (fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
          State.pendingRisk nextState) :
    Pr{let x ← applyProgrammedQueryMonitor leafIndex resume state}[x = true] ≤
      (fuel.succ : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
        State.pendingRisk state := by
  apply applyUniformQueryMonitor_true_probability_le
  intro digest nextState
  exact prEvent_bind_le_of_forall_le _ _ _ fun output => hresume output nextState

noncomputable def applyProgrammedSignAttemptMonitor
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) : ProbComp Bool :=
  applyUniformSignAttemptMonitor leafIndex
    (fun digest nextState =>
      Rom.sampleHashOutputWithDigest digest >>= fun output =>
        resume output nextState)
    state

theorem applyProgrammedSignAttemptMonitor_true_probability_le
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) (fuel : Nat)
    (hresume : ∀ output nextState,
      Pr{let x ← resume output nextState}[x = true] ≤
        (fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
          State.pendingRisk nextState) :
    Pr{let x ← applyProgrammedSignAttemptMonitor leafIndex resume state}[x = true] ≤
      (fuel : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
        State.pendingRisk state := by
  apply applyUniformSignAttemptMonitor_true_probability_le
  intro digest nextState
  exact prEvent_bind_le_of_forall_le _ _ _ fun output => hresume output nextState

noncomputable def applyHashOutputQueryMonitor
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) : ProbComp Bool := do
  let output ← uniformHashOutput
  let digest := truncateHash output
  match state.signed leafIndex with
  | some target =>
      if digest = target then pure true else resume output state
  | none =>
      if TargetSum.ValidDigest digest then
        resume output (state.addPending leafIndex digest)
      else resume output state

noncomputable def applyHashOutputSignAttemptMonitor
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) : ProbComp Bool := do
  let output ← uniformHashOutput
  let digest := truncateHash output
  if TargetSum.ValidDigest digest then
    match state.signed leafIndex with
    | some _ => pure false
    | none =>
        if digest ∈ state.pending leafIndex then pure true
        else resume output (state.install leafIndex digest)
  else resume output state

theorem applyProgrammedQueryMonitor_evalDist_eq
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) :
    (applyProgrammedQueryMonitor leafIndex resume state) =ᵈ
      (applyHashOutputQueryMonitor leafIndex resume state) := by
  let continuation := fun result : Digest × HashOutput =>
    match state.signed leafIndex with
    | some target =>
        if result.1 = target then pure true else resume result.2 state
    | none =>
        if TargetSum.ValidDigest result.1 then
          resume result.2 (state.addPending leafIndex result.1)
        else resume result.2 state
  calc
    _ =ᵈ ($ᵗ Digest >>= fun digest =>
          Rom.sampleHashOutputWithDigest digest >>= fun output =>
            continuation (digest, output)) := by
      unfold applyProgrammedQueryMonitor applyUniformQueryMonitor continuation
      apply EvalDistEq.bind_right
      intro digest
      cases hsigned : state.signed leafIndex with
      | none =>
          by_cases hvalid : TargetSum.ValidDigest digest <;>
            simp only [hvalid, ↓reduceIte, EvalDistEq.refl]
      | some target =>
          by_cases heq : digest = target
          · simp only [heq, ↓reduceIte]
            symm
            exact OracleComp.EvalDistEq.bind_const _ _
          · simp only [heq, ↓reduceIte, EvalDistEq.refl]
    _ =ᵈ (Rom.sampledHashOutputWithDigest >>= continuation) := .of_eq rfl
    _ =ᵈ ($ᵗ HashOutput >>= fun output =>
          continuation (truncateHash output, output)) :=
      Rom.evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind continuation
    _ = _ := rfl

theorem applyProgrammedSignAttemptMonitor_evalDist_eq
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) :
    (applyProgrammedSignAttemptMonitor leafIndex resume state) =ᵈ
      (applyHashOutputSignAttemptMonitor leafIndex resume state) := by
  let continuation := fun result : Digest × HashOutput =>
    if TargetSum.ValidDigest result.1 then
      match state.signed leafIndex with
      | some _ => pure false
      | none =>
          if result.1 ∈ state.pending leafIndex then pure true
          else resume result.2 (state.install leafIndex result.1)
    else resume result.2 state
  calc
    _ =ᵈ ($ᵗ Digest >>= fun digest =>
          Rom.sampleHashOutputWithDigest digest >>= fun output =>
            continuation (digest, output)) := by
      unfold applyProgrammedSignAttemptMonitor applyUniformSignAttemptMonitor continuation
      apply EvalDistEq.bind_right
      intro digest
      by_cases hvalid : TargetSum.ValidDigest digest
      · simp only [hvalid, ↓reduceIte]
        cases hsigned : state.signed leafIndex with
        | some target =>
            symm
            exact OracleComp.EvalDistEq.bind_const _ _
        | none =>
            by_cases hmem : digest ∈ state.pending leafIndex
            · simp only [hmem, ↓reduceIte]
              symm
              exact OracleComp.EvalDistEq.bind_const _ _
            · simp only [hmem, ↓reduceIte, EvalDistEq.refl]
      · simp only [hvalid, ↓reduceIte, EvalDistEq.refl]
    _ =ᵈ (Rom.sampledHashOutputWithDigest >>= continuation) := .of_eq rfl
    _ =ᵈ ($ᵗ HashOutput >>= fun output =>
          continuation (truncateHash output, output)) :=
      Rom.evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind continuation
    _ = _ := rfl

noncomputable def State.applyObserved
    (state : EncodingMonitor.State) : EncodingMonitor.ObservedAction →
      Option (EncodingMonitor.State × Bool)
  | .query leafIndex output =>
      let digest := truncateHash output
      match state.signed leafIndex with
      | some target => some (state, digest = target)
      | none =>
          if TargetSum.ValidDigest digest then
            some (state.addPending leafIndex digest, false)
          else some (state, false)
  | .sign leafIndex output =>
      let digest := truncateHash output
      if TargetSum.ValidDigest digest then
        match state.signed leafIndex with
        | some _ => none
        | none => some (state.install leafIndex digest, digest ∈ state.pending leafIndex)
      else some (state, false)

theorem applyHashOutputQueryMonitor_eq_observed
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) :
    applyHashOutputQueryMonitor leafIndex resume state =
      uniformHashOutput >>= fun output =>
        match State.applyObserved state (.query leafIndex output) with
        | none => pure false
        | some (nextState, hit) =>
            if hit then pure true else resume output nextState := by
  unfold applyHashOutputQueryMonitor State.applyObserved
  apply bind_congr
  intro output
  cases hsigned : state.signed leafIndex with
  | some target =>
      by_cases heq : truncateHash output = target <;>
        simp [hsigned, heq]
  | none =>
      by_cases hvalid : TargetSum.ValidDigest (truncateHash output) <;>
        simp [hsigned, hvalid]

theorem applyHashOutputSignAttemptMonitor_eq_observed
    (leafIndex : LeafIndex)
    (resume : HashOutput → EncodingMonitor.State → ProbComp Bool)
    (state : EncodingMonitor.State) :
    applyHashOutputSignAttemptMonitor leafIndex resume state =
      uniformHashOutput >>= fun output =>
        match State.applyObserved state (.sign leafIndex output) with
        | none => pure false
        | some (nextState, hit) =>
            if hit then pure true else resume output nextState := by
  unfold applyHashOutputSignAttemptMonitor State.applyObserved
  apply bind_congr
  intro output
  by_cases hvalid : TargetSum.ValidDigest (truncateHash output)
  · cases hsigned : state.signed leafIndex with
    | some target => simp [hvalid, hsigned]
    | none =>
        by_cases hmem : truncateHash output ∈ state.pending leafIndex <;>
          simp [hvalid, hsigned, hmem]
  · simp [hvalid]

noncomputable def runObserved : EncodingMonitor.State →
    List EncodingMonitor.ObservedAction → Bool
  | _state, [] => false
  | state, action :: actions =>
      match State.applyObserved state action with
      | none => false
      | some (nextState, hit) => hit || runObserved nextState actions

def ActionValid : EncodingMonitor.ObservedAction → Prop
  | .query _ output => TargetSum.ValidDigest (truncateHash output)
  | .sign _ output => TargetSum.ValidDigest (truncateHash output)

noncomputable instance : DecidablePred ActionValid :=
  Classical.decPred _

noncomputable def validActions
    (actions : List EncodingMonitor.ObservedAction) :
    List EncodingMonitor.ObservedAction :=
  match actions with
  | [] => []
  | action :: tail =>
      if ActionValid action then action :: validActions tail
      else validActions tail

noncomputable def validObservedSignLeafIndices
    (actions : List EncodingMonitor.ObservedAction) : List LeafIndex :=
  EncodingMonitor.observedSignLeafIndices (validActions actions)

@[simp]
theorem validActions_append
    (left right : List EncodingMonitor.ObservedAction) :
    validActions (left ++ right) = validActions left ++ validActions right := by
  induction left with
  | nil => rfl
  | cons action left ih =>
      by_cases hvalid : ActionValid action <;>
        simp [validActions, hvalid, ih]

theorem validActions_append_two_valid
    (before middle after : List EncodingMonitor.ObservedAction)
    (first second : EncodingMonitor.ObservedAction)
    (hfirst : ActionValid first) (hsecond : ActionValid second) :
    validActions (before ++ [first] ++ middle ++ [second] ++ after) =
      validActions before ++ [first] ++ validActions middle ++ [second] ++
        validActions after := by
  simp [validActions, hfirst, hsecond]

@[simp]
theorem validObservedSignLeafIndices_append
    (left right : List EncodingMonitor.ObservedAction) :
    validObservedSignLeafIndices (left ++ right) =
      validObservedSignLeafIndices left ++ validObservedSignLeafIndices right := by
  simp [validObservedSignLeafIndices]

@[simp] theorem validObservedSignLeafIndices_singleton_query
    (leafIndex : LeafIndex) (output : HashOutput) :
    validObservedSignLeafIndices [.query leafIndex output] = [] := by
  by_cases hvalid : ActionValid (.query leafIndex output) <;>
    simp [validObservedSignLeafIndices, validActions, hvalid,
      EncodingMonitor.observedSignLeafIndices]

theorem validObservedSignLeafIndices_singleton_sign
    (leafIndex : LeafIndex) (output : HashOutput) :
    validObservedSignLeafIndices [.sign leafIndex output] =
      if ActionValid (.sign leafIndex output) then [leafIndex] else [] := by
  by_cases hvalid : ActionValid (.sign leafIndex output) <;>
    simp [validObservedSignLeafIndices, validActions, hvalid,
      EncodingMonitor.observedSignLeafIndices]

theorem validActions_sublist_of_sublist
    {left right : List EncodingMonitor.ObservedAction}
    (hsub : left.Sublist right) :
    (validActions left).Sublist (validActions right) := by
  induction hsub with
  | slnil => simp [validActions]
  | cons action hsub ih =>
      by_cases hvalid : ActionValid action
      · simpa [validActions, hvalid] using ih.cons action
      · simpa [validActions, hvalid] using ih
  | cons_cons action hsub ih =>
      by_cases hvalid : ActionValid action
      · simpa [validActions, hvalid] using ih.cons_cons action
      · simpa [validActions, hvalid] using ih

theorem validActions_sublist
    (actions : List EncodingMonitor.ObservedAction) :
    (validActions actions).Sublist actions := by
  induction actions with
  | nil => simp [validActions]
  | cons action actions ih =>
      by_cases hvalid : ActionValid action
      · simpa [validActions, hvalid] using ih.cons_cons action
      · simpa [validActions, hvalid] using ih.cons action

def State.Valid (state : EncodingMonitor.State) : Prop :=
  (∀ leafIndex digest, state.signed leafIndex = some digest →
    TargetSum.ValidDigest digest) ∧
  ∀ leafIndex digest, digest ∈ state.pending leafIndex → TargetSum.ValidDigest digest

theorem State.valid_empty : State.Valid EncodingMonitor.State.empty := by
  constructor <;> simp [EncodingMonitor.State.empty]

theorem State.Valid.addPending {state : EncodingMonitor.State}
    (hstate : State.Valid state) (leafIndex : LeafIndex) (digest : Digest)
    (hvalid : TargetSum.ValidDigest digest) :
    State.Valid (state.addPending leafIndex digest) := by
  constructor
  · exact hstate.1
  · intro candidate value hmem
    by_cases heq : candidate = leafIndex
    · subst candidate
      simp [EncodingMonitor.State.addPending] at hmem
      exact hmem.elim (fun hvalue => hvalue ▸ hvalid) (hstate.2 leafIndex value)
    · apply hstate.2 candidate value
      simpa [EncodingMonitor.State.addPending, heq] using hmem

theorem State.Valid.install {state : EncodingMonitor.State}
    (hstate : State.Valid state) (leafIndex : LeafIndex) (digest : Digest)
    (hvalid : TargetSum.ValidDigest digest) :
    State.Valid (state.install leafIndex digest) := by
  constructor
  · intro candidate value hsigned
    by_cases heq : candidate = leafIndex
    · subst candidate
      simp [EncodingMonitor.State.install] at hsigned
      subst value
      exact hvalid
    · exact hstate.1 candidate value (by
        simpa [EncodingMonitor.State.install, heq] using hsigned)
  · intro candidate value hmem
    by_cases heq : candidate = leafIndex
    · subst candidate
      simp [EncodingMonitor.State.install] at hmem
    · exact hstate.2 candidate value (by
        simpa [EncodingMonitor.State.install, heq] using hmem)

theorem State.applyObserved_eq_standard_of_valid
    (state : EncodingMonitor.State) (action : EncodingMonitor.ObservedAction)
    (hvalid : ActionValid action) :
    State.applyObserved state action =
      EncodingMonitor.State.applyObserved state action := by
  cases action with
  | query leafIndex output =>
      simp only [ActionValid] at hvalid
      simp [State.applyObserved, EncodingMonitor.State.applyObserved, hvalid]
      rfl
  | sign leafIndex output =>
      simp only [ActionValid] at hvalid
      simp [State.applyObserved, EncodingMonitor.State.applyObserved, hvalid]
      rfl

theorem State.applyObserved_eq_unchanged_of_invalid
    (state : EncodingMonitor.State) (action : EncodingMonitor.ObservedAction)
    (hstate : State.Valid state) (hinvalid : ¬ActionValid action) :
    State.applyObserved state action = some (state, false) := by
  cases action with
  | query leafIndex output =>
      simp only [ActionValid] at hinvalid
      cases hsigned : state.signed leafIndex with
      | none => simp [State.applyObserved, hsigned, hinvalid]
      | some target =>
          have htarget := hstate.1 leafIndex target hsigned
          have hne : truncateHash output ≠ target := by
            intro heq
            exact hinvalid (heq ▸ htarget)
          simp [State.applyObserved, hsigned, hne]
  | sign leafIndex output =>
      simp only [ActionValid] at hinvalid
      simp [State.applyObserved, hinvalid]

theorem State.Valid.applyObserved {state : EncodingMonitor.State}
    (hstate : State.Valid state) (action : EncodingMonitor.ObservedAction)
    (hvalid : ActionValid action)
    (nextState : EncodingMonitor.State) (hit : Bool)
    (happly : State.applyObserved state action = some (nextState, hit)) :
    State.Valid nextState := by
  cases action with
  | query leafIndex output =>
      simp only [ActionValid] at hvalid
      cases hsigned : state.signed leafIndex with
      | some target =>
          simp [State.applyObserved, hsigned] at happly
          rcases happly with ⟨rfl, rfl⟩
          exact hstate
      | none =>
          simp [State.applyObserved, hsigned, hvalid] at happly
          rcases happly with ⟨rfl, rfl⟩
          exact hstate.addPending leafIndex (truncateHash output) hvalid
  | sign leafIndex output =>
      simp only [ActionValid] at hvalid
      cases hsigned : state.signed leafIndex with
      | some target => simp [State.applyObserved, hsigned, hvalid] at happly
      | none =>
          simp [State.applyObserved, hsigned, hvalid] at happly
          rcases happly with ⟨rfl, rfl⟩
          exact hstate.install leafIndex (truncateHash output) hvalid

theorem runObserved_eq_standard_validActions
    (state : EncodingMonitor.State)
    (actions : List EncodingMonitor.ObservedAction)
    (hstate : State.Valid state) :
    runObserved state actions =
      EncodingMonitor.runObserved state (validActions actions) := by
  induction actions generalizing state with
  | nil => rfl
  | cons action actions ih =>
      by_cases hvalid : ActionValid action
      · rw [runObserved, validActions, ite_eq_left hvalid,
          EncodingMonitor.runObserved_cons]
        have heq := State.applyObserved_eq_standard_of_valid state action hvalid
        cases happly : State.applyObserved state action with
        | none =>
            have hstandard : EncodingMonitor.State.applyObserved state action = none :=
              heq.symm.trans happly
            simp [hstandard]
        | some result =>
            rcases result with ⟨nextState, hit⟩
            have hnext := hstate.applyObserved action hvalid nextState hit happly
            have hstandard : EncodingMonitor.State.applyObserved state action =
                some (nextState, hit) := heq.symm.trans happly
            simp [hstandard, ih nextState hnext]
      · rw [runObserved, validActions, ite_eq_right hvalid]
        rw [State.applyObserved_eq_unchanged_of_invalid state action hstate hvalid]
        simp [ih state hstate]

theorem runObserved_empty_eq_true_mono_sublist
    {left right : List EncodingMonitor.ObservedAction}
    (hsub : left.Sublist right)
    (hnodup : (validObservedSignLeafIndices right).Nodup)
    (hhit : runObserved EncodingMonitor.State.empty left = true) :
    runObserved EncodingMonitor.State.empty right = true := by
  rw [runObserved_eq_standard_validActions _ _ State.valid_empty] at hhit ⊢
  exact EncodingMonitor.runObserved_empty_eq_true_mono_sublist
    (validActions_sublist_of_sublist hsub) hnodup hhit

end XmssSecurity.CappedEncodingMonitor
end

end

-- XmssSecurity/Proof/WotsExtraction.lean
section

@[expose] public section

/-!
# What a WOTS forgery exposes

Pure facts about target-sum WOTS chains over an arbitrary step function. Equal chain endpoints
come from equal starts or a collision at one step (`eq_or_hasStepCollision`). Two distinct valid
encodings recovering the same endpoints give a backward witness (a forged value earlier in a chain
that walks to the signed value) or a suffix collision (`classify_distinct_valid_encodings`); one
encoding with different chain values gives a suffix collision
(`suffixCollision_of_sameEncoding_of_values_ne`); an opening at an unsigned leaf index reveals a
hidden honest chain value or gives a suffix collision (`freshChainValue_or_suffixCollision`).
`eq_or_hasLeafCollision` is the same split for leaf hashes.
-/

namespace XmssSecurity.Wots

@[simp]
theorem walk_zero {α : Type} (step : Nat → α → α) (position : Nat) (value : α) :
    walk step position 0 value = value := rfl

theorem walk_add {α : Type} (step : Nat → α → α) (position first second : Nat)
    (value : α) :
    walk step position (first + second) value =
      walk step (position + first) second (walk step position first value) := by
  induction second with
  | zero => simp
  | succ second ih =>
      simp only [walk]
      exact congrArg₂ step (Nat.add_assoc position first second).symm ih

theorem walk_split {α : Type} (step : Nat → α → α) (start split finish : Nat)
    (value : α) (hstart : start ≤ split) (hfinish : split ≤ finish) :
    walk step start (finish - start) value =
      walk step split (finish - split) (walk step start (split - start) value) := by
  rw [show finish - start = (split - start) + (finish - split) by omega, walk_add]
  congr 2
  omega

def HasStepCollision {α : Type} (step : Nat → α → α) (position steps : Nat)
    (left right : α) : Prop :=
  ∃ offset, offset < steps ∧
    walk step position offset left ≠ walk step position offset right ∧
    step (position + offset) (walk step position offset left) =
      step (position + offset) (walk step position offset right)

/-- Equal chain endpoints come from equal starts or from a collision at one chain step. -/
theorem eq_or_hasStepCollision {α : Type} (step : Nat → α → α) (position steps : Nat)
    (left right : α) (hend : walk step position steps left = walk step position steps right) :
    left = right ∨ HasStepCollision step position steps left right := by
  induction steps with
  | zero =>
      left
      simpa using hend
  | succ steps ih =>
      rcases Classical.em
        (walk step position steps left = walk step position steps right) with hmid | hmid
      · rcases ih hmid with hstart | hcollision
        · exact Or.inl hstart
        · exact Or.inr <| by
            obtain ⟨offset, hoffset, hne, heq⟩ := hcollision
            exact ⟨offset, Nat.lt_succ_of_lt hoffset, hne, heq⟩
      · right
        exact ⟨steps, Nat.lt_succ_self steps, hmid, by simpa only [walk] using hend⟩

/-- A value forged earlier in a chain either recovers the signed value or creates a chain collision. -/
theorem backward_value_or_hasStepCollision {α : Type} (step : Nat → α → α)
    (forgedPosition signedPosition finish : Nat) (forgedValue signedValue : α)
    (hforged : forgedPosition ≤ signedPosition) (hsigned : signedPosition ≤ finish)
    (hend : walk step forgedPosition (finish - forgedPosition) forgedValue =
      walk step signedPosition (finish - signedPosition) signedValue) :
    walk step forgedPosition (signedPosition - forgedPosition) forgedValue = signedValue ∨
      HasStepCollision step signedPosition (finish - signedPosition)
        (walk step forgedPosition (signedPosition - forgedPosition) forgedValue) signedValue := by
  apply eq_or_hasStepCollision
  rw [← walk_split step forgedPosition signedPosition finish forgedValue hforged hsigned]
  exact hend

def signChain {α : Type} (step : Nat → α → α) (digit : Digit) (secret : α) : α :=
  walk step 0 digit.val secret

def recoverChain {α : Type} (step : Nat → α → α) (digit : Digit) (value : α) : α :=
  walk step digit.val (chainLength - 1 - digit.val) value

def publicChain {α : Type} (step : Nat → α → α) (secret : α) : α :=
  walk step 0 (chainLength - 1) secret

/-- Continuing an honestly generated chain value reaches its public endpoint. -/
theorem recover_signChain_eq_publicChain {α : Type} (step : Nat → α → α)
    (digit : Digit) (secret : α) :
    recoverChain step digit (signChain step digit secret) = publicChain step secret := by
  calc
    recoverChain step digit (signChain step digit secret) =
        walk step 0 (digit.val + (chainLength - 1 - digit.val)) secret := by
      simpa [recoverChain, signChain] using
        (walk_add step 0 digit.val (chainLength - 1 - digit.val) secret).symm
    _ = publicChain step secret := by
      unfold publicChain
      congr 2
      omega

/-- A distinct valid WOTS encoding with the same recovered endpoints yields a backward preimage or a chain collision. -/
theorem extract_of_distinct_valid_encodings {α : Type}
    (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α)
    (hsigned : TargetSum.Valid signedEncoding) (hforged : TargetSum.Valid forgedEncoding)
    (hne : signedEncoding ≠ forgedEncoding)
    (hendpoints : ∀ i,
      recoverChain (step i) (forgedEncoding i) (forgedValue i) =
        recoverChain (step i) (signedEncoding i) (signedValue i)) :
    ∃ i, forgedEncoding i < signedEncoding i ∧
      (walk (step i) (forgedEncoding i).val
          ((signedEncoding i).val - (forgedEncoding i).val) (forgedValue i) = signedValue i ∨
        HasStepCollision (step i) (signedEncoding i).val
          (chainLength - 1 - (signedEncoding i).val)
          (walk (step i) (forgedEncoding i).val
            ((signedEncoding i).val - (forgedEncoding i).val) (forgedValue i))
          (signedValue i)) := by
  obtain ⟨i, hi⟩ := TargetSum.exists_forged_lt_signed hsigned hforged hne
  refine ⟨i, hi, ?_⟩
  apply backward_value_or_hasStepCollision
  · exact hi.le
  · exact Nat.le_pred_of_lt (signedEncoding i).isLt
  · simpa only [recoverChain] using hendpoints i

def IsBackwardWitnessAt {α : Type} (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α) (i : ChainIndex) : Prop :=
  forgedEncoding i < signedEncoding i ∧
  walk (step i) (forgedEncoding i).val
    ((signedEncoding i).val - (forgedEncoding i).val) (forgedValue i) = signedValue i

def HasBackwardWitness {α : Type} (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α) : Prop :=
  ∃ i, IsBackwardWitnessAt step signedEncoding forgedEncoding signedValue forgedValue i

theorem walk_signChain_to_later {α : Type} (step : Nat → α → α)
    (earlier later : Nat) (secret : α) (hle : earlier ≤ later) :
    walk step earlier (later - earlier) (walk step 0 earlier secret) =
      walk step 0 later secret := by
  simpa using (walk_split step 0 earlier later secret (Nat.zero_le earlier) hle).symm

theorem backwardWitness_eq_honest_or_hasStepCollision {α : Type}
    (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue secret : ChainIndex → α) (i : ChainIndex)
    (hsigned : signedValue i = signChain (step i) (signedEncoding i) (secret i))
    (hwitness : IsBackwardWitnessAt step signedEncoding forgedEncoding signedValue forgedValue i) :
    forgedValue i = signChain (step i) (forgedEncoding i) (secret i) ∨
      HasStepCollision (step i) (forgedEncoding i).val
        ((signedEncoding i).val - (forgedEncoding i).val)
        (forgedValue i) (signChain (step i) (forgedEncoding i) (secret i)) := by
  apply eq_or_hasStepCollision
  calc
    walk (step i) (forgedEncoding i).val
        ((signedEncoding i).val - (forgedEncoding i).val) (forgedValue i) =
      signedValue i := hwitness.2
    _ = signChain (step i) (signedEncoding i) (secret i) := hsigned
    _ = walk (step i) (forgedEncoding i).val
        ((signedEncoding i).val - (forgedEncoding i).val)
        (signChain (step i) (forgedEncoding i) (secret i)) := by
      symm
      exact walk_signChain_to_later (step i) (forgedEncoding i).val
        (signedEncoding i).val (secret i) hwitness.1.le

def IsSuffixCollisionAt {α : Type} (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α)
    (position : TargetSum.SuffixPosition signedEncoding) : Prop :=
  let i := position.1
  let offset := position.2.val
  let forgedAtSigned := walk (step i) (forgedEncoding i).val
    ((signedEncoding i).val - (forgedEncoding i).val) (forgedValue i)
  forgedEncoding i ≤ signedEncoding i ∧
    walk (step i) (signedEncoding i).val offset forgedAtSigned ≠
      walk (step i) (signedEncoding i).val offset (signedValue i) ∧
    step i ((signedEncoding i).val + offset)
        (walk (step i) (signedEncoding i).val offset forgedAtSigned) =
      step i ((signedEncoding i).val + offset)
        (walk (step i) (signedEncoding i).val offset (signedValue i))

def HasSuffixCollisionWitness {α : Type} (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α) : Prop :=
  ∃ position, IsSuffixCollisionAt step signedEncoding forgedEncoding signedValue forgedValue position

/-- The WOTS extraction alternatives are indexed by 58 chains and exactly 68 valid suffix positions. -/
theorem classify_distinct_valid_encodings {α : Type}
    (step : ChainIndex → Nat → α → α)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → α)
    (hsigned : TargetSum.Valid signedEncoding) (hforged : TargetSum.Valid forgedEncoding)
    (hne : signedEncoding ≠ forgedEncoding)
    (hendpoints : ∀ i,
      recoverChain (step i) (forgedEncoding i) (forgedValue i) =
        recoverChain (step i) (signedEncoding i) (signedValue i)) :
    HasBackwardWitness step signedEncoding forgedEncoding signedValue forgedValue ∨
      HasSuffixCollisionWitness step signedEncoding forgedEncoding signedValue forgedValue := by
  obtain ⟨i, hi, hbackward | hcollision⟩ :=
    extract_of_distinct_valid_encodings step signedEncoding forgedEncoding signedValue forgedValue
      hsigned hforged hne hendpoints
  · exact Or.inl ⟨i, hi, hbackward⟩
  · right
    obtain ⟨offset, hoffset, hne, heq⟩ := hcollision
    exact ⟨⟨i, ⟨offset, hoffset⟩⟩, hi.le, hne, heq⟩

/-- With the same encoding, different chain values recovering the same endpoints expose a suffix collision. -/
theorem suffixCollision_of_sameEncoding_of_values_ne {α : Type}
    (step : ChainIndex → Nat → α → α) (encoding : Encoding)
    (signedValue forgedValue : ChainIndex → α)
    (hne : signedValue ≠ forgedValue)
    (hendpoints : ∀ i,
      recoverChain (step i) (encoding i) (forgedValue i) =
        recoverChain (step i) (encoding i) (signedValue i)) :
    HasSuffixCollisionWitness step encoding encoding signedValue forgedValue := by
  have hcoordinate : ∃ i, forgedValue i ≠ signedValue i := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact (h i).symm
  obtain ⟨i, hi⟩ := hcoordinate
  have hcollision := eq_or_hasStepCollision (step i) (encoding i).val
    (chainLength - 1 - (encoding i).val) (forgedValue i) (signedValue i)
    (by simpa only [recoverChain] using hendpoints i)
  rcases hcollision with heq | ⟨offset, hoffset, hstepNe, hstepEq⟩
  · exact (hi heq).elim
  · exact ⟨⟨i, ⟨offset, hoffset⟩⟩, le_rfl, by simpa using hstepNe,
      by simpa using hstepEq⟩

def IsFreshChainValueAt {α : Type} (step : ChainIndex → Nat → α → α)
    (encoding : Encoding) (forgedValue secret : ChainIndex → α) (i : ChainIndex) : Prop :=
  forgedValue i = signChain (step i) (encoding i) (secret i)

def HasFreshChainValue {α : Type} (step : ChainIndex → Nat → α → α)
    (encoding : Encoding) (forgedValue secret : ChainIndex → α) : Prop :=
  ∃ i, IsFreshChainValueAt step encoding forgedValue secret i

/-- A fresh-leaf-index WOTS opening either reveals an honest hidden chain value or creates a suffix collision. -/
theorem freshChainValue_or_suffixCollision {α : Type}
    (step : ChainIndex → Nat → α → α) (encoding : Encoding)
    (forgedValue secret : ChainIndex → α)
    (hendpoints : ∀ i,
      recoverChain (step i) (encoding i) (forgedValue i) = publicChain (step i) (secret i)) :
    HasFreshChainValue step encoding forgedValue secret ∨
      HasSuffixCollisionWitness step encoding encoding
        (fun i => signChain (step i) (encoding i) (secret i)) forgedValue := by
  classical
  rcases Classical.em
    (∀ i, forgedValue i = signChain (step i) (encoding i) (secret i)) with hall | hall
  · left
    exact ⟨⟨0, by decide⟩, hall _⟩
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hcollision := eq_or_hasStepCollision (step i) (encoding i).val
      (chainLength - 1 - (encoding i).val) (forgedValue i)
      (signChain (step i) (encoding i) (secret i)) (by
        change recoverChain (step i) (encoding i) (forgedValue i) =
          recoverChain (step i) (encoding i) (signChain (step i) (encoding i) (secret i))
        rw [recover_signChain_eq_publicChain]
        exact hendpoints i)
    rcases hcollision with heq | ⟨offset, hoffset, hstepNe, hstepEq⟩
    · exact (hi heq).elim
    · exact ⟨⟨i, ⟨offset, hoffset⟩⟩, le_rfl, by simpa using hstepNe,
        by simpa using hstepEq⟩

def HasLeafCollision {α β : Type} (leafHash : (ChainIndex → α) → β)
    (left right : ChainIndex → α) : Prop :=
  left ≠ right ∧ leafHash left = leafHash right

/-- Equal WOTS leaves come from equal recovered endpoint vectors or one leaf-hash collision. -/
theorem eq_or_hasLeafCollision {α β : Type} (leafHash : (ChainIndex → α) → β)
    (left right : ChainIndex → α) (hleaf : leafHash left = leafHash right) :
    left = right ∨ HasLeafCollision leafHash left right := by
  rcases Classical.em (left = right) with heq | heq
  · exact Or.inl heq
  · exact Or.inr ⟨heq, hleaf⟩

end XmssSecurity.Wots
end

end

-- XmssSecurity/Proof/ForgeryCases.lean
section

@[expose] public section

/-!
# The bottom layer's forgery cases, over arbitrary hash functions

A forgery whose bottom path reaches the same root as an honest one, with the hash functions given as
plain functions. At a signed leaf index, a strong forgery gives an encoding collision, a backward
chain witness, a suffix collision, a leaf collision or a Merkle path collision
(`classify_sameLeafIndex_forgery`); at a leaf index never signed, a fresh chain value, a suffix
collision, a leaf collision with the honest WOTS public key or a Merkle path collision
(`classify_freshLeafIndex_forgery`). `sameLeafIndex_forgery_has_badEvent` and
`freshLeafIndex_forgery_has_badEvent` name the case as one indexed `BadEvent`.
-/

namespace XmssSecurity

def recoveredEndpoints (step : ChainIndex → Nat → Digest → Digest)
    (encoding : Encoding) (values : ChainIndex → Digest) : ChainIndex → Digest :=
  fun i => Wots.recoverChain (step i) (encoding i) (values i)

noncomputable def SameLeafIndexBadEventOccurs {EncodingInput : Type}
    (encodingHash : EncodingInput → Digest)
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (signedInput forgedInput : EncodingInput)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → Digest)
    (signedPath forgedPath : Nat → Digest)
    (hsignedValid : TargetSum.Valid signedEncoding) : BadEvent → Prop
  | .encoding => signedInput ≠ forgedInput ∧ encodingHash signedInput = encodingHash forgedInput
  | .chain chain =>
      Wots.IsBackwardWitnessAt step signedEncoding forgedEncoding signedValue forgedValue chain
  | .suffixCollision slot =>
      ∃ position : TargetSum.SuffixPosition signedEncoding,
        TargetSum.enumerateSuffixPositions signedEncoding hsignedValid position = slot ∧
        Wots.IsSuffixCollisionAt step signedEncoding forgedEncoding signedValue forgedValue position
  | .leaf => Wots.HasLeafCollision leafHash
      (recoveredEndpoints step forgedEncoding forgedValue)
      (recoveredEndpoints step signedEncoding signedValue)
  | .merkle level => Merkle.IsXmssPathCollisionAt nodeHash forgedPath signedPath
      (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
      (leafHash (recoveredEndpoints step signedEncoding signedValue)) level

/-- The deterministic core of the same-leaf-index strong-forgery reduction. -/
theorem classify_sameLeafIndex_forgery {EncodingInput : Type}
    (encodingHash : EncodingInput → Digest)
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (signedInput forgedInput : EncodingInput)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → Digest)
    (signedPath forgedPath : Nat → Digest)
    (hsignedEncoding : TargetSum.decodeDigest (encodingHash signedInput) = some signedEncoding)
    (hforgedEncoding : TargetSum.decodeDigest (encodingHash forgedInput) = some forgedEncoding)
    (hroot : Merkle.ascend nodeHash forgedPath 0 treeHeight
        (leafHash (recoveredEndpoints step forgedEncoding forgedValue)) =
      Merkle.ascend nodeHash signedPath 0 treeHeight
        (leafHash (recoveredEndpoints step signedEncoding signedValue)))
    (hstrong : signedInput ≠ forgedInput ∨ signedValue ≠ forgedValue ∨
      ¬Merkle.SamePathSegment signedPath forgedPath 0 treeHeight) :
    (signedInput ≠ forgedInput ∧ encodingHash signedInput = encodingHash forgedInput) ∨
      Wots.HasBackwardWitness step signedEncoding forgedEncoding signedValue forgedValue ∨
      Wots.HasSuffixCollisionWitness step signedEncoding forgedEncoding signedValue forgedValue ∨
      Wots.HasLeafCollision leafHash
        (recoveredEndpoints step forgedEncoding forgedValue)
        (recoveredEndpoints step signedEncoding signedValue) ∨
      Merkle.HasXmssPathCollision nodeHash forgedPath signedPath
        (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
        (leafHash (recoveredEndpoints step signedEncoding signedValue)) := by
  classical
  have hsignedValid := (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2
  have hforgedValid := (TargetSum.decodeDigest_eq_some_iff.mp hforgedEncoding).2
  rcases Merkle.sameXmssPath_or_hasCollision nodeHash forgedPath signedPath
      (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
      (leafHash (recoveredEndpoints step signedEncoding signedValue)) hroot with
    ⟨hleaf, hpath⟩ | hmerkle
  · rcases Wots.eq_or_hasLeafCollision leafHash
      (recoveredEndpoints step forgedEncoding forgedValue)
      (recoveredEndpoints step signedEncoding signedValue) hleaf with hendpoints | hleafCollision
    · have hendpoints' : ∀ i,
          Wots.recoverChain (step i) (forgedEncoding i) (forgedValue i) =
            Wots.recoverChain (step i) (signedEncoding i) (signedValue i) := by
        intro i
        exact congrFun hendpoints i
      by_cases hencoding : signedEncoding = forgedEncoding
      · subst forgedEncoding
        by_cases hvalue : signedValue = forgedValue
        · rcases Classical.em (signedInput = forgedInput) with hinput | hinput
          · exfalso
            rcases hstrong with hneInput | hneValue | hnePath
            · exact hneInput hinput
            · exact hneValue hvalue
            · exact hnePath fun offset hoffset => (hpath offset hoffset).symm
          · left
            exact TargetSum.hash_collision_of_same_decodedEncoding encodingHash hinput
              hsignedEncoding hforgedEncoding
        · exact Or.inr <| Or.inr <| Or.inl <|
            Wots.suffixCollision_of_sameEncoding_of_values_ne step signedEncoding
              signedValue forgedValue hvalue hendpoints'
      · rcases Wots.classify_distinct_valid_encodings step signedEncoding forgedEncoding
          signedValue forgedValue hsignedValid hforgedValid hencoding hendpoints' with
        hbackward | hsuffix
        · exact Or.inr <| Or.inl hbackward
        · exact Or.inr <| Or.inr <| Or.inl hsuffix
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl hleafCollision
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr hmerkle

/-- Every same-leaf-index strong forgery selects one of the 175 explicitly indexed bad events. -/
theorem sameLeafIndex_forgery_has_badEvent {EncodingInput : Type}
    (encodingHash : EncodingInput → Digest)
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (signedInput forgedInput : EncodingInput)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → Digest)
    (signedPath forgedPath : Nat → Digest)
    (hsignedEncoding : TargetSum.decodeDigest (encodingHash signedInput) = some signedEncoding)
    (hforgedEncoding : TargetSum.decodeDigest (encodingHash forgedInput) = some forgedEncoding)
    (hroot : Merkle.ascend nodeHash forgedPath 0 treeHeight
        (leafHash (recoveredEndpoints step forgedEncoding forgedValue)) =
      Merkle.ascend nodeHash signedPath 0 treeHeight
        (leafHash (recoveredEndpoints step signedEncoding signedValue)))
    (hstrong : signedInput ≠ forgedInput ∨ signedValue ≠ forgedValue ∨
      ¬Merkle.SamePathSegment signedPath forgedPath 0 treeHeight) :
    ∃ event, SameLeafIndexBadEventOccurs encodingHash step leafHash nodeHash
      signedInput forgedInput signedEncoding forgedEncoding signedValue forgedValue
      signedPath forgedPath (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2 event := by
  have hsignedValid := (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2
  rcases classify_sameLeafIndex_forgery encodingHash step leafHash nodeHash
      signedInput forgedInput signedEncoding forgedEncoding signedValue forgedValue
      signedPath forgedPath hsignedEncoding hforgedEncoding hroot hstrong with
    hencoding | hbackward | hsuffix | hleaf | hmerkle
  · exact ⟨.encoding, hencoding⟩
  · obtain ⟨chain, hchain⟩ := hbackward
    exact ⟨.chain chain, hchain⟩
  · obtain ⟨position, hposition⟩ := hsuffix
    exact ⟨.suffixCollision (TargetSum.enumerateSuffixPositions signedEncoding hsignedValid position),
      position, rfl, hposition⟩
  · exact ⟨.leaf, hleaf⟩
  · obtain ⟨level, hlevel⟩ := hmerkle
    exact ⟨.merkle level, hlevel⟩

noncomputable def FreshLeafIndexBadEventOccurs
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (forgedEncoding : Encoding)
    (forgedValue secret : ChainIndex → Digest)
    (forgedPath honestPath : Nat → Digest)
    (hforgedValid : TargetSum.Valid forgedEncoding) : BadEvent → Prop
  | .encoding => False
  | .chain chain => Wots.IsFreshChainValueAt step forgedEncoding forgedValue secret chain
  | .suffixCollision slot =>
      ∃ position : TargetSum.SuffixPosition forgedEncoding,
        TargetSum.enumerateSuffixPositions forgedEncoding hforgedValid position = slot ∧
        Wots.IsSuffixCollisionAt step forgedEncoding forgedEncoding
          (fun i => Wots.signChain (step i) (forgedEncoding i) (secret i)) forgedValue position
  | .leaf => Wots.HasLeafCollision leafHash
      (recoveredEndpoints step forgedEncoding forgedValue)
      (fun i => Wots.publicChain (step i) (secret i))
  | .merkle level => Merkle.IsXmssPathCollisionAt nodeHash forgedPath honestPath
      (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
      (leafHash (fun i => Wots.publicChain (step i) (secret i))) level

/-- The deterministic core of the fresh-leaf-index forgery reduction. -/
theorem classify_freshLeafIndex_forgery
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (forgedEncoding : Encoding)
    (forgedValue secret : ChainIndex → Digest)
    (forgedPath honestPath : Nat → Digest)
    (hroot : Merkle.ascend nodeHash forgedPath 0 treeHeight
        (leafHash (recoveredEndpoints step forgedEncoding forgedValue)) =
      Merkle.ascend nodeHash honestPath 0 treeHeight
        (leafHash (fun i => Wots.publicChain (step i) (secret i)))) :
    Wots.HasFreshChainValue step forgedEncoding forgedValue secret ∨
      Wots.HasSuffixCollisionWitness step forgedEncoding forgedEncoding
        (fun i => Wots.signChain (step i) (forgedEncoding i) (secret i)) forgedValue ∨
      Wots.HasLeafCollision leafHash
        (recoveredEndpoints step forgedEncoding forgedValue)
        (fun i => Wots.publicChain (step i) (secret i)) ∨
      Merkle.HasXmssPathCollision nodeHash forgedPath honestPath
        (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
        (leafHash (fun i => Wots.publicChain (step i) (secret i))) := by
  rcases Merkle.sameXmssPath_or_hasCollision nodeHash forgedPath honestPath
      (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
      (leafHash (fun i => Wots.publicChain (step i) (secret i))) hroot with
    ⟨hleaf, _hpath⟩ | hmerkle
  · rcases Wots.eq_or_hasLeafCollision leafHash
      (recoveredEndpoints step forgedEncoding forgedValue)
      (fun i => Wots.publicChain (step i) (secret i)) hleaf with
      hendpoints | hleafCollision
    · have hendpoints' : ∀ i,
          Wots.recoverChain (step i) (forgedEncoding i) (forgedValue i) =
            Wots.publicChain (step i) (secret i) := by
        intro i
        exact congrFun hendpoints i
      rcases Wots.freshChainValue_or_suffixCollision step forgedEncoding forgedValue secret
          hendpoints' with hchain | hsuffix
      · exact Or.inl hchain
      · exact Or.inr <| Or.inl hsuffix
    · exact Or.inr <| Or.inr <| Or.inl hleafCollision
  · exact Or.inr <| Or.inr <| Or.inr hmerkle

/-- Every fresh-leaf-index forgery selects one of the same 175 indexed bad-event slots. -/
theorem freshLeafIndex_forgery_has_badEvent
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (forgedEncoding : Encoding)
    (forgedValue secret : ChainIndex → Digest)
    (forgedPath honestPath : Nat → Digest)
    (hforgedValid : TargetSum.Valid forgedEncoding)
    (hroot : Merkle.ascend nodeHash forgedPath 0 treeHeight
        (leafHash (recoveredEndpoints step forgedEncoding forgedValue)) =
      Merkle.ascend nodeHash honestPath 0 treeHeight
        (leafHash (fun i => Wots.publicChain (step i) (secret i)))) :
    ∃ event, FreshLeafIndexBadEventOccurs step leafHash nodeHash forgedEncoding forgedValue secret
      forgedPath honestPath hforgedValid event := by
  rcases classify_freshLeafIndex_forgery step leafHash nodeHash forgedEncoding forgedValue secret
      forgedPath honestPath hroot with hchain | hsuffix | hleaf | hmerkle
  · obtain ⟨chain, hchain⟩ := hchain
    exact ⟨.chain chain, hchain⟩
  · obtain ⟨position, hposition⟩ := hsuffix
    exact ⟨.suffixCollision (TargetSum.enumerateSuffixPositions forgedEncoding hforgedValid position),
      position, rfl, hposition⟩
  · exact ⟨.leaf, hleaf⟩
  · obtain ⟨level, hlevel⟩ := hmerkle
    exact ⟨.merkle level, hlevel⟩

end XmssSecurity
end

end
