module

public import XmssSecurity.Proof.ConsistentQueryBound
public import Mathlib.Data.Set.Card.Arithmetic
import all Init.Data.Sum.Basic

/-! # The forgery game and query budgets for the packed hash model -/

@[expose] public section

/-!
## The security game with its final cache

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

/-- A uniform draw leaves the random oracle's cache unchanged. -/
theorem unifFwdImpl_cache_eq (n : unifSpec.Domain) (cache : QueryCache HashSpec)
    (result : unifSpec.Range n × QueryCache HashSpec)
    (hmem : result ∈ support ((unifFwdImpl HashSpec n).run cache)) : result.2 = cache := by
  rw [show (unifFwdImpl HashSpec n).run cache =
      (fun sample => (sample, cache)) <$> (liftM (unifSpec.query n) : ProbComp _) from rfl,
    support_map] at hmem
  obtain ⟨sample, _, rfl⟩ := hmem
  rfl

theorem romImpl_query_cache_le
    (input : OracleWorld.Domain) (initialCache : QueryCache HashSpec)
    (result : OracleWorld.Range input × QueryCache HashSpec)
    (hmem : result ∈ support ((romImpl input).run initialCache)) :
    initialCache ≤ result.2 := by
  cases input with
  | inl uniformInput =>
      exact le_of_eq (unifFwdImpl_cache_eq uniformInput initialCache result hmem).symm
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

@[expose] public section

/-!
## The security game with its full outcome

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

@[expose] public section

/-!
## The model's scheme

`Concrete.scheme` is the scheme the model's game runs: `Concrete.precomputedKeygen` samples the
parameter and the secrets, computes the root through the oracle and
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
        (precomputedSignAttempt secretKey leafIndex message (Concrete.trialRandomness base trial) :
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
  precomputedSignBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0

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

/-- `Gen`: sample the parameter and the secrets, compute the root through the oracle, and store every chain value and node as the replay of that computation. -/
noncomputable def precomputedKeygen :
    OracleComp OracleWorld (PublicKey × SecretKey) := do
  let parameter ← liftM samplePublicParameter
  let secret ← liftM sampleSecret
  let result ← liftM
    (honestKeygen parameter secret : OracleComp HashSpec _).withQueryLog
  let cache := hashCacheOfLog result.2
  return (⟨result.1, parameter⟩, precomputedSecretKey parameter result.1 secret cache)

attribute [irreducible] samplePublicParameter sampleSecret precomputedKeygen

end Concrete

/-- The concrete XMSS scheme: the precomputed key generation, the capped retry signer, and the ordinary verifier defined above. -/
noncomputable def Concrete.scheme : Scheme SecretKey where
  keygen := Concrete.precomputedKeygen
  sign := Concrete.precomputedCappedSign
  verify := fun publicKey leafIndex message signature =>
    liftM (Concrete.verify publicKey leafIndex message signature : OracleComp HashSpec Bool)

end XmssSecurity
end

@[expose] public section

/-!
## The scheme without precomputation

`Concrete.keygen` keeps only the parameter and the chain starts
(`SecretKey.withoutPrecomputation`), and `Concrete.cappedSign` recomputes the chain values and the
authentication path through the oracle at each signing. Erasing the stored
values of the precomputed key generation gives the lazy one (`erasePrecomputedKeygen_eq_keygen`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- A key with its secrets but no stored chain values or nodes. -/
def SecretKey.withoutPrecomputation (parameter : PublicParameter) (root : Digest)
    (chainStart : LeafIndex → ChainIndex → Digest) : SecretKey :=
  ⟨parameter, root, chainStart, fun _ _ _ => 0, fun _ _ => 0⟩

namespace Concrete

noncomputable def keygen : OracleComp OracleWorld (PublicKey × SecretKey) := do
  let parameter ← liftM samplePublicParameter
  let secret ← liftM sampleSecret
  let result ← liftM
    (honestKeygen parameter secret : OracleComp HashSpec _)
  return (⟨result, parameter⟩,
    SecretKey.withoutPrecomputation parameter result secret)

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

def signWithEncoding {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (encoding : Encoding) : m Signature := do
  let chainValue ← signedChainValues secretKey leafIndex encoding
  let authPath ← authenticationPath secretKey leafIndex
  return ⟨randomness, chainValue, authPath⟩

noncomputable def signAttempt {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) : m (Option Signature) := do
  let digest ← encodingHash secretKey.parameter secretKey.root leafIndex message randomness
  match TargetSum.decodeDigest digest with
  | none => pure none
  | some encoding => some <$> signWithEncoding secretKey leafIndex randomness encoding

noncomputable def signBoundedAttempts (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) : Nat → Nat → OracleComp OracleWorld (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let result ← liftM (signAttempt secretKey leafIndex message
        (Concrete.trialRandomness base trial) : OracleComp HashSpec (Option Signature))
      match result with
      | some signature => pure (some signature)
      | none => signBoundedAttempts secretKey leafIndex message base attempts (trial + 1)

noncomputable def cappedSign (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) : OracleComp OracleWorld (Option Signature) := do
  let base ← liftM signingRandomness
  signBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0

theorem cappedSign_eq (secretKey : SecretKey)
    (leafIndex : LeafIndex) (message : Message) :
    cappedSign secretKey leafIndex message = (do
      let base ← liftM signingRandomness
      signBoundedAttempts secretKey leafIndex message base signingAttemptLimit 0) := rfl

attribute [irreducible] cappedSign

def erasePrecomputation (secretKey : SecretKey) : SecretKey :=
  SecretKey.withoutPrecomputation secretKey.parameter secretKey.root secretKey.chainStart

def erasePrecomputedKeyResult (result : PublicKey × SecretKey) :
    PublicKey × SecretKey :=
  (result.1, erasePrecomputation result.2)

theorem erasePrecomputedKeygen_eq_keygen :
    erasePrecomputedKeyResult <$> precomputedKeygen = keygen := by
  unfold precomputedKeygen keygen
  simp only [erasePrecomputedKeyResult, erasePrecomputation,
    precomputedSecretKey, map_bind, map_pure]
  refine bind_congr fun parameter => bind_congr fun secret => ?_
  rw [bind_pure_comp, bind_pure_comp, ← liftM_map, ← liftM_map]
  apply congrArg (fun computation : OracleComp HashSpec (PublicKey × SecretKey) =>
    (liftM computation : OracleComp OracleWorld (PublicKey × SecretKey)))
  have hlog := loggingOracle.fst_map_run_simulateQ
    (honestKeygen parameter secret : OracleComp HashSpec Digest)
  conv_rhs => rw [← hlog, Functor.map_map]
  rfl

end Concrete

end XmssSecurity
end

@[expose] public section

/-!
## One attempt of the bounded signer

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
          (Concrete.signAttempt secretKey leafIndex message (Concrete.trialRandomness base trial) :
            OracleComp HashSpec (Option Signature))).run cache >>=
          Concrete.signBoundedAttemptsContinuation attempts (trial + 1) secretKey leafIndex
            message base) := by
  rw [Concrete.signBoundedAttempts, simulateQ_bind, StateT.run_bind]
  rw [simulate_lift_hash]
  apply bind_congr
  intro result
  rcases result with ⟨result, resultCache⟩
  cases result <;> simp [Concrete.signBoundedAttemptsContinuation]

end XmssSecurity
end

@[expose] public section

/-!
## The adversary's own budget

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

theorem total_sequenceFin {α : Type} (b : Nat) :
    ∀ {n : Nat} (computation : Fin n → HC α), (∀ index, IsTotalQueryBound (computation index) b) →
      IsTotalQueryBound (Concrete.sequenceFin computation) (n * b)
  | 0, _, _ => total_pure _ _
  | n + 1, computation, h => by
      rw [Concrete.sequenceFin]
      have hrest := total_sequenceFin b (fun index : Fin n => computation index.succ) fun index => h _
      have hmul : (n + 1) * b = b + (n * b + 0) := by ring
      rw [hmul]
      exact isTotalQueryBound_bind (h 0) fun _ => isTotalQueryBound_bind hrest fun _ => total_pure _ 0

/-- Sequencing programs with per-entry bounds is bounded by their sum. -/
theorem total_sequenceFin_sum {α : Type} :
    ∀ {n : Nat} (computation : Fin n → HC α) (b : Fin n → Nat),
      (∀ i, IsTotalQueryBound (computation i) (b i)) →
        IsTotalQueryBound (Concrete.sequenceFin computation) (∑ i, b i)
  | 0, _, _, _ => total_pure _ _
  | n + 1, computation, b, h => by
    rw [Concrete.sequenceFin, Fin.sum_univ_succ]
    have hrest := total_sequenceFin_sum (fun i : Fin n => computation i.succ) (fun i => b i.succ)
      fun i => h i.succ
    exact (isTotalQueryBound_bind (h 0) fun _ =>
      isTotalQueryBound_bind hrest fun _ => total_pure _ 0).mono (by simp)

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

theorem total_authenticationRoot_tree (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) (leaf : Digest) :
    IsTotalQueryBound (Concrete.authenticationRoot parameter leafIndex signature treeHeight leaf : HC Digest)
      treeHeight := by
  have h := total_authenticationRoot parameter leafIndex signature
  exact h _ _

/-- The verifier's hash calls: the digest, the chains' remaining steps, the leaf and the path. -/
def verifyHashCalls : Nat := 1 + (verificationChainHashes + (1 + treeHeight))

theorem total_bind_le {α β : Type} {first : HC α} {next : α → HC β} {a b n : Nat}
    (h1 : IsTotalQueryBound first a) (h2 : ∀ value, IsTotalQueryBound (next value) b) (h : a + b ≤ n) :
    IsTotalQueryBound (first >>= next) n :=
  (isTotalQueryBound_bind h1 h2).mono h

theorem total_bind_pure {α β : Type} {first : HC α} {a : Nat} (f : α → β) (h : IsTotalQueryBound first a) :
    IsTotalQueryBound (first >>= fun value => pure (f value)) a :=
  (isTotalQueryBound_bind h fun _ => total_pure _ 0).mono (Nat.le_of_eq (Nat.add_zero _))

/- The tree's height and the chain count, unfolded to literals, unroll the verifier under `whnf`. -/
attribute [local irreducible] treeHeight numChains in
theorem total_verify (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    IsTotalQueryBound (Concrete.verify publicKey leafIndex message signature : HC Bool) verifyHashCalls := by
  unfold Concrete.verify
  refine total_bind_le (by
      unfold Concrete.encodingHash
      exact isTotalQueryBound_bind (total_oracleHash _) fun _ => total_pure _ 0)
    (b := verificationChainHashes + (1 + treeHeight)) (fun digest => ?_)
    (by simp [verifyHashCalls])
  split
  · rename_i x hx
    refine total_bind_le (total_sequenceFin_sum _ (fun i => chainLength - 1 - (x i).val)
      fun i => total_chainWalk _ _ _ _ _ _) (b := 1 + treeHeight) (fun _ => ?_) ?_
    swap
    · rw [← TargetSum.verificationWork_eq x (TargetSum.decodeDigest_eq_some_iff.mp hx).2]
      exact Nat.le_refl _
    refine total_bind_le (by unfold Concrete.leafHash; exact total_tweakableHash _ _ _)
      (b := treeHeight) (fun _ => ?_) (Nat.le_refl _)
    unfold Concrete.verifyAfterLeaf
    exact total_bind_pure _ (total_authenticationRoot_tree _ _ _ _)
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

@[expose] public section

/-!
## The whole game's hash calls from the adversary's own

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

def encodingInput (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (input : Message × Randomness) : HashInput :=
  Concrete.encodingHashInput parameter root leafIndex input.1 input.2

def chainInput (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position : ChainStep) (value : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.chain leafIndex chain position)
    (Concrete.valueBytes value)

def leafInput (parameter : PublicParameter) (leafIndex : LeafIndex)
    (endpoints : ChainIndex → Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.leaf leafIndex)
    (Concrete.leafPayload endpoints)

def merkleInput (parameter : PublicParameter) (level : MerkleLevel)
    (node : MerkleNode) (left right : Digest) : HashInput :=
  XmssSecurity.tweakableHashInput parameter (.merkle level node)
    (Concrete.nodePayload left right)

def encodingHash (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (input : Message × Randomness) : Digest :=
  digestAt cache (encodingInput parameter root leafIndex input)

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

end CacheReplay

end Concrete

end XmssSecurity
end

@[expose] public section

/-!
## Truncated outputs and adaptive fresh-target collisions

A uniform hash output truncates to any fixed digest with probability `(2 ^ digestBits)⁻¹`
(`uniform_truncate_probability`). `AdaptiveFreshDigestCollisionWith` is the event that an input
absent from an initial cache gets the digest of its target input, which that cache already holds;
`ExpectedAdaptiveFreshTarget` bounds it.
-/

open OracleComp ENNReal

namespace XmssSecurity.Rom

/-- A uniform 256-bit oracle output has any fixed 144-bit truncation with probability exactly `2^-144`. -/
theorem uniform_truncate_probability (target : Digest) :
    Pr{let output ← $ᵗ HashOutput}[truncateHash output = target] =
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  change ((matchingOutputs target).card : ℝ≥0∞) /
      (Fintype.card HashOutput : ℝ≥0∞) = _
  rw [card_matchingOutputs, card_hashOutput, hashOutputBits_eq, Nat.pow_add,
    Nat.cast_mul, div_eq_mul_inv]
  have hzero : ((2 ^ highBits : Nat) : ℝ≥0∞) ≠ 0 := by positivity
  have htop : ((2 ^ highBits : Nat) : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.mul_inv (Or.inl hzero) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel hzero htop, one_mul]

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

@[expose] public section

/-!
## Hash inputs determine their domain and payload

The byte layout of a tweakable hash input is injective: equal inputs under one parameter have the
same domain (`domain_eq_of_tweakableHashInput_eq`, through the address fields `hashDomainFields`)
and the same payload (`payload_eq_of_tweakableHashInput_eq`), and the leaf and node payloads are
injective. The digest's input `rho || P || root || F || m || BE_32(idx)` determines its fields
(`encodingHashInput_inj`) and, at `122` bytes, is no addressed input of the verification, whose
payloads have `18`, `1296` or `36` bytes (`encodingHashInput_ne_tweakableHashInput`). The
`CacheView` input builders inherit this: `encodingInput_eq_iff` separates encoding inputs by leaf
index, message and randomness.
-/

open OracleSpec

namespace XmssSecurity

def hashDomainTag : HashDomain → Nat
  | .chain .. => 0
  | .leaf .. => 1
  | .merkle .. => 2

@[simp]
theorem length_bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    (bytesLE byteCount value).length = byteCount := by
  simp [bytesLE]

@[simp]
theorem length_bytesLE_publicParameter (value : PublicParameter) :
    (bytesLE 18 value).length = 18 :=
  length_bytesLE 18 value

@[simp]
theorem length_bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    (bytesBE byteCount value).length = byteCount := by
  simp [bytesBE]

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

theorem bytesBE_injective (byteCount : Nat) : Function.Injective (bytesBE byteCount) := by
  intro left right heq
  have hbytes :
      (fun index : Fin byteCount =>
          UInt8.ofBitVec (left.extractLsb' (8 * (byteCount - 1 - index.val)) 8)) =
        (fun index : Fin byteCount =>
          UInt8.ofBitVec (right.extractLsb' (8 * (byteCount - 1 - index.val)) 8)) :=
    List.ofFn_injective heq
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  let byte : Fin byteCount := ⟨byteCount - 1 - bit / 8, by omega⟩
  have hbyte := congrFun hbytes byte
  have hbyteBits := congrArg UInt8.toBitVec hbyte
  have hlocal := congrArg (fun value => value.getLsbD (bit % 8)) hbyteBits
  have hmod : bit % 8 < 8 := Nat.mod_lt bit (by omega)
  have hposition : 8 * (byteCount - 1 - (byteCount - 1 - bit / 8)) + bit % 8 = bit := by
    omega
  simpa [byte, BitVec.getLsbD_extractLsb', hmod, hposition] using hlocal

@[simp]
theorem length_fieldBytes (fields : TweakFields) : (fieldBytes fields).length = 22 := by
  simp [fieldBytes]

theorem fieldBytes_injective' {t1 t2 : TweakFields} (h : fieldBytes t1 = fieldBytes t2) :
    t1 = t2 := by
  obtain ⟨type1, keyPair1, word21, word31⟩ := t1
  obtain ⟨type2, keyPair2, word22, word32⟩ := t2
  simp only [fieldBytes, List.append_assoc] at h
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨htype, h⟩ := List.append_inj h (by simp)
  obtain ⟨hkeyPair, h⟩ := List.append_inj h (by simp)
  obtain ⟨hword2, hword3⟩ := List.append_inj h (by simp)
  simp only [bytesBE_injective 1 htype, bytesBE_injective 4 hkeyPair, bytesBE_injective 4 hword2,
    bytesBE_injective 4 hword3]

theorem fieldBytes_injective : Function.Injective fieldBytes :=
  fun _ _ h => fieldBytes_injective' h

@[simp]
theorem hashDomainFields_type (domain : HashDomain) :
    (hashDomainFields domain).type = BitVec.ofNat 8 (hashDomainTag domain) := by
  cases domain <;> rfl

private theorem ofNat_eq_of_lt {w left right : Nat}
    (hleft : left < 2 ^ w) (hright : right < 2 ^ w)
    (heq : BitVec.ofNat w left = BitVec.ofNat w right) : left = right := by
  have := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hleft,
    Nat.mod_eq_of_lt hright] at this

private theorem hashDomainTag_lt (domain : HashDomain) : hashDomainTag domain < 2 ^ 8 := by
  cases domain <;> norm_num [hashDomainTag]

/-- The address fixes the domain. -/
theorem domain_eq_of_hashDomainFields_eq {left right : HashDomain}
    (heq : hashDomainFields left = hashDomainFields right) : left = right := by
  have htypeBits := congrArg TweakFields.type heq
  rw [hashDomainFields_type, hashDomainFields_type] at htypeBits
  have htag := ofNat_eq_of_lt (hashDomainTag_lt left) (hashDomainTag_lt right) htypeBits
  cases left <;> cases right <;> simp only [hashDomainTag] at htag <;> (try omega)
  case chain.chain leftIndex leftChain leftStep rightIndex rightChain rightStep =>
    have := leftIndex.isLt; have := rightIndex.isLt; have := leftChain.isLt
    have := rightChain.isLt; have := leftStep.isLt; have := rightStep.isLt
    simp only [lifetime, treeHeight, chainLength, winternitzBits, numChains] at *
    simp only [hashDomainFields, tweakFields] at heq
    have hkey := ofNat_eq_of_lt (w := 32) (by omega) (by omega) (congrArg TweakFields.keyPair heq)
    have hchain := ofNat_eq_of_lt (w := 32) (by omega) (by omega) (congrArg TweakFields.word2 heq)
    have hstep := ofNat_eq_of_lt (w := 32) (by omega) (by omega) (congrArg TweakFields.word3 heq)
    congr 1 <;> apply Fin.ext <;> omega
  case leaf.leaf leftIndex rightIndex =>
    have := leftIndex.isLt; have := rightIndex.isLt
    simp only [lifetime, treeHeight] at *
    simp only [hashDomainFields, tweakFields] at heq
    have hkey := ofNat_eq_of_lt (w := 32) (by omega) (by omega) (congrArg TweakFields.keyPair heq)
    congr 1; apply Fin.ext; omega
  case merkle.merkle leftLevel leftNode rightLevel rightNode =>
    have := leftLevel.isLt; have := rightLevel.isLt; have := leftNode.isLt; have := rightNode.isLt
    simp only [lifetime, treeHeight] at *
    simp only [hashDomainFields, tweakFields] at heq
    have hlevel := ofNat_eq_of_lt (w := 32) (by omega) (by omega) (congrArg TweakFields.word2 heq)
    have hnode := ofNat_eq_of_lt (w := 32) (by omega) (by omega) (congrArg TweakFields.word3 heq)
    congr 1 <;> apply Fin.ext <;> omega

theorem domain_eq_of_tweakableHashInput_eq (parameter : PublicParameter)
    {leftDomain rightDomain : HashDomain} {leftMessage rightMessage : HashInput}
    (heq : tweakableHashInput parameter leftDomain leftMessage =
      tweakableHashInput parameter rightDomain rightMessage) :
    leftDomain = rightDomain := by
  have hprefix := (List.append_inj heq (by simp [tweakBytes])).1
  exact domain_eq_of_hashDomainFields_eq
    (fieldBytes_injective (List.append_right_injective (bytesLE 18 parameter) hprefix))

theorem payload_eq_of_tweakableHashInput_eq (parameter : PublicParameter)
    (domain : HashDomain) {left right : HashInput}
    (heq : tweakableHashInput parameter domain left =
      tweakableHashInput parameter domain right) :
    left = right :=
  List.append_right_injective (bytesLE 18 parameter ++ tweakBytes domain) heq

@[simp]
theorem length_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = 40 + payload.length := by
  simp [tweakableHashInput, tweakBytes]
  omega

namespace Concrete

theorem messageBytes_injective : Function.Injective messageBytes :=
  HashSig.Message.toList_bytes_injective

@[simp]
theorem length_messageBytes (message : Message) : message.bytes.toList.length = 36 := by
  simp

theorem length_encodingFrame : encodingFrame.length = 28 := rfl

@[simp]
theorem length_encodingHashInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness) :
    (encodingHashInput parameter root leafIndex message randomness).length = 122 := by
  rw [encodingHashInput, List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_append, length_bytesLE 18 randomness,
    length_bytesLE 18 parameter, length_bytesLE 18 root, length_encodingFrame,
    length_messageBytes, length_bytesBE]

/-- The digest's input determines its parameter, root, leaf index, message and randomness. -/
theorem encodingHashInput_inj {parameter parameter' : PublicParameter} {root root' : Digest}
    {leafIndex leafIndex' : LeafIndex} {message message' : Message}
    {randomness randomness' : Randomness}
    (heq : encodingHashInput parameter root leafIndex message randomness =
      encodingHashInput parameter' root' leafIndex' message' randomness') :
    parameter = parameter' ∧ root = root' ∧ leafIndex = leafIndex' ∧ message = message' ∧
      randomness = randomness' := by
  simp only [encodingHashInput, List.append_assoc] at heq
  obtain ⟨hrandomness, heq⟩ := List.append_inj heq
    ((length_bytesLE 18 randomness).trans (length_bytesLE 18 randomness').symm)
  obtain ⟨hparameter, heq⟩ := List.append_inj heq
    ((length_bytesLE 18 parameter).trans (length_bytesLE 18 parameter').symm)
  obtain ⟨hroot, heq⟩ := List.append_inj heq
    ((length_bytesLE 18 root).trans (length_bytesLE 18 root').symm)
  obtain ⟨_, heq⟩ := List.append_inj heq rfl
  obtain ⟨hmessage, hleafIndex⟩ := List.append_inj heq
    ((length_messageBytes message).trans (length_messageBytes message').symm)
  have hindex := congrArg BitVec.toNat (bytesBE_injective 4 hleafIndex)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show leafIndex.val < 2 ^ 32 from leafIndex.isLt),
    Nat.mod_eq_of_lt (show leafIndex'.val < 2 ^ 32 from leafIndex'.isLt)] at hindex
  exact ⟨bytesLE_injective 18 hparameter, bytesLE_injective 18 hroot, Fin.ext hindex,
    messageBytes_injective hmessage, bytesLE_injective 18 hrandomness⟩

/-- The digest's `122` bytes are no addressed input whose payload does not have `82` bytes. -/
theorem encodingHashInput_ne_tweakableHashInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness)
    (parameter' : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hpayload : payload.length ≠ 82) :
    encodingHashInput parameter root leafIndex message randomness ≠
      tweakableHashInput parameter' domain payload := by
  intro heq
  have := congrArg List.length heq
  simp only [length_encodingHashInput, length_tweakableHashInput] at this
  omega

@[simp]
theorem length_valueBytes (value : Digest) : (valueBytes value).length = 18 :=
  length_bytesLE 18 value

theorem valueBytes_injective : Function.Injective valueBytes :=
  bytesLE_injective 18

@[simp]
theorem length_leafPayload (endpoints : ChainIndex → Digest) :
    (leafPayload endpoints).length = 1296 := by
  rw [leafPayload, List.length_flatMap, List.map_ofFn]
  simp only [Function.comp_def, length_valueBytes, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

@[simp]
theorem length_nodePayload (left right : Digest) : (nodePayload left right).length = 36 := by
  simp [nodePayload]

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

theorem leafPayload_injective : Function.Injective leafPayload := by
  intro left right heq
  apply List.ofFn_injective
  exact flatMap_injective_of_eq_length valueBytes valueBytes_injective 18
    length_valueBytes (by simp) heq

theorem nodePayload_injective :
    Function.Injective fun input : Digest × Digest => nodePayload input.1 input.2 := by
  rintro ⟨leftFirst, leftSecond⟩ ⟨rightFirst, rightSecond⟩ heq
  obtain ⟨hfirst, hsecond⟩ := List.append_inj heq
    ((length_valueBytes leftFirst).trans (length_valueBytes rightFirst).symm)
  exact Prod.ext (valueBytes_injective hfirst) (valueBytes_injective hsecond)

namespace CacheView

theorem digestAt_eq_of_cache_eq_some {cache : QueryCache HashSpec} {input : HashInput}
    {output : HashOutput} (hcache : cache input = some output) :
    digestAt cache input = truncateHash output := by
  simp [digestAt, hcache]

theorem encodingInput_cached_of_decode_some
    (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (encodingHash cache parameter root leafIndex (message, randomness)) = some encoding) :
    ∃ output, cache (encodingInput parameter root leafIndex (message, randomness)) = some output := by
  cases hcache : cache (encodingInput parameter root leafIndex (message, randomness)) with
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

/-- Serialized encoding inputs are separated by leaf index as well as by message and randomness. -/
theorem encodingInput_eq_iff (parameter : PublicParameter) (root : Digest)
    (leftLeafIndex rightLeafIndex : LeafIndex) (left right : Message × Randomness) :
    encodingInput parameter root leftLeafIndex left =
        encodingInput parameter root rightLeafIndex right ↔
      leftLeafIndex = rightLeafIndex ∧ left = right := by
  constructor
  · intro heq
    obtain ⟨-, -, hleafIndex, hmessage, hrandomness⟩ := Concrete.encodingHashInput_inj heq
    exact ⟨hleafIndex, Prod.ext hmessage hrandomness⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem encodingInput_injective (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) :
    Function.Injective (encodingInput parameter root leafIndex) :=
  fun _ _ heq => ((encodingInput_eq_iff parameter root leafIndex leafIndex _ _).mp heq).2

theorem leafIndex_eq_of_encodingInput_eq (parameter : PublicParameter) (root : Digest)
    {leftLeafIndex rightLeafIndex : LeafIndex} {left right : Message × Randomness}
    (heq : encodingInput parameter root leftLeafIndex left =
      encodingInput parameter root rightLeafIndex right) :
    leftLeafIndex = rightLeafIndex :=
  (encodingInput_eq_iff parameter root leftLeafIndex rightLeafIndex left right).mp heq |>.1

/-- An encoding input is no chain, leaf or node input. -/
theorem encodingInput_ne_tweakableHashInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (input : Message × Randomness) (parameter' : PublicParameter)
    (domain : HashDomain) (payload : HashInput) (hpayload : payload.length ≠ 82) :
    encodingInput parameter root leafIndex input ≠ tweakableHashInput parameter' domain payload :=
  Concrete.encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ hpayload

theorem chainInput_injective (parameter : PublicParameter) (leafIndex : LeafIndex)
    (chain : ChainIndex) (position : ChainStep) :
    Function.Injective (chainInput parameter leafIndex chain position) := by
  intro left right heq
  apply Concrete.valueBytes_injective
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
