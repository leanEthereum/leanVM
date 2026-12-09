module

public import XmssSecurity.Proof.Bridge.Seed
public import XmssSecurity.Proof.ForgeryCases
public import LeanXmss.Statement
public import LeanXmss.Code
public import XmssSecurity.Proof.Deterministic.Inputs
public import XmssSecurity.Proof.ConsistentQueryBound
public import XmssSecurity.Proof.BoundedFirstLaneCoupling
public import XmssSecurity.Proof.CappedEncodingGameTrace
public import XmssSecurity.Proof.ChainTableTrajectories

/-!
# Own second lane

In parts:

* From the clean table game to the model
* The real game's hash calls
* The number of codewords
* The adversary phase with a ghost query count
* The partner potential
* The selection law of the scan signer
* One encoding query and the partner potential
* Per-leaf bookkeeping of the adversary phase
* The potentials of the adversary phase
* A signing request at an unsigned leaf index
* The adversary phase, query by query
* One key: the cached-selection collision against the encoding queries
* A cached-selection collision is a pre-signing or a post-signing bad event
* Lane 2 at the adversary's own count
-/

@[expose] public section

/-!
## From the clean table game to the model

The randomizer table is independent of key generation. For each key, memoizing the adversary and
drawing the table lazily turns the table signer into the model's signer, and the key distribution is
the model's: the clean table game is at most the model's game against the memoized adversary, and the
real budget bounds the model's calls after key generation.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

/-- The model's adversary: the statement's, translated and memoized. -/
noncomputable def modelAdversary (adversary : LeanXmss.Security.Adversary) : Adversary :=
  memoAdversary (toModelAdversary adversary)

/-- The clean game with the model's signer. -/
noncomputable def refGame (adversary : LeanXmss.Security.Adversary) : ProbComp Bool := do
  let d ← drawDerivations
  let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
  (simulateQ romImpl (Seeded.gameRest Concrete.scheme (modelAdversary adversary)
    (modelPublicKey d p.1) (modelSecretKey d p.1))).run' p.2

private theorem prob_bind_mono {α : Type} {mx : ProbComp α} {f g : α → ProbComp Bool}
    (h : ∀ a ∈ support mx, Pr{let x ← f a}[x = true] ≤ Pr{let x ← g a}[x = true]) :
    Pr{let x ← mx >>= f}[x = true] ≤ Pr{let x ← mx >>= g}[x = true] :=
  prEvent_bind_mono_of_forall_le_of_support mx f g _ _ h

theorem cleanGame_le_ref (adversary : LeanXmss.Security.Adversary) :
    Pr{let x ← cleanGame adversary}[x = true] ≤ Pr{let x ← refGame adversary}[x = true] := by
  unfold cleanGame refGame drawDerivations modelAdversary
  simp only [bind_assoc, pure_bind, honestRun, modelSecretKey, modelPublicKey, Derivations.parameter,
    secret_eq]
  refine prob_bind_mono fun param _ => prob_bind_mono fun ots _ => ?_
  conv_rhs => rw [(evalDist_drop_randomizers _).prEvent_eq (· = true)]
  conv_lhs => rw [(OracleComp.EvalDistEq.bind_bind_swap _ _ _).prEvent_eq (· = true)]
  refine prob_bind_mono fun p _ => ?_
  calc _ ≤ Pr{let x ← (sampleRandomizerOutputs >>= fun rnd => (simulateQ romImpl (Seeded.gameRest
        (tableScheme rnd) (memoAdversary (toModelAdversary adversary)) ⟨p.1.1, truncateHash param⟩
          (Concrete.precomputedSecretKey (truncateHash param) p.1.1 (startsEquiv LeafIndex ots).2
            (hashCacheOfLog p.1.2)))).run' p.2)}[x = true] :=
        prob_bind_mono fun rnd _ => prob_table_le_memo _ _ _ _ _
    _ = _ := (evalDist_table_memo _ _ _ _).prEvent_eq (· = true)

theorem refGame_eq (adversary : LeanXmss.Security.Adversary) :
    Pr{let x ← refGame adversary}[x = true] = forgeAdvantage Concrete.scheme (modelAdversary adversary) := by
  unfold refGame forgeAdvantage gameCore
  refine ((evalDist_keygen (fun pk sk cache => (simulateQ romImpl (Seeded.gameRest Concrete.scheme
    (modelAdversary adversary) pk sk)).run' cache)).prEvent_eq (· = true)).trans
      (congrArg (fun mx : ProbComp Bool => Pr{let x ← mx}[x = true]) ?_)
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rfl

/-! ## Budget -/

end XmssSecurity.Bridge
end

@[expose] public section

/-!
## The real game's hash calls

Static bounds on the real scheme's hash calls: key generation makes `keygenQueries`, a signature at
most `realSignCalls` (its `2^32` randomizer trials and the path it rebuilds), and verification
`realVerifyCalls`. With the adversary's own calls and requests bounded, so is the whole game.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

set_option backward.isDefEq.respectTransparency false

local notation "RH" => OracleComp LeanXmss.HashSpec

/- A tree node at the literal height `32` unfolds to `2^32` leaves under `whnf`. -/
attribute [local irreducible] LeanXmss.logLifetime

theorem QueryCount.total {ι : Type} {spec : OracleSpec ι} {α : Type} {c : OracleComp spec α} {n : Nat}
    (h : QueryCount c n) : IsTotalQueryBound c n := by
  induction h with
  | pure a => exact isQueryBound_pure _ _ _ _
  | query x next n _ ih =>
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨Nat.succ_pos _, fun a => by simpa using ih a⟩

theorem tbind {ι : Type} {spec : OracleSpec ι} {α β : Type} {first : OracleComp spec α}
    {next : α → OracleComp spec β} {a b n : Nat}
    (h1 : IsTotalQueryBound first a) (h2 : ∀ value, IsTotalQueryBound (next value) b) (h : a + b ≤ n) :
    IsTotalQueryBound (first >>= next) n :=
  (isTotalQueryBound_bind h1 h2).mono h

theorem tpure {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α) (n : Nat) :
    IsTotalQueryBound (pure a : OracleComp spec α) n :=
  isQueryBound_pure _ _ _ _

theorem total_thWithHash (parameter : PublicParameter) (fields : LeanXmss.AddressFields)
    (payload : HashInput) :
    IsTotalQueryBound (LeanXmss.Verification.thWithHash parameter fields payload : RH HashSig.Digest) 1 := by
  unfold LeanXmss.Verification.thWithHash
  have h := (queryCount_oracleHash (LeanXmss.thInput parameter fields payload)).bind
    (f := fun output => (pure (HashSig.truncateHash output) : OracleComp HashSpec HashSig.Digest))
    fun _ => QueryCount.pure _
  exact h.total

theorem total_realChainWalk (parameter : PublicParameter)
    (key : LeanXmss.LeafIndex) (chain : ChainIndex) (start steps : Nat)
    (hsteps : start + steps ≤ chainLength - 1) (value : Digest) :
    IsTotalQueryBound (LeanXmss.Verification.chainWalkWithHash parameter key chain start steps value :
      RH HashSig.Digest) 3 :=
  (queryCount_realChainWalk parameter key chain start steps hsteps value).total.mono (by
    simp only [chainLength, winternitzBits] at hsteps; omega)

theorem total_chains {f : LeanXmss.ChainIndex → RH HashSig.Digest} (h : ∀ chain, IsTotalQueryBound (f chain) 3) :
    IsTotalQueryBound (HashSig.OverPermutation.sequenceFin f) 216 := by
  rw [sequenceFin_eq]
  exact total_sequenceFin 3 f h

/-- The hash calls of a real one-time signature: the trials, then the secrets and chains. -/
theorem total_otsSignFrom (parameter : PublicParameter) (root : Digest) (key : LeanXmss.LeafIndex)
    (seed : SchemeSeed) (message : HashSig.Message) (base : HashSig.Randomizer) :
    ∀ attempts trial, IsTotalQueryBound (LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash parameter
      root key seed message base attempts trial : RH _) (attempts + 288)
  | 0, _ => tpure _ _
  | attempts + 1, trial => by
      rw [LeanXmss.KeyGenerationAndSigning.otsSignFromWithHash_succ]
      refine tbind (queryCount_messageDigest parameter root key message
        (base + BitVec.ofNat HashSig.digestBits trial)).total (b := attempts + 288)
        (fun digest => ?_) (by omega)
      split
      · refine tbind (queryCount_otsSecrets parameter key seed).total (b := 216) (fun secrets => ?_)
          (by omega)
        refine tbind (total_chains fun chain => total_realChainWalk _ _ _ 0 _ ?_ _) (b := 0)
          (fun _ => tpure _ _) le_rfl
        have := (‹LeanXmss.Encoding› chain).isLt
        simp only [HashSig.chainLength, HashSig.winternitzBits, chainLength, winternitzBits] at this ⊢
        omega
      · exact total_otsSignFrom parameter root key seed message base attempts (trial + 1)

theorem nodeQueries_le {level : Nat} (h : level ≤ 32) : nodeQueries level ≤ nodeQueries 32 := by
  have hp : 2 ^ level ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h
  have h1 : 1 ≤ 2 ^ level := Nat.one_le_two_pow
  simp only [nodeQueries]
  have := Nat.mul_le_mul_right (72 + 216 + 1) hp
  omega

theorem total_treeNode (parameter : PublicParameter) (seed : SchemeSeed) :
    ∀ (level node : Nat), level ≤ 32 →
    IsTotalQueryBound (LeanXmss.KeyGenerationAndSigning.treeNodeWithHash parameter seed level node :
      RH HashSig.Digest) (nodeQueries 32) := fun level node h =>
  (queryCount_realTreeNode parameter seed level node).total.mono (nodeQueries_le h)

theorem total_treePath (parameter : PublicParameter) (seed : SchemeSeed)
    (key : LeanXmss.LeafIndex) :
    IsTotalQueryBound (LeanXmss.KeyGenerationAndSigning.treePathWithHash parameter seed key :
      RH (Fin LeanXmss.logLifetime → HashSig.Digest)) (32 * nodeQueries 32) := by
  unfold LeanXmss.KeyGenerationAndSigning.treePathWithHash
  rw [sequenceFin_eq]
  refine (total_sequenceFin (nodeQueries 32) _ fun level =>
    total_treeNode _ _ _ _ (by have := level.isLt; simp only [LeanXmss.logLifetime] at this; omega)).mono ?_
  simp only [LeanXmss.logLifetime, le_refl]

/-- A real signature: the randomizer, the trials, the chains and the path. -/
def realSignCalls : Nat := 1 + (2 ^ 32 + 288) + 32 * nodeQueries 32

theorem total_signWithHash (secretKey : LeanXmss.SchemeSeedKey) (index : LeanXmss.LeafIndex)
    (message : HashSig.Message) :
    IsTotalQueryBound (LeanXmss.KeyGenerationAndSigning.signWithHash secretKey index message :
      RH (Option LeanXmss.SignatureFields)) realSignCalls := by
  unfold LeanXmss.KeyGenerationAndSigning.signWithHash LeanXmss.KeyGenerationAndSigning.otsSignWithHash
  rw [bind_assoc]
  refine tbind (total_thWithHash _ _ _) (b := (2 ^ 32 + 288) + 32 * nodeQueries 32) (fun base => ?_)
    (by simp only [realSignCalls]; omega)
  refine tbind (total_otsSignFrom _ _ _ _ _ _ _ _) (b := 32 * nodeQueries 32) (fun result => ?_)
    le_rfl
  split
  · exact tbind (total_treePath _ _ _) (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

theorem queryCount_keygen (secretKey : LeanXmss.SecretKey) :
    QueryCount (LeanXmss.KeyGenerationAndSigning.keygenWithHash secretKey : RH _)
      keygenQueries := by
  rw [keygen_eq, show keygenQueries = 1 + (keygenQueries - 1) by decide]
  have h := (queryCount_oracleHash (LeanXmss.seedTag ++ secretKey.bytes.toList)).bind
    (f := realKeygen) fun seed => queryCount_realKeygen seed
  exact h

/-! ## Verification -/

theorem total_treeFold (parameter : PublicParameter) (key : LeanXmss.LeafIndex)
    (path : Fin LeanXmss.logLifetime → HashSig.Digest) :
    ∀ (levels : Nat) (value : HashSig.Digest),
      IsTotalQueryBound (LeanXmss.Verification.treeFoldWithHash parameter key path levels value :
        RH HashSig.Digest) levels
  | 0, _ => tpure _ _
  | levels + 1, value => by
      rw [LeanXmss.Verification.treeFold_eq_succ]
      refine tbind (total_treeFold parameter key path levels value) (b := 1) (fun current => ?_) le_rfl
      dsimp only
      split <;> exact (queryCount_realHash _ _ _).total

theorem total_otsLeaf (parameter : PublicParameter) (root : Digest) (key : LeanXmss.LeafIndex)
    (message : HashSig.Message) (randomness : HashSig.Randomizer)
    (values : LeanXmss.ChainIndex → HashSig.Digest) :
    IsTotalQueryBound (LeanXmss.Verification.otsLeafWithHash parameter root key message randomness
      values : RH (Option HashSig.Digest)) (1 + (216 + 1)) := by
  unfold LeanXmss.Verification.otsLeafWithHash
  refine tbind (queryCount_messageDigest parameter root key message randomness).total
    (b := 216 + 1) (fun digest => ?_) le_rfl
  split
  · refine tbind (total_chains fun chain => total_realChainWalk _ _ _ _ _ ?_ _) (b := 1)
      (fun endpoints => ?_) le_rfl
    · have := (‹LeanXmss.Encoding› chain).isLt
      simp only [HashSig.chainLength, HashSig.winternitzBits, chainLength, winternitzBits] at this ⊢
      omega
    · exact tbind (queryCount_realHash _ _ _).total (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

/-- Verification: the digest, the chains, the leaf and the path. -/
def realVerifyCalls : Nat := 1 + (216 + 1) + 32

theorem total_verifyWithHash (publicKey : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (signature : LeanXmss.SignatureFields) :
    IsTotalQueryBound (LeanXmss.Verification.verifyWithHash publicKey message signature : RH Bool)
      realVerifyCalls := by
  unfold LeanXmss.Verification.verifyWithHash
  refine tbind (total_otsLeaf _ _ _ _ _ _) (b := 32) (fun leaf => ?_) le_rfl
  split
  · refine tbind ((total_treeFold _ _ _ _ _).mono (show LeanXmss.logLifetime ≤ 32 by
      simp only [LeanXmss.logLifetime, le_refl])) (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

/-! ## The real game -/

theorem realOwn_iff (t : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain) :
    (t matches .inl (.inr _)) = true ↔ OnWorld IsWorldHashQuery t := by
  rcases t with (_ | _) | _ <;> simp [OnWorld, IsWorldHashQuery]

theorem real_forward_bound (t : LeanXmss.OracleWorld.Domain) :
    IsQueryBoundP ((QueryImpl.ofLift LeanXmss.OracleWorld
        (WriterT (QueryLog LeanXmss.SigningOracleSpecFields)
          (OracleComp LeanXmss.OracleWorld))) t).run
      IsWorldHashQuery (if IsWorldHashQuery t then 1 else 0) := by
  change IsQueryBoundP ((fun a => (a, (∅ : QueryLog LeanXmss.SigningOracleSpecFields))) <$>
    (liftM (LeanXmss.OracleWorld.query t) : OracleComp LeanXmss.OracleWorld _)) IsWorldHashQuery _
  rw [isQueryBoundP_map_iff, ← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
  refine ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
  by_cases h : IsWorldHashQuery t <;> simp [h]

theorem real_signing_bound (secretKey : LeanXmss.SchemeSeedKey) (request : LeanXmss.SigningRequest) :
    IsQueryBoundP (LeanXmss.Security.signingOracle secretKey request).run IsWorldHashQuery realSignCalls := by
  simp only [LeanXmss.Security.signingOracle, QueryImpl.withLogging_apply]
  simp [WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell]
  exact isQueryBoundP_liftM_of_total _ _ (total_signWithHash _ _ _)

/-- The real game's hash calls: key generation, the adversary's own, its requests' and verification. -/
theorem realGame_bound (adversary : LeanXmss.Security.Adversary) (q s : Nat)
    (hadv : LeanXmss.Security.AdversaryHashQueryBound adversary q)
    (hsign : LeanXmss.Security.SigningRequestBound adversary s) :
    IsQueryBoundP (LeanXmss.Security.gameCore adversary : OracleComp OracleWorld Bool) IsWorldHashQuery
      (keygenQueries + (q + s * realSignCalls) + realVerifyCalls) := by
  unfold LeanXmss.Security.gameCore
  rw [show keygenQueries + (q + s * realSignCalls) + realVerifyCalls =
    0 + (keygenQueries + ((q + s * realSignCalls) + (realVerifyCalls + 0))) by omega]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_probComp _ _) fun seed _ => ?_
  refine isQueryBoundP_bind (isQueryBoundP_liftM_of_total _ _ (queryCount_keygen seed).total) fun keys _ => ?_
  obtain ⟨publicKey, secretKey⟩ := keys
  refine isQueryBoundP_bind (isQueryBoundP_simulateQ_writer_run IsWorldHashQuery _ realSignCalls
    real_forward_bound (real_signing_bound secretKey) _ q s
    ((isQueryBoundP_congr_pred realOwn_iff).mp (hadv _))
    ((isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp [OnSecond]).mp (hsign _)))
    fun result _ => ?_
  obtain ⟨forgery, log⟩ := result
  exact isQueryBoundP_bind (isQueryBoundP_liftM_of_total _ _ (total_verifyWithHash _ _ _)) fun _ _ =>
    isQueryBoundP_pure _ _ _

theorem realGame_hasHashQueryBound (adversary : LeanXmss.Security.Adversary) (q s : Nat)
    (hadv : LeanXmss.Security.AdversaryHashQueryBound adversary q)
    (hsign : LeanXmss.Security.SigningRequestBound adversary s) :
    LeanXmss.Security.HasHashQueryBound adversary (keygenQueries + (q + s * realSignCalls) + realVerifyCalls) := by
  intro result hresult
  have h := hashQueryBound_of_isQueryBoundP _ _ (realGame_bound adversary q s hadv hsign) ∅
  simp only [HashQueryBound, simulateQ_countHashQueries] at h
  exact h result hresult

end XmssSecurity.Bridge
end

@[expose] public section

/-!
## The number of codewords

`validDigests` is in bijection with the digit words of sum `T`, which `LeanXmss.Code` counts.
-/

namespace XmssSecurity.TargetSum

set_option maxRecDepth 4000 in
/-- A codeword is determined by its digits. -/
theorem validDigests_card_eq :
    validDigests.card = (Finset.univ.filter Valid : Finset Encoding).card := by
  apply Finset.card_bij (fun d _ => digestEncoding d)
  · intro d hd
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hd).2
    have h := decodeDigest_eq_some_iff.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 ▸ h.2⟩
  · intro d _ d' _ he
    exact digestEncoding_injective he
  · intro x hx
    obtain ⟨d, hd⟩ := digestEncoding_surjective x
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      x, decodeDigest_eq_some_iff.mpr ⟨hd, (Finset.mem_filter.mp hx).2⟩⟩, hd⟩

set_option maxRecDepth 4000 in
/-- The two libraries' digit words of sum `T` are the same set. -/
theorem card_valid_eq_codeCount :
    (Finset.univ.filter Valid : Finset Encoding).card =
      Common.Codeword.codeCount HashSig.chainLength LeanXmss.chainCount LeanXmss.targetSum := by
  have hv : ∀ x : Encoding, Valid x ↔ ∑ i, (x i).val = LeanXmss.targetSum := fun _ => by
    unfold Valid sum
    exact Iff.rfl
  unfold Common.Codeword.codeCount
  exact Finset.card_bij (fun x _ => x)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => h)
    (fun x hx =>
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv x).mpr (Finset.mem_filter.mp hx).2⟩, rfl⟩)

theorem validDigests_card :
    validDigests.card = 171599407929672932648141304823101934536 := by
  rw [validDigests_card_eq, card_valid_eq_codeCount, LeanXmss.Codeword.codeCount_target]

theorem two_pow_123_le_validDigests_card : 2 ^ 123 ≤ validDigests.card := by
  rw [validDigests_card]; norm_num

theorem validDigests_card_le_two_pow_128 : validDigests.card ≤ 2 ^ 128 := by
  rw [validDigests_card]; norm_num

end XmssSecurity.TargetSum
end

@[expose] public section

/-!
## The adversary phase with a ghost query count

The traced handler `cappedCacheTracedMappedAdversaryImpl`, extended with a count of the
adversary's own hash queries (`impl`, `tick`), its steps through the source handler, and the cost
`overBudget` of a hash query made once the budget is spent. `OwnSecondLane` proves that cost zero
under the adversary's hash-query bound (`expectedSimulatedCost_overBudget`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Ghost

/-- A hash query of the adversary. -/
def IsAdvHash : (OracleWorld + SigningSpec).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

noncomputable instance : DecidablePred IsAdvHash := Classical.decPred _

/-- An encoding query of the adversary. -/
def IsAdvEncoding (parameter : PublicParameter) (root : Digest) :
    (OracleWorld + SigningSpec).Domain → Prop
  | .inl input => CappedEncodingMonitor.IsEncodingHashQuery parameter root input
  | .inr _ => False

noncomputable instance (parameter : PublicParameter) (root : Digest) :
    DecidablePred (IsAdvEncoding parameter root) :=
  Classical.decPred _

abbrev State := (QueryCache HashSpec × SigningCacheTrace) × ℕ

/-- The count after a query. -/
noncomputable def tick (input : (OracleWorld + SigningSpec).Domain) (k : ℕ) : ℕ :=
  if IsAdvHash input then k + 1 else k

/-- The traced handler with the ghost count of adversary hash queries. -/
noncomputable def impl (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec) (StateT State ProbComp) :=
  QueryImpl.extendState (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    fun input _ _ _ k => tick input k

variable (publicKey : PublicKey) (secretKey : SecretKey)

theorem impl_run (input : (OracleWorld + SigningSpec).Domain) (cache : QueryCache HashSpec)
    (trace : SigningCacheTrace) (k : ℕ) :
    (impl publicKey secretKey input).run ((cache, trace), k) =
      (fun r => (r.1, ((r.2, signingCacheTraceUpdate input cache r.1 r.2 trace), tick input k))) <$>
        (simulateQ romImpl (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey input)).run
          cache := by
  rw [impl, QueryImpl.extendState_apply, cappedCacheTracedMappedAdversaryImpl,
    QueryImpl.extendState_apply, CappedEncodingMonitor.cappedUnloggedMappedAdversaryImpl_eq_source_compose]
  simp only [QueryImpl.apply_compose, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

theorem source_world (input : OracleWorld.Domain) :
    cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey (.inl input) =
      liftM (OracleWorld.query input) := rfl

theorem source_sign (request : SignRequest) :
    cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey (.inr request) =
      Concrete.scheme.sign secretKey request.leafIndex request.message := rfl

theorem simulateQ_source_world (input : OracleWorld.Domain) (cache : QueryCache HashSpec) :
    (simulateQ romImpl (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey (.inl input))).run
      cache = (romImpl input).run cache := by
  rw [source_world]
  change (simulateQ romImpl (liftM (OracleWorld.query input) :
    OracleComp OracleWorld (OracleWorld.Range input))).run cache = _
  rw [simulateQ_spec_query]

theorem expect_world (input : OracleWorld.Domain) (cache : QueryCache HashSpec)
    (trace : SigningCacheTrace) (k : ℕ) (F : State → ℝ≥0∞) :
    ∑' r, Pr{let x ← (impl publicKey secretKey (.inl input)).run ((cache, trace), k)}[x = r] * F r.2 =
      ∑' r, Pr{let x ← (romImpl input).run cache}[x = r] * F ((r.2, trace), tick (.inl input) k) := by
  rw [impl_run, OracleComp.tsum_prEvent_map_mul, simulateQ_source_world]
  rfl

theorem expect_sign (request : SignRequest) (cache : QueryCache HashSpec)
    (trace : SigningCacheTrace) (k : ℕ) (F : State → ℝ≥0∞) :
    ∑' r, Pr{let x ← (impl publicKey secretKey (.inr request)).run ((cache, trace), k)}[x = r] * F r.2 =
      ∑' r, Pr{let x ← ((simulateQ romImpl (Concrete.scheme.sign secretKey request.leafIndex
          request.message)).run cache)}[x = r] *
        F ((r.2, trace ++ [⟨request, r.1, cache, r.2⟩]), k) := by
  rw [impl_run, OracleComp.tsum_prEvent_map_mul]
  simp [tick, IsAdvHash, signingCacheTraceUpdate, source_sign]

theorem mem_support_world {input : OracleWorld.Domain} {cache : QueryCache HashSpec}
    {trace : SigningCacheTrace} {k : ℕ} {r}
    (hr : r ∈ support ((impl publicKey secretKey (.inl input)).run ((cache, trace), k))) :
    ∃ r0 ∈ support ((romImpl input).run cache), r = (r0.1, ((r0.2, trace), tick (.inl input) k)) := by
  rw [impl_run, support_map, simulateQ_source_world] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  exact ⟨r0, hr0, rfl⟩

theorem mem_support_sign {request : SignRequest} {cache : QueryCache HashSpec}
    {trace : SigningCacheTrace} {k : ℕ} {r}
    (hr : r ∈ support ((impl publicKey secretKey (.inr request)).run ((cache, trace), k))) :
    ∃ r0 ∈ support ((simulateQ romImpl (Concrete.scheme.sign secretKey request.leafIndex
        request.message)).run cache),
      r = (r0.1, ((r0.2, trace ++ [⟨request, r0.1, cache, r0.2⟩]), k)) := by
  rw [impl_run, support_map] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  exact ⟨r0, hr0, by simp [tick, IsAdvHash, signingCacheTraceUpdate]⟩

/-- Forgetting the count gives the source game's adversary run. -/
theorem impl_run_proj {α : Type _} (computation : OracleComp (OracleWorld + SigningSpec) α)
    (cache : QueryCache HashSpec) :
    (fun r => (r.1, r.2.1.1)) <$> (simulateQ (impl publicKey secretKey) computation).run ((cache, []), 0) =
      (simulateQ romImpl (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
        computation)).run cache := by
  rw [← CappedEncodingMonitor.cappedUnloggedMappedAdversary_simulateQ_run_eq_source,
    ← cappedCacheTracedMappedAdversaryImpl_cache_projection publicKey secretKey computation cache [],
    ← OracleComp.extendState_run_proj_eq (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
      (fun input _ _ _ k => tick input k) computation (cache, []) 0, Functor.map_map]
  rfl

theorem simulateQ_source_query_bind {α : Type _} (input : (OracleWorld + SigningSpec).Domain)
    (next : (OracleWorld + SigningSpec).Range input → OracleComp (OracleWorld + SigningSpec) α) :
    simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
        (liftM ((OracleWorld + SigningSpec).query input) >>= next) =
      cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey input >>= fun r =>
        simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey) (next r) := by
  simp [simulateQ_bind]

/-- The cost of an adversary hash query made with the budget `Q` spent. -/
noncomputable def overBudget (Q : ℕ) (input : (OracleWorld + SigningSpec).Domain) (s : State) : ℝ≥0∞ :=
  if IsAdvHash input ∧ Q ≤ s.2 then ⊤ else 0

end XmssSecurity.Ghost
end

@[expose] public section

/-!
## The partner potential

For one leaf index, the cached encoding inputs `(message, randomness)` and the scan walk on each
message's line of randomizers. A cached input is a hit when its digest is valid; it is partnered when
another cached input of the same leaf index has the same digest. `W y` is the start mass the scan
carries to `y`, `Φ` the mass of the partnered hits and `H` the mass of all hits.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Partner

open Common.LoopWalk LoopWalk

/-- The probability that a fresh uniform output truncates to a valid digest. -/
noncomputable def landing : ℝ≥0∞ :=
  (TargetSum.validDigests.card : ℝ≥0∞) * ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹

/-- The successor of a randomizer. -/
def nextRand : Equiv.Perm Randomness := Equiv.addRight 1

abbrev Position := Message × Randomness

variable (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)

def input (y : Position) : HashInput :=
  Concrete.CacheView.encodingInput parameter root leafIndex y

noncomputable def status (y : Position) : St :=
  match cache (input parameter root leafIndex y) with
  | none => .fresh
  | some output => if TargetSum.ValidDigest (truncateHash output) then .hit else .miss

def IsHit (y : Position) : Prop :=
  ∃ output, cache (input parameter root leafIndex y) = some output ∧
    TargetSum.ValidDigest (truncateHash output)

def IsPartnered (y : Position) : Prop :=
  ∃ output, cache (input parameter root leafIndex y) = some output ∧
    TargetSum.ValidDigest (truncateHash output) ∧
    ∃ z ≠ y, ∃ other, cache (input parameter root leafIndex z) = some other ∧
      truncateHash other = truncateHash output

/-- The start mass the scan on `y`'s message carries to `y`. -/
noncomputable def W (y : Position) : ℝ≥0∞ :=
  ∑ r, reach nextRand landing (fun ρ => status cache parameter root leafIndex (y.1, ρ)) y.2
    signingAttemptLimit r

open Classical in
noncomputable def Φ : ℝ≥0∞ :=
  ∑ y, if IsPartnered cache parameter root leafIndex y then W cache parameter root leafIndex y else 0

open Classical in
noncomputable def H : ℝ≥0∞ :=
  ∑ y, if IsHit cache parameter root leafIndex y then W cache parameter root leafIndex y else 0

open Classical in
/-- The cached inputs of the leaf index. -/
noncomputable def C : Nat :=
  (Finset.univ.filter fun y : Position => (cache (input parameter root leafIndex y)).isSome).card

open Classical in
/-- The cached hits of the leaf index. -/
noncomputable def V : Nat :=
  (Finset.univ.filter fun y : Position => IsHit cache parameter root leafIndex y).card

end XmssSecurity.Partner
end

@[expose] public section

/-!
## The selection law of the scan signer

For one message and one cache, the scan `base, base + 1, ...` of
`Concrete.precomputedSignBoundedAttempts` returns a cached hit `y` with exactly the probability
`reach nextRand landing (scanStatus ...) y A base` of `LoopWalk`: a fresh position lands with
probability `landing`, and the cache grows only at positions the walk has left and, within
`2^144` attempts, never revisits.
-/

namespace XmssSecurity

theorem card_randomness : Fintype.card Randomness = 2 ^ randomnessBits := by
  simp

end XmssSecurity

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Scan

open Common.LoopWalk LoopWalk

/-- The probability that a uniform oracle answer truncates to a valid digest. -/
noncomputable def landing : ℝ≥0∞ :=
  (TargetSum.validDigests.card : ℝ≥0∞) / 2 ^ digestBits

theorem probEvent_landing :
    Pr{let output ← $ᵗ HashOutput}[TargetSum.ValidDigest (truncateHash output)] =
      landing := by
  have h := Rom.evalDist_truncate_uniformHashOutput.prEvent_eq TargetSum.ValidDigest
  rw [prEvent_map] at h
  rw [h, SampleableType.prEvent_uniformSample]
  have hcard : Fintype.card Digest = 2 ^ digestBits := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- What an attempt at `randomness` returns for the oracle answer `output`. -/
noncomputable def attemptResult (secretKey : SecretKey) (leafIndex : LeafIndex) (randomness : Randomness)
    (output : HashOutput) : Option Signature :=
  (TargetSum.decodeDigest (truncateHash output)).map
    (Concrete.precomputedSignWithEncoding secretKey leafIndex randomness)

theorem attempt_run (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (cache : QueryCache HashSpec) :
    (simulateQ randomOracle (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature))).run cache =
      (fun z => (attemptResult secretKey leafIndex randomness z.1, z.2)) <$>
        (randomOracle (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex
          (message, randomness))).run cache := by
  unfold Concrete.precomputedSignAttempt Concrete.encodingHash Concrete.oracleHash
  simp only [simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  simp [-QueryImpl.withCaching_apply, Concrete.CacheView.encodingInput]
  refine bind_congr fun z => ?_
  cases h : TargetSum.decodeDigest (truncateHash z.1) <;> simp [attemptResult, h]

theorem probEvent_not_landing :
    Pr{let output ← $ᵗ HashOutput}[¬TargetSum.ValidDigest (truncateHash output)] =
      1 - landing := by
  rw [OracleComp.prEvent_not_eq_one_sub, probEvent_landing]

theorem attemptResult_of_not_valid (secretKey : SecretKey) (leafIndex : LeafIndex)
    (randomness : Randomness) {output : HashOutput}
    (h : ¬TargetSum.ValidDigest (truncateHash output)) :
    attemptResult secretKey leafIndex randomness output = none := by
  unfold attemptResult
  cases hd : TargetSum.decodeDigest (truncateHash output) with
  | none => rfl
  | some encoding => exact absurd ⟨encoding, hd⟩ h

theorem attemptResult_of_valid (secretKey : SecretKey) (leafIndex : LeafIndex)
    (randomness : Randomness) {output : HashOutput}
    (h : TargetSum.ValidDigest (truncateHash output)) :
    ∃ signature, attemptResult secretKey leafIndex randomness output = some signature ∧
      signature.randomness = randomness := by
  obtain ⟨encoding, he⟩ := h
  exact ⟨Concrete.precomputedSignWithEncoding secretKey leafIndex randomness encoding,
    by simp [attemptResult, he], rfl⟩

/-- The status of the scan position `randomness` for one message in `cache`. -/
noncomputable def scanStatus (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (cache : QueryCache HashSpec) (randomness : Randomness) : St :=
  match cache (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex (message, randomness)) with
  | none => .fresh
  | some output => if TargetSum.ValidDigest (truncateHash output) then .hit else .miss

theorem scanStatus_cacheQuery_of_ne (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (cache : QueryCache HashSpec) {randomness other : Randomness}
    (h : other ≠ randomness) (output : HashOutput) :
    scanStatus secretKey leafIndex message
        (cache.cacheQuery (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex
          (message, randomness)) output) other =
      scanStatus secretKey leafIndex message cache other := by
  unfold scanStatus
  rw [QueryCache.cacheQuery_of_ne]
  intro heq
  exact h (congrArg Prod.snd (Concrete.CacheView.encodingInput_injective _ _ _ heq))

/-- The scan's successor `ρ ↦ ρ + 1`. -/
def nextRand : Equiv.Perm Randomness := Equiv.addRight 1

theorem nextRand_trial (base : Randomness) (trial : ℕ) :
    nextRand (base + BitVec.ofNat randomnessBits trial) =
      base + BitVec.ofNat randomnessBits (trial + 1) := by
  simp [nextRand, BitVec.ofNat_add, add_assoc]

theorem trial_ne (base : Randomness) (trial k : ℕ) (hk : 0 < k) (hk' : k < 2 ^ randomnessBits) :
    base + BitVec.ofNat randomnessBits (trial + k) ≠ base + BitVec.ofNat randomnessBits trial := by
  intro h
  rw [BitVec.ofNat_add, ← add_assoc, add_eq_left] at h
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk'] at this
  omega

theorem continuation_some (attempts trial : ℕ) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (signature : Signature) (cache : QueryCache HashSpec) :
    Concrete.precomputedSignBoundedAttemptsContinuation attempts trial secretKey leafIndex message base
      (some signature, cache) = pure (some signature, cache) := by
  simp [Concrete.precomputedSignBoundedAttemptsContinuation]

theorem continuation_none (attempts trial : ℕ) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (cache : QueryCache HashSpec) :
    Concrete.precomputedSignBoundedAttemptsContinuation attempts trial secretKey leafIndex message base
      (none, cache) = (simulateQ romImpl
        (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial)).run
          cache := by
  simp [Concrete.precomputedSignBoundedAttemptsContinuation]

/-- **Selection law, from any trial.** The scan from trial `trial` returns the cached hit `y` with the
probability that the walk from `base + trial` reaches `y`, as long as the statuses `st` agree with the
cache on the positions it may visit. -/
theorem selection_eq_reach (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness) (st : Randomness → St) (y : Randomness) :
    ∀ (A trial : ℕ) (cache : QueryCache HashSpec), A ≤ 2 ^ randomnessBits →
      scanStatus secretKey leafIndex message cache y = .hit →
      (∀ j < A, scanStatus secretKey leafIndex message cache
          (base + BitVec.ofNat randomnessBits (trial + j)) =
        st (base + BitVec.ofNat randomnessBits (trial + j))) →
      Pr{let result ← ((simulateQ romImpl
          (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base A trial)).run
            cache)}[∃ s, result.1 = some s ∧ s.randomness = y] =
        reach nextRand landing st y A (base + BitVec.ofNat randomnessBits trial)
  | 0, trial, cache, _, _, _ => by
      simp [Concrete.precomputedSignBoundedAttempts, reach]
  | A + 1, trial, cache, hA, hy, hst => by
      set r := base + BitVec.ofNat randomnessBits trial with hr
      have hnext : nextRand r = base + BitVec.ofNat randomnessBits (trial + 1) :=
        nextRand_trial base trial
      have hstr : scanStatus secretKey leafIndex message cache r = st r := by
        simpa using hst 0 (Nat.succ_pos A)
      have hshift : ∀ j < A, scanStatus secretKey leafIndex message cache
          (base + BitVec.ofNat randomnessBits (trial + 1 + j)) =
            st (base + BitVec.ofNat randomnessBits (trial + 1 + j)) := fun j hj => by
        rw [show trial + 1 + j = trial + (j + 1) by omega]
        exact hst (j + 1) (by omega)
      have ih := selection_eq_reach secretKey leafIndex message base st y A (trial + 1)
      rw [Concrete.precomputedSignBoundedAttempts_run_succ_eq, attempt_run]
      cases hc : cache (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex (message, r)) with
      | some output =>
          rw [randomOracle, QueryImpl.withCaching_run_some _ hc, map_pure, pure_bind]
          by_cases hv : TargetSum.ValidDigest (truncateHash output)
          · obtain ⟨signature, hsig, hrand⟩ := attemptResult_of_valid secretKey leafIndex r hv
            rw [hsig, continuation_some, prEvent_pure]
            by_cases hry : r = y
            · subst hry
              rw [reach_self, ite_eq_left ⟨signature, rfl, hrand⟩]
            · have hhit : st r = .hit := by
                rw [← hstr]
                simp [scanStatus, hc, hv]
              rw [reach_succ_hit A hry hhit, ite_eq_right]
              rintro ⟨s, hs, hsy⟩
              cases hs
              exact hry (hrand.symm.trans hsy)
          · have hmiss : st r = .miss := by
              rw [← hstr]
              simp [scanStatus, hc, hv]
            have hry : r ≠ y := by
              rintro rfl
              rw [hy] at hstr
              rw [← hstr] at hmiss
              cases hmiss
            rw [attemptResult_of_not_valid secretKey leafIndex r hv, continuation_none,
              reach_succ_miss A hry hmiss, hnext]
            exact ih cache (by omega) hy hshift
      | none =>
          have hfresh : st r = .fresh := by
            rw [← hstr]
            simp [scanStatus, hc]
          have hry : r ≠ y := by
            rintro rfl
            rw [hy] at hstr
            rw [← hstr] at hfresh
            cases hfresh
          rw [randomOracle_run_none_eq_uniformHashOutput _ _ hc, Functor.map_map, bind_map_left]
          rw [OracleComp.prEvent_bind_eq_tsum, reach_succ_fresh A hry hfresh, hnext,
            ← probEvent_not_landing, OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun output => ?_
          by_cases hv : TargetSum.ValidDigest (truncateHash output)
          · obtain ⟨signature, hsig, hrand⟩ := attemptResult_of_valid secretKey leafIndex r hv
            rw [hsig, continuation_some, prEvent_pure, ite_eq_right, ite_eq_right (not_not.mpr hv), zero_mul,
              mul_zero]
            rintro ⟨s, hs, hsy⟩
            cases hs
            exact hry (hrand.symm.trans hsy)
          · rw [attemptResult_of_not_valid secretKey leafIndex r hv, continuation_none, ite_eq_left hv,
              uniformHashOutput, ih _ (by omega)]
            · rw [scanStatus_cacheQuery_of_ne _ _ _ _ (Ne.symm hry)]
              exact hy
            · intro j hj
              rw [scanStatus_cacheQuery_of_ne _ _ _ _ ?_]
              · exact hshift j hj
              · rw [hr, show trial + 1 + j = trial + (j + 1) by omega]
                exact trial_ne base trial (j + 1) (by omega) (by omega)

/-- **Selection law.** The scan from `base` returns a cached hit `y` with the probability that the walk
over the cache's statuses reaches `y` from `base`. -/
theorem selection_eq (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (cache : QueryCache HashSpec) (base y : Randomness) {A : ℕ} (hA : A ≤ 2 ^ randomnessBits)
    (hy : scanStatus secretKey leafIndex message cache y = .hit) :
    Pr{let result ← ((simulateQ romImpl
        (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base A 0)).run cache)}[∃ s, result.1 = some s ∧ s.randomness = y] =
      reach nextRand landing (scanStatus secretKey leafIndex message cache) y A base := by
  simpa using selection_eq_reach secretKey leafIndex message base
    (scanStatus secretKey leafIndex message cache) y A 0 cache hA hy (fun _ _ => rfl)

theorem signingAttemptLimit_le : signingAttemptLimit ≤ 2 ^ randomnessBits := by
  unfold signingAttemptLimit randomnessBits
  exact Nat.pow_le_pow_right (by norm_num) (by norm_num)

noncomputable local instance : SampleableType Randomness :=
  SampleableType.ofFintype Randomness

/-- **Selection law, averaged over the start.** -/
theorem selection_uniform_eq (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (cache : QueryCache HashSpec) (y : Randomness)
    (hy : scanStatus secretKey leafIndex message cache y = .hit) :
    Pr{let result ← (do
      let base ← $ᵗ Randomness
      (simulateQ romImpl (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base
        signingAttemptLimit 0)).run cache)}[∃ s, result.1 = some s ∧ s.randomness = y] =
      (∑ r, reach nextRand landing (scanStatus secretKey leafIndex message cache) y
        signingAttemptLimit r) * ((2 ^ randomnessBits : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [OracleComp.prEvent_bind_eq_tsum, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun base _ => ?_
  rw [selection_eq secretKey leafIndex message cache base y signingAttemptLimit_le hy,
    SampleableType.prEvent_uniformSample_eq_singleton, card_randomness, mul_comm]

end XmssSecurity.Scan
end

@[expose] public section

/-!
## One encoding query and the partner potential

A query at a fresh position `x` of the leaf index, its output `u` uniform. With `ex f` the mean of `f u`:

* `line_cacheQuery_self`, `line_cacheQuery_of_ne`: the query sets the status of `x` by the `outcome` of `u`.
* `nextRand_no_return`: the successor does not return within the attempt limit.
* `probOutput_valid`, `ex_digest`: `u` lands w.p. `landing` and hits a digest w.p. `N⁻¹`.
* `ex_W`: the reach to any position is a martingale.
* `ex_Φ_le`: the partner step, `E[Φ'] ≤ Φ + (V · W x + H) · N⁻¹`.
* `ex_V_mul_H`: the compensator step, `E[V' · H'] ≥ V · H + landing · (H + V · W x)`.
* `landing_mul_H_le`: the mass bound, `landing · H ≤ landing · C + V · (1 − landing)`.
* `potentials_cacheQuery_of_not_input`: other inputs change nothing.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Partner

open Common.LoopWalk LoopWalk

theorem nextRand_pow_apply (j : ℕ) (ρ : Randomness) : (nextRand ^ j) ρ = ρ + BitVec.ofNat _ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp only [nextRand, Equiv.coe_addRight]
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]

theorem nextRand_no_return (ρ : Randomness) (j : ℕ) (h0 : 0 < j) (hj : j < signingAttemptLimit) :
    (nextRand ^ j) ρ ≠ ρ := by
  rw [nextRand_pow_apply]
  intro h
  have h2 : BitVec.ofNat randomnessBits j = 0 := by
    have := congrArg (· - ρ) h
    simpa using this
  have := congrArg BitVec.toNat h2
  simp [randomnessBits] at this
  simp [signingAttemptLimit] at hj
  omega


/-! ### Expectations over a fresh output -/

/-- The mean of `f` over a uniform oracle output. -/
noncomputable def ex (f : HashOutput → ℝ≥0∞) : ℝ≥0∞ := ∑ u, Pr{let x ← $ᵗ HashOutput}[x = u] * f u

theorem ex_const (c : ℝ≥0∞) : ex (fun _ => c) = c := by
  simp only [ex, SampleableType.prEvent_uniformSample_eq_singleton, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem ex_add (f g : HashOutput → ℝ≥0∞) : ex (fun u => f u + g u) = ex f + ex g := by
  simp only [ex, mul_add, Finset.sum_add_distrib]

theorem ex_mul_const (f : HashOutput → ℝ≥0∞) (c : ℝ≥0∞) : ex (fun u => f u * c) = ex f * c := by
  simp only [ex, Finset.sum_mul, mul_assoc]

theorem ex_const_mul (f : HashOutput → ℝ≥0∞) (c : ℝ≥0∞) : ex (fun u => c * f u) = c * ex f := by
  simp only [ex, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem ex_sum {ι : Type} (s : Finset ι) (f : ι → HashOutput → ℝ≥0∞) :
    ex (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum]; exact Finset.sum_comm

theorem ex_ite (P : Prop) [Decidable P] (f : HashOutput → ℝ≥0∞) :
    ex (fun u => if P then f u else 0) = if P then ex f else 0 := by
  split_ifs
  · rfl
  · exact ex_const 0

theorem ex_mono {f g : HashOutput → ℝ≥0∞} (h : ∀ u, f u ≤ g u) : ex f ≤ ex g :=
  Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (h u)

/-- `N⁻¹`, the probability of one digest. -/
theorem ex_digest (d : Digest) :
    ex (fun u => if truncateHash u = d then 1 else 0) = ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  rw [← Rom.uniform_truncate_probability d, OracleComp.prEvent_eq_tsum_ite, tsum_fintype, ex]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp only [mul_one, mul_zero]

theorem ex_valid : ex (fun u => if TargetSum.ValidDigest (truncateHash u) then 1 else 0) = landing := by
  have h : ∀ u : HashOutput, (if TargetSum.ValidDigest (truncateHash u) then (1 : ℝ≥0∞) else 0) =
      ∑ d ∈ TargetSum.validDigests, if truncateHash u = d then 1 else 0 := fun u => by
    rw [Finset.sum_ite_eq]
    simp [TargetSum.validDigests]
  simp_rw [h]
  rw [ex_sum]
  simp_rw [ex_digest]
  rw [Finset.sum_const, nsmul_eq_mul, landing]

theorem probOutput_valid :
    Pr{let u ← $ᵗ HashOutput}[TargetSum.ValidDigest (truncateHash u)] = landing := by
  rw [← ex_valid, OracleComp.prEvent_eq_tsum_ite, tsum_fintype, ex]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp only [mul_one, mul_zero]

theorem landing_le_one : landing ≤ 1 := by
  rw [← probOutput_valid]; exact (prEvent_le_one _)

theorem landing_ne_top : landing ≠ ⊤ := ne_top_of_le_ne_top one_ne_top landing_le_one

/-- The status a fresh output gives its position. -/
noncomputable def outcome (u : HashOutput) : St :=
  if TargetSum.ValidDigest (truncateHash u) then .hit else .miss

/-- A function of the outcome has mean `landing · F hit + (1 − landing) · F miss`. -/
theorem ex_outcome (F : St → ℝ≥0∞) :
    ex (fun u => F (outcome u)) = landing * F .hit + (1 - landing) * F .miss := by
  have hinv : ex (fun u => if TargetSum.ValidDigest (truncateHash u) then 0 else 1) = 1 - landing := by
    refine ENNReal.eq_sub_of_add_eq landing_ne_top ?_
    rw [← ex_valid, ← ex_add]
    convert ex_const (1 : ℝ≥0∞) using 2
    funext u
    split_ifs <;> simp
  have h : ∀ u, F (outcome u) = (if TargetSum.ValidDigest (truncateHash u) then 1 else 0) * F .hit +
      (if TargetSum.ValidDigest (truncateHash u) then 0 else 1) * F .miss := fun u => by
    unfold outcome; split_ifs <;> simp
  simp_rw [h]
  rw [ex_add, ex_mul_const, ex_mul_const, ex_valid, hinv]


/-! ### One query at a position -/

open Classical

variable (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)

/-- The statuses on a message's line. -/
noncomputable def line (m : Message) (ρ : Randomness) : St := status cache parameter root leafIndex (m, ρ)

/-- The digest cached at a position, `0` if none. -/
def dig (y : Position) : Digest := ((cache (input parameter root leafIndex y)).map truncateHash).getD 0

theorem input_injective : Function.Injective (input parameter root leafIndex) :=
  Concrete.CacheView.encodingInput_injective parameter root leafIndex

variable {cache parameter root leafIndex}

theorem W_eq (y : Position) :
    W cache parameter root leafIndex y = ∑ r, reach nextRand landing (line cache parameter root leafIndex y.1) y.2
      signingAttemptLimit r := rfl

theorem isHit_iff (y : Position) : IsHit cache parameter root leafIndex y ↔ status cache parameter root leafIndex y = .hit := by
  unfold IsHit status
  cases h : cache (input parameter root leafIndex y) with
  | none => simp
  | some o => by_cases hv : TargetSum.ValidDigest (truncateHash o) <;> simp [hv]

theorem status_ne_fresh_iff (y : Position) :
    status cache parameter root leafIndex y ≠ .fresh ↔ (cache (input parameter root leafIndex y)).isSome := by
  unfold status
  cases cache (input parameter root leafIndex y) with
  | none => simp
  | some o => simp only [Option.isSome_some, iff_true]; split_ifs <;> simp

theorem cacheQuery_input_of_ne (x y : Position) (u : HashOutput) (h : y ≠ x) :
    cache.cacheQuery (input parameter root leafIndex x) u (input parameter root leafIndex y) =
      cache (input parameter root leafIndex y) :=
  QueryCache.cacheQuery_of_ne _ _ fun he => h (input_injective parameter root leafIndex he)

theorem status_cacheQuery (x y : Position) (u : HashOutput) :
    status (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y =
      if y = x then outcome u else status cache parameter root leafIndex y := by
  split_ifs with h
  · subst h; simp [status, outcome]
  · unfold status; rw [cacheQuery_input_of_ne x y u h]

/-- **Line facts.** The query rewrites the status of `x` on its line by the outcome. -/
theorem line_cacheQuery_self (x : Position) (u : HashOutput) :
    line (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex x.1 =
      Function.update (line cache parameter root leafIndex x.1) x.2 (outcome u) := by
  funext ρ
  rw [line, status_cacheQuery]
  by_cases h : ρ = x.2
  · subst h; simp
  · rw [ite_eq_right fun he => h (by rw [← he]), Function.update_of_ne h, line]

/-- **Line facts.** Other messages' lines are unchanged. -/
theorem line_cacheQuery_of_ne (x : Position) (u : HashOutput) {m : Message} (hm : m ≠ x.1) :
    line (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex m =
      line cache parameter root leafIndex m := by
  funext ρ
  rw [line, status_cacheQuery, ite_eq_right fun he => hm (by rw [← he]), line]


/-! ### Other inputs -/

section Agree

variable {c₁ c₂ : QueryCache HashSpec}
  (h : ∀ y, c₁ (input parameter root leafIndex y) = c₂ (input parameter root leafIndex y))
include h

theorem status_congr : status c₁ parameter root leafIndex = status c₂ parameter root leafIndex := by
  funext y; simp only [status, h]

theorem W_congr : W c₁ parameter root leafIndex = W c₂ parameter root leafIndex := by
  funext y; simp only [W, status_congr h]

theorem Φ_congr : Φ c₁ parameter root leafIndex = Φ c₂ parameter root leafIndex := by
  refine Finset.sum_congr rfl fun y _ => if_congr ?_ (by rw [W_congr h]) rfl
  simp only [IsPartnered, h]

theorem H_congr : H c₁ parameter root leafIndex = H c₂ parameter root leafIndex := by
  refine Finset.sum_congr rfl fun y _ => if_congr ?_ (by rw [W_congr h]) rfl
  simp only [IsHit, h]

theorem C_congr : C c₁ parameter root leafIndex = C c₂ parameter root leafIndex := by
  simp only [C, h]

theorem V_congr : V c₁ parameter root leafIndex = V c₂ parameter root leafIndex := by
  unfold V
  exact congrArg Finset.card (Finset.filter_congr fun y _ => by simp only [IsHit, h])

end Agree

/-- **Other inputs.** A query outside the leaf index's encoding inputs changes none of the potentials. -/
theorem potentials_cacheQuery_of_not_input {i : HashInput} (hi : ∀ y, i ≠ input parameter root leafIndex y)
    (u : HashOutput) :
    Φ (cache.cacheQuery i u) parameter root leafIndex = Φ cache parameter root leafIndex ∧
      H (cache.cacheQuery i u) parameter root leafIndex = H cache parameter root leafIndex ∧
      C (cache.cacheQuery i u) parameter root leafIndex = C cache parameter root leafIndex ∧
      V (cache.cacheQuery i u) parameter root leafIndex = V cache parameter root leafIndex := by
  have h : ∀ y, cache.cacheQuery i u (input parameter root leafIndex y) = cache (input parameter root leafIndex y) :=
    fun y => QueryCache.cacheQuery_of_ne _ _ fun he => hi y he.symm
  exact ⟨Φ_congr h, H_congr h, C_congr h, V_congr h⟩


/-! ### The mass on the hits -/

theorem card_filter_prod (P : Position → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ≥0∞) = ∑ m, ((Finset.univ.filter fun ρ => P (m, ρ)).card : ℝ≥0∞) := by
  simp only [Finset.natCast_card_filter]
  rw [Fintype.sum_prod_type]

theorem C_eq : (C cache parameter root leafIndex : ℝ≥0∞) =
    ∑ m, ((Finset.univ.filter fun ρ => line cache parameter root leafIndex m ρ ≠ .fresh).card : ℝ≥0∞) := by
  rw [C, card_filter_prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.filter_congr fun ρ _ => (status_ne_fresh_iff (m, ρ)).symm]
  rfl

theorem V_eq : (V cache parameter root leafIndex : ℝ≥0∞) =
    ∑ m, ((Finset.univ.filter fun ρ => line cache parameter root leafIndex m ρ = .hit).card : ℝ≥0∞) := by
  rw [V, card_filter_prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.filter_congr fun ρ _ => isHit_iff (m, ρ)]
  rfl

theorem H_eq : H cache parameter root leafIndex =
    ∑ m, ∑ z, if line cache parameter root leafIndex m z = .hit then
      ∑ r, reach nextRand landing (line cache parameter root leafIndex m) z signingAttemptLimit r else 0 := by
  rw [H, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => ?_
  exact if_congr (isHit_iff (m, z)) rfl rfl

theorem H_eq_hitReach : H cache parameter root leafIndex =
    ∑ m, ∑ r, hitReach nextRand landing (line cache parameter root leafIndex m) signingAttemptLimit r := by
  rw [H_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hitReach]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- **Mass bound.** -/
theorem landing_mul_H_le :
    landing * H cache parameter root leafIndex ≤
      landing * C cache parameter root leafIndex + V cache parameter root leafIndex * (1 - landing) := by
  rw [H_eq, C_eq, V_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ =>
    mass_hit_le landing_le_one (line cache parameter root leafIndex m) signingAttemptLimit nextRand_no_return


/-- A new hit only cuts walks. -/
theorem reach_update_hit_le {α : Type} [DecidableEq α] {σ : Equiv.Perm α} {p : ℝ≥0∞} (st : α → St) (x y : α) :
    ∀ (A : ℕ) (r : α), reach σ p (Function.update st x .hit) y A r ≤ reach σ p st y A r
  | 0, _ => le_rfl
  | A + 1, r => by
      by_cases hr : r = y
      · rw [hr, reach_self, reach_self]
      by_cases hrx : r = x
      · rw [reach_succ_hit A hr (by rw [hrx, Function.update_self])]; exact bot_le
      have hst : Function.update st x St.hit r = st r := Function.update_of_ne hrx _ _
      have ih := reach_update_hit_le (σ := σ) (p := p) st x y A (σ r)
      cases h : st r with
      | hit => rw [reach_succ_hit A hr (hst.trans h), reach_succ_hit A hr h]
      | miss => rw [reach_succ_miss A hr (hst.trans h), reach_succ_miss A hr h]; exact ih
      | fresh => rw [reach_succ_fresh A hr (hst.trans h), reach_succ_fresh A hr h]; gcongr

/-! ### The reach under the query -/

section Query

variable (x : Position)

theorem W_cacheQuery_of_ne (u : HashOutput) {y : Position} (hm : y.1 ≠ x.1) :
    W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y = W cache parameter root leafIndex y := by
  rw [W_eq, W_eq, line_cacheQuery_of_ne x u hm]

theorem W_cacheQuery_line (u : HashOutput) (ρ : Randomness) :
    W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex (x.1, ρ) =
      ∑ r, reach nextRand landing (Function.update (line cache parameter root leafIndex x.1) x.2 (outcome u)) ρ
        signingAttemptLimit r := by
  rw [W_eq, line_cacheQuery_self]

theorem W_cacheQuery_self (u : HashOutput) :
    W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex x = W cache parameter root leafIndex x := by
  have := W_cacheQuery_line (cache := cache) (parameter := parameter) (root := root) (leafIndex := leafIndex) x u x.2
  rw [this, W_eq]
  exact Finset.sum_congr rfl fun r _ => reach_update_self _ _ _ _ _

/-- A landing at `x` does not raise the reach to any position. -/
theorem W_cacheQuery_le_of_hit {u : HashOutput} (hu : outcome u = .hit) (y : Position) :
    W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y ≤ W cache parameter root leafIndex y := by
  by_cases hm : y.1 = x.1
  · obtain ⟨m, ρ⟩ := y
    simp only at hm
    subst hm
    rw [W_cacheQuery_line, hu, W_eq]
    exact Finset.sum_le_sum fun r _ => reach_update_hit_le _ _ _ _ _
  · rw [W_cacheQuery_of_ne x u hm]

variable {x} (hx : cache (input parameter root leafIndex x) = none)
include hx

theorem line_fresh : line cache parameter root leafIndex x.1 x.2 = .fresh := by
  simp [line, status, hx]

/-- **Martingale.** The mean reach to any position is unchanged by the query. -/
theorem ex_W (y : Position) :
    ex (fun u => W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y) =
      W cache parameter root leafIndex y := by
  by_cases hm : y.1 = x.1
  · obtain ⟨m, ρ⟩ := y
    simp only at hm
    subst hm
    simp_rw [W_cacheQuery_line]
    rw [ex_outcome (fun s => ∑ r, reach nextRand landing (Function.update (line cache parameter root leafIndex x.1) x.2 s)
      ρ signingAttemptLimit r), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, W_eq]
    exact Finset.sum_congr rfl fun r _ => reach_probe landing_le_one _ (line_fresh hx) ρ _
      (fun j h0 hj => nextRand_no_return _ j h0 hj) r
  · simp_rw [W_cacheQuery_of_ne x _ hm]
    exact ex_const _

theorem not_isHit_x : ¬ IsHit cache parameter root leafIndex x := by
  rw [isHit_iff]; simp [status, hx]

theorem isHit_cacheQuery (u : HashOutput) (y : Position) :
    IsHit (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y ↔
      (y = x ∧ outcome u = .hit) ∨ IsHit cache parameter root leafIndex y := by
  rw [isHit_iff, isHit_iff, status_cacheQuery]
  by_cases h : y = x
  · subst h
    have := not_isHit_x hx
    rw [isHit_iff] at this
    simp [this]
  · simp [h]

theorem V_cacheQuery (u : HashOutput) :
    (V (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex : ℝ≥0∞) =
      V cache parameter root leafIndex + if outcome u = .hit then 1 else 0 := by
  rw [V, V, Finset.natCast_card_filter, Finset.natCast_card_filter]
  have h : ∀ y, (if IsHit (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y then
      (1 : ℝ≥0∞) else 0) = (if IsHit cache parameter root leafIndex y then 1 else 0) +
        if y = x then (if outcome u = .hit then 1 else 0) else 0 := fun y => by
    by_cases hy : y = x
    · subst hy; simp [isHit_cacheQuery hx, not_isHit_x hx]
    · simp [isHit_cacheQuery hx, hy]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem H_cacheQuery (u : HashOutput) :
    H (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex =
      (∑ y, if IsHit cache parameter root leafIndex y then
        W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y else 0) +
      if outcome u = .hit then W cache parameter root leafIndex x else 0 := by
  rw [H]
  have h : ∀ y, (if IsHit (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y then
      W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y else 0) =
      (if IsHit cache parameter root leafIndex y then
        W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y else 0) +
        if y = x then (if outcome u = .hit then W cache parameter root leafIndex x else 0) else 0 := fun y => by
    by_cases hy : y = x
    · subst hy; simp [isHit_cacheQuery hx, not_isHit_x hx, W_cacheQuery_self]
    · simp [isHit_cacheQuery hx, hy]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- The mean hit mass grows by the landing mass at `x`. -/
theorem ex_H :
    ex (fun u => H (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex) =
      H cache parameter root leafIndex + landing * W cache parameter root leafIndex x := by
  simp_rw [H_cacheQuery hx]
  rw [ex_add, ex_sum]
  simp_rw [ex_ite, ex_W hx]
  rw [ex_outcome (fun s => if s = .hit then W cache parameter root leafIndex x else 0), ite_eq_left rfl,
    ite_eq_right (by decide), mul_zero, add_zero, H]

omit hx in
/-- A landing at `x` never lowers the hit mass. -/
theorem H_le_cacheQuery_of_hit {u : HashOutput} (hu : outcome u = .hit) :
    H cache parameter root leafIndex ≤ H (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex := by
  rw [H_eq_hitReach, H_eq_hitReach]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ => ?_
  by_cases hm : m = x.1
  · subst hm
    rw [line_cacheQuery_self, hu]
    exact hitReach_le_update landing_le_one _ _ _ _
  · rw [line_cacheQuery_of_ne x u hm]

/-- **The compensator step.** -/
theorem ex_V_mul_H :
    (V cache parameter root leafIndex : ℝ≥0∞) * H cache parameter root leafIndex +
        landing * (H cache parameter root leafIndex + V cache parameter root leafIndex * W cache parameter root leafIndex x) ≤
      ex (fun u => (V (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex : ℝ≥0∞) *
        H (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex) := by
  simp_rw [V_cacheQuery hx, add_mul]
  rw [ex_add, ex_const_mul, ex_H hx]
  have hlow : ex (fun u => (if outcome u = .hit then (1 : ℝ≥0∞) else 0) * H cache parameter root leafIndex) ≤
      ex (fun u => (if outcome u = .hit then (1 : ℝ≥0∞) else 0) *
        H (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex) :=
    ex_mono fun u => by
      split_ifs with hu
      · simpa using H_le_cacheQuery_of_hit (x := x) hu
      · simp
  rw [ex_outcome (fun s => (if s = .hit then (1 : ℝ≥0∞) else 0) * H cache parameter root leafIndex)] at hlow
  simp only [ite_true, one_mul, reduceCtorEq, ite_false, zero_mul, mul_zero, add_zero] at hlow
  calc _ = (V cache parameter root leafIndex : ℝ≥0∞) * (H cache parameter root leafIndex + landing * W cache parameter root leafIndex x) +
        landing * H cache parameter root leafIndex := by ring
    _ ≤ _ := add_le_add le_rfl hlow

/-- A partnered position after the query was partnered before, or is `x` with the digest of a hit, or is a
hit whose digest the query repeats. -/
theorem Φ_cacheQuery_le (u : HashOutput) :
    Φ (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex ≤
      (∑ y, if IsPartnered cache parameter root leafIndex y then
        W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y else 0) +
      (∑ y, if IsHit cache parameter root leafIndex y then
        (if truncateHash u = dig cache parameter root leafIndex y then 1 else 0) * W cache parameter root leafIndex y else 0) +
      (∑ z, if IsHit cache parameter root leafIndex z then
        (if truncateHash u = dig cache parameter root leafIndex z then 1 else 0) else 0) * W cache parameter root leafIndex x := by
  set K := ∑ z, if IsHit cache parameter root leafIndex z then
    (if truncateHash u = dig cache parameter root leafIndex z then (1 : ℝ≥0∞) else 0) else 0
  have hterm : ∀ y, (if IsPartnered (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y then
      W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y else 0) ≤
      ((if IsPartnered cache parameter root leafIndex y then
        W (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y else 0) +
      (if IsHit cache parameter root leafIndex y then
        (if truncateHash u = dig cache parameter root leafIndex y then 1 else 0) * W cache parameter root leafIndex y else 0)) +
      if y = x then K * W cache parameter root leafIndex x else 0 := fun y => by
    by_cases hP : IsPartnered (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex y
    swap
    · rw [ite_eq_right hP]; exact bot_le
    rw [ite_eq_left hP]
    obtain ⟨o, ho, hv, z, hzy, other, hz, htr⟩ := hP
    by_cases hy : y = x
    · subst hy
      rw [QueryCache.cacheQuery_self, Option.some_inj] at ho
      subst ho
      have hz' : cache (input parameter root leafIndex z) = some other := by
        rwa [cacheQuery_input_of_ne y z _ hzy] at hz
      have hzhit : IsHit cache parameter root leafIndex z := ⟨other, hz', htr ▸ hv⟩
      have hdz : truncateHash u = dig cache parameter root leafIndex z := by simp [dig, hz', htr]
      have hK : 1 ≤ K := by
        have h1 := Finset.single_le_sum (f := fun z => if IsHit cache parameter root leafIndex z then
          (if truncateHash u = dig cache parameter root leafIndex z then (1 : ℝ≥0∞) else 0) else 0)
          (fun _ _ => bot_le) (@Finset.mem_univ Position _ z)
        rw [ite_eq_left hzhit, ite_eq_left hdz] at h1
        exact h1
      rw [ite_eq_left rfl, W_cacheQuery_self]
      exact le_add_left (le_mul_of_one_le_left bot_le hK)
    · have ho' : cache (input parameter root leafIndex y) = some o := by
        rwa [cacheQuery_input_of_ne x y u hy] at ho
      rw [ite_eq_right hy, add_zero]
      by_cases hzx : z = x
      · subst hzx
        rw [QueryCache.cacheQuery_self, Option.some_inj] at hz
        subst hz
        have hhit : IsHit cache parameter root leafIndex y := ⟨o, ho', hv⟩
        have hd : truncateHash u = dig cache parameter root leafIndex y := by simp [dig, ho', htr]
        have hu : outcome u = .hit := by simp [outcome, htr, hv]
        rw [ite_eq_left hhit, ite_eq_left hd, one_mul]
        exact le_add_left (W_cacheQuery_le_of_hit z hu y)
      · have hz' : cache (input parameter root leafIndex z) = some other := by
          rwa [cacheQuery_input_of_ne x z _ hzx] at hz
        rw [ite_eq_left ⟨o, ho', hv, z, hzy, other, hz', htr⟩]
        exact le_self_add
  rw [Φ]
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- **The partner step.** -/
theorem ex_Φ_le :
    ex (fun u => Φ (cache.cacheQuery (input parameter root leafIndex x) u) parameter root leafIndex) ≤
      Φ cache parameter root leafIndex +
        ((V cache parameter root leafIndex : ℝ≥0∞) * W cache parameter root leafIndex x + H cache parameter root leafIndex) *
          ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  refine (ex_mono (Φ_cacheQuery_le hx)).trans_eq ?_
  rw [ex_add, ex_add, ex_mul_const, ex_sum, ex_sum, ex_sum]
  simp_rw [ex_ite, ex_W hx, ex_mul_const, ex_digest]
  have hV : (∑ z, if IsHit cache parameter root leafIndex z then ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ else 0) =
      (V cache parameter root leafIndex : ℝ≥0∞) * ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
    rw [V, Finset.natCast_card_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  have hH : (∑ y, if IsHit cache parameter root leafIndex y then
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ * W cache parameter root leafIndex y else 0) =
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ * H cache parameter root leafIndex := by
    rw [H, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  rw [hV, hH, ← Φ]
  ring

end Query

end XmssSecurity.Partner
end

@[expose] public section

/-!
## Per-leaf bookkeeping of the adversary phase

A leaf index is signed once the trace has an entry at it; its first entry's initial cache is its
frozen cache. `dec` reads an encoding input back as its leaf index and position. The lemmas here say
how one oracle answer or one signing request moves the caches the potentials read.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Ghost

open Partner

/-- The first trace entry at a leaf index. -/
def first (trace : SigningCacheTrace) (leafIndex : LeafIndex) : Option SigningCacheEntry :=
  trace.find? fun entry => entry.request.leafIndex = leafIndex

theorem first_some {trace : SigningCacheTrace} {leafIndex : LeafIndex} {entry : SigningCacheEntry}
    (h : first trace leafIndex = some entry) : entry ∈ trace ∧ entry.request.leafIndex = leafIndex :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem first_append_of_some {trace : SigningCacheTrace} {leafIndex : LeafIndex}
    {entry : SigningCacheEntry} (h : first trace leafIndex = some entry) (rest : SigningCacheTrace) :
    first (trace ++ rest) leafIndex = some entry := by
  simp only [first, List.find?_append] at h ⊢
  rw [h]; rfl

theorem first_append_of_ne {trace : SigningCacheTrace} {leafIndex : LeafIndex}
    (entry : SigningCacheEntry) (h : entry.request.leafIndex ≠ leafIndex) :
    first (trace ++ [entry]) leafIndex = first trace leafIndex := by
  simp only [first, List.find?_append, List.find?_singleton]
  simp [h]

theorem first_append_self {trace : SigningCacheTrace} (entry : SigningCacheEntry) :
    first (trace ++ [entry]) entry.request.leafIndex ≠ none := by
  simp [first, List.find?_append]

theorem first_eq_none_iff {trace : SigningCacheTrace} {leafIndex : LeafIndex} :
    first trace leafIndex = none ↔ leafIndex ∉ trace.leafIndices := by
  simp [first, SigningCacheTrace.leafIndices]

theorem first_of_nodup {trace : SigningCacheTrace} (hnodup : trace.leafIndices.Nodup)
    {entry : SigningCacheEntry} (hentry : entry ∈ trace) :
    first trace entry.request.leafIndex = some entry := by
  cases h : first trace entry.request.leafIndex with
  | none =>
      exact absurd (List.mem_map.mpr ⟨entry, hentry, rfl⟩) (first_eq_none_iff.mp h)
  | some other =>
      obtain ⟨hother, hleaf⟩ := first_some h
      rw [List.inj_on_of_nodup_map (by simpa [SigningCacheTrace.leafIndices] using hnodup)
        hother hentry hleaf]

/-- The cache a leaf index's potentials read: its first entry's initial cache once signed. -/
def frozen (cache : QueryCache HashSpec) (trace : SigningCacheTrace) (leafIndex : LeafIndex) :
    QueryCache HashSpec :=
  ((first trace leafIndex).map SigningCacheEntry.initialCache).getD cache

theorem frozen_of_none {cache : QueryCache HashSpec} {trace : SigningCacheTrace} {leafIndex : LeafIndex}
    (h : first trace leafIndex = none) : frozen cache trace leafIndex = cache := by
  simp [frozen, h]

theorem frozen_of_some {cache : QueryCache HashSpec} {trace : SigningCacheTrace} {leafIndex : LeafIndex}
    {entry : SigningCacheEntry} (h : first trace leafIndex = some entry) :
    frozen cache trace leafIndex = entry.initialCache := by
  simp [frozen, h]

variable (parameter : PublicParameter) (root : Digest)

theorem input_ne_of_ne {leafIndex other : LeafIndex} (h : leafIndex ≠ other) (y z : Position) :
    input parameter root leafIndex y ≠ input parameter root other z := fun he =>
  h (Concrete.CacheView.leafIndex_eq_of_encodingInput_eq parameter root he)

/-- An encoding input's leaf index and position. -/
noncomputable def dec (x : HashInput) : Option (LeafIndex × Position) :=
  if h : ∃ p : LeafIndex × Position, input parameter root p.1 p.2 = x then some h.choose else none

theorem dec_input (leafIndex : LeafIndex) (y : Position) :
    dec parameter root (input parameter root leafIndex y) = some (leafIndex, y) := by
  have h : ∃ p : LeafIndex × Position, input parameter root p.1 p.2 = input parameter root leafIndex y :=
    ⟨(leafIndex, y), rfl⟩
  rw [dec, dite_eq_left h]
  have hspec := h.choose_spec
  have hleaf := Concrete.CacheView.leafIndex_eq_of_encodingInput_eq parameter root hspec
  rw [hleaf] at hspec
  have hy := input_injective parameter root leafIndex hspec
  rw [Option.some.injEq]
  exact Prod.ext hleaf hy

theorem dec_eq_some {x : HashInput} {p : LeafIndex × Position} (h : dec parameter root x = some p) :
    x = input parameter root p.1 p.2 := by
  unfold dec at h
  split at h
  · rename_i hx
    rw [← Option.some.inj h]
    exact hx.choose_spec.symm
  · cases h

theorem dec_eq_none {x : HashInput} (h : dec parameter root x = none) (leafIndex : LeafIndex) (y : Position) :
    x ≠ input parameter root leafIndex y := by
  rintro rfl
  rw [dec_input] at h
  cases h

variable {parameter root}

/-- A query at `x` leaves the frozen cache of a leaf index that is signed or does not own `x`. -/
theorem frozen_cacheQuery_agree {cache : QueryCache HashSpec} {trace : SigningCacheTrace}
    {x : HashInput} (u : HashOutput) {leafIndex : LeafIndex}
    (h : first trace leafIndex ≠ none ∨ ∀ y, x ≠ input parameter root leafIndex y) (y : Position) :
    frozen (cache.cacheQuery x u) trace leafIndex (input parameter root leafIndex y) =
      frozen cache trace leafIndex (input parameter root leafIndex y) := by
  cases hf : first trace leafIndex with
  | some entry => rw [frozen_of_some hf, frozen_of_some hf]
  | none =>
      rw [frozen_of_none hf, frozen_of_none hf]
      exact QueryCache.cacheQuery_of_ne _ _ fun he =>
        (h.resolve_left (by simpa using hf)) y he.symm

/-! ### The oracle on one query -/

theorem romImpl_expect_unif (n : ℕ) (cache : QueryCache HashSpec) (G : QueryCache HashSpec → ℝ≥0∞) :
    ∑' r, Pr{let x ← (romImpl (.inl n)).run cache}[x = r] * G r.2 = G cache := by
  have hrun : (unifFwdImpl HashSpec n).run cache =
      (fun sample => (sample, cache)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
    simpa [simulateQ_query] using
      (unifFwdImpl.simulateQ_run (hashSpec := HashSpec) (liftM (unifSpec.query n) : ProbComp _) cache)
  change ∑' r, Pr{let x ← (unifFwdImpl HashSpec n).run cache}[x = r] * G r.2 = G cache
  rw [hrun, OracleComp.tsum_prEvent_map_mul]
  exact OracleComp.tsum_prEvent_mul_of_const_on_support _ (fun _ _ => rfl)

theorem romImpl_expect_cached {x : HashInput} {cache : QueryCache HashSpec} {o : HashOutput}
    (hx : cache x = some o) (G : QueryCache HashSpec → ℝ≥0∞) :
    ∑' r, Pr{let y ← (romImpl (.inr x)).run cache}[y = r] * G r.2 = G cache := by
  change ∑' r, Pr{let y ← (randomOracle (spec := HashSpec) x).run cache}[y = r] * G r.2 = G cache
  rw [randomOracle, QueryImpl.withCaching_run_some _ hx, OracleComp.tsum_prEvent_pure_mul]

theorem romImpl_expect_fresh {x : HashInput} {cache : QueryCache HashSpec} (hx : cache x = none)
    (G : QueryCache HashSpec → ℝ≥0∞) :
    ∑' r, Pr{let y ← (romImpl (.inr x)).run cache}[y = r] * G r.2 = ex fun u : HashOutput => G (cache.cacheQuery x u) := by
  change ∑' r, Pr{let y ← (randomOracle (spec := HashSpec) x).run cache}[y = r] * G r.2 = _
  rw [randomOracle_run_none_eq_uniformHashOutput _ _ hx, OracleComp.tsum_prEvent_map_mul, tsum_fintype, ex]
  rfl

theorem romImpl_support_unif {n : ℕ} {cache : QueryCache HashSpec} {r}
    (hr : r ∈ support ((romImpl (.inl n)).run cache)) : r.2 = cache := by
  have hrun : (unifFwdImpl HashSpec n).run cache =
      (fun sample => (sample, cache)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
    simpa [simulateQ_query] using
      (unifFwdImpl.simulateQ_run (hashSpec := HashSpec) (liftM (unifSpec.query n) : ProbComp _) cache)
  change r ∈ support ((unifFwdImpl HashSpec n).run cache) at hr
  rw [hrun, support_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  rfl

theorem romImpl_support_cached {x : HashInput} {cache : QueryCache HashSpec} {o : HashOutput}
    (hx : cache x = some o) {r} (hr : r ∈ support ((romImpl (.inr x)).run cache)) : r.2 = cache := by
  change r ∈ support ((randomOracle (spec := HashSpec) x).run cache) at hr
  rw [randomOracle, QueryImpl.withCaching_run_some _ hx, support_pure] at hr
  rw [hr]

theorem romImpl_support_fresh {x : HashInput} {cache : QueryCache HashSpec} (hx : cache x = none) {r}
    (hr : r ∈ support ((romImpl (.inr x)).run cache)) : r.2 = cache.cacheQuery x r.1 := by
  change r ∈ support ((randomOracle (spec := HashSpec) x).run cache) at hr
  rw [randomOracle_run_none_eq_uniformHashOutput _ _ hx, support_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  rfl

/-! ### Signing -/

variable (secretKey : SecretKey)

/-- The signer changes no other leaf index's encoding inputs. -/
theorem sign_other_leaf {leafIndex other : LeafIndex} {message : Message} {cache : QueryCache HashSpec}
    {r : Option Signature × QueryCache HashSpec}
    (hr : r ∈ support ((simulateQ romImpl (Concrete.scheme.sign secretKey leafIndex message)).run cache))
    (hne : leafIndex ≠ other) (y : Position) :
    r.2 (input secretKey.parameter secretKey.root other y) = cache (input secretKey.parameter secretKey.root other y) := by
  cases hc : cache (input secretKey.parameter secretKey.root other y) with
  | none =>
      exact Concrete.precomputedCappedSign_preserves_other_leafIndex_encodingInput secretKey leafIndex
        other message y cache r.2 r.1 hr hne hc
  | some o => exact xmssRom_cache_le _ cache r hr hc

/-- A signature selects an input whose cached digest is valid. -/
theorem sign_selected_valid {leafIndex : LeafIndex} {message : Message} {cache : QueryCache HashSpec}
    {r : Option Signature × QueryCache HashSpec}
    (hr : r ∈ support ((simulateQ romImpl (Concrete.scheme.sign secretKey leafIndex message)).run cache))
    {signature : Signature} (hs : r.1 = some signature) {o : HashOutput}
    (ho : cache (input secretKey.parameter secretKey.root leafIndex (message, signature.randomness)) = some o) :
    TargetSum.ValidDigest (truncateHash o) := by
  obtain ⟨result, final⟩ := r
  simp only at hs
  subst hs
  obtain ⟨encoding, hdecode⟩ := Concrete.precomputedCappedSign_success_decode secretKey ⟨leafIndex, message⟩
    cache final signature hr
  have hfinal : final (input secretKey.parameter secretKey.root leafIndex (message, signature.randomness)) = some o :=
    xmssRom_cache_le _ cache _ hr ho
  have hfinal' : final (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex
      (message, signature.randomness)) = some o := hfinal
  unfold Concrete.CacheView.encodingHash Concrete.CacheView.digestAt at hdecode
  rw [hfinal'] at hdecode
  exact ⟨encoding, hdecode⟩

/-- After a signing request at `leafIndex`, every leaf index reads the same frozen cache. -/
theorem frozen_sign_agree {request : SignRequest} {cache : QueryCache HashSpec}
    {trace : SigningCacheTrace} {r : Option Signature × QueryCache HashSpec}
    (hr : r ∈ support ((simulateQ romImpl (Concrete.scheme.sign secretKey request.leafIndex
      request.message)).run cache)) (leafIndex : LeafIndex) (y : Position) :
    frozen r.2 (trace ++ [⟨request, r.1, cache, r.2⟩]) leafIndex (input secretKey.parameter secretKey.root leafIndex y) =
      frozen cache trace leafIndex (input secretKey.parameter secretKey.root leafIndex y) := by
  cases hf : first trace leafIndex with
  | some entry => rw [frozen_of_some hf, frozen_of_some (first_append_of_some hf _)]
  | none =>
      rw [frozen_of_none hf]
      by_cases hleaf : request.leafIndex = leafIndex
      · subst hleaf
        have hnew : first (trace ++ [⟨request, r.1, cache, r.2⟩]) request.leafIndex =
            some ⟨request, r.1, cache, r.2⟩ := by
          unfold first at hf ⊢
          rw [List.find?_append, hf]
          simp
        rw [frozen_of_some hnew]
      · rw [frozen_of_none ((first_append_of_ne _ hleaf).trans hf)]
        exact sign_other_leaf secretKey hr hleaf y

end XmssSecurity.Ghost
end

@[expose] public section

/-!
## The potentials of the adversary phase

Summed over leaf indices, each read on the leaf index's frozen cache:
* `openΦ`: the partner mass `Φ` of the unsigned leaf indices;
* `hvSum`: `V · H`;
* `nCount`, `vCount`: the cached inputs and the cached hits;
* `PreBad`: a first entry selected a cached input partnered in its initial cache;
* `PostBad`: a first entry selected a cached input, and a later query repeated its digest.

This file proves how one fresh oracle answer moves each of them.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Ghost

open Partner

local notation "N" => ((2 ^ digestBits : ℕ) : ℝ≥0∞)

theorem N_ne_zero : N ≠ 0 := by simp

theorem N_ne_top : N ≠ ⊤ := ENNReal.natCast_ne_top _

theorem N_mul_inv : N * N⁻¹ = 1 := ENNReal.mul_inv_cancel N_ne_zero N_ne_top

variable (parameter : PublicParameter) (root : Digest)

/-- No entry at the leaf index yet. -/
def Unsigned (trace : SigningCacheTrace) (leafIndex : LeafIndex) : Prop := first trace leafIndex = none

instance (trace : SigningCacheTrace) (leafIndex : LeafIndex) : Decidable (Unsigned trace leafIndex) :=
  decidable_of_iff ((first trace leafIndex).isNone = true) Option.isNone_iff_eq_none

noncomputable def nCount (cache : QueryCache HashSpec) (trace : SigningCacheTrace) : ℕ :=
  ∑ e, C (frozen cache trace e) parameter root e

noncomputable def vCount (cache : QueryCache HashSpec) (trace : SigningCacheTrace) : ℕ :=
  ∑ e, V (frozen cache trace e) parameter root e

noncomputable def hvSum (cache : QueryCache HashSpec) (trace : SigningCacheTrace) : ℝ≥0∞ :=
  ∑ e, (V (frozen cache trace e) parameter root e : ℝ≥0∞) * H (frozen cache trace e) parameter root e

noncomputable def openΦ (cache : QueryCache HashSpec) (trace : SigningCacheTrace) : ℝ≥0∞ :=
  ∑ e, if Unsigned trace e then Φ cache parameter root e else 0

/-- The partner step's cost of a query. -/
noncomputable def aCost (x : HashInput) (cache : QueryCache HashSpec) (trace : SigningCacheTrace) :
    ℝ≥0∞ :=
  (dec parameter root x).elim 0 fun p => if cache x = none ∧ Unsigned trace p.1 then
    (V cache parameter root p.1 : ℝ≥0∞) * W cache parameter root p.1 p.2 + H cache parameter root p.1 else 0

/-- A fresh encoding query at an unsigned leaf index. -/
noncomputable def openInd (x : HashInput) (cache : QueryCache HashSpec) (trace : SigningCacheTrace) :
    ℝ≥0∞ :=
  (dec parameter root x).elim 0 fun p => if cache x = none ∧ Unsigned trace p.1 then 1 else 0

/-- An encoding query at a signed leaf index. -/
noncomputable def signedInd (x : HashInput) (trace : SigningCacheTrace) : ℝ≥0∞ :=
  (dec parameter root x).elim 0 fun p => if Unsigned trace p.1 then 0 else 1

/-- The digest a signature selected, `0` if none. -/
noncomputable def selDigest (leafIndex : LeafIndex) (entry : SigningCacheEntry) : Digest :=
  entry.signature.elim 0 fun signature =>
    dig entry.initialCache parameter root leafIndex (entry.request.message, signature.randomness)

/-- The digest a query at `x` must hit to repeat a selected one. -/
noncomputable def target (x : HashInput) (trace : SigningCacheTrace) : Digest :=
  (dec parameter root x).elim 0 fun p => (first trace p.1).elim 0 fun entry => selDigest parameter root p.1 entry

def PreBad (secretKey : SecretKey) (trace : SigningCacheTrace) : Prop :=
  ∃ (e : LeafIndex) (entry : SigningCacheEntry), first trace e = some entry ∧
    entry.CachedSelectionCollision secretKey entry.initialCache

def PostBad (trace : SigningCacheTrace) (cache : QueryCache HashSpec) : Prop :=
  ∃ e entry, first trace e = some entry ∧
    ∃ (signature : Signature) (o : HashOutput) (z : Position) (o' : HashOutput),
    entry.signature = some signature ∧
    entry.initialCache (input parameter root e (entry.request.message, signature.randomness)) = some o ∧
    entry.finalCache (input parameter root e z) = none ∧ cache (input parameter root e z) = some o' ∧
    truncateHash o = truncateHash o'

variable {parameter root}

theorem openInd_add_signedInd_le (x : HashInput) (cache : QueryCache HashSpec)
    (trace : SigningCacheTrace) :
    openInd parameter root x cache trace + signedInd parameter root x trace ≤
      if (dec parameter root x).isSome then 1 else 0 := by
  unfold openInd signedInd
  cases dec parameter root x with
  | none => simp
  | some p =>
      rw [Option.elim_some, Option.elim_some, Option.isSome_some, ite_eq_left rfl]
      by_cases h : Unsigned trace p.1
      · rw [ite_eq_left h, add_zero]
        split_ifs
        · exact le_rfl
        · exact zero_le
      · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.2), zero_add]

/-! ### Counts under one fresh answer -/

theorem C_cacheQuery {cache : QueryCache HashSpec} {leafIndex : LeafIndex} {y : Position}
    (hx : cache (input parameter root leafIndex y) = none) (u : HashOutput) :
    C (cache.cacheQuery (input parameter root leafIndex y) u) parameter root leafIndex =
      C cache parameter root leafIndex + 1 := by
  unfold C
  have hy : y ∉ Finset.univ.filter fun z : Position => (cache (input parameter root leafIndex z)).isSome := by
    rw [Finset.mem_filter, hx]; simp
  rw [← Finset.card_insert_of_notMem hy]
  refine congrArg Finset.card (Finset.ext fun z => ?_)
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
  by_cases hz : z = y
  · subst hz
    simp only [QueryCache.cacheQuery_self, Option.isSome_some, and_true, true_or, iff_true]
    exact @Finset.mem_univ Position _ z
  · rw [cacheQuery_input_of_ne y z u hz]
    simp only [hz, false_or]

theorem V_cacheQuery_nat {cache : QueryCache HashSpec} {leafIndex : LeafIndex} {y : Position}
    (hx : cache (input parameter root leafIndex y) = none) (u : HashOutput) :
    V (cache.cacheQuery (input parameter root leafIndex y) u) parameter root leafIndex =
      V cache parameter root leafIndex + if outcome u = .hit then 1 else 0 := by
  have h := V_cacheQuery hx u
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- Off the queried leaf index, or at a signed one, the frozen caches agree. -/
theorem frozen_agree_of_dec {cache : QueryCache HashSpec} {trace : SigningCacheTrace} {x : HashInput}
    (u : HashOutput) {leafIndex : LeafIndex}
    (h : ∀ p, dec parameter root x = some p → p.1 = leafIndex → first trace leafIndex ≠ none) (y : Position) :
    frozen (cache.cacheQuery x u) trace leafIndex (input parameter root leafIndex y) =
      frozen cache trace leafIndex (input parameter root leafIndex y) := by
  refine frozen_cacheQuery_agree u ?_ y
  by_cases hf : first trace leafIndex = none
  · refine Or.inr fun z hz => ?_
    subst hz
    exact h _ (dec_input parameter root leafIndex z) rfl hf
  · exact Or.inl hf

theorem frozen_agree_of_ne {cache : QueryCache HashSpec} {trace : SigningCacheTrace} (u : HashOutput)
    {leafIndex other : LeafIndex} (z : Position) (hne : other ≠ leafIndex) (y : Position) :
    frozen (cache.cacheQuery (input parameter root leafIndex z) u) trace other (input parameter root other y) =
      frozen cache trace other (input parameter root other y) :=
  frozen_agree_of_dec u (fun p hp hp1 => by
    rw [dec_input, Option.some.injEq] at hp
    subst hp
    exact absurd hp1.symm hne) y

theorem frozen_agree_of_signed {cache : QueryCache HashSpec} {trace : SigningCacheTrace} (u : HashOutput)
    {leafIndex other : LeafIndex} (z : Position) (hs : ¬Unsigned trace leafIndex) (y : Position) :
    frozen (cache.cacheQuery (input parameter root leafIndex z) u) trace other (input parameter root other y) =
      frozen cache trace other (input parameter root other y) :=
  frozen_agree_of_dec u (fun p hp hp1 => by
    rw [dec_input, Option.some.injEq] at hp
    subst hp hp1
    exact hs) y

theorem frozen_agree_of_none {cache : QueryCache HashSpec} {trace : SigningCacheTrace} {x : HashInput}
    (hd : dec parameter root x = none) (u : HashOutput) (other : LeafIndex) (y : Position) :
    frozen (cache.cacheQuery x u) trace other (input parameter root other y) =
      frozen cache trace other (input parameter root other y) :=
  frozen_agree_of_dec u (fun p hp _ => by rw [hd] at hp; cases hp) y

/-! ### One fresh answer -/

section Fresh

variable {cache : QueryCache HashSpec} {trace : SigningCacheTrace}

theorem openΦ_fresh {x : HashInput} (hx : cache x = none) :
    ex (fun u => openΦ parameter root (cache.cacheQuery x u) trace) ≤
      openΦ parameter root cache trace + aCost parameter root x cache trace * N⁻¹ := by
  cases hd : dec parameter root x with
  | none =>
      have h : ∀ u, openΦ parameter root (cache.cacheQuery x u) trace = openΦ parameter root cache trace := fun u =>
        Finset.sum_congr rfl fun e _ => by
          rw [(potentials_cacheQuery_of_not_input (fun y => dec_eq_none parameter root hd e y) u).1]
      simp_rw [h]
      rw [ex_const, aCost, hd, Option.elim_none, zero_mul, add_zero]
  | some p =>
      obtain ⟨e, z⟩ := p
      have hxe := dec_eq_some parameter root hd
      simp only at hxe
      subst hxe
      unfold openΦ
      rw [ex_sum]
      have hterm : ∀ e' ∈ (Finset.univ : Finset LeafIndex),
          ex (fun u => if Unsigned trace e' then
            Φ (cache.cacheQuery (input parameter root e z) u) parameter root e' else 0) ≤
          (if Unsigned trace e' then Φ cache parameter root e' else 0) +
            if e' = e then aCost parameter root (input parameter root e z) cache trace * N⁻¹ else 0 := by
        intro e' _
        rw [ex_ite]
        by_cases hu : Unsigned trace e'
        · rw [ite_eq_left hu, ite_eq_left hu]
          by_cases he : e' = e
          · subst he
            rw [ite_eq_left rfl, aCost, dec_input, Option.elim_some, ite_eq_left ⟨hx, hu⟩]
            exact ex_Φ_le hx
          · rw [ite_eq_right he, add_zero]
            have h := fun u => (potentials_cacheQuery_of_not_input (cache := cache)
              (fun y => input_ne_of_ne parameter root (Ne.symm he) z y) u).1
            simp_rw [h]
            rw [ex_const]
        · rw [ite_eq_right hu, ite_eq_right hu, zero_add]
          exact zero_le
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ e)]

theorem hvSum_fresh {x : HashInput} (hx : cache x = none) :
    hvSum parameter root cache trace + landing * aCost parameter root x cache trace ≤
      ex (fun u => hvSum parameter root (cache.cacheQuery x u) trace) := by
  cases hd : dec parameter root x with
  | none =>
      have h : ∀ u, hvSum parameter root (cache.cacheQuery x u) trace = hvSum parameter root cache trace := fun u =>
        Finset.sum_congr rfl fun e _ => by
          rw [V_congr (frozen_agree_of_none hd u e), H_congr (frozen_agree_of_none hd u e)]
      simp_rw [h]
      rw [ex_const, aCost, hd, Option.elim_none, mul_zero, add_zero]
  | some p =>
      obtain ⟨e, z⟩ := p
      have hxe := dec_eq_some parameter root hd
      simp only at hxe
      subst hxe
      unfold hvSum
      rw [ex_sum]
      have hterm : ∀ e' ∈ (Finset.univ : Finset LeafIndex),
          (V (frozen cache trace e') parameter root e' : ℝ≥0∞) * H (frozen cache trace e') parameter root e' +
            (if e' = e then landing * aCost parameter root (input parameter root e z) cache trace else 0) ≤
          ex (fun u => (V (frozen (cache.cacheQuery (input parameter root e z) u) trace e') parameter root e' : ℝ≥0∞) *
            H (frozen (cache.cacheQuery (input parameter root e z) u) trace e') parameter root e') := by
        intro e' _
        by_cases hopen : e' = e ∧ Unsigned trace e
        · obtain ⟨rfl, hu⟩ := hopen
          rw [ite_eq_left rfl, aCost, dec_input, Option.elim_some, ite_eq_left ⟨hx, hu⟩]
          simp only [frozen_of_none hu]
          refine le_of_eq_of_le ?_ (ex_V_mul_H hx)
          rw [add_comm (_ * W _ _ _ _ _)]
        · have hagree : ∀ u y, frozen (cache.cacheQuery (input parameter root e z) u) trace e'
              (input parameter root e' y) = frozen cache trace e' (input parameter root e' y) := fun u y => by
            by_cases he : e' = e
            · subst he
              exact frozen_agree_of_signed u z (fun hu => hopen ⟨rfl, hu⟩) y
            · exact frozen_agree_of_ne u z he y
          have hzero : (if e' = e then landing * aCost parameter root (input parameter root e z) cache trace else 0) = 0 := by
            split_ifs with he
            · subst he
              rw [aCost, dec_input, Option.elim_some, ite_eq_right (fun h => hopen ⟨rfl, h.2⟩), mul_zero]
            · rfl
          rw [hzero, add_zero]
          simp_rw [V_congr (hagree _), H_congr (hagree _)]
          rw [ex_const]
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum hterm)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ e)]

theorem counts_fresh_closed {x : HashInput}
    (h : ∀ p, dec parameter root x = some p → ¬Unsigned trace p.1) (u : HashOutput) :
    nCount parameter root (cache.cacheQuery x u) trace = nCount parameter root cache trace ∧
      vCount parameter root (cache.cacheQuery x u) trace = vCount parameter root cache trace := by
  have hagree : ∀ e y, frozen (cache.cacheQuery x u) trace e (input parameter root e y) =
      frozen cache trace e (input parameter root e y) := fun e y =>
    frozen_agree_of_dec u (fun p hp hp1 => by subst hp1; exact h p hp) y
  exact ⟨Finset.sum_congr rfl fun e _ => C_congr (hagree e),
    Finset.sum_congr rfl fun e _ => V_congr (hagree e)⟩

theorem counts_fresh_open {e : LeafIndex} {z : Position} (hx : cache (input parameter root e z) = none)
    (hu : Unsigned trace e) (u : HashOutput) :
    nCount parameter root (cache.cacheQuery (input parameter root e z) u) trace = nCount parameter root cache trace + 1 ∧
      vCount parameter root (cache.cacheQuery (input parameter root e z) u) trace =
        vCount parameter root cache trace + if outcome u = .hit then 1 else 0 := by
  have hrest : ∀ e' ∈ (Finset.univ : Finset LeafIndex).erase e, ∀ y,
      frozen (cache.cacheQuery (input parameter root e z) u) trace e' (input parameter root e' y) =
        frozen cache trace e' (input parameter root e' y) := fun e' he' y =>
    frozen_agree_of_ne u z (Finset.ne_of_mem_erase he') y
  unfold nCount vCount
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  simp only [frozen_of_none hu]
  rw [C_cacheQuery hx, V_cacheQuery_nat hx,
    Finset.sum_congr rfl fun e' he' => C_congr (hrest e' he'),
    Finset.sum_congr rfl fun e' he' => V_congr (hrest e' he')]
  constructor <;> ring

theorem postBad_fresh {x : HashInput} (hx : cache x = none) (u : HashOutput)
    (h : PostBad parameter root trace (cache.cacheQuery x u)) :
    PostBad parameter root trace cache ∨
      (signedInd parameter root x trace = 1 ∧ truncateHash u = target parameter root x trace) := by
  obtain ⟨e, entry, hf, signature, o, z, o', hs, ho, hfin, hc, ht⟩ := h
  by_cases hxz : input parameter root e z = x
  · subst hxz
    rw [QueryCache.cacheQuery_self, Option.some.injEq] at hc
    subst hc
    have hsigned : ¬Unsigned trace e := by unfold Unsigned; rw [hf]; simp
    refine Or.inr ⟨by rw [signedInd, dec_input, Option.elim_some, ite_eq_right hsigned], ?_⟩
    rw [target, dec_input, Option.elim_some, hf, Option.elim_some, selDigest, hs, Option.elim_some, dig, ho]
    exact ht.symm
  · rw [QueryCache.cacheQuery_of_ne _ _ hxz] at hc
    exact Or.inl ⟨e, entry, hf, signature, o, z, o', hs, ho, hfin, hc, ht⟩

end Fresh

open Classical in
/-- The post-signing collision, as an indicator. -/
noncomputable def postPot (parameter : PublicParameter) (root : Digest) (trace : SigningCacheTrace) (cache : QueryCache HashSpec) : ℝ≥0∞ :=
  if trace.leafIndices.Nodup ∧ PostBad parameter root trace cache then 1 else 0

theorem postPot_fresh {cache : QueryCache HashSpec} {trace : SigningCacheTrace} {x : HashInput}
    (hx : cache x = none) :
    ex (fun u => postPot parameter root trace (cache.cacheQuery x u)) ≤
      postPot parameter root trace cache + signedInd parameter root x trace * N⁻¹ := by
  have hpoint : ∀ u, postPot parameter root trace (cache.cacheQuery x u) ≤ postPot parameter root trace cache +
      signedInd parameter root x trace * if truncateHash u = target parameter root x trace then 1 else 0 := by
    intro u
    unfold postPot
    by_cases h1 : trace.leafIndices.Nodup ∧ PostBad parameter root trace (cache.cacheQuery x u)
    · rw [ite_eq_left h1]
      rcases postBad_fresh hx u h1.2 with h | ⟨hs, ht⟩
      · rw [ite_eq_left ⟨h1.1, h⟩]; exact le_self_add
      · rw [hs, ite_eq_left ht, one_mul]; exact le_add_self
    · rw [ite_eq_right h1]; exact zero_le
  refine (ex_mono hpoint).trans (le_of_eq ?_)
  rw [ex_add, ex_const, ex_const_mul, ex_digest]

/-! ### One signing request -/

section Sign

variable (secretKey : SecretKey) {request : SignRequest} {cache : QueryCache HashSpec}
  {trace : SigningCacheTrace} {r : Option Signature × QueryCache HashSpec}

theorem first_append_eq_of_some {e : LeafIndex} {entry : SigningCacheEntry} (new : SigningCacheEntry)
    (h' : first (trace ++ [new]) e = some entry) :
    first trace e = some entry ∨ (Unsigned trace e ∧ entry = new) := by
  cases h : first trace e with
  | some other =>
      rw [first_append_of_some h] at h'
      exact Or.inl h'
  | none =>
      refine Or.inr ⟨h, ?_⟩
      by_cases hl : new.request.leafIndex = e
      · subst hl
        unfold first at h h'
        rw [List.find?_append, h] at h'
        simpa [eq_comm] using h'
      · rw [first_append_of_ne _ hl, h] at h'
        cases h'

variable (hr : r ∈ support ((simulateQ romImpl (Concrete.scheme.sign secretKey request.leafIndex
  request.message)).run cache))
include hr

theorem counts_sign :
    nCount secretKey.parameter secretKey.root r.2 (trace ++ [⟨request, r.1, cache, r.2⟩]) =
        nCount secretKey.parameter secretKey.root cache trace ∧
      vCount secretKey.parameter secretKey.root r.2 (trace ++ [⟨request, r.1, cache, r.2⟩]) =
        vCount secretKey.parameter secretKey.root cache trace ∧
      hvSum secretKey.parameter secretKey.root r.2 (trace ++ [⟨request, r.1, cache, r.2⟩]) =
        hvSum secretKey.parameter secretKey.root cache trace := by
  have h := fun e => frozen_sign_agree secretKey (trace := trace) hr e
  exact ⟨Finset.sum_congr rfl fun e _ => C_congr (h e),
    Finset.sum_congr rfl fun e _ => V_congr (h e),
    Finset.sum_congr rfl fun e _ => by rw [V_congr (h e), H_congr (h e)]⟩

theorem openΦ_sign :
    openΦ secretKey.parameter secretKey.root r.2 (trace ++ [⟨request, r.1, cache, r.2⟩]) +
        (if Unsigned trace request.leafIndex then Φ cache secretKey.parameter secretKey.root request.leafIndex else 0) =
      openΦ secretKey.parameter secretKey.root cache trace := by
  unfold openΦ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ request.leafIndex),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ request.leafIndex),
    ite_eq_right (show ¬Unsigned (trace ++ [⟨request, r.1, cache, r.2⟩]) request.leafIndex from
      first_append_self (trace := trace) ⟨request, r.1, cache, r.2⟩), zero_add, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun e he => ?_)
  have hne := Finset.ne_of_mem_erase he
  have hu : Unsigned (trace ++ [⟨request, r.1, cache, r.2⟩]) e ↔ Unsigned trace e := by
    unfold Unsigned; rw [first_append_of_ne _ (Ne.symm hne)]
  rw [if_congr hu (Φ_congr fun y => sign_other_leaf secretKey hr (Ne.symm hne) y) rfl]

omit hr in
theorem preBad_sign (h : PreBad secretKey (trace ++ [⟨request, r.1, cache, r.2⟩])) :
    PreBad secretKey trace ∨
      (Unsigned trace request.leafIndex ∧
        (⟨request, r.1, cache, r.2⟩ : SigningCacheEntry).CachedSelectionCollision secretKey cache) := by
  obtain ⟨e, entry, hf, hcsc⟩ := h
  rcases first_append_eq_of_some _ hf with hold | ⟨hu, rfl⟩
  · exact Or.inl ⟨e, entry, hold, hcsc⟩
  · by_cases hl : request.leafIndex = e
    · subst hl
      exact Or.inr ⟨hu, hcsc⟩
    · rw [first_append_of_ne _ hl] at hf
      unfold Unsigned at hu
      rw [hu] at hf
      cases hf

theorem postPot_sign :
    postPot secretKey.parameter secretKey.root (trace ++ [⟨request, r.1, cache, r.2⟩]) r.2 ≤
      postPot secretKey.parameter secretKey.root trace cache := by
  unfold postPot
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    obtain ⟨hnodup, e, entry, hf, signature, o, z, o', hs, ho, hfin, hc, ht⟩ := h1
    rw [SigningCacheTrace.leafIndices_append, List.nodup_append] at hnodup
    have hfresh : Unsigned trace request.leafIndex :=
      first_eq_none_iff.mpr fun hmem => hnodup.2.2 _ hmem _ (by simp [SigningCacheTrace.leafIndices]) rfl
    rcases first_append_eq_of_some _ hf with hold | ⟨hu, rfl⟩
    · have hne : request.leafIndex ≠ e := fun hl => by
        subst hl; unfold Unsigned at hfresh; rw [hfresh] at hold; cases hold
      rw [sign_other_leaf secretKey hr hne] at hc
      exact h2 ⟨hnodup.1, e, entry, hold, signature, o, z, o', hs, ho, hfin, hc, ht⟩
    · by_cases hl : request.leafIndex = e
      · subst hl
        change r.2 _ = none at hfin
        rw [hfin] at hc
        cases hc
      · rw [first_append_of_ne _ hl] at hf
        unfold Unsigned at hu
        rw [hu] at hf
        cases hf
  · exact zero_le
  · exact le_rfl

end Sign

end XmssSecurity.Ghost
end

@[expose] public section

/-!
## A signing request at an unsigned leaf index

The signer selects a cached hit `y` with probability at most `W y / 2^144`, so it selects a partnered one with
probability at most `Φ / 2^144`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Ghost

open Partner

theorem scan_landing_eq : Scan.landing = Partner.landing := by
  rw [Scan.landing, Partner.landing, div_eq_mul_inv]
  push_cast
  rfl

variable (secretKey : SecretKey)

theorem scanStatus_eq (leafIndex : LeafIndex) (message : Message) (cache : QueryCache HashSpec) :
    Scan.scanStatus secretKey leafIndex message cache =
      fun ρ => status cache secretKey.parameter secretKey.root leafIndex (message, ρ) := by
  funext ρ
  unfold Scan.scanStatus status input
  cases cache (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex (message, ρ)) with
  | none => rfl
  | some o => by_cases hv : TargetSum.ValidDigest (truncateHash o) <;> simp [hv]

theorem sign_select_le (leafIndex : LeafIndex) (message : Message) (cache : QueryCache HashSpec)
    (ρ : Randomness) (hy : IsHit cache secretKey.parameter secretKey.root leafIndex (message, ρ)) :
    Pr{let r ← (simulateQ romImpl (Concrete.scheme.sign secretKey leafIndex message)).run cache}[∃ s, r.1 = some s ∧ s.randomness = ρ] ≤
      W cache secretKey.parameter secretKey.root leafIndex (message, ρ) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsample :
      (simulateQ romImpl (liftM Concrete.signingRandomness)).run cache =
        (fun base => (base, cache)) <$> Concrete.signingRandomness := by
    change (simulateQ (unifFwdImpl HashSpec +
        (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM Concrete.signingRandomness)).run cache = _
    exact roSim.run_liftM (hashSpec := HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      Concrete.signingRandomness cache
  have hstatus : Scan.scanStatus secretKey leafIndex message cache ρ = .hit := by
    rw [scanStatus_eq]; exact (isHit_iff (message, ρ)).mp hy
  change Pr{let x ← ((simulateQ romImpl (Concrete.precomputedCappedSign secretKey leafIndex message)).run
    cache)}[∃ s, x.1 = some s ∧ s.randomness = ρ] ≤ _
  rw [Concrete.precomputedCappedSign, simulateQ_bind, StateT.run_bind, hsample,
    Concrete.signingRandomness_eq, bind_map_left]
  refine (Scan.selection_uniform_eq secretKey leafIndex message cache ρ hstatus).le.trans (le_of_eq ?_)
  rw [scanStatus_eq, W, ← scan_landing_eq]
  congr 1

open Classical in
/-- **The signer selects a partnered input with probability at most `Φ / 2^144`.** -/
theorem sign_collision_le (leafIndex : LeafIndex) (message : Message) (cache : QueryCache HashSpec) :
    Pr{let r ← (simulateQ romImpl (Concrete.scheme.sign secretKey leafIndex message)).run cache}[(⟨⟨leafIndex, message⟩, r.1, cache, r.2⟩ : SigningCacheEntry).CachedSelectionCollision
          secretKey cache] ≤
      Φ cache secretKey.parameter secretKey.root leafIndex * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  set S : Finset Randomness :=
    Finset.univ.filter fun ρ => IsPartnered cache secretKey.parameter secretKey.root leafIndex (message, ρ)
  calc _ ≤ Pr{let r ← (simulateQ romImpl (Concrete.scheme.sign secretKey leafIndex message)).run cache}[∃ ρ ∈ S, ∃ s, r.1 = some s ∧ s.randomness = ρ] := by
        refine prEvent_mono_of_support _ _ _ fun r hr hcol => ?_
        obtain ⟨sig, so, z, oo, hsig, hso, hoo, hz, htrunc⟩ := hcol
        refine ⟨sig.randomness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sig, hsig, rfl⟩
        exact ⟨so, hso, sign_selected_valid secretKey hr hsig hso, z, hz, oo, hoo, htrunc.symm⟩
    _ ≤ ∑ ρ ∈ S, Pr{let r ← (simulateQ romImpl (Concrete.scheme.sign secretKey leafIndex message)).run cache}[∃ s, r.1 = some s ∧ s.randomness = ρ] :=
        prEvent_exists_finset_le S _ _
    _ ≤ ∑ ρ ∈ S, W cache secretKey.parameter secretKey.root leafIndex (message, ρ) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun ρ hρ => sign_select_le secretKey leafIndex message cache ρ ?_
        obtain ⟨o, ho, hv, -⟩ := (Finset.mem_filter.mp hρ).2
        exact ⟨o, ho, hv⟩
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        refine mul_le_mul' ?_ le_rfl
        rw [Φ, Fintype.sum_prod_type, Finset.sum_filter]
        exact Finset.single_le_sum (f := fun m => ∑ ρ : Randomness,
          if IsPartnered cache secretKey.parameter secretKey.root leafIndex (m, ρ) then
            W cache secretKey.parameter secretKey.root leafIndex (m, ρ) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ message)

end XmssSecurity.Ghost
end

@[expose] public section

/-!
## The adversary phase, query by query

The four potentials on the ghost state and their one-query steps, for `Frame`'s `expectedFinal_le`
and `expectedFinal_ge`:
* `f1 = N² 1{PreBad} + N openΦ`, raised by `aCost` on a fresh encoding query at an unsigned leaf index;
* `f2 = hvSum`, raised by at least `landing · aCost`;
* `f3 = F3 (nCount, vCount, count)`, raised by `A` on the same queries, and `⊤` past the budget;
* `f4 = N² 1{PostBad}`, raised by `N` on an encoding query at a signed leaf index.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Ghost

open Partner

local notation "N" => ((2 ^ digestBits : ℕ) : ℝ≥0∞)

/-- A cost charged on hash queries only. -/
def onHash (g : HashInput → State → ℝ≥0∞) (input : (OracleWorld + SigningSpec).Domain) (s : State) :
    ℝ≥0∞ :=
  Sum.elim (Sum.elim (fun _ => 0) fun x => g x s) (fun _ => 0) input

@[simp] theorem onHash_hash (g : HashInput → State → ℝ≥0∞) (x : HashInput) (s : State) :
    onHash g (.inl (.inr x)) s = g x s := rfl

@[simp] theorem onHash_unif (g : HashInput → State → ℝ≥0∞) (n : ℕ) (s : State) :
    onHash g (.inl (.inl n)) s = 0 := rfl

@[simp] theorem onHash_sign (g : HashInput → State → ℝ≥0∞) (request : SignRequest) (s : State) :
    onHash g (.inr request) s = 0 := rfl

/-! ### The landing probability -/

/-- `landing` as a real number. -/
noncomputable def pReal : ℝ := landing.toReal

theorem landing_eq_ofReal : landing = ENNReal.ofReal pReal := (ENNReal.ofReal_toReal landing_ne_top).symm

theorem pReal_eq : pReal = (TargetSum.validDigests.card : ℝ) / 2 ^ 144 := by
  rw [pReal, landing, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem pReal_ge : 1 / 2 ^ 21 ≤ pReal := by
  rw [pReal_eq, le_div_iff₀ (by positivity)]
  have : (2 : ℝ) ^ 123 ≤ TargetSum.validDigests.card := by exact_mod_cast TargetSum.two_pow_123_le_validDigests_card
  linarith

theorem pReal_le : pReal ≤ 1 / 2 ^ 16 := by
  rw [pReal_eq, div_le_iff₀ (by positivity)]
  have : (TargetSum.validDigests.card : ℝ) ≤ 2 ^ 128 := by exact_mod_cast TargetSum.validDigests_card_le_two_pow_128
  linarith

theorem pReal_pos : 0 < pReal := lt_of_lt_of_le (by positivity) pReal_ge

theorem pReal_le_one : pReal ≤ 1 := pReal_le.trans (by norm_num)

theorem one_sub_landing : 1 - landing = ENNReal.ofReal (1 - pReal) := by
  rw [landing_eq_ofReal, ENNReal.ofReal_sub _ pReal_pos.le, ENNReal.ofReal_one]

theorem landing_ne_zero : landing ≠ 0 := by
  rw [landing_eq_ofReal]; exact (ENNReal.ofReal_pos.mpr pReal_pos).ne'

/-! ### Expectations -/

theorem tsum_le_add_mul_probEvent {β : Type} (mx : ProbComp β) (g : β → ℝ≥0∞) (a b : ℝ≥0∞)
    (E : β → Prop) [DecidablePred E] (h : ∀ r ∈ support mx, g r ≤ a + b * if E r then 1 else 0) :
    ∑' r, Pr{let x ← mx}[x = r] * g r ≤ a + b * Pr{let x ← mx}[E x] := by
  calc ∑' r, Pr{let x ← mx}[x = r] * g r ≤ ∑' r, Pr{let x ← mx}[x = r] * (a + b * if E r then 1 else 0) := by
        refine tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ support mx
        · exact mul_le_mul_right (h r hr) _
        · simp [(prEvent_eq_zero_of_not_mem_support _) hr]
    _ = (∑' r, Pr{let x ← mx}[x = r]) * a + b * Pr{let x ← mx}[E x] := by
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun r => ?_
        split_ifs <;> ring
    _ ≤ a + b * Pr{let x ← mx}[E x] := by
        gcongr
        calc (∑' r, Pr{let x ← mx}[x = r]) * a ≤ 1 * a := by gcongr; exact (OracleComp.tsum_prEvent_le_one _)
          _ = a := one_mul a

theorem tsum_le_of_support {β : Type} (mx : ProbComp β) (g : β → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ r ∈ support mx, g r ≤ a) : ∑' r, Pr{let x ← mx}[x = r] * g r ≤ a := by
  classical
  simpa using tsum_le_add_mul_probEvent mx g a 0 (fun _ => False) (fun r hr => by simpa using h r hr)

theorem tsum_eq_of_support {β : Type} (mx : ProbComp β) (g : β → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ r ∈ support mx, g r = a) : ∑' r, Pr{let x ← mx}[x = r] * g r = a :=
  OracleComp.tsum_prEvent_mul_of_const_on_support mx h

theorem W_ne_top (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (y : Position) : W cache parameter root leafIndex y ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => Common.LoopWalk.reach_ne_top _ _ _ _

theorem Φ_ne_top (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex) :
    Φ cache parameter root leafIndex ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun y _ => by split_ifs; exacts [W_ne_top _ _ _ _ y, ENNReal.zero_ne_top]

/-! ### `f1`: the pre-signing collision -/

variable (publicKey : PublicKey) (secretKey : SecretKey)

open Classical in
noncomputable def f1 (s : State) : ℝ≥0∞ :=
  N * N * (if PreBad secretKey s.1.2 then 1 else 0) + N * openΦ secretKey.parameter secretKey.root s.1.1 s.1.2

noncomputable def cost1 : (OracleWorld + SigningSpec).Domain → State → ℝ≥0∞ :=
  onHash fun x s => aCost secretKey.parameter secretKey.root x s.1.1 s.1.2

theorem f1_step (input : (OracleWorld + SigningSpec).Domain) (s : State) :
    ∑' r, Pr{let x ← (impl publicKey secretKey input).run s}[x = r] * f1 secretKey r.2 ≤
      f1 secretKey s + cost1 secretKey input s := by
  obtain ⟨⟨cache, trace⟩, k⟩ := s
  cases input with
  | inl w =>
      rw [expect_world]
      cases w with
      | inl n =>
          rw [romImpl_expect_unif n cache (fun c => f1 secretKey ((c, trace), tick (.inl (.inl n)) k))]
          exact le_self_add
      | inr x =>
          cases hc : cache x with
          | some o =>
              rw [romImpl_expect_cached hc (fun c => f1 secretKey ((c, trace), tick (.inl (.inr x)) k))]
              exact le_self_add
          | none =>
              rw [romImpl_expect_fresh hc (fun c => f1 secretKey ((c, trace), tick (.inl (.inr x)) k))]
              unfold cost1
              rw [onHash_hash]
              unfold f1
              classical
              rw [ex_add, ex_const (N * N * (if PreBad secretKey trace then 1 else 0)), ex_const_mul, add_assoc]
              refine add_le_add le_rfl ((mul_le_mul' le_rfl (openΦ_fresh hc)).trans (le_of_eq ?_))
              have hN : N * (aCost secretKey.parameter secretKey.root x cache trace * N⁻¹) =
                  aCost secretKey.parameter secretKey.root x cache trace := by
                rw [mul_comm (aCost _ _ _ _ _), ← mul_assoc, N_mul_inv, one_mul]
              rw [mul_add, hN]
  | inr request =>
      rw [expect_sign]
      classical
      set e := request.leafIndex
      set U : ℝ≥0∞ := if Unsigned trace e then Φ cache secretKey.parameter secretKey.root e else 0
      have hU : U ≤ openΦ secretKey.parameter secretKey.root cache trace := by
        rw [openΦ]
        exact Finset.single_le_sum (f := fun e' => if Unsigned trace e' then Φ cache secretKey.parameter secretKey.root e' else 0)
          (fun _ _ => zero_le) (Finset.mem_univ e)
      have hUtop : U ≠ ⊤ := by unfold U; split_ifs; exacts [Φ_ne_top _ _ _ _, ENNReal.zero_ne_top]
      refine (tsum_le_add_mul_probEvent _ _
        (N * N * (if PreBad secretKey trace then 1 else 0) + N * (openΦ secretKey.parameter secretKey.root cache trace - U))
        (N * N * if Unsigned trace e then 1 else 0)
        (fun r => (⟨request, r.1, cache, r.2⟩ : SigningCacheEntry).CachedSelectionCollision secretKey cache)
        fun r hr => ?_).trans ?_
      · have hΦ : openΦ secretKey.parameter secretKey.root r.2 (trace ++ [⟨request, r.1, cache, r.2⟩]) =
            openΦ secretKey.parameter secretKey.root cache trace - U :=
          ENNReal.eq_sub_of_add_eq hUtop (openΦ_sign secretKey hr)
        unfold f1
        rw [hΦ, add_right_comm]
        refine add_le_add ?_ le_rfl
        rw [mul_assoc (N * N), ← mul_add]
        refine mul_le_mul' le_rfl ?_
        by_cases h1 : PreBad secretKey (trace ++ [⟨request, r.1, cache, r.2⟩])
        · rw [ite_eq_left h1]
          rcases preBad_sign secretKey h1 with h | ⟨h, h'⟩
          · rw [ite_eq_left h]; exact le_self_add
          · rw [ite_eq_left h, ite_eq_left h', mul_one]; exact le_add_self
        · rw [ite_eq_right h1]; exact zero_le
      · rw [add_assoc, f1, cost1, onHash_sign, add_zero]
        refine add_le_add le_rfl ?_
        calc N * (openΦ secretKey.parameter secretKey.root cache trace - U) +
              N * N * (if Unsigned trace e then 1 else 0) *
                Pr{let x ← (simulateQ romImpl (Concrete.scheme.sign secretKey request.leafIndex
                  request.message)).run cache}[(⟨request, x.1, cache, x.2⟩ :
                    SigningCacheEntry).CachedSelectionCollision secretKey cache] ≤
            N * (openΦ secretKey.parameter secretKey.root cache trace - U) + N * U := by
              refine add_le_add le_rfl ?_
              unfold U
              split_ifs
              · rw [mul_one, mul_assoc]
                refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (sign_collision_le secretKey e request.message
                  cache)).trans (le_of_eq ?_))
                rw [mul_comm, mul_assoc, mul_comm _ N, N_mul_inv, mul_one]
              · rw [mul_zero, mul_zero, zero_mul]
          _ = N * openΦ secretKey.parameter secretKey.root cache trace := by
              rw [← mul_add, tsub_add_cancel_of_le hU]

theorem aCost_cached {parameter : PublicParameter} {root : Digest} {x : HashInput} {cache : QueryCache HashSpec}
    {o : HashOutput} (hc : cache x = some o) (trace : SigningCacheTrace) :
    aCost parameter root x cache trace = 0 := by
  unfold aCost
  cases dec parameter root x with
  | none => rfl
  | some p => rw [Option.elim_some, ite_eq_right fun h => by rw [hc] at h; exact Option.some_ne_none _ h.1]

theorem counts_fresh_le {parameter : PublicParameter} {root : Digest} {x : HashInput} {cache : QueryCache HashSpec}
    {trace : SigningCacheTrace} (hx : cache x = none) (u : HashOutput) :
    nCount parameter root (cache.cacheQuery x u) trace ≤ nCount parameter root cache trace + 1 := by
  cases hd : dec parameter root x with
  | none =>
      rw [(counts_fresh_closed (fun p hp => by rw [hd] at hp; cases hp) u).1]; omega
  | some p =>
      obtain ⟨e, z⟩ := p
      have hxe := dec_eq_some parameter root hd
      simp only at hxe
      subst hxe
      by_cases hu : Unsigned trace e
      · rw [(counts_fresh_open hx hu u).1]
      · rw [(counts_fresh_closed (fun p hp => by
          rw [dec_input, Option.some.injEq] at hp; subst hp; exact hu) u).1]; omega

theorem tick_world_hash (x : HashInput) (k : ℕ) : tick (.inl (.inr x)) k = k + 1 := by
  simp [tick, IsAdvHash]

theorem tick_world_unif (n : ℕ) (k : ℕ) : tick (.inl (.inl n)) k = k := by
  simp [tick, IsAdvHash]

/-! ### `f2`: the compensator -/

noncomputable def f2 (s : State) : ℝ≥0∞ := hvSum secretKey.parameter secretKey.root s.1.1 s.1.2

theorem f2_step (input : (OracleWorld + SigningSpec).Domain) (s : State) :
    f2 secretKey s + landing * cost1 secretKey input s ≤
      ∑' r, Pr{let x ← (impl publicKey secretKey input).run s}[x = r] * f2 secretKey r.2 := by
  obtain ⟨⟨cache, trace⟩, k⟩ := s
  cases input with
  | inl w =>
      rw [expect_world]
      cases w with
      | inl n =>
          rw [romImpl_expect_unif n cache (fun c => f2 secretKey ((c, trace), tick (.inl (.inl n)) k)),
            cost1, onHash_unif, mul_zero, add_zero]
          exact le_rfl
      | inr x =>
          cases hc : cache x with
          | some o =>
              rw [romImpl_expect_cached hc (fun c => f2 secretKey ((c, trace), tick (.inl (.inr x)) k)),
                cost1, onHash_hash, aCost_cached hc, mul_zero, add_zero]
              exact le_rfl
          | none =>
              rw [romImpl_expect_fresh hc (fun c => f2 secretKey ((c, trace), tick (.inl (.inr x)) k)),
                cost1, onHash_hash]
              exact hvSum_fresh hc
  | inr request =>
      rw [expect_sign, cost1, onHash_sign, mul_zero, add_zero]
      exact le_of_eq (tsum_eq_of_support _ _ _ fun r hr => (counts_sign secretKey hr).2.2).symm

/-! ### `f3`: the moment of the landed count -/

variable (Q : ℕ)

noncomputable def f3 (s : State) : ℝ≥0∞ :=
  F3 pReal Q (nCount secretKey.parameter secretKey.root s.1.1 s.1.2) (vCount secretKey.parameter secretKey.root s.1.1 s.1.2) s.2

noncomputable def cost3 (input : (OracleWorld + SigningSpec).Domain) (s : State) : ℝ≥0∞ :=
  overBudget Q input s +
    ENNReal.ofReal (momentA pReal Q) * onHash (fun x s => openInd secretKey.parameter secretKey.root x s.1.1 s.1.2) input s

def Inv (s : State) : Prop := nCount secretKey.parameter secretKey.root s.1.1 s.1.2 ≤ s.2

theorem inv_step (input : (OracleWorld + SigningSpec).Domain) (s : State) (hs : Inv secretKey s)
    (r) (hr : r ∈ support ((impl publicKey secretKey input).run s)) : Inv secretKey r.2 := by
  obtain ⟨⟨cache, trace⟩, k⟩ := s
  unfold Inv at hs ⊢
  cases input with
  | inl w =>
      obtain ⟨r0, hr0, rfl⟩ := mem_support_world publicKey secretKey hr
      cases w with
      | inl n =>
          rw [romImpl_support_unif hr0, tick_world_unif]
          exact hs
      | inr x =>
          rw [tick_world_hash]
          cases hc : cache x with
          | some o => rw [romImpl_support_cached hc hr0]; exact hs.trans (Nat.le_succ k)
          | none =>
              rw [romImpl_support_fresh hc hr0]
              exact (counts_fresh_le hc r0.1).trans (Nat.succ_le_succ hs)
  | inr request =>
      obtain ⟨r0, hr0, rfl⟩ := mem_support_sign publicKey secretKey hr
      rw [(counts_sign secretKey hr0).1]
      exact hs

theorem f3_step (hQ : Q ≤ 2 ^ 143) (input : (OracleWorld + SigningSpec).Domain) (s : State)
    (hs : Inv secretKey s) :
    ∑' r, Pr{let x ← (impl publicKey secretKey input).run s}[x = r] * f3 secretKey Q r.2 ≤
      f3 secretKey Q s + cost3 secretKey Q input s := by
  obtain ⟨⟨cache, trace⟩, k⟩ := s
  unfold Inv at hs
  by_cases hover : IsAdvHash input ∧ Q ≤ k
  · rw [cost3, overBudget, ite_eq_left hover, top_add, add_top]
    exact le_top
  cases input with
  | inl w =>
      rw [expect_world]
      cases w with
      | inl n =>
          rw [romImpl_expect_unif n cache (fun c => f3 secretKey Q ((c, trace), tick (.inl (.inl n)) k)),
            tick_world_unif]
          exact le_self_add
      | inr x =>
          have hk : k < Q := by
            by_contra h
            exact hover ⟨trivial, by omega⟩
          cases hc : cache x with
          | some o =>
              rw [romImpl_expect_cached hc (fun c => f3 secretKey Q ((c, trace), tick (.inl (.inr x)) k)),
                tick_world_hash]
              exact le_add_right (F3_budget hk)
          | none =>
              rw [romImpl_expect_fresh hc (fun c => f3 secretKey Q ((c, trace), tick (.inl (.inr x)) k)),
                tick_world_hash]
              have hclosed : (∀ p, dec secretKey.parameter secretKey.root x = some p → ¬Unsigned trace p.1) →
                  (ex fun u : HashOutput => f3 secretKey Q ((cache.cacheQuery x u, trace), k + 1)) ≤
                    f3 secretKey Q ((cache, trace), k) + cost3 secretKey Q (.inl (.inr x)) ((cache, trace), k) := by
                intro h
                have hconst : ∀ u : HashOutput, f3 secretKey Q ((cache.cacheQuery x u, trace), k + 1) =
                    F3 pReal Q (nCount secretKey.parameter secretKey.root cache trace) (vCount secretKey.parameter secretKey.root cache trace)
                      (k + 1) := fun u => by
                  unfold f3
                  rw [(counts_fresh_closed h u).1, (counts_fresh_closed h u).2]
                rw [show (fun u : HashOutput => f3 secretKey Q ((cache.cacheQuery x u, trace), k + 1)) =
                  fun _ => F3 pReal Q (nCount secretKey.parameter secretKey.root cache trace)
                    (vCount secretKey.parameter secretKey.root cache trace) (k + 1) from funext hconst, ex_const]
                exact le_add_right (F3_budget hk)
              cases hd : dec secretKey.parameter secretKey.root x with
              | none => exact hclosed fun p hp => by rw [hd] at hp; cases hp
              | some p =>
                  obtain ⟨e, z⟩ := p
                  have hxe := dec_eq_some secretKey.parameter secretKey.root hd
                  simp only at hxe
                  subst hxe
                  by_cases hu : Unsigned trace e
                  · have hopen : ∀ u : HashOutput, f3 secretKey Q ((cache.cacheQuery
                        (input secretKey.parameter secretKey.root e z) u, trace), k + 1) =
                        (fun st : Common.LoopWalk.St => F3 pReal Q (nCount secretKey.parameter secretKey.root cache trace + 1)
                          (vCount secretKey.parameter secretKey.root cache trace + if st = .hit then 1 else 0) (k + 1))
                          (outcome u) := fun u => by
                      unfold f3
                      rw [(counts_fresh_open hc hu u).1, (counts_fresh_open hc hu u).2]
                    rw [show (fun u : HashOutput => f3 secretKey Q ((cache.cacheQuery
                        (input secretKey.parameter secretKey.root e z) u, trace), k + 1)) = _ from funext hopen,
                      ex_outcome (fun st : Common.LoopWalk.St => F3 pReal Q (nCount secretKey.parameter secretKey.root cache trace + 1)
                          (vCount secretKey.parameter secretKey.root cache trace + if st = .hit then 1 else 0) (k + 1)),
                      ite_eq_left (rfl : Common.LoopWalk.St.hit = .hit),
                      ite_eq_right (show ¬Common.LoopWalk.St.miss = .hit by decide), add_zero,
                      cost3, overBudget, ite_eq_right hover, zero_add, onHash_hash, openInd, hd, Option.elim_some,
                      ite_eq_left (show cache (input secretKey.parameter secretKey.root e z) = none ∧ Unsigned trace e from ⟨hc, hu⟩),
                      mul_one, one_sub_landing, landing_eq_ofReal]
                    exact F3_encoding pReal_ge pReal_le hQ hs hk
                  · exact hclosed fun p hp hup => by
                      rw [dec_input, Option.some.injEq] at hp
                      subst hp
                      exact hu hup
  | inr request =>
      rw [expect_sign]
      refine le_add_right (le_of_eq (tsum_eq_of_support _ _ _ fun r hr => ?_))
      unfold f3
      rw [(counts_sign secretKey hr).1, (counts_sign secretKey hr).2.1]

/-- **The mass bound.** -/
theorem landing_mul_hvSum_le {k : ℕ} (parameter : PublicParameter) (root : Digest) (cache : QueryCache HashSpec)
    (trace : SigningCacheTrace) :
    landing * hvSum parameter root cache trace ≤
      landing ^ 2 * F3 pReal Q (nCount parameter root cache trace) (vCount parameter root cache trace) k := by
  set n := nCount parameter root cache trace
  set v := vCount parameter root cache trace
  have h1 : landing * hvSum parameter root cache trace ≤
      landing * ((∑ e, V (frozen cache trace e) parameter root e * C (frozen cache trace e) parameter root e : ℕ) : ℝ≥0∞) +
        (1 - landing) * ((∑ e, V (frozen cache trace e) parameter root e * V (frozen cache trace e) parameter root e : ℕ) :
          ℝ≥0∞) := by
    unfold hvSum
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    calc landing * ((V (frozen cache trace e) parameter root e : ℝ≥0∞) * H (frozen cache trace e) parameter root e) =
          V (frozen cache trace e) parameter root e * (landing * H (frozen cache trace e) parameter root e) := by ring
      _ ≤ V (frozen cache trace e) parameter root e * (landing * C (frozen cache trace e) parameter root e +
            V (frozen cache trace e) parameter root e * (1 - landing)) := mul_le_mul' le_rfl landing_mul_H_le
      _ = _ := by ring
  have hVC : (∑ e, V (frozen cache trace e) parameter root e * C (frozen cache trace e) parameter root e) ≤ v * n := by
    refine (Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left (V (frozen cache trace e) parameter root e) ?_).trans
      (Finset.sum_mul _ _ _).symm.le
    exact Finset.single_le_sum (f := fun e => C (frozen cache trace e) parameter root e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  have hVV : (∑ e, V (frozen cache trace e) parameter root e * V (frozen cache trace e) parameter root e) ≤ v * v := by
    refine (Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left (V (frozen cache trace e) parameter root e) ?_).trans
      (Finset.sum_mul _ _ _).symm.le
    exact Finset.single_le_sum (f := fun e => V (frozen cache trace e) parameter root e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  refine h1.trans ?_
  calc landing * ((∑ e, V (frozen cache trace e) parameter root e * C (frozen cache trace e) parameter root e : ℕ) : ℝ≥0∞) +
        (1 - landing) * ((∑ e, V (frozen cache trace e) parameter root e * V (frozen cache trace e) parameter root e : ℕ) :
          ℝ≥0∞) ≤ landing * ((v * n : ℕ) : ℝ≥0∞) + (1 - landing) * ((v * v : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = ENNReal.ofReal (pReal * v * n + (1 - pReal) * v ^ 2) := by
        rw [one_sub_landing, landing_eq_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul pReal_pos.le, ← ENNReal.ofReal_mul (by linarith [pReal_le_one]),
          ← ENNReal.ofReal_add (mul_nonneg pReal_pos.le (Nat.cast_nonneg _))
            (mul_nonneg (by linarith [pReal_le_one]) (Nat.cast_nonneg _))]
        congr 1
        push_cast
        ring
    _ ≤ ENNReal.ofReal (pReal ^ 2) * F3 pReal Q n v k := ofReal_le_F3 pReal_pos pReal_le_one n v k
    _ = _ := by rw [landing_eq_ofReal, ENNReal.ofReal_pow pReal_pos.le]

/-! ### `f4`: the post-signing collision -/

noncomputable def worldSigned (parameter : PublicParameter) (root : Digest) (trace : SigningCacheTrace) :
    OracleWorld.Domain → ℝ≥0∞
  | .inr x => signedInd parameter root x trace
  | _ => 0

theorem worldSigned_inr (parameter : PublicParameter) (root : Digest) (trace : SigningCacheTrace) (x : HashInput) :
    worldSigned parameter root trace (.inr x) = signedInd parameter root x trace := rfl

theorem worldSigned_inl (parameter : PublicParameter) (root : Digest) (trace : SigningCacheTrace) (n : ℕ) :
    worldSigned parameter root trace (.inl n) = 0 := rfl

theorem postPot_romImpl (parameter : PublicParameter) (root : Digest) (trace : SigningCacheTrace) (w : OracleWorld.Domain)
    (cache : QueryCache HashSpec) :
    ∑' r, Pr{let x ← (romImpl w).run cache}[x = r] * postPot parameter root trace r.2 ≤
      postPot parameter root trace cache + worldSigned parameter root trace w * N⁻¹ := by
  cases w with
  | inl n =>
      rw [romImpl_expect_unif n cache (postPot parameter root trace)]
      exact le_self_add
  | inr x =>
      cases hc : cache x with
      | some o =>
          rw [romImpl_expect_cached hc (postPot parameter root trace)]
          exact le_self_add
      | none =>
          rw [romImpl_expect_fresh hc (postPot parameter root trace), worldSigned_inr]
          exact postPot_fresh hc

theorem worldSigned_le (parameter : PublicParameter) (root : Digest) (trace : SigningCacheTrace) (w : OracleWorld.Domain) :
    worldSigned parameter root trace w ≤ if CappedEncodingMonitor.IsEncodingHashQuery parameter root w then 1 else 0 := by
  cases w with
  | inl n => exact zero_le
  | inr x =>
      rw [worldSigned_inr]
      unfold signedInd
      cases hd : dec parameter root x with
      | none => exact zero_le
      | some p =>
          have hx := dec_eq_some parameter root hd
          have henc : CappedEncodingMonitor.IsEncodingHashQuery parameter root (.inr x) := by
            have h := encodingInputLeafIndex?_encodingInput parameter root p.1 p.2
            have h' : encodingInputLeafIndex? parameter root x = some p.1 := by rw [hx]; exact h
            rw [CappedEncodingMonitor.IsEncodingHashQuery_inr, h']
            rfl
          rw [ite_eq_left henc, Option.elim_some]
          split_ifs
          · exact zero_le
          · exact le_rfl

theorem N_mul_N_mul_inv (a : ℝ≥0∞) : N * N * (a * N⁻¹) = N * a := by
  rw [mul_comm a, mul_assoc, ← mul_assoc N N⁻¹ a, N_mul_inv, one_mul]

noncomputable def f4 (s : State) : ℝ≥0∞ := N * N * postPot secretKey.parameter secretKey.root s.1.2 s.1.1

noncomputable def cost4 (input : (OracleWorld + SigningSpec).Domain) (s : State) : ℝ≥0∞ :=
  N * onHash (fun x s => signedInd secretKey.parameter secretKey.root x s.1.2) input s

theorem f4_step (input : (OracleWorld + SigningSpec).Domain) (s : State) :
    ∑' r, Pr{let x ← (impl publicKey secretKey input).run s}[x = r] * f4 secretKey r.2 ≤
      f4 secretKey s + cost4 secretKey input s := by
  obtain ⟨⟨cache, trace⟩, k⟩ := s
  cases input with
  | inl w =>
      rw [expect_world]
      calc _ = N * N * ∑' r, Pr{let x ← (romImpl w).run cache}[x = r] * postPot secretKey.parameter secretKey.root trace r.2 := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun r => ?_
            rw [mul_left_comm]
            rfl
        _ ≤ N * N * (postPot secretKey.parameter secretKey.root trace cache + worldSigned secretKey.parameter secretKey.root trace w * N⁻¹) :=
            mul_le_mul' le_rfl (postPot_romImpl _ _ _ _ _)
        _ = f4 secretKey ((cache, trace), k) + cost4 secretKey (.inl w) ((cache, trace), k) := by
            rw [mul_add, N_mul_N_mul_inv, f4, cost4]
            cases w with
            | inl n => rw [worldSigned_inl, onHash_unif]
            | inr x => rw [worldSigned_inr, onHash_hash]
  | inr request =>
      rw [expect_sign, cost4, onHash_sign, mul_zero, add_zero]
      refine tsum_le_of_support _ _ _ fun r hr => ?_
      exact mul_le_mul' le_rfl (postPot_sign secretKey hr)

end XmssSecurity.Ghost
end

@[expose] public section

/-!
## One key: the cached-selection collision against the encoding queries

From a key cache with no encoding input, the adversary phase followed by a final computation (the
verification) has a first entry whose selected cached input is partnered, or whose selected digest a
later query repeats, with probability at most the source game's expected encoding queries over
`2^144`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Ghost

open Partner

local notation "N" => ((2 ^ digestBits : ℕ) : ℝ≥0∞)

variable (publicKey : PublicKey) (secretKey : SecretKey) {cache0 : QueryCache HashSpec}
  (hc0 : ∀ e y, cache0 (input secretKey.parameter secretKey.root e y) = none)

section Initial

include hc0

theorem C_initial (e : LeafIndex) : C cache0 secretKey.parameter secretKey.root e = 0 := by
  unfold C
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ h
  rw [hc0] at h
  exact Bool.false_ne_true h

theorem V_initial (e : LeafIndex) : V cache0 secretKey.parameter secretKey.root e = 0 := by
  classical
  unfold V
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y _ ⟨o, ho, -⟩
  rw [hc0] at ho
  cases ho

theorem Φ_initial (e : LeafIndex) : Φ cache0 secretKey.parameter secretKey.root e = 0 := by
  unfold Φ
  refine Finset.sum_eq_zero fun y _ => ite_eq_right ?_
  rintro ⟨o, ho, -⟩
  rw [hc0] at ho
  cases ho

theorem f1_initial : f1 secretKey ((cache0, []), 0) = 0 := by
  have hpre : ¬PreBad secretKey [] := by rintro ⟨e, entry, h, -⟩; cases h
  unfold f1 openΦ
  rw [ite_eq_right hpre, mul_zero, zero_add, Finset.sum_eq_zero fun e _ => by rw [Φ_initial secretKey hc0, ite_self],
    mul_zero]

theorem f2_initial : f2 secretKey ((cache0, []), 0) = 0 := by
  unfold f2 hvSum
  exact Finset.sum_eq_zero fun e _ => by
    rw [show frozen cache0 [] e = cache0 from rfl, V_initial secretKey hc0, Nat.cast_zero, zero_mul]

theorem counts_initial :
    nCount secretKey.parameter secretKey.root cache0 [] = 0 ∧ vCount secretKey.parameter secretKey.root cache0 [] = 0 :=
  ⟨Finset.sum_eq_zero fun e _ => C_initial secretKey hc0 e,
    Finset.sum_eq_zero fun e _ => V_initial secretKey hc0 e⟩

theorem f3_initial (Q : ℕ) : f3 secretKey Q ((cache0, []), 0) = 0 := by
  unfold f3
  rw [(counts_initial secretKey hc0).1, (counts_initial secretKey hc0).2]
  exact F3_zero _ _

theorem inv_initial : Inv secretKey ((cache0, []), 0) := by
  unfold Inv
  rw [(counts_initial secretKey hc0).1]

end Initial

theorem postPot_nil (cache : QueryCache HashSpec) : postPot secretKey.parameter secretKey.root [] cache = 0 := by
  unfold postPot
  rw [ite_eq_right]
  rintro ⟨-, e, entry, h, -⟩
  cases h

/-- The adversary's fresh encoding queries at unsigned leaf indices. -/
noncomputable def openCost : (OracleWorld + SigningSpec).Domain → State → ℝ≥0∞ :=
  onHash fun x s => openInd secretKey.parameter secretKey.root x s.1.1 s.1.2

/-- The adversary's encoding queries at signed leaf indices. -/
noncomputable def signedCost : (OracleWorld + SigningSpec).Domain → State → ℝ≥0∞ :=
  onHash fun x s => signedInd secretKey.parameter secretKey.root x s.1.2

include hc0 in
/-- **Before signing.** -/
theorem preBad_le {α : Type _} (Q : ℕ) (hQ : Q ≤ 2 ^ 143) (computation : OracleComp (OracleWorld + SigningSpec) α)
    (hover : expectedSimulatedCost (impl publicKey secretKey) (overBudget Q) computation ((cache0, []), 0) = 0) :
    N * N * Pr{let r ← (simulateQ (impl publicKey secretKey) computation).run ((cache0, []), 0)}[PreBad secretKey r.2.1.2] ≤
      ENNReal.ofReal (momentA pReal Q) *
        expectedSimulatedCost (impl publicKey secretKey) (openCost secretKey) computation ((cache0, []), 0) := by
  classical
  set s0 : State := ((cache0, []), 0)
  set I := impl publicKey secretKey
  set cost := expectedSimulatedCost I (cost1 secretKey) computation s0
  have hpre : N * N * Pr{let r ← (simulateQ I computation).run s0}[PreBad secretKey r.2.1.2] ≤ cost := by
    refine (const_mul_probEvent_le_expectedFinal I (f1 secretKey) (fun s => PreBad secretKey s.1.2) (N * N)
      (fun s h => ?_) computation s0).trans ?_
    · unfold f1; rw [ite_eq_left h, mul_one]; exact le_self_add
    · refine (expectedFinal_le I (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (f1 secretKey)
        (cost1 secretKey) (fun input s _ => f1_step publicKey secretKey input s) computation s0 trivial).trans ?_
      rw [f1_initial secretKey hc0, zero_add]
  have h2 : landing * cost ≤ expectedFinal I (f2 secretKey) computation s0 := by
    have h := expectedFinal_ge I (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (f2 secretKey)
      (fun input s => landing * cost1 secretKey input s) (fun input s _ => f2_step publicKey secretKey input s)
      computation s0 trivial
    rwa [f2_initial secretKey hc0, zero_add, expectedSimulatedCost_const_mul] at h
  have h23 : landing * expectedFinal I (f2 secretKey) computation s0 ≤
      landing ^ 2 * expectedFinal I (f3 secretKey Q) computation s0 := by
    unfold expectedFinal
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    rw [mul_left_comm, mul_left_comm (landing ^ 2)]
    exact mul_le_mul' le_rfl (landing_mul_hvSum_le Q (k := r.2.2) secretKey.parameter secretKey.root r.2.1.1
      r.2.1.2)
  have h3 : expectedFinal I (f3 secretKey Q) computation s0 ≤
      ENNReal.ofReal (momentA pReal Q) * expectedSimulatedCost I (openCost secretKey) computation s0 := by
    refine (expectedFinal_le I (inv_step publicKey secretKey) (f3 secretKey Q) (cost3 secretKey Q)
      (fun input s hs => f3_step publicKey secretKey Q hQ input s hs) computation s0
      (inv_initial secretKey hc0)).trans (le_of_eq ?_)
    rw [f3_initial secretKey hc0, zero_add]
    unfold cost3
    rw [expectedSimulatedCost_add, expectedSimulatedCost_const_mul, hover, zero_add]
    rfl
  have hl0 : landing ^ 2 ≠ 0 := pow_ne_zero 2 landing_ne_zero
  have hlt : landing ^ 2 ≠ ⊤ := pow_ne_top landing_ne_top
  have hcost : cost ≤ ENNReal.ofReal (momentA pReal Q) *
      expectedSimulatedCost I (openCost secretKey) computation s0 := by
    rw [← ENNReal.mul_le_mul_iff_right hl0 hlt]
    calc landing ^ 2 * cost = landing * (landing * cost) := by ring
      _ ≤ landing * expectedFinal I (f2 secretKey) computation s0 := mul_le_mul' le_rfl h2
      _ ≤ _ := h23.trans (mul_le_mul' le_rfl h3)
  exact hpre.trans hcost

/-- **After signing.** The final computation's encoding queries each repeat a selected digest with
probability `2^-144`. -/
theorem postPot_final_le {β : Type _} (trace : SigningCacheTrace) (computation : OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) :
    ∑' y, Pr{let x ← (simulateQ romImpl computation).run cache}[x = y] * (N * N * postPot secretKey.parameter secretKey.root trace y.2) ≤
      N * N * postPot secretKey.parameter secretKey.root trace cache +
        N * expectedSimulatedQueryCount romImpl
          (CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter secretKey.root) computation cache := by
  refine (expectedFinal_le romImpl (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun c => N * N * postPot secretKey.parameter secretKey.root trace c)
    (fun w _ => N * worldSigned secretKey.parameter secretKey.root trace w) (fun w c _ => ?_) computation cache trivial).trans ?_
  · calc _ = N * N * ∑' r, Pr{let x ← (romImpl w).run c}[x = r] * postPot secretKey.parameter secretKey.root trace r.2 := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun r => mul_left_comm _ _ _
      _ ≤ N * N * (postPot secretKey.parameter secretKey.root trace c + worldSigned secretKey.parameter secretKey.root trace w * N⁻¹) :=
          mul_le_mul' le_rfl (postPot_romImpl _ _ _ _ _)
      _ = _ := by rw [mul_add, N_mul_N_mul_inv]
  · refine add_le_add le_rfl ?_
    rw [expectedSimulatedCost_const_mul, ← expectedSimulatedCost_indicator]
    exact mul_le_mul' le_rfl (expectedSimulatedCost_mono romImpl
      (fun w _ => worldSigned_le secretKey.parameter secretKey.root trace w) computation cache)

theorem momentA_le_N {Q : ℕ} (hQ : Q < 2 ^ 143) : ENNReal.ofReal (momentA pReal Q) ≤ N := by
  have hd : digestBits = 144 := rfl
  have hN : N = ENNReal.ofReal ((2 : ℝ) ^ digestBits) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [hN]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hd]
  have hQ' : (Q : ℝ) ≤ 2 ^ 143 := by exact_mod_cast hQ.le
  have hp := pReal_ge
  unfold momentA momentK
  by_cases hsmall : (Q : ℝ) ≤ 2 ^ 143 - 2 ^ 83
  · nlinarith
  · nlinarith

theorem openCost_add_signedCost_le (input : (OracleWorld + SigningSpec).Domain) (s : State) :
    openCost secretKey input s + signedCost secretKey input s ≤
      if IsAdvEncoding secretKey.parameter secretKey.root input then 1 else 0 := by
  rcases input with (n | x) | request
  · rw [openCost, signedCost, onHash_unif, onHash_unif, add_zero]; exact zero_le
  · rw [openCost, signedCost, onHash_hash, onHash_hash]
    refine (openInd_add_signedInd_le x s.1.1 s.1.2).trans ?_
    split_ifs with hd henc
    · exact le_rfl
    · exfalso
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
      have h := encodingInputLeafIndex?_encodingInput secretKey.parameter secretKey.root p.1 p.2
      have h' : encodingInputLeafIndex? secretKey.parameter secretKey.root x = some p.1 := by
        rw [dec_eq_some secretKey.parameter secretKey.root hp]; exact h
      apply henc
      change (encodingInputLeafIndex? secretKey.parameter secretKey.root x).isSome
      rw [h']
      rfl
    · exact zero_le
    · exact le_rfl
  · rw [openCost, signedCost, onHash_sign, onHash_sign, add_zero]; exact zero_le

include hc0 in
/-- **One key**, against the adversary's own encoding queries and the final computation's. -/
theorem collision_le_core {α : Type _} {β : Type _} (Q : ℕ) (hQ : Q < 2 ^ 143) (computation : OracleComp (OracleWorld + SigningSpec) α)
    (cont : α → OracleComp OracleWorld β)
    (hover : expectedSimulatedCost (impl publicKey secretKey) (overBudget Q) computation ((cache0, []), 0) = 0) :
    N * N * Pr{let y ← ((simulateQ (impl publicKey secretKey) computation).run ((cache0, []), 0) >>= fun r =>
        (fun v => (r, v)) <$> (simulateQ romImpl (cont r.1)).run r.2.1.1)}[y.1.2.1.2.leafIndices.Nodup ∧
        (PreBad secretKey y.1.2.1.2 ∨ PostBad secretKey.parameter secretKey.root y.1.2.1.2 y.2.2)] ≤
      N * (expectedSimulatedCost (impl publicKey secretKey)
          (fun input _ => if IsAdvEncoding secretKey.parameter secretKey.root input then 1 else 0) computation ((cache0, []), 0) +
        ∑' y, Pr{let x ← ((simulateQ romImpl (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey
          secretKey) computation)).run cache0)}[x = y] *
          expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter secretKey.root)
            (cont y.1) y.2) := by
  classical
  set s0 : State := ((cache0, []), 0)
  set I := impl publicKey secretKey
  set run := (simulateQ I computation).run s0
  set P := secretKey.parameter
  set R := secretKey.root
  set Ecount := fun (r : α × State) =>
    expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery P R) (cont r.1) r.2.1.1
  -- the event against the two potentials
  have hsplit : N * N * Pr{let y ← run >>= fun r => (fun v => (r, v)) <$> (simulateQ romImpl (cont r.1)).run r.2.1.1}[y.1.2.1.2.leafIndices.Nodup ∧
        (PreBad secretKey y.1.2.1.2 ∨ PostBad P R y.1.2.1.2 y.2.2)] ≤
      ∑' r, Pr{let x ← run}[x = r] * (N * N * (if PreBad secretKey r.2.1.2 then 1 else 0) +
        (f4 secretKey r.2 + N * Ecount r)) := by
    rw [OracleComp.prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [prEvent_map, OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
    calc ∑' v, N * N * (if (fun y : (α × State) × (β × QueryCache HashSpec) => y.1.2.1.2.leafIndices.Nodup ∧
            (PreBad secretKey y.1.2.1.2 ∨ PostBad P R y.1.2.1.2 y.2.2)) ((fun v => (r, v)) v) then
            Pr{let x ← (simulateQ romImpl (cont r.1)).run r.2.1.1}[x = v] else 0) ≤
          ∑' v, Pr{let x ← (simulateQ romImpl (cont r.1)).run r.2.1.1}[x = v] *
            (N * N * (if PreBad secretKey r.2.1.2 then 1 else 0) + N * N * postPot P R r.2.1.2 v.2) := by
          refine tsum_le_tsum fun v => ?_
          dsimp only
          by_cases h1 : r.2.1.2.leafIndices.Nodup ∧ (PreBad secretKey r.2.1.2 ∨ PostBad P R r.2.1.2 v.2)
          · rw [ite_eq_left h1, mul_comm]
            refine mul_le_mul' le_rfl ?_
            by_cases h2 : PreBad secretKey r.2.1.2
            · rw [ite_eq_left h2, mul_one]; exact le_self_add
            · rw [ite_eq_right h2, mul_zero, zero_add]
              unfold postPot
              rw [ite_eq_left ⟨h1.1, h1.2.resolve_left h2⟩, mul_one]
          · rw [ite_eq_right h1, mul_zero]; exact zero_le
      _ = (∑' v, Pr{let x ← (simulateQ romImpl (cont r.1)).run r.2.1.1}[x = v]) *
              (N * N * (if PreBad secretKey r.2.1.2 then 1 else 0)) +
            ∑' v, Pr{let x ← (simulateQ romImpl (cont r.1)).run r.2.1.1}[x = v] * (N * N * postPot P R r.2.1.2 v.2) := by
          simp_rw [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right]
      _ ≤ 1 * (N * N * (if PreBad secretKey r.2.1.2 then 1 else 0)) +
            (N * N * postPot P R r.2.1.2 r.2.1.1 + N * Ecount r) :=
          add_le_add (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
            (postPot_final_le secretKey r.2.1.2 (cont r.1) r.2.1.1)
      _ = _ := by rw [one_mul]; rfl
  have hpre := preBad_le publicKey secretKey hc0 Q hQ.le computation hover
  have hf4 : expectedFinal I (f4 secretKey) computation s0 ≤
      N * expectedSimulatedCost I (signedCost secretKey) computation s0 := by
    refine (expectedFinal_le I (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (f4 secretKey) (cost4 secretKey)
      (fun input s _ => f4_step publicKey secretKey input s) computation s0 trivial).trans (le_of_eq ?_)
    rw [show f4 secretKey s0 = 0 by rw [f4, postPot_nil, mul_zero], zero_add, ← expectedSimulatedCost_const_mul]
    rfl
  have hadv : expectedSimulatedCost I (openCost secretKey) computation s0 +
      expectedSimulatedCost I (signedCost secretKey) computation s0 ≤
      expectedSimulatedCost I (fun input _ => if IsAdvEncoding P R input then 1 else 0) computation s0 := by
    rw [← expectedSimulatedCost_add]
    exact expectedSimulatedCost_mono I (openCost_add_signedCost_le secretKey) computation s0
  have hcont : ∑' r, Pr{let x ← run}[x = r] * Ecount r =
      ∑' y, Pr{let x ← ((simulateQ romImpl (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
        computation)).run cache0)}[x = y] *
        expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery P R) (cont y.1) y.2 := by
    rw [← impl_run_proj, OracleComp.tsum_prEvent_map_mul]
  refine hsplit.trans ?_
  calc ∑' r, Pr{let x ← run}[x = r] * (N * N * (if PreBad secretKey r.2.1.2 then 1 else 0) +
        (f4 secretKey r.2 + N * Ecount r)) =
      N * N * Pr{let r ← run}[PreBad secretKey r.2.1.2] + expectedFinal I (f4 secretKey) computation s0 +
        N * ∑' r, Pr{let x ← run}[x = r] * Ecount r := by
        simp_rw [mul_add]
        rw [tsum_add, tsum_add, add_assoc, expectedFinal, ← ENNReal.tsum_mul_left,
          OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
        congr 1
        · refine tsum_congr fun r => ?_
          split_ifs <;> ring
        · congr 1
          exact tsum_congr fun r => mul_left_comm _ _ _
    _ ≤ N * expectedSimulatedCost I (openCost secretKey) computation s0 +
          N * expectedSimulatedCost I (signedCost secretKey) computation s0 + N * ∑' r, Pr{let x ← run}[x = r] * Ecount r :=
        add_le_add (add_le_add (hpre.trans (mul_le_mul' (momentA_le_N hQ) le_rfl)) hf4) le_rfl
    _ ≤ _ := by
        rw [← mul_add, ← mul_add, hcont]
        exact mul_le_mul' le_rfl (add_le_add hadv le_rfl)

end XmssSecurity.Ghost
end

@[expose] public section

/-!
## A cached-selection collision is a pre-signing or a post-signing bad event

The signer selects only inputs whose cached digest, if any, decodes
(`SigningCacheTrace.SelectedValid`, an invariant of the traced adversary phase). So in a winning
game, whose signed leaf indices are distinct, a cached-selection collision is `Ghost.PreBad` (a
first entry selected a cached input partnered in its initial cache) or `Ghost.PostBad` (a later
query repeated a selected digest) (`cachedSelection_event_le`), both defined in
`XmssSecurity.Proof.OwnSecondLane`. `cappedDetailedGameAfterKeygenWithSigningTrace_eq_map` writes the traced
game through the ghost-count handler `Ghost.impl`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- Every signature selected an input whose initially cached digest, if any, is valid. -/
def SigningCacheTrace.SelectedValid (secretKey : SecretKey) (trace : SigningCacheTrace) : Prop :=
  ∀ entry ∈ trace, ∀ signature, entry.signature = some signature → ∀ o,
    entry.initialCache (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex
      (entry.request.message, signature.randomness)) = some o →
    TargetSum.ValidDigest (truncateHash o)

theorem cappedCacheTracedMappedAdversaryImpl_selectedValid {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialCache : QueryCache HashSpec) (initialTrace : SigningCacheTrace)
    (result : α × (QueryCache HashSpec × SigningCacheTrace))
    (htrace : initialTrace.SelectedValid secretKey)
    (hmem : result ∈ support
      ((simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
        computation).run (initialCache, initialTrace))) :
    result.2.2.SelectedValid secretKey := by
  refine OracleComp.simulateQ_run_preservesInv
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => state.2.SelectedValid secretKey) ?_ computation (initialCache, initialTrace) htrace result hmem
  intro input state hstate queryResult hquery
  rw [cappedCacheTracedMappedAdversaryImpl, QueryImpl.extendState_apply, mem_support_bind_iff] at hquery
  obtain ⟨⟨output, finalCache⟩, hbase, hpure⟩ := hquery
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst queryResult
  cases input with
  | inl worldInput => simpa [signingCacheTraceUpdate] using hstate
  | inr request =>
      intro entry hentry
      rw [signingCacheTraceUpdate, List.mem_append] at hentry
      rcases hentry with hentry | hentry
      · exact hstate entry hentry
      · simp only [List.mem_singleton] at hentry
        subst entry
        intro signature hsignature o ho
        exact Ghost.sign_selected_valid secretKey (r := (output, finalCache)) hbase hsignature ho

theorem cappedDetailedGameAfterKeygenWithSigningTrace_selectedValid
    (adversary : Adversary) (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (result : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hmem : result ∈ support
      (cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey initialCache)) :
    result.2.2.SelectedValid secretKey := by
  unfold cappedDetailedGameAfterKeygenWithSigningTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨forgery, adversaryCache, trace⟩, hadversary, hrest⟩ := hmem
  rw [mem_support_bind_iff] at hrest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  exact cappedCacheTracedMappedAdversaryImpl_selectedValid publicKey secretKey
    (adversary.main publicKey) initialCache [] (forgery, (adversaryCache, trace))
    (fun _ h => by cases h) hadversary

open Ghost in
/-- A winning cached-selection collision is a pre-signing partner or a post-signing repeat. -/
theorem cachedSelection_event_le (adversary : Adversary) (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (x : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hx : x ∈ support
      (cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey initialCache))
    (hevent : WinningOutcomeBadEventOccurs x.2.1 x.1 .encoding ∧
      ∃ entry ∈ x.2.2, entry.CachedSelectionCollision x.1.secretKey x.2.1) :
    x.2.2.leafIndices.Nodup ∧
      (PreBad secretKey x.2.2 ∨ PostBad secretKey.parameter secretKey.root x.2.2 x.2.1) := by
  obtain ⟨hsk, hlog, hle, -⟩ :=
    cappedDetailedGameAfterKeygenWithSigningTrace_invariants adversary publicKey secretKey initialCache x hx
  have hpres := cappedDetailedGameAfterKeygenWithSigningTrace_preservesOtherValidEncodingInputs
    adversary publicKey secretKey initialCache x hx
  have hsel := cappedDetailedGameAfterKeygenWithSigningTrace_selectedValid
    adversary publicKey secretKey initialCache x hx
  obtain ⟨hwin, entry, hentry, signature, so, z, oo, hs, hso, hoo, hz, ht⟩ := hevent
  rw [hsk] at hso hoo
  have hnodup : x.2.2.leafIndices.Nodup := by
    have hvalid := hwin.signingTranscript_valid
    rw [← hlog] at hvalid
    unfold SigningTranscript.Valid at hvalid
    simpa [SigningCacheTrace.leafIndices, SigningCacheTrace.toSigningLog, List.map_map,
      Function.comp_def] using hvalid
  have hfirst := first_of_nodup hnodup hentry
  refine ⟨hnodup, ?_⟩
  cases hz0 : entry.initialCache
      (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex z) with
  | some o =>
      have hoo' : oo = o := Option.some.inj (hoo.symm.trans ((hle entry hentry).1 hz0))
      subst hoo'
      exact Or.inl ⟨entry.request.leafIndex, entry, hfirst, signature, so, z, oo, hs, hso, hz0, hz, ht⟩
  | none =>
      refine Or.inr ⟨entry.request.leafIndex, entry, hfirst, signature, so, z, oo, hs, hso, ?_, hoo, ht⟩
      cases hlocal : entry.finalCache
          (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex z) with
      | none => exact hlocal
      | some o3 =>
          have houtput : o3 = oo := Option.some.inj (((hle entry hentry).2 hlocal).symm.trans hoo)
          have hvalid := hsel entry hentry signature hs so hso
          obtain ⟨encoding, hdecode⟩ := hvalid
          have hdecodeLocal : TargetSum.decodeDigest
              (Concrete.CacheView.encodingHash entry.finalCache secretKey.parameter secretKey.root
                entry.request.leafIndex z) = some encoding := by
            rw [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt_eq_of_cache_eq_some hlocal,
              houtput, ← ht]
            exact hdecode
          have hne : Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex
              (entry.request.message, signature.randomness) ≠
              Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex z := fun h =>
            hz (Concrete.CacheView.encodingInput_injective _ _ _ h).symm
          have hnone := hpres entry hentry signature hs entry.request.leafIndex z encoding hdecodeLocal hne hz0
          rw [hlocal] at hnone
          cases hnone

/-- The source game's verification, returning the forgery. -/
noncomputable def verifyCont (publicKey : PublicKey) (forgery : Forgery) : OracleComp OracleWorld (Forgery × Bool) :=
  Concrete.scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature >>= fun verified =>
    pure (forgery, verified)

open Ghost in
theorem cappedDetailedGameAfterKeygenWithSigningTrace_eq_map (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey) (initialCache : QueryCache HashSpec) :
    cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey initialCache =
      (fun y : (Forgery × State) × ((Forgery × Bool) × QueryCache HashSpec) =>
        ((⟨publicKey, secretKey, y.1.1, y.1.2.1.2.toSigningLog, y.2.1.2⟩ : GameOutcome), (y.2.2, y.1.2.1.2))) <$>
      ((simulateQ (impl publicKey secretKey) (adversary.main publicKey)).run ((initialCache, []), 0) >>= fun r =>
        (fun v => (r, v)) <$> (simulateQ romImpl (verifyCont publicKey r.1)).run r.2.1.1) := by
  have h : (simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey) (adversary.main publicKey)).run
      (initialCache, []) = Prod.map id Prod.fst <$>
        (simulateQ (impl publicKey secretKey) (adversary.main publicKey)).run ((initialCache, []), 0) :=
    (OracleComp.extendState_run_proj_eq _ _ _ _ _).symm
  unfold cappedDetailedGameAfterKeygenWithSigningTrace
  rw [h]
  simp [verifyCont, map_bind, bind_map_left, Functor.map_map]

end XmssSecurity
end

@[expose] public section

/-!
## Lane 2 at the adversary's own count

The cached-selection term counts the adversary's own encoding queries and the verification's, and the
structural term the adversary's own moved queries and the verification's: the signer's queries are
encoding queries, never moved. The adversary's two kinds are disjoint, so both terms together cost at
most the adversary's own hash calls and the verification's. The potential argument needs only the
adversary's own count below `2^143`: the ghost count of its queries never passes it.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

section Expected

variable {ι σ : Type} {spec : OracleSpec ι} (implementation : QueryImpl spec (StateT σ ProbComp))

/-- A static bound on the queries a cost charges bounds its expectation. -/
theorem expectedSimulatedCost_le_of_isQueryBoundP {α : Type} (p : ι → Prop) [DecidablePred p]
    (cost : spec.Domain → σ → ℝ≥0∞) (hcost : ∀ t s, cost t s ≤ if p t then 1 else 0)
    (computation : OracleComp spec α) :
    ∀ (n : ℕ) (s : σ), IsQueryBoundP computation p n →
      expectedSimulatedCost implementation cost computation s ≤ n := by
  induction computation using OracleComp.inductionOn with
  | pure value => intros; simp
  | query_bind t next ih =>
      intro n s hbound
      rw [isQueryBoundP_query_bind_iff] at hbound
      rw [expectedSimulatedCost_query_bind]
      have hsum : ∑' r, Pr{let x ← (implementation t).run s}[x = r] *
          expectedSimulatedCost implementation cost (next r.1) r.2 ≤
          ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) := by
        calc _ ≤ ∑' r, Pr{let x ← (implementation t).run s}[x = r] *
              ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) :=
              tsum_le_tsum fun r => mul_le_mul' le_rfl (ih r.1 _ r.2 (hbound.2 r.1))
          _ = (∑' r, Pr{let x ← (implementation t).run s}[x = r]) *
              ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) := ENNReal.tsum_mul_right
          _ ≤ 1 * ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) :=
              mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
          _ = _ := one_mul _
      refine (add_le_add (hcost t s) hsum).trans ?_
      by_cases hp : p t
      · have hn := hbound.1.resolve_left (not_not.2 hp)
        rw [ite_eq_left hp, ite_eq_left hp]
        exact_mod_cast (show 1 + (n - 1) ≤ n by omega)
      · rw [ite_eq_right hp, ite_eq_right hp, zero_add]

end Expected

/-! ## The signer's queries are encoding queries -/

theorem isQueryBoundP_liftM_probComp_zero {α : Type} (computation : ProbComp α)
    (p : OracleWorld.Domain → Prop) [DecidablePred p] (hunif : ∀ n, ¬p (.inl n)) :
    IsQueryBoundP (liftM computation : OracleComp OracleWorld α) p 0 := by
  have hall : IsQueryBoundP computation (fun _ => False) 0 :=
    (isQueryBoundP_congr_pred (fun _ => by simp)).mp ((isQueryBoundP_zero_iff computation (fun _ => True)).2
      (allQueriesSatisfy_of_forall (fun _ => trivial) _))
  exact IsQueryBoundP.liftComp_subSpec (q := p) (fun t => iff_of_false not_false (hunif t)) hall

theorem precomputedSignAttempt_zero (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (p : OracleWorld.Domain → Prop) [DecidablePred p]
    (henc : ∀ payload, ¬p (.inr (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload))) :
    IsQueryBoundP (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) p 0 := by
  have hhash : IsQueryBoundP (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) (fun x => p (.inr x)) 0 := by
    unfold Concrete.precomputedSignAttempt Concrete.encodingHash Concrete.oracleHash
    rw [HasQuery.instOfMonadLift_query, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (henc (message, randomness)), fun u => ?_⟩
    simp only [pure_bind]
    split <;> exact isQueryBoundP_pure _ _ _
  exact IsQueryBoundP.liftComp_subSpec (q := p) (fun _ => Iff.rfl) hhash

theorem precomputedSignBoundedAttempts_zero (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (p : OracleWorld.Domain → Prop) [DecidablePred p]
    (henc : ∀ payload, ¬p (.inr (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload))) :
    ∀ attempts trial, IsQueryBoundP (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message
      base attempts trial) p 0
  | 0, _ => isQueryBoundP_pure _ _ _
  | attempts + 1, trial => by
      rw [Concrete.precomputedSignBoundedAttempts]
      refine isQueryBoundP_bind_zero _ _ (precomputedSignAttempt_zero _ _ _ _ p henc) fun result => ?_
      split
      · exact isQueryBoundP_pure _ _ _
      · exact precomputedSignBoundedAttempts_zero secretKey leafIndex message base p henc attempts (trial + 1)

/-- The model signer makes no query outside its leaf index's encoding inputs. -/
theorem precomputedCappedSign_zero (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (p : OracleWorld.Domain → Prop) [DecidablePred p] (hunif : ∀ n, ¬p (.inl n))
    (henc : ∀ payload, ¬p (.inr (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload))) :
    IsQueryBoundP (Concrete.precomputedCappedSign secretKey leafIndex message) p 0 := by
  rw [Concrete.precomputedCappedSign]
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp_zero _ p hunif) fun base =>
    precomputedSignBoundedAttempts_zero _ _ _ _ p henc _ _

/-! ## The source game's queries through the adversary's -/

namespace Ghost

variable (publicKey : PublicKey) (secretKey : SecretKey)

/-- **The source game's `P`-queries are the adversary's**, when the signer makes none. -/
theorem expectedSimulatedQueryCount_source_le (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (hsign : ∀ (request : SignRequest) cache,
      expectedSimulatedQueryCount romImpl P (Concrete.scheme.sign secretKey request.leafIndex request.message)
        cache = 0)
    {α : Type} (computation : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ (cache : QueryCache HashSpec) (trace : SigningCacheTrace) (k : ℕ),
      expectedSimulatedQueryCount romImpl P
          (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey) computation) cache ≤
        expectedSimulatedCost (impl publicKey secretKey) (fun input _ => if OnWorld P input then 1 else 0)
          computation ((cache, trace), k) := by
  induction computation using OracleComp.inductionOn with
  | pure _ => intros; simp
  | query_bind input next ih =>
      intro cache trace k
      rw [expectedSimulatedCost_query_bind, simulateQ_source_query_bind, expectedSimulatedQueryCount_bind_tsum,
        impl_run, OracleComp.tsum_prEvent_map_mul]
      refine add_le_add ?_ (tsum_le_tsum fun r => mul_le_mul_right (ih _ _ _ _) _)
      cases input with
      | inl world =>
          rw [source_world, expectedSimulatedQueryCount_query]
          exact le_of_eq rfl
      | inr request =>
          rw [source_sign, hsign]
          exact zero_le

theorem isAdvHash_iff (input : (OracleWorld + SigningSpec).Domain) : IsAdvHash input ↔ IsAdvHashAction input := by
  rcases input with (_ | _) | _ <;> simp [IsAdvHash, IsAdvHashAction]

/-- **The ghost count stays within the adversary's own budget.** -/
theorem expectedSimulatedCost_overBudget (Q : ℕ) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ (cache : QueryCache HashSpec) (trace : SigningCacheTrace) (k n : ℕ),
      IsQueryBoundP computation IsAdvHashAction n → k + n ≤ Q →
      expectedSimulatedCost (impl publicKey secretKey) (overBudget Q) computation ((cache, trace), k) = 0 := by
  induction computation using OracleComp.inductionOn with
  | pure value => intros; simp
  | query_bind input next ih =>
      intro cache trace k n hbound hk
      rw [isQueryBoundP_query_bind_iff] at hbound
      rw [expectedSimulatedCost_query_bind]
      have hcost : overBudget Q input ((cache, trace), k) = 0 := by
        unfold overBudget
        rw [ite_eq_right]
        rintro ⟨hadv, hQ⟩
        have := hbound.1.resolve_left (not_not.2 ((isAdvHash_iff input).1 hadv))
        simp only at hQ
        omega
      rw [hcost, zero_add]
      refine tsum_eq_zero_iff.2 fun r => ?_
      by_cases hr : r ∈ support ((impl publicKey secretKey input).run ((cache, trace), k))
      · cases input with
        | inl world =>
            obtain ⟨r0, _, rfl⟩ := mem_support_world publicKey secretKey hr
            rw [ih r0.1 r0.2 trace _ _ (hbound.2 r0.1), mul_zero]
            by_cases hadv : IsAdvHashAction (.inl world : (OracleWorld + SigningSpec).Domain)
            · have h1 := hbound.1.resolve_left (not_not.2 hadv)
              have htick : tick (.inl world) k = k + 1 := by
                rw [tick, ite_eq_left ((isAdvHash_iff _).2 hadv)]
              rw [htick, ite_eq_left hadv]
              omega
            · have htick : tick (.inl world) k = k := by
                rw [tick, ite_eq_right (fun h => hadv ((isAdvHash_iff _).1 h))]
              rw [htick, ite_eq_right hadv]
              exact hk
        | inr request =>
            obtain ⟨r0, _, rfl⟩ := mem_support_sign publicKey secretKey hr
            have hadv : ¬IsAdvHashAction (.inr request : (OracleWorld + SigningSpec).Domain) := by
              simp [IsAdvHashAction]
            rw [ih r0.1 r0.2 _ k n (by simpa only [ite_eq_right hadv] using hbound.2 r0.1) hk, mul_zero]
      · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul]

end Ghost

/-! ## Lane 2 -/

/-- One key's cached-selection term: the adversary's own encoding queries and the verification's. -/
noncomputable def ownDigestTerm (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) : ℝ≥0∞ :=
  expectedSimulatedCost (Ghost.impl keyResult.1.1 keyResult.1.2)
      (fun input _ => if Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root input then 1 else 0)
      (adversary.main keyResult.1.1) ((keyResult.2, []), 0) +
    ∑' y, Pr{let x ← ((simulateQ romImpl (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1
      keyResult.1.2) (adversary.main keyResult.1.1))).run keyResult.2)}[x = y] *
      expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery keyResult.1.2.parameter keyResult.1.2.root)
        (verifyCont keyResult.1.1 y.1) y.2

open Ghost in
/-- Lane 2's digest term, key by key. -/
theorem capped_cachedSelection_le (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hq : q < 2 ^ 143) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningCachedSelectionOccurs x] ≤
      (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
        ownDigestTerm adversary keyResult) / ((2 ^ digestBits : Nat) : ENNReal) := by
  have hproj : Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningCachedSelectionOccurs x] =
      Pr{let x ← cappedDetailedGameWithSigningTrace adversary}[WinningOutcomeBadEventOccurs x.2.1 x.1 .encoding ∧
            ∃ entry ∈ x.2.2, entry.CachedSelectionCollision x.1.secretKey x.2.1] := by
    rw [← cappedDetailedGameWithEncodingTrace_projection, prEvent_map]
    rfl
  rw [hproj, cappedDetailedGameWithSigningTrace, OracleComp.prEvent_bind_eq_tsum, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun keyResult => ?_
  by_cases hkey : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅)
  · rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    obtain ⟨⟨publicKey, secretKey⟩, cache0⟩ := keyResult
    have hc0 : ∀ e y, cache0 (Partner.input secretKey.parameter secretKey.root e y) = none := fun e y =>
      Concrete.precomputedKeygen_cache_none_encodingInput _ (by simpa [Concrete.scheme] using hkey) e y
    have hcore := Ghost.collision_le_core publicKey secretKey hc0 _ hq (adversary.main publicKey)
      (verifyCont publicKey)
      (Ghost.expectedSimulatedCost_overBudget publicKey secretKey q _ cache0 [] 0 q (hown publicKey)
        (by omega))
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl Ghost.N_ne_zero) (Or.inl Ghost.N_ne_top)]
    rw [mul_assoc, ENNReal.mul_le_mul_iff_right Ghost.N_ne_zero Ghost.N_ne_top] at hcore
    refine le_trans ?_ hcore
    rw [mul_comm]
    refine mul_le_mul' le_rfl ?_
    rw [cappedDetailedGameAfterKeygenWithSigningTrace_eq_map, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun y hy hev => ?_
    refine cachedSelection_event_le adversary publicKey secretKey cache0 _ ?_ hev
    rw [cappedDetailedGameAfterKeygenWithSigningTrace_eq_map, support_map]
    exact ⟨y, hy, rfl⟩
  · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul]
    exact zero_le

theorem verifyCont_bound (publicKey : PublicKey) (forgery : Forgery) :
    IsQueryBoundP (verifyCont publicKey forgery) IsWorldHashQuery verifyHashCalls := by
  unfold verifyCont
  rw [show verifyHashCalls = verifyHashCalls + 0 from rfl]
  exact isQueryBoundP_bind (isQueryBoundP_liftM_of_total _ _ (total_verify _ _ _ _)) fun _ _ =>
    isQueryBoundP_pure _ _ _

/-- The structural predicate of a key. -/
abbrev StructuralQuery (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) :
    OracleWorld.Domain → Prop :=
  Rom.IsRelevantHashQuery fun input => keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input

theorem sign_structural_zero (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (request : SignRequest) (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
      (Concrete.scheme.sign keyResult.1.2 request.leafIndex request.message) cache = 0 := by
  refine le_antisymm ?_ zero_le
  have h := expectedSimulatedQueryCount_le_of_isQueryBoundP romImpl (StructuralQuery keyResult)
    (Concrete.scheme.sign keyResult.1.2 request.leafIndex request.message) cache 0
    (precomputedCappedSign_zero keyResult.1.2 request.leafIndex request.message _ (fun _ => id)
      fun payload h => h (keygenStructuralTargetInput_encodingInput _ _ _ payload))
  simpa using h

theorem advEncoding_add_structural_le (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (input : (OracleWorld + SigningSpec).Domain) :
    ((if Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root input then 1 else 0) +
      (if OnWorld (StructuralQuery keyResult) input then 1 else 0) : ℝ≥0∞) ≤
      if IsAdvHashAction input then 1 else 0 := by
  rcases input with (n | x) | request
  · rw [ite_eq_right (show ¬Ghost.IsAdvEncoding _ _ (.inl (.inl n)) from id),
      ite_eq_right (show ¬OnWorld (StructuralQuery keyResult) (.inl (.inl n)) from id), zero_add]
    exact zero_le
  · rw [ite_eq_left (show IsAdvHashAction (.inl (.inr x) : (OracleWorld + SigningSpec).Domain) from rfl)]
    have hdisj := encodingHashQuery_structuralQuery_disjoint keyResult.1.2 keyResult.2 (.inr x)
    by_cases henc : Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root (.inl (.inr x))
    · have hstr : ¬OnWorld (StructuralQuery keyResult) (.inl (.inr x) : (OracleWorld + SigningSpec).Domain) :=
        fun h => hdisj ⟨henc, h⟩
      rw [ite_eq_left henc, ite_eq_right hstr, add_zero]
    · rw [ite_eq_right henc, zero_add]
      split <;> simp
  · rw [ite_eq_right (show ¬Ghost.IsAdvEncoding _ _ (.inr request) from id),
      ite_eq_right (show ¬OnWorld (StructuralQuery keyResult) (.inr request) from id), zero_add]
    exact zero_le

/-- One key's two lane-2 terms cost at most the adversary's own calls and the verification's. -/
theorem ownDigestTerm_add_structural_le (q : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) :
    ownDigestTerm adversary keyResult +
        expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
          (cappedSourceUnloggedDetailedGameAfterKeygen adversary keyResult.1.1 keyResult.1.2) keyResult.2 ≤
      ((q + verifyHashCalls : Nat) : ℝ≥0∞) := by
  obtain ⟨⟨publicKey, secretKey⟩, cache0⟩ := keyResult
  set head := simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey) (adversary.main publicKey)
  set I := Ghost.impl publicKey secretKey
  set run := (simulateQ romImpl head).run cache0
  have hgame : cappedSourceUnloggedDetailedGameAfterKeygen adversary publicKey secretKey =
      head >>= verifyCont publicKey := rfl
  rw [hgame, expectedSimulatedQueryCount_bind_tsum]
  have hhead := Ghost.expectedSimulatedQueryCount_source_le publicKey secretKey
    (StructuralQuery ((publicKey, secretKey), cache0))
    (fun request cache => sign_structural_zero ((publicKey, secretKey), cache0) request cache)
    (adversary.main publicKey) cache0 [] 0
  have hadv : expectedSimulatedCost I (fun input _ => if Ghost.IsAdvEncoding secretKey.parameter secretKey.root input then 1 else 0)
        (adversary.main publicKey) ((cache0, []), 0) +
      expectedSimulatedCost I (fun input _ => if OnWorld (StructuralQuery ((publicKey, secretKey), cache0)) input
        then 1 else 0) (adversary.main publicKey) ((cache0, []), 0) ≤ q := by
    rw [← expectedSimulatedCost_add]
    exact expectedSimulatedCost_le_of_isQueryBoundP I IsAdvHashAction _
      (fun input _ => advEncoding_add_structural_le ((publicKey, secretKey), cache0) input) _ q _ (hown publicKey)
  have hverify : (∑' y, Pr{let x ← run}[x = y] *
        expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter secretKey.root)
          (verifyCont publicKey y.1) y.2) +
      (∑' y, Pr{let x ← run}[x = y] *
        expectedSimulatedQueryCount romImpl (StructuralQuery ((publicKey, secretKey), cache0))
          (verifyCont publicKey y.1) y.2) ≤ verifyHashCalls := by
    rw [← tsum_add]
    calc _ ≤ ∑' y, Pr{let x ← run}[x = y] * (verifyHashCalls : ℝ≥0∞) := by
          refine tsum_le_tsum fun y => ?_
          rw [← mul_add, ← expectedSimulatedQueryCount_or_of_disjoint romImpl _ _
            (encodingHashQuery_structuralQuery_disjoint secretKey cache0)]
          refine mul_le_mul' le_rfl (expectedSimulatedQueryCount_le_of_isQueryBoundP romImpl _ _ _ _ ?_)
          refine IsQueryBoundP.of_imp (fun t ht => ?_) (verifyCont_bound publicKey y.1)
          rcases t with _ | _
          · rcases ht with h | h <;> exact absurd h id
          · exact rfl
      _ = (∑' y, Pr{let x ← run}[x = y]) * (verifyHashCalls : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ ≤ 1 * (verifyHashCalls : ℝ≥0∞) := mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
      _ = _ := one_mul _
  have key : ∀ a b c d e f g : ℝ≥0∞, c ≤ e → a + e ≤ f → b + d ≤ g → (a + b) + (c + d) ≤ f + g :=
    fun a b c d e f g hce h1 h2 => by
      rw [add_add_add_comm]
      exact add_le_add ((add_le_add le_rfl hce).trans h1) h2
  unfold ownDigestTerm
  refine (key _ _ _ _ _ _ _ hhead hadv hverify).trans_eq ?_
  push_cast; rfl

/-- **Lane 2 at the adversary's own count.** -/
theorem hasSecondLaneBound (q : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q)
    (hq : q < 2 ^ 143) :
    HasSecondLaneBound (q + verifyHashCalls) adversary := by
  have hstructural :
      Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[WinningStructuralCollisionOccurs
        execution.2.1.1 execution.1] ≤
      expectedPostKeygenStructuralQueries adversary / ((2 ^ digestBits : Nat) : ENNReal) := by
    calc
      _ = Pr{let execution ← detailedGameWithCache Concrete.scheme adversary}[WinningStructuralCollisionOccurs
          execution.2 execution.1] := by
        rw [← cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map]
      _ ≤ _ := winningStructuralCollision_probability_le_expectedPostKeygenStructuralQueries adversary
  unfold HasSecondLaneBound WinningSecondLaneBadEventOccurs
  calc
    _ ≤ Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningCachedSelectionOccurs x] +
        Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[WinningStructuralCollisionOccurs
          execution.2.1.1 execution.1] := prEvent_or_le _ _ _
    _ ≤ (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          ownDigestTerm adversary keyResult) / ((2 ^ digestBits : Nat) : ENNReal) +
        expectedPostKeygenStructuralQueries adversary / ((2 ^ digestBits : Nat) : ENNReal) :=
      add_le_add (capped_cachedSelection_le q adversary hown hq) hstructural
    _ = (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          (ownDigestTerm adversary keyResult + expectedSimulatedQueryCount romImpl
            (StructuralQuery keyResult) (cappedSourceUnloggedDetailedGameAfterKeygen adversary
              keyResult.1.1 keyResult.1.2) keyResult.2)) / ((2 ^ digestBits : Nat) : ENNReal) := by
      rw [← ENNReal.add_div, expectedPostKeygenStructuralQueries, ← tsum_add]
      simp_rw [mul_add]
    _ ≤ ((q + verifyHashCalls : Nat) : ENNReal) / ((2 ^ digestBits : Nat) : ENNReal) := by
      gcongr
      calc _ ≤ ∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
              ((q + verifyHashCalls : Nat) : ENNReal) :=
            tsum_le_tsum fun keyResult =>
              mul_le_mul' le_rfl (ownDigestTerm_add_structural_le q adversary hown keyResult)
        _ = (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult]) *
              ((q + verifyHashCalls : Nat) : ENNReal) := ENNReal.tsum_mul_right
        _ ≤ 1 * ((q + verifyHashCalls : Nat) : ENNReal) :=
            mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
        _ = _ := one_mul _

end XmssSecurity
end
