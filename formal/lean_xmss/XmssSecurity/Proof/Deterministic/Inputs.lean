module

public import XmssSecurity.Proof.CappedEncodingGameTrace
public import XmssSecurity.Proof.ForgeryCases
public import XmssSecurity.Proof.ChainTableTrajectories
public import XmssSecurity.Proof.BoundedFirstLaneCoupling
public import Mathlib.Data.Set.Card.Arithmetic
public import XmssSecurity.Proof.Bridge.Naturality
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Sum

-- XmssSecurity/Proof/CappedEncodingActionTrace.lean
section

@[expose] public section

/-!
# Fresh encoding collisions hit the capped encoding monitor

Step by step, the encoding trace of `cappedDetailedGameWithEncodingTrace` records the game's fresh
encoding entries (`cappedEncodingTracedMappedAdversaryImpl_validEncodingCollisionInvariants`,
`cappedEncodingTracedMappedAdversaryImpl_postSigningInvariants`), and its signed leaf indices are
distinct in a run with a winning encoding event
(`cappedDetailedGameWithEncodingTrace_validSignLeafIndices_nodup_of_winning`). So a fresh signing
collision (a signature landing on an older valid digest,
`cappedDetailedGameWithEncodingTrace_freshSigningCollision_monitorHit`) and a decoding forged
encoding input still fresh at its signature and colliding with it later
(`cappedDetailedGameWithEncodingTrace_postSigningFreshForgedCollision_monitorHit`) each make the
capped encoding monitor hit on the trace; `LossDecomposition` uses both.
-/

open OracleComp OracleSpec

namespace XmssSecurity

open EncodingMonitor (ObservedAction)

def ValidFreshSigningCollisionsRepresented
    (secretKey : SecretKey) (signingTrace : SigningCacheTrace)
    (actions : EncodingActionTrace) : Prop :=
  signingTrace.leafIndices.Nodup →
    ∀ entry ∈ signingTrace, entry.FreshSigningEncodingCollision secretKey →
      ∃ signedOutput oldOutput before middle after,
        TargetSum.ValidDigest (truncateHash signedOutput) ∧
        TargetSum.ValidDigest (truncateHash oldOutput) ∧
        truncateHash signedOutput = truncateHash oldOutput ∧
        actions = before ++ [ObservedAction.query entry.request.leafIndex oldOutput] ++ middle ++
          [ObservedAction.sign entry.request.leafIndex signedOutput] ++ after

theorem ValidFreshSigningCollisionsRepresented.append_actions
    {secretKey : SecretKey} {signingTrace : SigningCacheTrace}
    {actions : EncodingActionTrace}
    (hrepresented : ValidFreshSigningCollisionsRepresented secretKey signingTrace actions)
    (suffix : EncodingActionTrace) :
    ValidFreshSigningCollisionsRepresented secretKey signingTrace
      (actions ++ suffix) := by
  intro hnodup entry hentry hcollision
  obtain ⟨signedOutput, oldOutput, before, middle, after, hsignedValid,
    holdValid, hdigest, hactions⟩ :=
    hrepresented hnodup entry hentry hcollision
  refine ⟨signedOutput, oldOutput, before, middle, after ++ suffix,
    hsignedValid, holdValid, hdigest, ?_⟩
  rw [hactions]
  simp [List.append_assoc]

theorem cappedCacheTracedMappedAdversaryImpl_query_signingTrace_eq
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      (QueryCache HashSpec × SigningCacheTrace))
    (hmem : result ∈ support
      ((cappedCacheTracedMappedAdversaryImpl publicKey secretKey input).run initialState)) :
    result.2.2 = signingCacheTraceUpdate input initialState.1 result.1
      result.2.1 initialState.2 := by
  rw [cappedCacheTracedMappedAdversaryImpl, QueryImpl.extendState_apply,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨output, finalCache⟩, _hbase, hpure⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  rfl

theorem cappedCacheTracedMappedAdversaryImpl_query_base_support
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      (QueryCache HashSpec × SigningCacheTrace))
    (hmem : result ∈ support
      ((cappedCacheTracedMappedAdversaryImpl publicKey secretKey input).run initialState)) :
    (result.1, result.2.1) ∈ support
      ((cappedUnloggedMappedAdversaryImpl publicKey secretKey input).run initialState.1) := by
  rw [cappedCacheTracedMappedAdversaryImpl, QueryImpl.extendState_apply,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨output, finalCache⟩, hbase, hpure⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact hbase

theorem cappedEncodingTracedMappedAdversaryImpl_query_support_info
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support
      ((cappedEncodingTracedMappedAdversaryImpl publicKey secretKey input).run
        initialState)) :
    ∃ output finalState suffix,
      result = (output, (finalState,
        encodingActionTraceUpdate secretKey input initialState.1 output
          finalState initialState.2)) ∧
      (output, finalState.1) ∈ support
        ((cappedUnloggedMappedAdversaryImpl publicKey secretKey input).run
          initialState.1.1) ∧
      finalState.2 = signingCacheTraceUpdate input initialState.1.1 output
        finalState.1 initialState.1.2 ∧
      initialState.1.1 ≤ finalState.1 ∧
      encodingActionTraceUpdate secretKey input initialState.1 output finalState
        initialState.2 = initialState.2 ++ suffix := by
  rw [cappedEncodingTracedMappedAdversaryImpl, QueryImpl.extendState_apply,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨output, finalState⟩, hbase, hpure⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  have hbaseSupport := cappedCacheTracedMappedAdversaryImpl_query_base_support
    publicKey secretKey input initialState.1 (output, finalState) hbase
  have htraceEq := cappedCacheTracedMappedAdversaryImpl_query_signingTrace_eq
    publicKey secretKey input initialState.1 (output, finalState) hbase
  obtain ⟨suffix, hsuffix⟩ : ∃ suffix : EncodingActionTrace,
      encodingActionTraceUpdate secretKey input initialState.1 output finalState
          initialState.2 = initialState.2 ++ suffix := by
    rcases encodingActionTraceUpdate_eq_or_append secretKey input initialState.1
      output finalState initialState.2 with hsame | ⟨observation, happend⟩
    · exact ⟨[], by simpa using hsame⟩
    · exact ⟨[observation], happend⟩
  exact ⟨output, finalState, suffix, rfl, hbaseSupport, htraceEq,
    cappedUnloggedMappedAdversaryImpl_cache_le publicKey secretKey input
      initialState.1.1 (output, finalState.1) hbaseSupport,
    hsuffix⟩

theorem cappedUnloggedMappedAdversaryImpl_directHash_fresh_cache_eq
    (publicKey : PublicKey) (secretKey : SecretKey)
    (queriedInput targetInput : HashInput)
    (initialCache finalCache : QueryCache HashSpec)
    (output targetOutput : HashOutput)
    (hmem : (output, finalCache) ∈ support
      ((cappedUnloggedMappedAdversaryImpl publicKey secretKey
        (.inl (.inr queriedInput))).run initialCache))
    (hfresh : initialCache targetInput = none)
    (hfinal : finalCache targetInput = some targetOutput) :
    queriedInput = targetInput ∧ output = targetOutput := by
  change (output, finalCache) ∈ support
    ((randomOracle (spec := HashSpec) queriedInput).run initialCache) at hmem
  cases hqueried : initialCache queriedInput with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hqueried, support_map] at hmem
      obtain ⟨sampled, _hsampled, heq⟩ := hmem
      cases heq
      by_cases hinput : queriedInput = targetInput
      · subst targetInput
        have hself := QueryCache.cacheQuery_self initialCache queriedInput output
        rw [hfinal] at hself
        exact ⟨rfl, Option.some.inj hself.symm⟩
      · have hnone : (initialCache.cacheQuery queriedInput output) targetInput = none := by
          rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hinput)]
          exact hfresh
        rw [hfinal] at hnone
        contradiction
  | some cached =>
      rw [QueryImpl.withCaching_run_some _ hqueried, support_pure,
        Set.mem_singleton_iff] at hmem
      cases hmem
      rw [hfresh] at hfinal
      contradiction

theorem cappedUnloggedMappedAdversaryImpl_uniform_cache_eq
    (publicKey : PublicKey) (secretKey : SecretKey)
    (uniformInput : unifSpec.Domain)
    (initialCache : QueryCache HashSpec)
    (result : unifSpec.Range uniformInput × QueryCache HashSpec)
    (hmem : result ∈ support
      ((cappedUnloggedMappedAdversaryImpl publicKey secretKey
        (.inl (.inl uniformInput))).run initialCache)) :
    result.2 = initialCache := by
  have hrun :
      (unifFwdImpl HashSpec uniformInput).run initialCache =
        (fun sample => (sample, initialCache)) <$>
          (liftM (unifSpec.query uniformInput) : ProbComp _) := by
    simpa [simulateQ_query] using
      (unifFwdImpl.simulateQ_run
        (hashSpec := HashSpec)
        (liftM (unifSpec.query uniformInput) : ProbComp _) initialCache)
  change result ∈ support ((unifFwdImpl HashSpec uniformInput).run initialCache) at hmem
  rw [hrun, support_map] at hmem
  obtain ⟨sample, _hsample, heq⟩ := hmem
  exact (congrArg Prod.snd heq).symm

theorem cappedEncodingTracedMappedAdversaryImpl_query_signLeafIndices_sublist
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hsublist : List.Sublist
      (EncodingMonitor.observedSignLeafIndices initialState.2) initialState.1.2.leafIndices)
    (hmem : result ∈ support
      ((cappedEncodingTracedMappedAdversaryImpl publicKey secretKey input).run initialState)) :
    List.Sublist (EncodingMonitor.observedSignLeafIndices result.2.2)
      result.2.1.2.leafIndices := by
  obtain ⟨output, finalState, _suffix, hresult, _hbase, htraceEq,
    _hcacheLe, _hsuffix⟩ :=
    cappedEncodingTracedMappedAdversaryImpl_query_support_info publicKey
      secretKey input initialState result hmem
  subst result
  exact encodingActionTraceUpdate_signLeafIndices_sublist secretKey input initialState.1
    output finalState initialState.2 htraceEq hsublist

theorem cappedEncodingTracedMappedAdversaryImpl_query_freshSigningActionsRepresented
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hrepresented : FreshSigningActionsRepresented secretKey initialState.1.2
      initialState.2)
    (hmem : result ∈ support
      ((cappedEncodingTracedMappedAdversaryImpl publicKey secretKey input).run initialState)) :
    FreshSigningActionsRepresented secretKey result.2.1.2 result.2.2 := by
  obtain ⟨output, finalState, suffix, hresult, hbaseSupport, htraceEq,
    _hcacheLe, hsuffix⟩ :=
    cappedEncodingTracedMappedAdversaryImpl_query_support_info publicKey
      secretKey input initialState result hmem
  subst result
  cases input with
  | inl worldInput =>
      rw [signingCacheTraceUpdate] at htraceEq
      rw [htraceEq, hsuffix]
      exact hrepresented.append_actions suffix
  | inr request =>
      rw [signingCacheTraceUpdate] at htraceEq
      rw [htraceEq]
      intro entry hentry signature hsignature hfresh
      rw [List.mem_append] at hentry
      rcases hentry with hentry | hentry
      · rw [hsuffix]
        exact hrepresented.append_actions suffix entry hentry signature hsignature hfresh
      · simp only [List.mem_singleton] at hentry
        subst entry
        cases output with
        | none => simp at hsignature
        | some returnedSignature =>
            simp only [Option.some.injEq] at hsignature
            subst returnedSignature
            change initialState.1.1
              (Concrete.CacheView.encodingInput secretKey.parameter request.leafIndex
                (request.message, signature.randomness)) = none at hfresh
            have hsignSupport : (some signature, finalState.1) ∈ support
                ((simulateQ romImpl
                  (Concrete.precomputedCappedSign secretKey request.leafIndex
                    request.message)).run
                    initialState.1.1) := by
              change (some signature, finalState.1) ∈ support
                ((simulateQ romImpl
                  (Concrete.precomputedCappedSign secretKey request.leafIndex
                    request.message)).run
                    initialState.1.1) at hbaseSupport
              exact hbaseSupport
            obtain ⟨hashOutput, houtput⟩ :=
              Concrete.precomputedCappedSign_success_encodingInput_cached secretKey
                request initialState.1.1 finalState.1 signature hsignSupport
            refine ⟨hashOutput, initialState.2, [], houtput, ?_⟩
            simp [encodingActionTraceUpdate, encodingObservation?, hfresh, houtput]

theorem cappedEncodingTracedMappedAdversaryImpl_query_unsignedEncodingEntriesRepresented
    (publicKey : PublicKey) (secretKey : SecretKey)
    (baseCache : QueryCache HashSpec)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hrepresented : UnsignedEncodingEntriesRepresented secretKey.parameter baseCache
      initialState.1.1 initialState.1.2 initialState.2)
    (hmem : result ∈ support
      ((cappedEncodingTracedMappedAdversaryImpl publicKey secretKey input).run initialState)) :
    UnsignedEncodingEntriesRepresented secretKey.parameter baseCache
      result.2.1.1 result.2.1.2 result.2.2 := by
  obtain ⟨output, finalState, suffix, hresult, hbaseSupport, htraceEq,
    hcacheLe, hsuffix⟩ :=
    cappedEncodingTracedMappedAdversaryImpl_query_support_info publicKey
      secretKey input initialState result hmem
  subst result
  change UnsignedEncodingEntriesRepresented secretKey.parameter baseCache finalState.1
    finalState.2
      (encodingActionTraceUpdate secretKey input initialState.1 output finalState
        initialState.2)
  cases input with
  | inl worldInput =>
      rw [signingCacheTraceUpdate] at htraceEq
      cases worldInput with
      | inl uniformInput =>
          have hcacheEq := cappedUnloggedMappedAdversaryImpl_uniform_cache_eq publicKey
            secretKey uniformInput initialState.1.1 (output, finalState.1) hbaseSupport
          change finalState.1 = initialState.1.1 at hcacheEq
          rw [htraceEq, hcacheEq]
          simpa [encodingActionTraceUpdate, encodingObservation?] using hrepresented
      | inr queriedInput =>
          rw [htraceEq]
          intro leafIndex hunsigned targetInput targetOutput hencoding hbaseFresh hfinal
          cases hinitial : initialState.1.1 targetInput with
          | some oldOutput =>
              have hfinalOld := hcacheLe hinitial
              have houtputEq : oldOutput = targetOutput := by
                rw [hfinal] at hfinalOld
                exact Option.some.inj hfinalOld.symm
              subst oldOutput
              obtain ⟨before, after, hactions⟩ := hrepresented leafIndex hunsigned
                targetInput targetOutput hencoding hbaseFresh hinitial
              refine ⟨before, after ++ suffix, ?_⟩
              rw [hsuffix, hactions]
              simp [List.append_assoc]
          | none =>
              obtain ⟨hinput, houtput⟩ :=
                cappedUnloggedMappedAdversaryImpl_directHash_fresh_cache_eq publicKey
                  secretKey queriedInput targetInput initialState.1.1 finalState.1
                  output targetOutput hbaseSupport hinitial hfinal
              subst queriedInput
              subst output
              refine ⟨initialState.2, [], ?_⟩
              simp [encodingActionTraceUpdate, encodingObservation?, hinitial,
                hencoding]
  | inr request =>
      rw [signingCacheTraceUpdate] at htraceEq
      rw [htraceEq]
      intro leafIndex hunsigned targetInput targetOutput hencoding hbaseFresh hfinal
      have hunsignedInitial : leafIndex ∉ initialState.1.2.leafIndices := by
        intro hmem
        exact hunsigned (by simp [hmem])
      have hotherLeafIndex : request.leafIndex ≠ leafIndex := by
        intro heq
        subst leafIndex
        exact hunsigned (by simp [SigningCacheTrace.leafIndices])
      cases hinitial : initialState.1.1 targetInput with
      | some oldOutput =>
          have hfinalOld := hcacheLe hinitial
          have houtputEq : oldOutput = targetOutput := by
            rw [hfinal] at hfinalOld
            exact Option.some.inj hfinalOld.symm
          subst oldOutput
          obtain ⟨before, after, hactions⟩ := hrepresented leafIndex hunsignedInitial
            targetInput targetOutput hencoding hbaseFresh hinitial
          refine ⟨before, after ++ suffix, ?_⟩
          rw [hsuffix, hactions]
          simp [List.append_assoc]
      | none =>
          have hsignSupport : (output, finalState.1) ∈ support
              ((simulateQ romImpl
                (Concrete.precomputedCappedSign secretKey request.leafIndex
                  request.message)).run
                  initialState.1.1) := by
            change (output, finalState.1) ∈ support
              ((simulateQ romImpl
                (Concrete.precomputedCappedSign secretKey request.leafIndex
                  request.message)).run
                  initialState.1.1) at hbaseSupport
            exact hbaseSupport
          obtain ⟨targetPair, htargetPair⟩ :=
            exists_encodingInput_of_encodingInputLeafIndex?_eq_some secretKey.parameter
              targetInput leafIndex hencoding
          have hnone :=
            Concrete.precomputedCappedSign_preserves_other_leafIndex_encodingInput
              secretKey request.leafIndex leafIndex request.message targetPair initialState.1.1
              finalState.1 output hsignSupport hotherLeafIndex
            (by rw [htargetPair]; exact hinitial)
          rw [htargetPair, hfinal] at hnone
          cases hnone

theorem cappedEncodingTracedMappedAdversaryImpl_query_validFreshSigningCollisionsRepresented
    (publicKey : PublicKey) (secretKey : SecretKey)
    (baseCache : QueryCache HashSpec)
    (hbaseEncodingFree : ∀ leafIndex input,
      baseCache (Concrete.CacheView.encodingInput secretKey.parameter leafIndex input) = none)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hunsigned : UnsignedEncodingEntriesRepresented secretKey.parameter baseCache
      initialState.1.1 initialState.1.2 initialState.2)
    (hrepresented : ValidFreshSigningCollisionsRepresented secretKey initialState.1.2
      initialState.2)
    (hmem : result ∈ support
      ((cappedEncodingTracedMappedAdversaryImpl publicKey secretKey input).run initialState)) :
    ValidFreshSigningCollisionsRepresented secretKey result.2.1.2 result.2.2 := by
  obtain ⟨output, finalState, suffix, hresult, hbaseSupport, htraceEq,
    _hcacheLe, hsuffix⟩ :=
    cappedEncodingTracedMappedAdversaryImpl_query_support_info publicKey
      secretKey input initialState result hmem
  subst result
  change ValidFreshSigningCollisionsRepresented secretKey finalState.2
    (encodingActionTraceUpdate secretKey input initialState.1 output finalState
      initialState.2)
  cases input with
  | inl worldInput =>
      rw [signingCacheTraceUpdate] at htraceEq
      rw [htraceEq, hsuffix]
      exact hrepresented.append_actions suffix
  | inr request =>
      rw [signingCacheTraceUpdate] at htraceEq
      rw [htraceEq]
      intro hnodup entry hentry hcollision
      have hnodupInitial : initialState.1.2.leafIndices.Nodup :=
        (List.nodup_append.mp (by simpa using hnodup)).1
      rw [List.mem_append] at hentry
      rcases hentry with hentry | hentry
      · rw [hsuffix]
        exact hrepresented.append_actions suffix hnodupInitial entry hentry hcollision
      · simp only [List.mem_singleton] at hentry
        subst entry
        obtain ⟨signature, signedOutput, oldInput, oldOutput, hsignature,
          hfresh, hsigned, hold, _hne, hdigest⟩ := hcollision
        change initialState.1.1
          (Concrete.CacheView.encodingInput secretKey.parameter request.leafIndex
            (request.message, signature.randomness)) = none at hfresh
        change finalState.1
          (Concrete.CacheView.encodingInput secretKey.parameter request.leafIndex
            (request.message, signature.randomness)) = some signedOutput at hsigned
        change initialState.1.1
          (Concrete.CacheView.encodingInput secretKey.parameter request.leafIndex oldInput) =
            some oldOutput at hold
        cases output with
        | none => simp at hsignature
        | some returnedSignature =>
            simp only [Option.some.injEq] at hsignature
            subst returnedSignature
            have hsignSupport : (some signature, finalState.1) ∈ support
                ((simulateQ romImpl
                  (Concrete.precomputedCappedSign secretKey request.leafIndex
                    request.message)).run initialState.1.1) := by
              change (some signature, finalState.1) ∈ support
                ((simulateQ romImpl
                  (Concrete.precomputedCappedSign secretKey request.leafIndex
                    request.message)).run initialState.1.1) at hbaseSupport
              exact hbaseSupport
            obtain ⟨encoding, hdecode⟩ :=
              Concrete.precomputedCappedSign_success_decode secretKey request
                initialState.1.1 finalState.1 signature hsignSupport
            have hsignedValid : TargetSum.ValidDigest (truncateHash signedOutput) := by
              refine ⟨encoding, ?_⟩
              simpa [Concrete.CacheView.encodingHash,
                Concrete.CacheView.digestAt_eq_of_cache_eq_some hsigned] using hdecode
            have holdValid : TargetSum.ValidDigest (truncateHash oldOutput) := by
              rw [← hdigest]
              exact hsignedValid
            have hrequestFresh : request.leafIndex ∉ initialState.1.2.leafIndices := by
              intro hmem
              have hcross := (List.nodup_append.mp (by simpa using hnodup)).2.2
              exact hcross request.leafIndex hmem request.leafIndex
                (by simp [SigningCacheTrace.leafIndices]) rfl
            obtain ⟨before, middle, hqueryActions⟩ := hunsigned request.leafIndex
              hrequestFresh
              (Concrete.CacheView.encodingInput secretKey.parameter request.leafIndex oldInput)
              oldOutput (by simp) (hbaseEncodingFree request.leafIndex oldInput) hold
            refine ⟨signedOutput, oldOutput, before, middle, [], hsignedValid,
              holdValid, hdigest, ?_⟩
            rw [show encodingActionTraceUpdate secretKey (.inr request) initialState.1
                (some signature) finalState initialState.2 =
                initialState.2 ++ [ObservedAction.sign request.leafIndex signedOutput] by
              simp [encodingActionTraceUpdate, encodingObservation?, hfresh, hsigned]]
            rw [hqueryActions]
            simp [List.append_assoc]

theorem cappedEncodingTracedMappedAdversaryImpl_query_postSigningQueriesRepresented
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hsignActions : FreshSigningActionsRepresented secretKey initialState.1.2
      initialState.2)
    (hrepresented : PostSigningQueriesRepresented secretKey initialState.1.2
      initialState.1.1 initialState.2)
    (hmem : result ∈ support
      ((cappedEncodingTracedMappedAdversaryImpl publicKey secretKey input).run initialState)) :
    PostSigningQueriesRepresented secretKey result.2.1.2 result.2.1.1
      result.2.2 := by
  obtain ⟨output, finalState, suffix, hresult, hbaseSupport, htraceEq,
    hcacheLe, hsuffix⟩ :=
    cappedEncodingTracedMappedAdversaryImpl_query_support_info publicKey
      secretKey input initialState result hmem
  subst result
  change PostSigningQueriesRepresented secretKey finalState.2 finalState.1
    (encodingActionTraceUpdate secretKey input initialState.1 output finalState
      initialState.2)
  cases input with
  | inl worldInput =>
      rw [signingCacheTraceUpdate] at htraceEq
      cases worldInput with
      | inl uniformInput =>
          have hcacheEq := cappedUnloggedMappedAdversaryImpl_uniform_cache_eq publicKey
            secretKey uniformInput initialState.1.1 (output, finalState.1) hbaseSupport
          change finalState.1 = initialState.1.1 at hcacheEq
          rw [htraceEq, hcacheEq]
          simpa [encodingActionTraceUpdate, encodingObservation?] using hrepresented
      | inr queriedInput =>
          rw [htraceEq]
          intro hnodup entry hentry signature signedOutput targetInput targetOutput
            hsignature hfresh hsigned hencoding hentryFresh hfinal
          cases hinitial : initialState.1.1 targetInput with
          | some oldOutput =>
              have hfinalOld := hcacheLe hinitial
              have houtputEq : oldOutput = targetOutput := by
                rw [hfinal] at hfinalOld
                exact Option.some.inj hfinalOld.symm
              subst oldOutput
              obtain ⟨before, middle, after, hactions⟩ := hrepresented hnodup entry
                hentry signature signedOutput targetInput targetOutput hsignature hfresh
                hsigned hencoding hentryFresh hinitial
              refine ⟨before, middle, after ++ suffix, ?_⟩
              rw [hsuffix, hactions]
              simp [List.append_assoc]
          | none =>
              obtain ⟨hinput, houtput⟩ :=
                cappedUnloggedMappedAdversaryImpl_directHash_fresh_cache_eq publicKey
                  secretKey queriedInput targetInput initialState.1.1 finalState.1
                  output targetOutput hbaseSupport hinitial hfinal
              subst queriedInput
              subst output
              obtain ⟨actionSignedOutput, before, middle, hcached, hsignActionsEq⟩ :=
                hsignActions entry hentry signature hsignature hfresh
              have hsignedOutputEq : actionSignedOutput = signedOutput := by
                rw [hsigned] at hcached
                exact Option.some.inj hcached.symm
              subst actionSignedOutput
              refine ⟨before, middle, [], ?_⟩
              rw [show encodingActionTraceUpdate secretKey (.inl (.inr targetInput))
                  initialState.1 targetOutput finalState initialState.2 =
                  initialState.2 ++ [ObservedAction.query entry.request.leafIndex targetOutput] by
                simp [encodingActionTraceUpdate, encodingObservation?, hinitial,
                  hencoding]]
              rw [hsignActionsEq]
              simp [List.append_assoc]
  | inr request =>
      rw [signingCacheTraceUpdate] at htraceEq
      rw [htraceEq]
      intro hnodup entry hentry signature signedOutput targetInput targetOutput
        hsignature hfresh hsigned hencoding hentryFresh hfinal
      have hnodupInitial : initialState.1.2.leafIndices.Nodup :=
        (List.nodup_append.mp (by simpa using hnodup)).1
      rw [List.mem_append] at hentry
      rcases hentry with hentry | hentry
      · have hotherLeafIndex : request.leafIndex ≠ entry.request.leafIndex := by
          intro heq
          have hcross := (List.nodup_append.mp (by simpa using hnodup)).2.2
          exact hcross entry.request.leafIndex
            (by exact List.mem_map.mpr ⟨entry, hentry, rfl⟩) request.leafIndex
            (by simp [SigningCacheTrace.leafIndices]) heq.symm
        cases hinitial : initialState.1.1 targetInput with
        | some oldOutput =>
            have hfinalOld := hcacheLe hinitial
            have houtputEq : oldOutput = targetOutput := by
              rw [hfinal] at hfinalOld
              exact Option.some.inj hfinalOld.symm
            subst oldOutput
            obtain ⟨before, middle, after, hactions⟩ := hrepresented hnodupInitial
              entry hentry signature signedOutput targetInput targetOutput hsignature
              hfresh hsigned hencoding hentryFresh hinitial
            refine ⟨before, middle, after ++ suffix, ?_⟩
            rw [hsuffix, hactions]
            simp [List.append_assoc]
        | none =>
            have hsignSupport : (output, finalState.1) ∈ support
                ((simulateQ romImpl
                  (Concrete.precomputedCappedSign secretKey request.leafIndex
                    request.message)).run
                    initialState.1.1) := by
              change (output, finalState.1) ∈ support
                ((simulateQ romImpl
                  (Concrete.precomputedCappedSign secretKey request.leafIndex
                    request.message)).run
                    initialState.1.1) at hbaseSupport
              exact hbaseSupport
            obtain ⟨targetPair, htargetPair⟩ :=
              exists_encodingInput_of_encodingInputLeafIndex?_eq_some secretKey.parameter
                targetInput entry.request.leafIndex hencoding
            have hnone :=
              Concrete.precomputedCappedSign_preserves_other_leafIndex_encodingInput
                secretKey request.leafIndex entry.request.leafIndex request.message targetPair
                initialState.1.1 finalState.1 output hsignSupport hotherLeafIndex
              (by rw [htargetPair]; exact hinitial)
            rw [htargetPair, hfinal] at hnone
            cases hnone
      · simp only [List.mem_singleton] at hentry
        subst entry
        change finalState.1 targetInput = none at hentryFresh
        rw [hfinal] at hentryFresh
        cases hentryFresh

theorem cappedEncodingTracedMappedAdversaryImpl_signLeafIndices_sublist {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : α ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hsublist : List.Sublist
      (EncodingMonitor.observedSignLeafIndices initialState.2) initialState.1.2.leafIndices)
    (hmem : result ∈ support
      ((simulateQ (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
        computation).run initialState)) :
    List.Sublist (EncodingMonitor.observedSignLeafIndices result.2.2)
      result.2.1.2.leafIndices :=
  OracleComp.simulateQ_run_preservesInv
    (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => List.Sublist (EncodingMonitor.observedSignLeafIndices state.2)
      state.1.2.leafIndices)
    (by
      intro input state hstate queryResult hquery
      exact cappedEncodingTracedMappedAdversaryImpl_query_signLeafIndices_sublist
        publicKey secretKey input state queryResult hstate hquery)
    computation initialState hsublist result hmem

theorem cappedEncodingTracedMappedAdversaryImpl_validEncodingCollisionInvariants {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (baseCache : QueryCache HashSpec)
    (hbaseEncodingFree : ∀ leafIndex input,
      baseCache (Concrete.CacheView.encodingInput secretKey.parameter leafIndex input) = none)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : α ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hunsigned : UnsignedEncodingEntriesRepresented secretKey.parameter baseCache
      initialState.1.1 initialState.1.2 initialState.2)
    (hcollisions : ValidFreshSigningCollisionsRepresented secretKey initialState.1.2
      initialState.2)
    (hmem : result ∈ support
      ((simulateQ (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
        computation).run initialState)) :
    UnsignedEncodingEntriesRepresented secretKey.parameter baseCache result.2.1.1
        result.2.1.2 result.2.2 ∧
      ValidFreshSigningCollisionsRepresented secretKey result.2.1.2 result.2.2 :=
  OracleComp.simulateQ_run_preservesInv
    (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
    (fun state =>
      UnsignedEncodingEntriesRepresented secretKey.parameter baseCache
          state.1.1 state.1.2 state.2 ∧
        ValidFreshSigningCollisionsRepresented secretKey state.1.2 state.2)
    (by
      intro input state hstate queryResult hquery
      constructor
      · exact
          cappedEncodingTracedMappedAdversaryImpl_query_unsignedEncodingEntriesRepresented
            publicKey secretKey baseCache input state queryResult hstate.1 hquery
      · exact
          cappedEncodingTracedMappedAdversaryImpl_query_validFreshSigningCollisionsRepresented
            publicKey secretKey baseCache hbaseEncodingFree input state queryResult
            hstate.1 hstate.2 hquery)
    computation initialState ⟨hunsigned, hcollisions⟩ result hmem

theorem cappedEncodingTracedMappedAdversaryImpl_postSigningInvariants {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)
    (result : α ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hsignActions : FreshSigningActionsRepresented secretKey initialState.1.2
      initialState.2)
    (hpostSigning : PostSigningQueriesRepresented secretKey initialState.1.2
      initialState.1.1 initialState.2)
    (hmem : result ∈ support
      ((simulateQ (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
        computation).run initialState)) :
    FreshSigningActionsRepresented secretKey result.2.1.2 result.2.2 ∧
      PostSigningQueriesRepresented secretKey result.2.1.2 result.2.1.1
        result.2.2 :=
  OracleComp.simulateQ_run_preservesInv
    (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
    (fun state =>
      FreshSigningActionsRepresented secretKey state.1.2 state.2 ∧
        PostSigningQueriesRepresented secretKey state.1.2 state.1.1 state.2)
    (by
      intro input state hstate queryResult hquery
      constructor
      · exact cappedEncodingTracedMappedAdversaryImpl_query_freshSigningActionsRepresented
          publicKey secretKey input state queryResult hstate.1 hquery
      · exact cappedEncodingTracedMappedAdversaryImpl_query_postSigningQueriesRepresented
          publicKey secretKey input state queryResult hstate.1 hstate.2 hquery)
    computation initialState ⟨hsignActions, hpostSigning⟩ result hmem

theorem cappedDetailedGameAfterKeygenWithEncodingTrace_signLeafIndices_sublist
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support
      (cappedDetailedGameAfterKeygenWithEncodingTrace adversary publicKey secretKey
        initialCache)) :
    List.Sublist (EncodingMonitor.observedSignLeafIndices result.2.2)
      result.2.1.2.leafIndices := by
  unfold cappedDetailedGameAfterKeygenWithEncodingTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨forgery, adversaryState, encodingTrace⟩, hadversary, hrest⟩ := hmem
  rw [mem_support_bind_iff] at hrest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  have hsublist := cappedEncodingTracedMappedAdversaryImpl_signLeafIndices_sublist
    publicKey secretKey (adversary.main publicKey) ((initialCache, []), [])
    (forgery, (adversaryState, encodingTrace))
    (List.Sublist.refl []) hadversary
  change List.Sublist (EncodingMonitor.observedSignLeafIndices
    (appendVerificationEncodingObservation secretKey forgery adversaryState.1
      finalCache encodingTrace)) adversaryState.2.leafIndices
  let forgedInput := Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
    (forgery.message, forgery.signature.randomness)
  by_cases hfresh : adversaryState.1 forgedInput = none
  · cases houtput : finalCache forgedInput with
    | none =>
        simpa [appendVerificationEncodingObservation, forgedInput, hfresh,
          houtput, EncodingMonitor.observedSignLeafIndices] using hsublist
    | some output =>
        simpa [appendVerificationEncodingObservation, forgedInput, hfresh,
          houtput, EncodingMonitor.observedSignLeafIndices] using hsublist
  · simpa [appendVerificationEncodingObservation, forgedInput, hfresh,
      EncodingMonitor.observedSignLeafIndices] using hsublist

theorem cappedDetailedGameAfterKeygenWithEncodingTrace_validFreshSigningCollisionsRepresented
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (hinitialEncodingFree : ∀ leafIndex input,
      initialCache
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex input) = none)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support
      (cappedDetailedGameAfterKeygenWithEncodingTrace adversary publicKey secretKey
        initialCache)) :
    ValidFreshSigningCollisionsRepresented secretKey result.2.1.2 result.2.2 := by
  unfold cappedDetailedGameAfterKeygenWithEncodingTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨forgery, adversaryState, encodingTrace⟩, hadversary, hrest⟩ := hmem
  rw [mem_support_bind_iff] at hrest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  have hinvariants := cappedEncodingTracedMappedAdversaryImpl_validEncodingCollisionInvariants
    publicKey secretKey initialCache hinitialEncodingFree (adversary.main publicKey)
    ((initialCache, []), []) (forgery, (adversaryState, encodingTrace))
    (UnsignedEncodingEntriesRepresented.refl secretKey.parameter initialCache)
    (by simp [ValidFreshSigningCollisionsRepresented, SigningCacheTrace.leafIndices]) hadversary
  have hrepresented := hinvariants.2
  change ValidFreshSigningCollisionsRepresented secretKey adversaryState.2
    (appendVerificationEncodingObservation secretKey forgery adversaryState.1
      finalCache encodingTrace)
  let forgedInput := Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
    (forgery.message, forgery.signature.randomness)
  by_cases hfresh : adversaryState.1 forgedInput = none
  · cases houtput : finalCache forgedInput with
    | none =>
        simpa [appendVerificationEncodingObservation, forgedInput, hfresh,
          houtput] using hrepresented
    | some output =>
        simpa [appendVerificationEncodingObservation, forgedInput, hfresh, houtput]
          using hrepresented.append_actions
            [EncodingMonitor.ObservedAction.query forgery.leafIndex output]
  · simpa [appendVerificationEncodingObservation, forgedInput, hfresh] using hrepresented

theorem cappedDetailedGameWithEncodingTrace_signLeafIndices_sublist
    (adversary : Adversary)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support (cappedDetailedGameWithEncodingTrace adversary)) :
    List.Sublist (EncodingMonitor.observedSignLeafIndices result.2.2)
      result.2.1.2.leafIndices := by
  unfold cappedDetailedGameWithEncodingTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  exact cappedDetailedGameAfterKeygenWithEncodingTrace_signLeafIndices_sublist adversary
    publicKey secretKey keyCache result hrest

theorem cappedDetailedGameWithEncodingTrace_validFreshSigningCollisionsRepresented
    (adversary : Adversary)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support (cappedDetailedGameWithEncodingTrace adversary)) :
    ValidFreshSigningCollisionsRepresented result.1.secretKey result.2.1.2 result.2.2 := by
  unfold cappedDetailedGameWithEncodingTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨keyResult, hkeygen, hrest⟩ := hmem
  obtain ⟨⟨publicKey, secretKey⟩, keyCache⟩ := keyResult
  have hkeygen' : ((publicKey, secretKey), keyCache) ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  have hencodingFree : ∀ leafIndex input,
      keyCache (Concrete.CacheView.encodingInput secretKey.parameter leafIndex input) = none :=
    fun leafIndex input => Concrete.precomputedKeygen_cache_none_encodingInput
      ((publicKey, secretKey), keyCache) hkeygen' leafIndex input
  have hrepresented :=
    cappedDetailedGameAfterKeygenWithEncodingTrace_validFreshSigningCollisionsRepresented
      adversary publicKey secretKey keyCache hencodingFree result hrest
  have hprojection : (result.1, result.2.1) ∈ support
      (cappedDetailedGameAfterKeygenWithSigningTrace adversary publicKey secretKey keyCache) := by
    rw [← cappedDetailedGameAfterKeygenWithEncodingTrace_projection, support_map]
    exact ⟨result, hrest, rfl⟩
  have hsecretKey :=
    (cappedDetailedGameAfterKeygenWithSigningTrace_invariants adversary publicKey secretKey
      keyCache (result.1, result.2.1) hprojection).1
  rw [hsecretKey]
  exact hrepresented

theorem cappedDetailedGameWithEncodingTrace_signingLeafIndices_nodup_of_winning
    (adversary : Adversary)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support (cappedDetailedGameWithEncodingTrace adversary))
    (hevent : WinningOutcomeBadEventOccurs result.2.1.1 result.1 .encoding) :
    result.2.1.2.leafIndices.Nodup := by
  have hprojected : (result.1, result.2.1) ∈
      support (cappedDetailedGameWithSigningTrace adversary) := by
    rw [← cappedDetailedGameWithEncodingTrace_projection, support_map]
    exact ⟨result, hmem, rfl⟩
  have hlog := (cappedDetailedGameWithSigningTrace_invariants adversary
    (result.1, result.2.1) hprojected).1
  have htraceNodup : result.2.1.2.leafIndices.Nodup := by
    have hvalid := hevent.signingTranscript_valid
    rw [← hlog] at hvalid
    unfold SigningTranscript.Valid at hvalid
    simpa [SigningCacheTrace.leafIndices, SigningCacheTrace.toSigningLog,
      List.map_map, Function.comp_def] using hvalid
  exact htraceNodup

theorem cappedDetailedGameWithEncodingTrace_signLeafIndices_nodup_of_winning
    (adversary : Adversary)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support (cappedDetailedGameWithEncodingTrace adversary))
    (hevent : WinningOutcomeBadEventOccurs result.2.1.1 result.1 .encoding) :
    (EncodingMonitor.observedSignLeafIndices result.2.2).Nodup := by
  have htraceNodup :=
    cappedDetailedGameWithEncodingTrace_signingLeafIndices_nodup_of_winning adversary result
      hmem hevent
  exact htraceNodup.sublist
    (cappedDetailedGameWithEncodingTrace_signLeafIndices_sublist adversary result hmem)

theorem cappedDetailedGameWithEncodingTrace_validSignLeafIndices_nodup_of_winning
    (adversary : Adversary)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support (cappedDetailedGameWithEncodingTrace adversary))
    (hevent : WinningOutcomeBadEventOccurs result.2.1.1 result.1 .encoding) :
    (CappedEncodingMonitor.validObservedSignLeafIndices result.2.2).Nodup := by
  have hraw := cappedDetailedGameWithEncodingTrace_signLeafIndices_nodup_of_winning
    adversary result hmem hevent
  exact hraw.sublist (EncodingMonitor.observedSignLeafIndices_sublist
    (CappedEncodingMonitor.validActions_sublist result.2.2))

theorem CappedEncodingMonitor.runObserved_empty_eq_true_of_query_before_sign_of_valid
    (leafIndex : LeafIndex) (oldOutput signedOutput : HashOutput)
    (before middle after : EncodingActionTrace)
    (holdValid : TargetSum.ValidDigest (truncateHash oldOutput))
    (hsignedValid : TargetSum.ValidDigest (truncateHash signedOutput))
    (hdigest : truncateHash oldOutput = truncateHash signedOutput)
    (hnodup : (CappedEncodingMonitor.validObservedSignLeafIndices
      (before ++ [ObservedAction.query leafIndex oldOutput] ++ middle ++
        [ObservedAction.sign leafIndex signedOutput] ++ after)).Nodup) :
    CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
      (before ++ [ObservedAction.query leafIndex oldOutput] ++ middle ++
        [ObservedAction.sign leafIndex signedOutput] ++ after) = true := by
  rw [CappedEncodingMonitor.runObserved_eq_standard_validActions _ _
    CappedEncodingMonitor.State.valid_empty]
  have hquery : CappedEncodingMonitor.ActionValid (.query leafIndex oldOutput) := holdValid
  have hsign : CappedEncodingMonitor.ActionValid (.sign leafIndex signedOutput) := hsignedValid
  rw [CappedEncodingMonitor.validActions_append_two_valid before middle after
    (.query leafIndex oldOutput) (.sign leafIndex signedOutput) hquery hsign]
  apply EncodingMonitor.runObserved_empty_eq_true_of_query_before_sign_of_nodup
    leafIndex oldOutput signedOutput (CappedEncodingMonitor.validActions before)
      (CappedEncodingMonitor.validActions middle)
      (CappedEncodingMonitor.validActions after) hdigest
  change (EncodingMonitor.observedSignLeafIndices
    (CappedEncodingMonitor.validActions
      (before ++ [ObservedAction.query leafIndex oldOutput] ++ middle ++
        [ObservedAction.sign leafIndex signedOutput] ++ after))).Nodup at hnodup
  rw [CappedEncodingMonitor.validActions_append_two_valid before middle after
    (.query leafIndex oldOutput) (.sign leafIndex signedOutput) hquery hsign] at hnodup
  exact hnodup

theorem CappedEncodingMonitor.runObserved_empty_eq_true_of_sign_before_query_of_valid
    (leafIndex : LeafIndex) (signedOutput forgedOutput : HashOutput)
    (before middle after : EncodingActionTrace)
    (hsignedValid : TargetSum.ValidDigest (truncateHash signedOutput))
    (hforgedValid : TargetSum.ValidDigest (truncateHash forgedOutput))
    (hdigest : truncateHash signedOutput = truncateHash forgedOutput)
    (hnodup : (CappedEncodingMonitor.validObservedSignLeafIndices
      (before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
        [ObservedAction.query leafIndex forgedOutput] ++ after)).Nodup) :
    CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
      (before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
        [ObservedAction.query leafIndex forgedOutput] ++ after) = true := by
  rw [CappedEncodingMonitor.runObserved_eq_standard_validActions _ _
    CappedEncodingMonitor.State.valid_empty]
  have hsign : CappedEncodingMonitor.ActionValid (.sign leafIndex signedOutput) := hsignedValid
  have hquery : CappedEncodingMonitor.ActionValid (.query leafIndex forgedOutput) := hforgedValid
  rw [CappedEncodingMonitor.validActions_append_two_valid before middle after
    (.sign leafIndex signedOutput) (.query leafIndex forgedOutput) hsign hquery]
  apply EncodingMonitor.runObserved_empty_eq_true_of_sign_before_query_of_nodup
    leafIndex signedOutput forgedOutput (CappedEncodingMonitor.validActions before)
      (CappedEncodingMonitor.validActions middle)
      (CappedEncodingMonitor.validActions after) hdigest
  change (EncodingMonitor.observedSignLeafIndices
    (CappedEncodingMonitor.validActions
      (before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
        [ObservedAction.query leafIndex forgedOutput] ++ after))).Nodup at hnodup
  rw [CappedEncodingMonitor.validActions_append_two_valid before middle after
    (.sign leafIndex signedOutput) (.query leafIndex forgedOutput) hsign hquery] at hnodup
  exact hnodup

theorem cappedDetailedGameWithEncodingTrace_freshSigningCollision_monitorHit
    (adversary : Adversary)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support (cappedDetailedGameWithEncodingTrace adversary))
    (hevent : WinningOutcomeBadEventOccurs result.2.1.1 result.1 .encoding)
    (hcollision : ∃ entry ∈ result.2.1.2,
      entry.FreshSigningEncodingCollision result.1.secretKey) :
    CappedEncodingMonitor.runObserved EncodingMonitor.State.empty result.2.2 = true := by
  obtain ⟨entry, hentry, hentryCollision⟩ := hcollision
  have hactionNodup :=
    cappedDetailedGameWithEncodingTrace_validSignLeafIndices_nodup_of_winning
      adversary result hmem hevent
  have hrepresented :=
    cappedDetailedGameWithEncodingTrace_validFreshSigningCollisionsRepresented
      adversary result hmem
  obtain ⟨signedOutput, oldOutput, before, middle, after, hsignedValid,
    holdValid, hdigest, hactions⟩ :=
    hrepresented
      (cappedDetailedGameWithEncodingTrace_signingLeafIndices_nodup_of_winning
        adversary result hmem hevent)
      entry hentry hentryCollision
  rw [hactions]
  exact CappedEncodingMonitor.runObserved_empty_eq_true_of_query_before_sign_of_valid
    entry.request.leafIndex oldOutput signedOutput before middle after holdValid
      hsignedValid hdigest.symm (by simpa [hactions] using hactionNodup)

theorem cappedDetailedGameWithEncodingTrace_postSigningFreshForgedCollision_monitorHit
    (adversary : Adversary)
    (result : GameOutcome ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace))
    (hmem : result ∈ support (cappedDetailedGameWithEncodingTrace adversary))
    (hevent : WinningOutcomeBadEventOccurs result.2.1.1 result.1 .encoding)
    (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash result.2.1.1 result.1.secretKey.parameter
        result.1.forgery.leafIndex
        (result.1.forgery.message, result.1.forgery.signature.randomness)) =
      some encoding)
    (hcollision : ∃ entry ∈ result.2.1.2,
      entry.PostSigningFreshForgedEncodingCollision result.1.secretKey
        result.1.forgery result.2.1.1) :
    CappedEncodingMonitor.runObserved EncodingMonitor.State.empty result.2.2 = true := by
  have htraceNodup :=
    cappedDetailedGameWithEncodingTrace_signingLeafIndices_nodup_of_winning adversary result
      hmem hevent
  have hactionNodup :=
    cappedDetailedGameWithEncodingTrace_validSignLeafIndices_nodup_of_winning adversary result
      hmem hevent
  unfold cappedDetailedGameWithEncodingTrace at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  unfold cappedDetailedGameAfterKeygenWithEncodingTrace at hrest
  rw [mem_support_bind_iff] at hrest
  obtain ⟨⟨forgery, adversaryState, encodingTrace⟩, hadversary, hverifyRest⟩ := hrest
  rw [mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hverifyRest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  have hinvariants := cappedEncodingTracedMappedAdversaryImpl_postSigningInvariants
    publicKey secretKey (adversary.main publicKey) ((keyCache, []), [])
    (forgery, (adversaryState, encodingTrace))
    (by simp [FreshSigningActionsRepresented])
    (by simp [PostSigningQueriesRepresented]) hadversary
  have hsignActions := hinvariants.1
  have hpostSigning := hinvariants.2
  obtain ⟨entry, hentry, hfreshForged, hentryForgedFresh,
    signature, hsignature, hsignedFresh⟩ := hcollision
  obtain ⟨collisionSignature, signedOutput, forgedOutput,
    hcollisionSignature, hleafIndex, _hforgedInitiallyFresh, hsigned,
    hforgedFinal, _hdistinct, hdigest⟩ := hfreshForged
  have hsignatureEq : collisionSignature = signature := by
    rw [hsignature] at hcollisionSignature
    exact (Option.some.inj hcollisionSignature).symm
  subst collisionSignature
  have hleafIndex' : entry.request.leafIndex = forgery.leafIndex := by
    simpa using hleafIndex
  let forgedInput := Concrete.CacheView.encodingInput secretKey.parameter forgery.leafIndex
    (forgery.message, forgery.signature.randomness)
  have hforgedValid : TargetSum.ValidDigest (truncateHash forgedOutput) := by
    refine ⟨encoding, ?_⟩
    simpa [Concrete.CacheView.encodingHash, forgedInput,
      Concrete.CacheView.digestAt_eq_of_cache_eq_some hforgedFinal] using hdecode
  have hsignedValid : TargetSum.ValidDigest (truncateHash signedOutput) := by
    rw [hdigest]
    exact hforgedValid
  cases hadversaryForged : adversaryState.1 forgedInput with
  | some adversaryOutput =>
      have hcacheLe : adversaryState.1 ≤ finalCache :=
        xmssRom_cache_le _ adversaryState.1 (verified, finalCache) hverify
      have hadversaryOutputEq : adversaryOutput = forgedOutput := by
        have hcached := hcacheLe hadversaryForged
        change finalCache forgedInput = some forgedOutput at hforgedFinal
        rw [hforgedFinal] at hcached
        exact Option.some.inj hcached.symm
      subst adversaryOutput
      obtain ⟨before, middle, after, hactionsBase⟩ :=
        hpostSigning htraceNodup entry hentry signature signedOutput forgedInput
          forgedOutput hsignature hsignedFresh hsigned
          (by simp [forgedInput, hleafIndex']) hentryForgedFresh hadversaryForged
      have hactions :
          appendVerificationEncodingObservation secretKey forgery adversaryState.1
              finalCache encodingTrace =
            before ++ [ObservedAction.sign entry.request.leafIndex signedOutput] ++ middle ++
              [ObservedAction.query entry.request.leafIndex forgedOutput] ++ after := by
        simpa [appendVerificationEncodingObservation, forgedInput,
          hadversaryForged] using hactionsBase
      rw [hactions]
      exact CappedEncodingMonitor.runObserved_empty_eq_true_of_sign_before_query_of_valid
        entry.request.leafIndex signedOutput forgedOutput before middle after hsignedValid
        hforgedValid hdigest
        (by simpa [hactions] using hactionNodup)
  | none =>
      obtain ⟨actionOutput, before, middle, hactionOutput, hactionsBase⟩ :=
        hsignActions entry hentry signature hsignature hsignedFresh
      have hactionOutputEq : actionOutput = signedOutput := by
        rw [hsigned] at hactionOutput
        exact Option.some.inj hactionOutput.symm
      subst actionOutput
      have hactions :
          appendVerificationEncodingObservation secretKey forgery adversaryState.1
              finalCache encodingTrace =
            before ++ [ObservedAction.sign entry.request.leafIndex signedOutput] ++ middle ++
              [ObservedAction.query entry.request.leafIndex forgedOutput] ++ [] := by
        have hactionsBase' : encodingTrace =
            before ++ [ObservedAction.sign entry.request.leafIndex signedOutput] ++ middle := by
          simpa using hactionsBase
        change finalCache forgedInput = some forgedOutput at hforgedFinal
        rw [hactionsBase']
        simp [appendVerificationEncodingObservation, forgedInput,
          hadversaryForged, hforgedFinal, ← hleafIndex', List.append_assoc]
      rw [hactions]
      exact CappedEncodingMonitor.runObserved_empty_eq_true_of_sign_before_query_of_valid
        entry.request.leafIndex signedOutput forgedOutput before middle [] hsignedValid
        hforgedValid hdigest
        (by simpa [hactions] using hactionNodup)

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedEncodingSourceImpl.lean
section

@[expose] public section

/-!
# Encoding hash queries and the capped source implementation

`IsEncodingHashQuery parameter` holds the hash queries at an encoding input of some leaf index
(`encodingInputLeafIndex?`). The capped adversary's implementation
`cappedUnloggedMappedAdversaryImpl` is `romImpl` composed with
`cappedSourceUnloggedMappedAdversaryImpl` (`cappedUnloggedMappedAdversaryImpl_eq_source_compose`,
`cappedUnloggedMappedAdversary_simulateQ_run_eq_source`). `CappedUnifiedExpectedDigest`,
`OwnSecondLane` and the `Scan` modules use them.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.CappedEncodingMonitor

def IsEncodingHashQuery (parameter : PublicParameter) :
    OracleWorld.Domain → Prop
  | .inr input => (encodingInputLeafIndex? parameter input).isSome
  | _ => False

theorem IsEncodingHashQuery_inr (parameter : PublicParameter) (input : HashInput) :
    IsEncodingHashQuery parameter (.inr input) =
      (encodingInputLeafIndex? parameter input).isSome := rfl

noncomputable instance (parameter : PublicParameter) :
    DecidablePred (IsEncodingHashQuery parameter) :=
  Classical.decPred _

theorem cappedUnloggedMappedAdversaryImpl_eq_source_compose
    (publicKey : PublicKey) (secretKey : SecretKey) :
    cappedUnloggedMappedAdversaryImpl publicKey secretKey =
      romImpl ∘ₛ
        cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey := by
  funext input
  cases input with
  | inl worldInput =>
      simp [cappedUnloggedMappedAdversaryImpl,
        cappedSourceUnloggedMappedAdversaryImpl]
  | inr request => rfl

theorem cappedUnloggedMappedAdversary_simulateQ_run_eq_source {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (cache : QueryCache HashSpec) :
    (simulateQ (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        computation).run cache =
      (simulateQ romImpl
        (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
          computation)).run cache := by
  rw [cappedUnloggedMappedAdversaryImpl_eq_source_compose,
    QueryImpl.simulateQ_compose]

end XmssSecurity.CappedEncodingMonitor
end

end

-- XmssSecurity/Proof/PrecomputedBoundedSignProbability.lean
section

@[expose] public section

/-!
# One attempt of the capped retry signer

Under `romImpl`, the bounded attempts of `Concrete.precomputedSignBoundedAttempts` unroll into one
attempt with randomizer `base + trial` under the random oracle, then
`Concrete.precomputedSignBoundedAttemptsContinuation`: its signature, or the remaining attempts from
its cache (`Concrete.precomputedSignBoundedAttempts_run_succ_eq`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

noncomputable def Concrete.precomputedSignBoundedAttemptsContinuation
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness) (result : Option Signature × QueryCache HashSpec) :
    ProbComp (Option Signature × QueryCache HashSpec) :=
  match result.1 with
  | some signature => pure (some signature, result.2)
  | none => (simulateQ romImpl
      (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial)).run
        result.2

attribute [irreducible] Concrete.precomputedSignBoundedAttemptsContinuation

theorem Concrete.precomputedSignBoundedAttempts_run_succ_eq
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness) (cache : QueryCache HashSpec) :
    (simulateQ romImpl
      (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base (attempts + 1)
        trial)).run cache =
      ((simulateQ randomOracle
          (Concrete.precomputedSignAttempt secretKey leafIndex message
            (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature))).run cache >>=
          Concrete.precomputedSignBoundedAttemptsContinuation attempts (trial + 1) secretKey
            leafIndex message base) := by
  rw [Concrete.precomputedSignBoundedAttempts, simulateQ_bind, StateT.run_bind]
  have hroute :
      simulateQ romImpl
          (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message
            (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature))) =
        simulateQ randomOracle
          (Concrete.precomputedSignAttempt secretKey leafIndex message
            (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature)) := by
    change simulateQ (unifFwdImpl HashSpec + randomOracle)
        (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message
          (base + BitVec.ofNat randomnessBits trial) :
          OracleComp HashSpec (Option Signature))) = _
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.precomputedSignAttempt secretKey leafIndex message
        (base + BitVec.ofNat randomnessBits trial) :
        OracleComp HashSpec (Option Signature))
  rw [hroute]
  apply bind_congr
  intro result
  rcases result with ⟨result, resultCache⟩
  cases result <;> simp [Concrete.precomputedSignBoundedAttemptsContinuation]

end XmssSecurity
end

end

-- XmssSecurity/Proof/TopKeygenCache.lean
section

@[expose] public section

/-!
# Key generation's cache: the bottom forest's nodes and the top layer

What key generation caches at the bottom forest's Merkle addresses (global node indices, so the
address at `MerkleLevel ℓ` takes nodes below `2^(2h - ℓ - 1)`), and at the top layer's addresses: one honest input per top
chain step, top leaf and top Merkle node, and at a top message digest address only the trials of
the honest bottom root, of which the selected one is the only one that decodes.
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-! ### The bottom forest's Merkle nodes -/

theorem Concrete.precomputedKeygen_cache_has_forestMerkleInput_in_largerCache
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (2 * treeHeight - (level.val + 1))) :
    ∃ output, keyResult.2
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node
        (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node false))
        (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node true))) = some output :=
  Concrete.keygen_cache_has_merkleInput_in_largerCache _
    (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem) largerCache hle level node hnode

theorem Concrete.precomputedKeygen_cache_forestMerkleInput_eq_none_of_ne_in_largerCache
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (2 * treeHeight - (level.val + 1)))
    (left right : Digest)
    (hne : (left, right) ≠
      (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node false),
        Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node true))) :
    keyResult.2
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node left right) = none :=
  Concrete.keygen_cache_merkleInput_eq_none_of_ne_in_largerCache _
    (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem) largerCache hle level node hnode
    left right hne

theorem Concrete.precomputedKeygen_forestMerkleChildren_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (2 * treeHeight - (level.val + 1))) :
    (Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node false),
      Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node true)) =
    (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node false),
      Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node true)) :=
  Concrete.keygen_merkleChildren_eq_of_cache_le _
    (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem) largerCache hle level node hnode

/-- Key generation fixes every honest bottom root in all later cache extensions. -/
theorem Concrete.precomputedKeygen_bottomRoot_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache) (key : TopIndex) :
    Concrete.bottomRoot keyResult.2 keyResult.1.2 key =
      Concrete.bottomRoot largerCache keyResult.1.2 key := by
  have hlevel : treeHeight - 1 < treeHeight := by decide
  let level : MerkleLevel := ⟨treeHeight - 1, hlevel⟩
  have hnode : (Concrete.bottomRootNode key).val < 2 ^ (2 * treeHeight - (level.val + 1)) := by
    have hkey := key.isLt
    simp only [Concrete.bottomRootNode, level, topLifetime, treeHeight] at hkey ⊢
    omega
  have hchildren := Concrete.precomputedKeygen_forestMerkleChildren_eq_of_cache_le keyResult hmem
    largerCache hle level (Concrete.bottomRootNode key) hnode
  obtain ⟨output, hcached⟩ :=
    Concrete.precomputedKeygen_cache_has_forestMerkleInput_in_largerCache keyResult hmem
      largerCache hle level (Concrete.bottomRootNode key) hnode
  simp only [Prod.mk.injEq] at hchildren
  unfold Concrete.bottomRoot
  rw [show treeHeight = (treeHeight - 1) + 1 by decide, Concrete.CacheReplay.treeNode_succ_eq,
    Concrete.CacheReplay.treeNode_succ_eq, dite_eq_left hlevel, dite_eq_left hlevel]
  unfold Concrete.CacheView.merkleHash
  change Concrete.CacheView.digestAt keyResult.2
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level (Concrete.bottomRootNode key)
        _ _) =
    Concrete.CacheView.digestAt largerCache
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level (Concrete.bottomRootNode key)
        _ _)
  rw [hchildren.1, hchildren.2, Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached,
    Concrete.CacheView.digestAt_eq_of_cache_eq_some (hle hcached)]

/-! ### Top chains -/

-- The top tree is fully concrete at `treeHeight`; keep elaboration from unfolding it.
attribute [local irreducible] Concrete.topTreeNode

/-- A precomputed key generation contains a run of the honest computation on its own secret key. -/
theorem Concrete.precomputedKeygen_honestRun
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅)) :
    ∃ (topBase : TopIndex → Randomness)
      (result : Digest × (TopIndex → Option (Randomness × Encoding))),
      result.2 = keyResult.1.2.topSigned ∧
      (result, keyResult.2) ∈ support ((simulateQ randomOracle
        (Concrete.honestKeygen keyResult.1.2.parameter keyResult.1.2.chainStart
          keyResult.1.2.topChainStart (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅) := by
  obtain ⟨parameter, secret, topSecret, topBase, result, hkey, hrun⟩ :=
    Concrete.keygen_support_rootTree _ (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem)
  have hparameter : keyResult.1.2.parameter = parameter := congrArg (fun r => r.2.parameter) hkey
  have hsecret : keyResult.1.2.chainStart = secret := congrArg (fun r => r.2.chainStart) hkey
  have htopSecret : keyResult.1.2.topChainStart = topSecret :=
    congrArg (fun r => r.2.topChainStart) hkey
  have htopSigned : keyResult.1.2.topSigned = result.2 := congrArg (fun r => r.2.topSigned) hkey
  refine ⟨topBase, result, htopSigned.symm, ?_⟩
  rw [hparameter, hsecret, htopSecret]
  exact hrun

theorem Concrete.CacheReplay.eval_topOneTimePublicKey (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest) (key : TopIndex) :
    evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
      (Concrete.topOneTimePublicKey parameter topSecret key :
        OracleComp HashSpec (ChainIndex → Digest)) =
      Concrete.CacheReplay.topOneTimePublicKey cache parameter topSecret key := by
  funext chain
  simp [Concrete.topOneTimePublicKey, Concrete.CacheReplay.topOneTimePublicKey]

/-- Key generation caches every honest top chain step. -/
theorem Concrete.precomputedKeygen_cache_has_topChainInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (key : TopIndex) (chain : ChainIndex) (step : ChainStep) :
    ∃ output, keyResult.2
      (Concrete.CacheView.topChainInput keyResult.1.2.parameter key chain step
        (Wots.walk
          (Concrete.CacheView.topChainStep keyResult.2 keyResult.1.2.parameter key chain)
          0 step.val (keyResult.1.2.topChainStart key chain))) = some output := by
  obtain ⟨topBase, result, _, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
  obtain ⟨beforeCache, afterCache, value, hwalk, hafter⟩ :=
    Concrete.CacheReplay.honestKeygen_runsBelow_topChainWalk hrun key chain (step.val + 1)
      (by have := step.isLt; omega)
  obtain ⟨output, hcached⟩ := Concrete.CacheReplay.keyChainWalk_query_cached_in_largerCache
    keyResult.1.2.parameter (.inr key) chain 0 (step.val + 1)
    (keyResult.1.2.topChainStart key chain) step.val (by omega) (by have := step.isLt; omega)
    beforeCache afterCache keyResult.2 value (by rwa [Concrete.keyChainWalk_inr]) hafter
  have hstep : (⟨0 + step.val, by have := step.isLt; omega⟩ : ChainStep) = step :=
    Fin.ext (Nat.zero_add _)
  rw [hstep] at hcached
  exact ⟨output, hcached⟩

/-- Key generation caches no other input at an honest top chain step's address. -/
theorem Concrete.precomputedKeygen_cache_topChainInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (key : TopIndex) (chain : ChainIndex) (step : ChainStep) (value : Digest)
    (hne : value ≠ Wots.walk
      (Concrete.CacheView.topChainStep keyResult.2 keyResult.1.2.parameter key chain)
      0 step.val (keyResult.1.2.topChainStart key chain)) :
    keyResult.2
      (Concrete.CacheView.topChainInput keyResult.1.2.parameter key chain step value) = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.precomputedKeygen_cache_has_topChainInput keyResult hmem key chain step
  cases hforged : keyResult.2
      (Concrete.CacheView.topChainInput keyResult.1.2.parameter key chain step value) with
  | none => rfl
  | some forgedOutput =>
      exfalso
      obtain ⟨topBase, result, _, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
      have heq := Concrete.CacheReplay.cache_unique_of_query_bound_one _ _ ∅ keyResult.2 result
        (Concrete.honestKeygen_queryBound_topChainAddress keyResult.1.2.parameter
          keyResult.1.2.chainStart keyResult.1.2.topChainStart topBase key chain step)
        (by simp) hrun _ _ forgedOutput honestOutput
        ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl)
        ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl) hforged hhonest
      exact hne (Concrete.digestBytes_injective
        (payload_eq_of_tweakableHashInput_eq _ _ heq))

theorem Concrete.CacheView.topChainStep_eq (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex) (position : Nat)
    (value : Digest) (hposition : position < chainLength - 1) :
    topChainStep cache parameter key chain position value =
      digestAt cache (topChainInput parameter key chain ⟨position, hposition⟩ value) := by
  simp [topChainStep, hposition]

/-- Key generation fixes every honest top chain value in all later cache extensions. -/
theorem Concrete.precomputedKeygen_topChainWalk_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (key : TopIndex) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    Wots.walk
        (Concrete.CacheView.topChainStep keyResult.2 keyResult.1.2.parameter key chain)
        0 steps (keyResult.1.2.topChainStart key chain) =
      Wots.walk
        (Concrete.CacheView.topChainStep largerCache keyResult.1.2.parameter key chain)
        0 steps (keyResult.1.2.topChainStart key chain) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      have hstep : steps < chainLength - 1 := by omega
      obtain ⟨output, hcached⟩ := Concrete.precomputedKeygen_cache_has_topChainInput keyResult
        hmem key chain ⟨steps, hstep⟩
      simp only [Wots.walk, Nat.zero_add]
      rw [← ih (by omega), Concrete.CacheView.topChainStep_eq _ _ _ _ _ _ hstep,
        Concrete.CacheView.topChainStep_eq _ _ _ _ _ _ hstep,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some (hle hcached)]

/-! ### Top leaves -/

theorem Concrete.precomputedKeygen_topOneTimePublicKey_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache) (key : TopIndex) :
    Concrete.CacheReplay.topOneTimePublicKey keyResult.2 keyResult.1.2.parameter
        keyResult.1.2.topChainStart key =
      Concrete.CacheReplay.topOneTimePublicKey largerCache keyResult.1.2.parameter
        keyResult.1.2.topChainStart key := by
  funext chain
  exact Concrete.precomputedKeygen_topChainWalk_eq_of_cache_le keyResult hmem largerCache hle
    key chain (chainLength - 1) le_rfl

/-- Key generation caches every honest top leaf. -/
theorem Concrete.precomputedKeygen_cache_has_topLeafInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (key : TopIndex) :
    ∃ output, keyResult.2
      (Concrete.CacheView.topLeafInput keyResult.1.2.parameter key
        (Concrete.CacheReplay.topOneTimePublicKey keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.topChainStart key)) = some output := by
  obtain ⟨topBase, result, _, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
  obtain ⟨beforeCache, afterCache, value, hleaf, hafter⟩ :=
    Concrete.CacheReplay.honestKeygen_runsBelow_topTreeNode hrun 0 key (by omega)
      (by rw [Nat.sub_zero]; exact key.isLt)
  rw [Concrete.topTreeNode, Concrete.topLeafAt] at hleaf
  obtain ⟨endpoints, endpointsCache, hendpoints, hhash, hendpointsLe⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hleaf
  obtain ⟨output, hcached, _⟩ := Concrete.CacheReplay.tweakableHash_query_cached
    keyResult.1.2.parameter (.topLeaf key) (Concrete.leafPayload endpoints) endpointsCache
    afterCache value hhash
  have hendpointsEval := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support _
    beforeCache endpointsCache keyResult.2 endpoints hendpoints
    ((Concrete.CacheReplay.randomOracle_cache_le _ _ _ hhash).trans hafter)
  rw [Concrete.CacheReplay.eval_topOneTimePublicKey] at hendpointsEval
  refine ⟨output, ?_⟩
  rw [hendpointsEval]
  exact hafter hcached

/-- Key generation caches no other input at an honest top leaf's address. -/
theorem Concrete.precomputedKeygen_cache_topLeafInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (key : TopIndex) (endpoints : ChainIndex → Digest)
    (hne : endpoints ≠ Concrete.CacheReplay.topOneTimePublicKey keyResult.2
      keyResult.1.2.parameter keyResult.1.2.topChainStart key) :
    keyResult.2 (Concrete.CacheView.topLeafInput keyResult.1.2.parameter key endpoints) = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.precomputedKeygen_cache_has_topLeafInput keyResult hmem key
  cases hforged : keyResult.2
      (Concrete.CacheView.topLeafInput keyResult.1.2.parameter key endpoints) with
  | none => rfl
  | some forgedOutput =>
      exfalso
      obtain ⟨topBase, result, _, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
      have heq := Concrete.CacheReplay.cache_unique_of_query_bound_one _ _ ∅ keyResult.2 result
        (Concrete.honestKeygen_queryBound_topLeafAddress keyResult.1.2.parameter
          keyResult.1.2.chainStart keyResult.1.2.topChainStart topBase key)
        (by simp) hrun _ _ forgedOutput honestOutput
        ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl)
        ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl) hforged hhonest
      exact hne (Concrete.leafPayload_injective (payload_eq_of_tweakableHashInput_eq _ _ heq))

/-! ### Top Merkle nodes -/

/-- Key generation caches every honest top Merkle node. -/
theorem Concrete.precomputedKeygen_cache_has_topMerkleInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (level : MerkleLevel) (node : TopNode)
    (hnode : node.val < 2 ^ (treeHeight - (level.val + 1))) :
    ∃ output, keyResult.2
      (Concrete.CacheView.topMerkleInput keyResult.1.2.parameter level node
        (Concrete.CacheReplay.topTreeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val (Concrete.topChildNode node false))
        (Concrete.CacheReplay.topTreeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val (Concrete.topChildNode node true))) =
        some output := by
  obtain ⟨topBase, result, _, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
  obtain ⟨beforeCache, afterCache, value, hnodeRun, hafter⟩ :=
    Concrete.CacheReplay.honestKeygen_runsBelow_topTreeNode hrun (level.val + 1) node
      level.isLt hnode
  rw [Concrete.topTreeNode] at hnodeRun
  obtain ⟨left, leftCache, hleft, hrest, hleftLe⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hnodeRun
  obtain ⟨right, rightCache, hright, hhash, hrightLe⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hrest
  simp only [level.isLt, ↓reduceDIte] at hhash
  obtain ⟨output, hcached, _⟩ := Concrete.CacheReplay.tweakableHash_query_cached
    keyResult.1.2.parameter (.topMerkle ⟨level.val, level.isLt⟩ node)
    (Concrete.nodePayload left right) rightCache afterCache value hhash
  have hleftEval := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support _
    beforeCache leftCache keyResult.2 left hleft (hleftLe.trans hafter)
  have hrightEval := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support _
    leftCache rightCache keyResult.2 right hright (hrightLe.trans hafter)
  rw [Concrete.CacheReplay.eval_topTreeNode] at hleftEval hrightEval
  refine ⟨output, ?_⟩
  rw [hleftEval, hrightEval]
  exact hafter hcached

/-- Key generation caches no other input at an honest top Merkle node's address. -/
theorem Concrete.precomputedKeygen_cache_topMerkleInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (level : MerkleLevel) (node : TopNode)
    (hnode : node.val < 2 ^ (treeHeight - (level.val + 1)))
    (left right : Digest)
    (hne : (left, right) ≠
      (Concrete.CacheReplay.topTreeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val (Concrete.topChildNode node false),
        Concrete.CacheReplay.topTreeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val (Concrete.topChildNode node true))) :
    keyResult.2
      (Concrete.CacheView.topMerkleInput keyResult.1.2.parameter level node left right) = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.precomputedKeygen_cache_has_topMerkleInput keyResult hmem level node hnode
  cases hforged : keyResult.2
      (Concrete.CacheView.topMerkleInput keyResult.1.2.parameter level node left right) with
  | none => rfl
  | some forgedOutput =>
      exfalso
      obtain ⟨topBase, result, _, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
      have heq := Concrete.CacheReplay.cache_unique_of_query_bound_one _ _ ∅ keyResult.2 result
        (Concrete.honestKeygen_queryBound_topMerkleAddress keyResult.1.2.parameter
          keyResult.1.2.chainStart keyResult.1.2.topChainStart topBase level node)
        (by simp) hrun _ _ forgedOutput honestOutput
        ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl)
        ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl) hforged hhonest
      exact hne (Concrete.nodePayload_injective (payload_eq_of_tweakableHashInput_eq _ _ heq))

theorem Concrete.topChildNode_lt (levels : Nat) (node : TopNode)
    (hnode : node.val < 2 ^ (treeHeight - (levels + 1))) (hlevels : levels < treeHeight)
    (right : Bool) :
    (Concrete.topChildNode node right).val < 2 ^ (treeHeight - levels) := by
  have hsplit : 2 ^ (treeHeight - levels) = 2 * 2 ^ (treeHeight - (levels + 1)) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hbound : 2 * node.val + (if right then 1 else 0) < 2 ^ (treeHeight - levels) := by
    rw [hsplit]
    split <;> omega
  have hlife : 2 ^ (treeHeight - levels) ≤ topLifetime := by
    simp only [topLifetime]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  simp only [Concrete.topChildNode, Concrete.topNodeOfNat]
  rw [Nat.mod_eq_of_lt (hbound.trans_le hlife)]
  exact hbound

/-- Key generation fixes every honest top tree node in all later cache extensions. -/
theorem Concrete.precomputedKeygen_topTreeNode_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (levels : Nat) (hlevels : levels ≤ treeHeight) (node : TopNode)
    (hnode : node.val < 2 ^ (treeHeight - levels)) :
    Concrete.CacheReplay.topTreeNode keyResult.2 keyResult.1.2.parameter
        keyResult.1.2.topChainStart levels node =
      Concrete.CacheReplay.topTreeNode largerCache keyResult.1.2.parameter
        keyResult.1.2.topChainStart levels node := by
  induction levels generalizing node with
  | zero =>
      obtain ⟨output, hcached⟩ :=
        Concrete.precomputedKeygen_cache_has_topLeafInput keyResult hmem node
      rw [Concrete.CacheReplay.topTreeNode_zero_eq, Concrete.CacheReplay.topTreeNode_zero_eq]
      unfold Concrete.CacheReplay.topLeafAt Concrete.CacheView.topLeafHash
      rw [← Concrete.precomputedKeygen_topOneTimePublicKey_eq_of_cache_le keyResult hmem
          largerCache hle node,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some (hle hcached)]
  | succ levels ih =>
      have hlevel : levels < treeHeight := by omega
      have hchild := fun right => Concrete.topChildNode_lt levels node hnode hlevel right
      rw [Concrete.CacheReplay.topTreeNode_succ_eq, Concrete.CacheReplay.topTreeNode_succ_eq,
        dite_eq_left hlevel, dite_eq_left hlevel]
      obtain ⟨output, hcached⟩ := Concrete.precomputedKeygen_cache_has_topMerkleInput keyResult
        hmem ⟨levels, hlevel⟩ node hnode
      unfold Concrete.CacheView.topMerkleHash
      rw [← ih (by omega) _ (hchild false), ← ih (by omega) _ (hchild true),
        Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some (hle hcached)]

/-! ### Top message digests -/

/-- A computation making no query in a class leaves the cache unchanged on that class. -/
theorem Concrete.CacheReplay.cache_eq_of_zero_query_bound {α : Type}
    (computation : OracleComp HashSpec α) (p : HashInput → Prop) [DecidablePred p]
    (initialCache finalCache : QueryCache HashSpec) (result : α)
    (hbound : computation.IsQueryBoundP p 0)
    (hmem : (result, finalCache) ∈
      support ((simulateQ randomOracle computation).run initialCache))
    (input : HashInput) (hinput : p input) : finalCache input = initialCache input := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache finalCache result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rw [hmem.2]
  | query_bind queried next ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hbound
      have hnot : ¬ p queried := by simpa using hbound.1
      have hne : queried ≠ input := fun heq => hnot (heq ▸ hinput)
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      have hmiddle : middleCache input = initialCache input := by
        cases hqueried : initialCache queried with
        | none =>
            rw [QueryImpl.withCaching_run_none _ hqueried, support_map] at hquery
            obtain ⟨sampled, _hsampled, heq⟩ := hquery
            cases heq
            exact QueryCache.cacheQuery_of_ne initialCache output hne.symm
        | some cached =>
            rw [QueryImpl.withCaching_run_some _ hqueried, support_pure,
              Set.mem_singleton_iff] at hquery
            cases hquery
            rfl
      rw [← hmiddle]
      exact ih output middleCache finalCache result (by simpa [hnot] using hbound.2 output) hrest

theorem Concrete.CacheReplay.sequenceFin_component_value {α : Type} {n : Nat}
    (computation : Fin n → OracleComp HashSpec α) (target : Fin n)
    (initialCache cache : QueryCache HashSpec) (values : Fin n → α)
    (hmem : (values, cache) ∈ support
      ((simulateQ randomOracle (Concrete.sequenceFin computation)).run initialCache)) :
    ∃ beforeCache afterCache,
      (values target, afterCache) ∈ support
        ((simulateQ randomOracle (computation target)).run beforeCache) ∧
      afterCache ≤ cache := by
  induction n generalizing initialCache with
  | zero => exact Fin.elim0 target
  | succ n ih =>
      rw [Concrete.sequenceFin] at hmem
      obtain ⟨head, headCache, hhead, hrest, hheadLe⟩ :=
        Concrete.CacheReplay.runsBelow_bind_left hmem
      obtain ⟨tail, tailCache, htail, hfinal, _⟩ := Concrete.CacheReplay.runsBelow_bind_left hrest
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hfinal
      obtain ⟨hvalues, hcache⟩ := hfinal
      subst hvalues
      obtain rfl | ⟨tailTarget, rfl⟩ := target.eq_zero_or_eq_succ
      · exact ⟨initialCache, headCache, hhead, hheadLe⟩
      · rw [← hcache] at htail
        obtain ⟨beforeCache, afterCache, hcomponent, hle⟩ :=
          ih (fun index => computation index.succ) tailTarget headCache tail htail
        exact ⟨beforeCache, afterCache, hcomponent, hle⟩

section TopEncoding

variable (parameter : PublicParameter) (key : TopIndex)

/-- A cached input at key `b`'s top message digest address whose digest decodes to `encoding`. -/
def TopDecodesAt (cache : QueryCache HashSpec) (input : HashInput) (encoding : Encoding) : Prop :=
  AtHashAddress parameter (.topEncoding key) input ∧
    ∃ output, cache input = some output ∧
      TargetSum.decodeDigest (truncateHash output) = some encoding

/-- Every decoding input at key `b`'s address is the trial a top signature `signed` selected, of one
bottom root. -/
def TopDecodingsSelected (cache : QueryCache HashSpec)
    (signed : Option (Randomness × Encoding)) : Prop :=
  ∃ root, ∀ input encoding, TopDecodesAt parameter key cache input encoding →
    ∃ randomness, signed = some (randomness, encoding) ∧
      input = Concrete.CacheView.topEncodingInput parameter key (root, randomness)

theorem topDecodesAt_of_zero_query_bound {α : Type} (computation : OracleComp HashSpec α)
    (hbound : computation.IsQueryBoundP (AtHashAddress parameter (.topEncoding key)) 0)
    (initialCache finalCache : QueryCache HashSpec) (result : α)
    (hmem : (result, finalCache) ∈
      support ((simulateQ randomOracle computation).run initialCache))
    (input : HashInput) (encoding : Encoding) :
    TopDecodesAt parameter key finalCache input encoding ↔
      TopDecodesAt parameter key initialCache input encoding := by
  constructor
  · rintro ⟨hat, output, hcached, hdecode⟩
    rw [Concrete.CacheReplay.cache_eq_of_zero_query_bound computation _ initialCache finalCache
      result hbound hmem input hat] at hcached
    exact ⟨hat, output, hcached, hdecode⟩
  · rintro ⟨hat, output, hcached, hdecode⟩
    rw [← Concrete.CacheReplay.cache_eq_of_zero_query_bound computation _ initialCache finalCache
      result hbound hmem input hat] at hcached
    exact ⟨hat, output, hcached, hdecode⟩

/-- One trial caches its own input and changes no other cache entry. -/
theorem topEncodingHash_run (root : Digest) (randomness : Randomness)
    (initialCache finalCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, finalCache) ∈ support ((simulateQ randomOracle
      (Concrete.topEncodingHash parameter key root randomness : OracleComp HashSpec Digest)).run
        initialCache)) :
    ∃ output, finalCache (Concrete.CacheView.topEncodingInput parameter key (root, randomness)) =
        some output ∧ digest = truncateHash output ∧
      ∀ input, input ≠ Concrete.CacheView.topEncodingInput parameter key (root, randomness) →
        finalCache input = initialCache input := by
  obtain ⟨output, hcached, hdigest⟩ := Concrete.CacheReplay.tweakableHash_query_cached parameter
    (.topEncoding key) (Concrete.topEncodingPayload root randomness) initialCache finalCache digest
    hmem
  refine ⟨output, hcached, hdigest, fun input hne => ?_⟩
  refine Concrete.CacheReplay.cache_eq_of_zero_query_bound _
    (· ≠ Concrete.CacheView.topEncodingInput parameter key (root, randomness))
    initialCache finalCache digest ?_ hmem input hne
  simp [Concrete.topEncodingHash, Concrete.tweakableHash, Concrete.oracleHash,
    Concrete.CacheView.topEncodingInput]

/-- A grinding returning a trial caches it, with its codeword. -/
theorem topSignFrom_some_cached (root : Digest) (base : Randomness) :
    ∀ (attempts trial : Nat) (initialCache finalCache : QueryCache HashSpec)
      (randomness : Randomness) (encoding : Encoding),
      (some (randomness, encoding), finalCache) ∈ support ((simulateQ randomOracle
        (Concrete.topSignFrom parameter key root base attempts trial :
          OracleComp HashSpec _)).run initialCache) →
      ∃ output, finalCache
          (Concrete.CacheView.topEncodingInput parameter key (root, randomness)) = some output ∧
        TargetSum.decodeDigest (truncateHash output) = some encoding := by
  intro attempts
  induction attempts with
  | zero =>
      intro trial initialCache finalCache randomness encoding hmem
      simp [Concrete.topSignFrom] at hmem
  | succ attempts ih =>
      intro trial initialCache finalCache randomness encoding hmem
      rw [Concrete.topSignFrom] at hmem
      obtain ⟨digest, digestCache, hdigest, hrest, _⟩ :=
        Concrete.CacheReplay.runsBelow_bind_left hmem
      obtain ⟨output, hcached, hdigestEq, _⟩ := topEncodingHash_run parameter key root _
        initialCache digestCache digest hdigest
      cases hdecode : TargetSum.decodeDigest digest with
      | none =>
          rw [hdecode] at hrest
          exact ih (trial + 1) digestCache finalCache randomness encoding hrest
      | some selected =>
          rw [hdecode] at hrest
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hrest
          obtain ⟨⟨hrandomness, hencoding⟩, hcache⟩ := hrest
          subst hrandomness hencoding hcache
          exact ⟨output, hcached, hdigestEq ▸ hdecode⟩

/-- From a cache with no decoding input at its address, a grinding leaves only its selected trial
decoding there. -/
theorem topSignFrom_decodings (root : Digest) (base : Randomness) :
    ∀ (attempts trial : Nat) (initialCache finalCache : QueryCache HashSpec)
      (result : Option (Randomness × Encoding)),
      (result, finalCache) ∈ support ((simulateQ randomOracle
        (Concrete.topSignFrom parameter key root base attempts trial :
          OracleComp HashSpec _)).run initialCache) →
      (∀ input encoding, ¬ TopDecodesAt parameter key initialCache input encoding) →
      ∀ input encoding, TopDecodesAt parameter key finalCache input encoding →
        ∃ randomness, result = some (randomness, encoding) ∧
          input = Concrete.CacheView.topEncodingInput parameter key (root, randomness) := by
  intro attempts
  induction attempts with
  | zero =>
      intro trial initialCache finalCache result hmem hnone input encoding hdecodes
      simp only [Concrete.topSignFrom, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rw [hmem.2] at hdecodes
      exact (hnone input encoding hdecodes).elim
  | succ attempts ih =>
      intro trial initialCache finalCache result hmem hnone input encoding hdecodes
      rw [Concrete.topSignFrom] at hmem
      obtain ⟨digest, digestCache, hdigest, hrest, _⟩ :=
        Concrete.CacheReplay.runsBelow_bind_left hmem
      obtain ⟨output, hcached, hdigestEq, hother⟩ := topEncodingHash_run parameter key root _
        initialCache digestCache digest hdigest
      have hdigestOther : ∀ input encoding, TopDecodesAt parameter key digestCache input encoding →
          input = Concrete.CacheView.topEncodingInput parameter key
            (root, base + BitVec.ofNat randomnessBits trial) ∧
          TargetSum.decodeDigest digest = some encoding := by
        rintro input encoding ⟨hat, inputOutput, hinput, hinputDecode⟩
        by_cases hsame : input = Concrete.CacheView.topEncodingInput parameter key
            (root, base + BitVec.ofNat randomnessBits trial)
        · subst hsame
          rw [hcached] at hinput
          cases hinput
          exact ⟨rfl, hdigestEq ▸ hinputDecode⟩
        · rw [hother input hsame] at hinput
          exact (hnone input encoding ⟨hat, inputOutput, hinput, hinputDecode⟩).elim
      cases hdecode : TargetSum.decodeDigest digest with
      | none =>
          rw [hdecode] at hrest
          refine ih (trial + 1) digestCache finalCache result hrest ?_ input encoding hdecodes
          intro input encoding hdecodes
          rw [hdecode] at hdigestOther
          exact absurd (hdigestOther input encoding hdecodes).2 (by simp)
      | some selected =>
          rw [hdecode] at hrest hdigestOther
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hrest
          obtain ⟨hresult, hcache⟩ := hrest
          rw [hcache] at hdecodes
          obtain ⟨hinput, hencoding⟩ := hdigestOther input encoding hdecodes
          cases hencoding
          exact ⟨_, hresult, hinput⟩

theorem topSignFrom_queryBound_zero_other_key (otherKey : TopIndex) (hne : otherKey ≠ key)
    (root : Digest) (base : Randomness) (attempts trial : Nat) :
    (Concrete.topSignFrom parameter otherKey root base attempts trial :
      OracleComp HashSpec (Option (Randomness × Encoding))).IsQueryBoundP
        (AtHashAddress parameter (.topEncoding key)) 0 := by
  induction attempts generalizing trial with
  | zero => simp [Concrete.topSignFrom]
  | succ attempts ih =>
      rw [Concrete.topSignFrom]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (Concrete.tweakableHash_queryBound_atOtherAddress parameter _ _ _ (by simpa using hne)) ?_
      intro digest _
      split
      · simp
      · exact ih _

theorem topDecodingsSelected_sequenceFin {n : Nat}
    (computation : Fin n → OracleComp HashSpec (Option (Randomness × Encoding))) (target : Fin n)
    (hother : ∀ index, index ≠ target →
      (computation index).IsQueryBoundP (AtHashAddress parameter (.topEncoding key)) 0)
    (htarget : ∀ initialCache finalCache result,
      (result, finalCache) ∈ support
        ((simulateQ randomOracle (computation target)).run initialCache) →
      (∀ input encoding, ¬ TopDecodesAt parameter key initialCache input encoding) →
      TopDecodingsSelected parameter key finalCache result)
    (initialCache finalCache : QueryCache HashSpec) (values : Fin n → Option (Randomness × Encoding))
    (hmem : (values, finalCache) ∈ support
      ((simulateQ randomOracle (Concrete.sequenceFin computation)).run initialCache))
    (hnone : ∀ input encoding, ¬ TopDecodesAt parameter key initialCache input encoding) :
    TopDecodingsSelected parameter key finalCache (values target) := by
  induction n generalizing initialCache with
  | zero => exact Fin.elim0 target
  | succ n ih =>
      rw [Concrete.sequenceFin] at hmem
      obtain ⟨head, headCache, hhead, hrest, _⟩ := Concrete.CacheReplay.runsBelow_bind_left hmem
      obtain ⟨tail, tailCache, htail, hfinal, _⟩ := Concrete.CacheReplay.runsBelow_bind_left hrest
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hfinal
      obtain ⟨hvalues, hcache⟩ := hfinal
      subst hvalues
      rw [← hcache] at htail
      obtain rfl | ⟨tailTarget, rfl⟩ := target.eq_zero_or_eq_succ
      · obtain ⟨root, hselected⟩ := htarget initialCache headCache head hhead hnone
        refine ⟨root, fun input encoding hdecodes => hselected input encoding ?_⟩
        refine (topDecodesAt_of_zero_query_bound parameter key _
          (Concrete.sequenceFin_queryBound_zero _ _ fun index =>
            hother index.succ (Fin.succ_ne_zero _))
          headCache finalCache tail htail input encoding).1 hdecodes
      · have hheadNone : ∀ input encoding, ¬ TopDecodesAt parameter key headCache input encoding :=
          fun input encoding hdecodes => hnone input encoding
            ((topDecodesAt_of_zero_query_bound parameter key _
              (hother 0 (Fin.succ_ne_zero _).symm)
              initialCache headCache head hhead input encoding).1 hdecodes)
        exact ih (fun index => computation index.succ) tailTarget
          (fun index hne => hother index.succ (by simpa using hne)) htarget headCache tail htail
          hheadNone

end TopEncoding

/-- Key generation's honest computation leaves, at each top message digest address, only the trial
its grinding selected decoding. -/
theorem Concrete.honestKeygen_topDecodingsSelected
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (result : Digest × (TopIndex → Option (Randomness × Encoding))) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
        OracleComp HashSpec _)).run ∅))
    (key : TopIndex) :
    TopDecodingsSelected parameter key cache (result.2 key) := by
  have hbottom : RejectsBottomTree parameter (AtHashAddress parameter (.topEncoding key)) := by
    intro domain payload hdomain _ hat
    rw [atHashAddress_tweakableHashInput_iff] at hat
    subst hat
    simp [HashDomain.isTop] at hdomain
  have htree (index : TopIndex) := Concrete.treeNode_queryBound_zero_of_rejectsBottomTree
    parameter _ hbottom secret treeHeight (Concrete.bottomRootNode index)
  unfold Concrete.honestKeygen at hmem
  obtain ⟨topSigned, signedCache, hsigned, hrest, _⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hmem
  obtain ⟨root, rootCache, hroot, hfinal, _⟩ := Concrete.CacheReplay.runsBelow_bind_left hrest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hfinal
  obtain ⟨hresult, hcache⟩ := hfinal
  subst hresult
  rw [← hcache] at hroot
  have hselected := topDecodingsSelected_sequenceFin parameter key _ key
    -- A tactic block, so `hsigned` fixes the computation first: elaborated before it, the bound's
    -- term differs from the computation and the kernel unfolds both to match them.
    (fun index hne => by
      refine OracleComp.isQueryBoundP_bind (m := 0) (htree index) fun bottomRoot _ => ?_
      exact OracleComp.isQueryBoundP_bind (m := 0) (by simp) fun base _ =>
        topSignFrom_queryBound_zero_other_key parameter key index hne bottomRoot base _ 0)
    (fun initialCache finalCache result hcomponent hnone => by
      obtain ⟨bottomRoot, bottomCache, hbottomRun, hbase, _⟩ :=
        Concrete.CacheReplay.runsBelow_bind_left hcomponent
      obtain ⟨base, baseCache, hbaseRun, hsign, _⟩ := Concrete.CacheReplay.runsBelow_bind_left hbase
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hbaseRun
      rw [hbaseRun.2] at hsign
      refine ⟨bottomRoot, topSignFrom_decodings parameter key bottomRoot _ _ 0 bottomCache
        finalCache result hsign ?_⟩
      intro input encoding hdecodes
      exact hnone input encoding ((topDecodesAt_of_zero_query_bound parameter key _ (htree key)
        initialCache bottomCache bottomRoot hbottomRun input encoding).1 hdecodes))
    ∅ signedCache topSigned hsigned (by
      rintro input encoding ⟨_, output, hcached, _⟩
      simp at hcached)
  obtain ⟨bottomRoot, hbottom⟩ := hselected
  refine ⟨bottomRoot, fun input encoding hdecodes => hbottom input encoding ?_⟩
  exact (topDecodesAt_of_zero_query_bound parameter key _
    (Concrete.topTreeNode_queryBound_zero_topEncoding parameter topSecret key _ _)
    signedCache cache root hroot input encoding).1 hdecodes

/-! ### Top message digests -/

theorem Concrete.CacheView.topEncodingInput_injective (parameter : PublicParameter)
    (key : TopIndex) : Function.Injective (topEncodingInput parameter key) := by
  rintro ⟨leftRoot, leftRandomness⟩ ⟨rightRoot, rightRandomness⟩ heq
  have hpayload := payload_eq_of_tweakableHashInput_eq parameter (.topEncoding key) heq
  obtain ⟨hroot, hrandomness⟩ := List.append_inj hpayload (by simp)
  exact Prod.ext (bytesLE_injective 16 hroot) (bytesLE_injective 16 hrandomness)

/-- Key generation caches the selected trial of every successful top grinding, with its codeword. -/
theorem Concrete.precomputedKeygen_cache_topEncodingInput_selected
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (key : TopIndex) (randomness : Randomness) (encoding : Encoding)
    (hsigned : keyResult.1.2.topSigned key = some (randomness, encoding)) :
    ∃ output, keyResult.2
        (Concrete.CacheView.topEncodingInput keyResult.1.2.parameter key
          (Concrete.bottomRoot keyResult.2 keyResult.1.2 key, randomness)) = some output ∧
      TargetSum.decodeDigest (truncateHash output) = some encoding := by
  obtain ⟨topBase, result, hresult, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
  unfold Concrete.honestKeygen at hrun
  obtain ⟨topSigned, signedCache, hsignedRun, hrest, hsignedLe⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hrun
  obtain ⟨root, rootCache, _, hfinal, _⟩ := Concrete.CacheReplay.runsBelow_bind_left hrest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hfinal
  have htopSigned : topSigned key = some (randomness, encoding) := by
    rw [← hsigned, ← hresult, hfinal.1]
  obtain ⟨componentCache, afterCache, hcomponent, hafterLe⟩ :=
    Concrete.CacheReplay.sequenceFin_component_value _ key ∅ signedCache topSigned hsignedRun
  rw [htopSigned] at hcomponent
  obtain ⟨bottomRoot, bottomCache, hbottomRun, hbase, hbottomLe⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hcomponent
  obtain ⟨base, baseCache, hbaseRun, hsign, _⟩ := Concrete.CacheReplay.runsBelow_bind_left hbase
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hbaseRun
  rw [hbaseRun.2] at hsign
  obtain ⟨output, hcached, hdecode⟩ := topSignFrom_some_cached keyResult.1.2.parameter key
    bottomRoot base _ 0 bottomCache afterCache randomness encoding hsign
  have hroot := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support _
    componentCache bottomCache keyResult.2 bottomRoot hbottomRun
    (hbottomLe.trans (hafterLe.trans hsignedLe))
  rw [Concrete.CacheReplay.eval_treeNode] at hroot
  refine ⟨output, ?_, hdecode⟩
  unfold Concrete.bottomRoot
  rw [hroot]
  exact hsignedLe (hafterLe hcached)

/-- Key generation caches the selected trial of every successful top grinding. -/
theorem Concrete.precomputedKeygen_cache_has_topEncodingInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (key : TopIndex) (randomness : Randomness) (encoding : Encoding)
    (hsigned : keyResult.1.2.topSigned key = some (randomness, encoding)) :
    ∃ output, keyResult.2
      (Concrete.CacheView.topEncodingInput keyResult.1.2.parameter key
        (Concrete.bottomRoot keyResult.2 keyResult.1.2 key, randomness)) = some output := by
  obtain ⟨output, hcached, _⟩ := Concrete.precomputedKeygen_cache_topEncodingInput_selected
    keyResult hmem key randomness encoding hsigned
  exact ⟨output, hcached⟩

/-- A top message digest input key generation caches whose digest decodes is the selected trial of a
successful grinding: it is the honest bottom root with the selected randomizer. The other trials,
also of the honest bottom root, all fail to decode. -/
theorem Concrete.precomputedKeygen_cache_topEncodingInput_decode
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (key : TopIndex) (input : Digest × Randomness) (output : HashOutput)
    (hcached : keyResult.2
      (Concrete.CacheView.topEncodingInput keyResult.1.2.parameter key input) = some output)
    (encoding : Encoding) (hdecode : TargetSum.decodeDigest (truncateHash output) = some encoding) :
    keyResult.1.2.topSigned key = some (input.2, encoding) ∧
      input.1 = Concrete.bottomRoot keyResult.2 keyResult.1.2 key := by
  obtain ⟨topBase, result, hresult, hrun⟩ := Concrete.precomputedKeygen_honestRun keyResult hmem
  obtain ⟨root, hselected⟩ := Concrete.honestKeygen_topDecodingsSelected _ _ _ topBase result
    keyResult.2 hrun key
  rw [hresult] at hselected
  obtain ⟨randomness, hsigned, hinput⟩ := hselected _ encoding
    ⟨(atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl, output, hcached, hdecode⟩
  have hinputEq := Concrete.CacheView.topEncodingInput_injective _ key hinput
  subst hinputEq
  refine ⟨hsigned, ?_⟩
  obtain ⟨honestOutput, hhonest, hhonestDecode⟩ :=
    Concrete.precomputedKeygen_cache_topEncodingInput_selected keyResult hmem key randomness
      encoding hsigned
  obtain ⟨honestRandomness, _, hhonestInput⟩ := hselected _ encoding
    ⟨(atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl, honestOutput, hhonest, hhonestDecode⟩
  have hhonestEq := Concrete.CacheView.topEncodingInput_injective _ key hhonestInput
  exact (congrArg Prod.fst hhonestEq).symm

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedMerkleOrientation.lean
section

@[expose] public section

/-!
# A Merkle bad event is a fresh collision with key generation's node

`keygenMerkleTargetInput` sends a Merkle input to the honest input key generation cached at its
address, made of the two honest children. After a supported key generation, a bottom Merkle bad
event of a game at any level (`OutcomeBadEventOccurs` at `.merkle level`) is an adaptive fresh
digest collision between key generation's cache and the final cache against that target
(`merkle_event_afterKeygen_orientation`, in the sense of `Rom.AdaptiveFreshDigestCollisionWith`):
verification caches the forged node input at the colliding level
(`detailed_execution_verified_merkle_query_cached_as`), the other side is the honest path (the
returned signature's at a signed leaf index, the honest signature's at an unsigned one), and key
generation cached no other input at that address.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.CappedMerkle


theorem detailed_execution_verified_merkle_query_cached_as
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (encoding : Encoding) (hverified : execution.1.verified = true)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some encoding)
    (level : MerkleLevel) :
    ∃ output, execution.2
      (Concrete.CacheView.nodeInput execution.1.secretKey.parameter
        execution.1.forgery.leafIndex level
        (Merkle.ascend
          (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
            execution.1.forgery.leafIndex)
          (Concrete.signaturePath execution.1.forgery.signature) 0 level.val
          (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter
            execution.1.forgery.leafIndex
            (recoveredEndpoints
              (fun chain => Concrete.CacheView.chainStep execution.2
                execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
              encoding execution.1.forgery.signature.chainValue)))
        (Concrete.signaturePath execution.1.forgery.signature level.val)) = some output := by
  have hparameter :=
    (capped_detailed_execution_key_components_consistent adversary execution hmem).1
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hfinal
  cases hfinal
  simp only at hparameter hverified hdecode ⊢
  subst verified
  have hroute :
      simulateQ romImpl
          (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
            OracleComp HashSpec Bool) := by
    simp only [Concrete.scheme, romImpl]
    change simulateQ (unifFwdImpl HashSpec +
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)) = _
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)
  rw [hroute] at hverify
  have hdecodePublic : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash finalCache publicKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = some encoding := by
    rw [hparameter]
    exact hdecode
  rw [← hparameter]
  exact Concrete.CacheReplay.verify_true_merkle_query_cached_as_in_largerCache publicKey
    forgery.leafIndex forgery.message forgery.signature encoding level adversaryCache finalCache
    finalCache hverify hdecodePublic le_rfl

def orderedNodePair (leafIndex : LeafIndex) (level : Nat) (current sibling : Digest) : Digest × Digest :=
  if leafIndex.val.testBit level then (sibling, current) else (current, sibling)

@[simp]
theorem nodeInput_eq_merkleInput_ordered (parameter : PublicParameter) (leafIndex : LeafIndex)
    (level : MerkleLevel) (current sibling : Digest) :
    Concrete.CacheView.nodeInput parameter leafIndex level current sibling =
      Concrete.CacheView.merkleInput parameter level
        (Concrete.CacheView.nodeIndex leafIndex level.val)
        (orderedNodePair leafIndex level.val current sibling).1
        (orderedNodePair leafIndex level.val current sibling).2 := by
  by_cases hbit : leafIndex.val.testBit level.val = true
  · simp [Concrete.CacheView.nodeInput, Concrete.CacheView.merkleInput,
      Concrete.CacheView.authenticationNodePayload, orderedNodePair, hbit]
  · have hbitFalse := Bool.eq_false_of_not_eq_true hbit
    simp [Concrete.CacheView.nodeInput, Concrete.CacheView.merkleInput,
      Concrete.CacheView.authenticationNodePayload, orderedNodePair, hbitFalse]

theorem orderedNodePair_injective (leafIndex : LeafIndex) (level : Nat) :
    Function.Injective fun pair : Digest × Digest =>
      orderedNodePair leafIndex level pair.1 pair.2 := by
  intro left right heq
  by_cases hbit : leafIndex.val.testBit level = true
  · simp [orderedNodePair, hbit] at heq
    exact Prod.ext heq.2 heq.1
  · have hbitFalse := Bool.eq_false_of_not_eq_true hbit
    simpa [orderedNodePair, hbitFalse] using heq

theorem nodeIndex_valid_at_level (leafIndex : LeafIndex) (level : MerkleLevel) :
    (Concrete.CacheView.nodeIndex leafIndex level.val).val <
      2 ^ (2 * treeHeight - (level.val + 1)) := by
  have hsum : (2 * treeHeight - (level.val + 1)) + (level.val + 1) = 2 * treeHeight := by
    have := level.isLt
    omega
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (level.val + 1))).2
  calc
    leafIndex.val < 2 ^ (2 * treeHeight) := leafIndex.isLt
    _ = 2 ^ (2 * treeHeight - (level.val + 1)) * 2 ^ (level.val + 1) := by
      rw [← Nat.pow_add, hsum]

noncomputable def keygenMerkleTargetInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (input : HashInput) : HashInput :=
  if h : ∃ address : MerkleLevel × MerkleNode, ∃ left right,
      input = Concrete.CacheView.merkleInput secretKey.parameter address.1 address.2
        left right then
    let address := h.choose
    Concrete.CacheView.merkleInput secretKey.parameter address.1 address.2
      (Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
        address.1.val (Concrete.childNode address.2 false))
      (Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
        address.1.val (Concrete.childNode address.2 true))
  else input

@[simp]
theorem keygenMerkleTargetInput_merkleInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) :
    keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
      Concrete.CacheView.merkleInput secretKey.parameter level node
        (Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
          level.val (Concrete.childNode node false))
        (Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
          level.val (Concrete.childNode node true)) := by
  unfold keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨chosenLeft, chosenRight, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      (hinput.trans rfl)
    simp only [HashDomain.merkle.injEq] at hdomain
    rcases hdomain with ⟨hlevel, hnode⟩
    dsimp only
    rw [← hlevel, ← hnode]
  · rename_i h
    exfalso
    exact h ⟨(level, node), left, right, rfl⟩

attribute [irreducible] keygenMerkleTargetInput

theorem ordered_honestNodePair_eq_children
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (level : MerkleLevel) :
    orderedNodePair leafIndex level.val
        (Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
          level.val (Concrete.CacheReplay.pathNode leafIndex level.val))
        (Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
          level.val (Concrete.authenticationPathNode leafIndex level)) =
      (Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) false),
        Concrete.CacheReplay.treeNode cache secretKey.parameter secretKey.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) true)) := by
  rw [Concrete.CacheReplay.nodeIndex_eq_pathNode_succ]
  have hchildren := Concrete.CacheReplay.pathNode_children leafIndex level.val level.isLt
  by_cases hbit : leafIndex.val.testBit level.val = true
  · simp only [hbit, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [orderedNodePair, hbit, hleft, hright]
  · have hbitFalse := Bool.eq_false_of_not_eq_true hbit
    simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [orderedNodePair, hbitFalse, hleft, hright]

theorem adaptiveFreshDigestCollisionWith_of_merkleCollision
    (secretKey : SecretKey) (initialCache finalCache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (level : MerkleLevel)
    (forgedCurrent forgedSibling honestCurrent honestSibling : Digest)
    (forgedOutput honestOutput : HashOutput)
    (hforgedFinal : finalCache
      (Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
        forgedCurrent forgedSibling) = some forgedOutput)
    (hforgedInitial : initialCache
      (Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
        forgedCurrent forgedSibling) = none)
    (hhonestInitial : initialCache
      (Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
        honestCurrent honestSibling) = some honestOutput)
    (hcollision : Concrete.CacheView.digestAt finalCache
        (Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
          forgedCurrent forgedSibling) =
      Concrete.CacheView.digestAt finalCache
        (Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
          honestCurrent honestSibling))
    (hhonest : orderedNodePair leafIndex level.val honestCurrent honestSibling =
      (Concrete.CacheReplay.treeNode initialCache secretKey.parameter secretKey.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) false),
        Concrete.CacheReplay.treeNode initialCache secretKey.parameter secretKey.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) true))) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenMerkleTargetInput secretKey initialCache) := by
  let forgedInput := Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
    forgedCurrent forgedSibling
  have hhonestLeft := congrArg Prod.fst hhonest
  have hhonestRight := congrArg Prod.snd hhonest
  simp only at hhonestLeft hhonestRight
  have hhonestInitial' := hhonestInitial
  rw [nodeInput_eq_merkleInput_ordered] at hhonestInitial'
  have hcollision' := hcollision
  rw [nodeInput_eq_merkleInput_ordered, nodeInput_eq_merkleInput_ordered] at hcollision'
  refine ⟨forgedInput, forgedOutput, honestOutput, hforgedFinal, hforgedInitial, ?_, ?_⟩
  · rw [show forgedInput = Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
      forgedCurrent forgedSibling by rfl]
    rw [nodeInput_eq_merkleInput_ordered, keygenMerkleTargetInput_merkleInput,
      ← hhonestLeft, ← hhonestRight]
    exact hhonestInitial'
  · rw [show forgedInput = Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
      forgedCurrent forgedSibling by rfl]
    rw [nodeInput_eq_merkleInput_ordered, keygenMerkleTargetInput_merkleInput,
      ← hhonestLeft, ← hhonestRight]
    exact hcollision'

theorem merkleCollision_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (secretKey : SecretKey) (hsecret : secretKey = keyResult.1.2)
    (leafIndex : LeafIndex) (level : MerkleLevel)
    (forgedCurrent forgedSibling honestCurrent honestSibling : Digest)
    (forgedOutput : HashOutput)
    (hforgedCached : execution.2
      (Concrete.CacheView.nodeInput secretKey.parameter leafIndex level
        forgedCurrent forgedSibling) = some forgedOutput)
    (hne : (forgedCurrent, forgedSibling) ≠ (honestCurrent, honestSibling))
    (heq : Concrete.CacheView.nodeHash execution.2 secretKey.parameter leafIndex level.val
        forgedCurrent forgedSibling =
      Concrete.CacheView.nodeHash execution.2 secretKey.parameter leafIndex level.val
        honestCurrent honestSibling)
    (hhonest : orderedNodePair leafIndex level.val honestCurrent honestSibling =
      (Concrete.CacheReplay.treeNode execution.2 secretKey.parameter secretKey.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) false),
        Concrete.CacheReplay.treeNode execution.2 secretKey.parameter secretKey.chainStart
          level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) true))) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  subst secretKey
  have hafterCacheLe := xmssRom_cache_le
    (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)
    keyResult.2 execution hafter
  have hkeygen' : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  let node := Concrete.CacheView.nodeIndex leafIndex level.val
  have horderedNe : orderedNodePair leafIndex level.val forgedCurrent forgedSibling ≠
      orderedNodePair leafIndex level.val honestCurrent honestSibling := by
    intro hordered
    exact hne (orderedNodePair_injective leafIndex level.val hordered)
  have hforgedInitial :=
    Concrete.precomputedKeygen_cache_forestMerkleInput_eq_none_of_ne_in_largerCache keyResult
      hkeygen' execution.2 hafterCacheLe level node (nodeIndex_valid_at_level leafIndex level)
      (orderedNodePair leafIndex level.val forgedCurrent forgedSibling).1
      (orderedNodePair leafIndex level.val forgedCurrent forgedSibling).2 (by
        rw [← hhonest]
        exact horderedNe)
  rw [← nodeInput_eq_merkleInput_ordered] at hforgedInitial
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.precomputedKeygen_cache_has_forestMerkleInput_in_largerCache keyResult hkeygen'
      execution.2 hafterCacheLe level node (nodeIndex_valid_at_level leafIndex level)
  dsimp only [node] at hhonestCached
  have hhonestLeft := congrArg Prod.fst hhonest
  have hhonestRight := congrArg Prod.snd hhonest
  simp only at hhonestLeft hhonestRight
  rw [← hhonestLeft, ← hhonestRight, ← nodeInput_eq_merkleInput_ordered] at hhonestCached
  have hcollision := heq
  rw [Concrete.CacheView.nodeHash_eq _ _ _ _ _ _ level.isLt,
    Concrete.CacheView.nodeHash_eq _ _ _ _ _ _ level.isLt] at hcollision
  have hstable := Concrete.precomputedKeygen_forestMerkleChildren_eq_of_cache_le keyResult hkeygen'
    execution.2 hafterCacheLe level node (nodeIndex_valid_at_level leafIndex level)
  have hhonestInitial : orderedNodePair leafIndex level.val honestCurrent honestSibling =
      (Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) false),
        Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val
          (Concrete.childNode (Concrete.CacheView.nodeIndex leafIndex level.val) true)) := by
    dsimp only [node] at hstable
    exact hhonest.trans hstable.symm
  exact adaptiveFreshDigestCollisionWith_of_merkleCollision keyResult.1.2 keyResult.2
    execution.2 leafIndex level forgedCurrent forgedSibling honestCurrent honestSibling
    forgedOutput honestOutput hforgedCached hforgedInitial hhonestCached hcollision
    hhonestInitial

theorem merkle_path_collision_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (hverified : execution.1.verified = true)
    (leafIndex : LeafIndex) (hleafIndex : leafIndex = execution.1.forgery.leafIndex)
    (forgedEncoding : Encoding)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding)
    (honestPath : Nat → Digest) (honestLeaf : Digest) (level : MerkleLevel)
    (hevent : Merkle.IsXmssPathCollisionAt
      (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter leafIndex)
      (Concrete.signaturePath execution.1.forgery.signature) honestPath
      (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep execution.2
            execution.1.secretKey.parameter leafIndex chain)
          forgedEncoding execution.1.forgery.signature.chainValue))
      honestLeaf level)
    (hhonestCurrent : Merkle.ascend
        (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter leafIndex)
        honestPath 0 level.val honestLeaf =
      Concrete.CacheReplay.treeNode execution.2 execution.1.secretKey.parameter
        execution.1.secretKey.chainStart level.val
        (Concrete.CacheReplay.pathNode leafIndex level.val))
    (hhonestSibling : honestPath level.val =
      Concrete.CacheReplay.treeNode execution.2 execution.1.secretKey.parameter
        execution.1.secretKey.chainStart level.val
        (Concrete.authenticationPathNode leafIndex level)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  subst leafIndex
  let forgedCurrent := Merkle.ascend
    (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
      execution.1.forgery.leafIndex)
    (Concrete.signaturePath execution.1.forgery.signature) 0 level.val
    (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter
      execution.1.forgery.leafIndex
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep execution.2
          execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
        forgedEncoding execution.1.forgery.signature.chainValue))
  let forgedSibling :=
    Concrete.signaturePath execution.1.forgery.signature level.val
  let honestCurrent := Merkle.ascend
    (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
      execution.1.forgery.leafIndex) honestPath 0 level.val honestLeaf
  let honestSibling := honestPath level.val
  change (forgedCurrent, forgedSibling) ≠ (honestCurrent, honestSibling) ∧
    Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex level.val forgedCurrent forgedSibling =
      Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex level.val honestCurrent honestSibling at hevent
  obtain ⟨hne, heq⟩ := hevent
  have hhonest : orderedNodePair execution.1.forgery.leafIndex level.val
      honestCurrent honestSibling =
      (Concrete.CacheReplay.treeNode execution.2
          execution.1.secretKey.parameter execution.1.secretKey.chainStart level.val
          (Concrete.childNode
            (Concrete.CacheView.nodeIndex execution.1.forgery.leafIndex level.val) false),
        Concrete.CacheReplay.treeNode execution.2
          execution.1.secretKey.parameter execution.1.secretKey.chainStart level.val
          (Concrete.childNode
            (Concrete.CacheView.nodeIndex execution.1.forgery.leafIndex level.val) true)) := by
    rw [show honestCurrent = Concrete.CacheReplay.treeNode execution.2
        execution.1.secretKey.parameter execution.1.secretKey.chainStart level.val
        (Concrete.CacheReplay.pathNode execution.1.forgery.leafIndex level.val) by
          exact hhonestCurrent,
      show honestSibling = Concrete.CacheReplay.treeNode execution.2
        execution.1.secretKey.parameter execution.1.secretKey.chainStart level.val
        (Concrete.authenticationPathNode execution.1.forgery.leafIndex level) by
          exact hhonestSibling]
    exact ordered_honestNodePair_eq_children execution.2 execution.1.secretKey
      execution.1.forgery.leafIndex level
  have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary
    keyResult hkeygen execution hafter
  obtain ⟨forgedOutput, hforgedCached⟩ :=
    detailed_execution_verified_merkle_query_cached_as adversary execution hgame
      forgedEncoding hverified hforgedDecode level
  change execution.2
      (Concrete.CacheView.nodeInput execution.1.secretKey.parameter
        execution.1.forgery.leafIndex level forgedCurrent forgedSibling) =
      some forgedOutput at hforgedCached
  have hkeys := CappedLeaf.detailedGameAfterKeygen_keys_eq adversary keyResult.1.1
    keyResult.1.2 keyResult.2 execution hafter
  exact merkleCollision_afterKeygen_orientation adversary keyResult hkeygen execution
    hafter execution.1.secretKey hkeys.2 execution.1.forgery.leafIndex level
    forgedCurrent forgedSibling honestCurrent honestSibling forgedOutput
    hforgedCached hne heq hhonest

theorem same_merkle_witness_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (hverified : execution.1.verified = true)
    (request : SignRequest) (signature : Signature)
    (signedEncoding forgedEncoding : Encoding)
    (hsignedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        request.leafIndex (request.message, signature.randomness)) = some signedEncoding)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        request.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding)
    (hreturned : SigningTranscript.Returned execution.1.signingLog request signature)
    (hleafIndex : request.leafIndex = execution.1.forgery.leafIndex)
    (level : MerkleLevel)
    (hevent : Concrete.SameLeafIndexBadEventOccurs execution.2
      execution.1.secretKey.parameter request.leafIndex request.message
      execution.1.forgery.message signedEncoding forgedEncoding signature
      execution.1.forgery.signature
      (TargetSum.decodeDigest_eq_some_iff.mp hsignedDecode).2 (.merkle level)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary keyResult hkeygen execution hafter
  have hsignature := CappedLeaf.detailed_execution_returned_signature_eq adversary execution hgame
    request signature signedEncoding hsignedDecode hreturned
  have hdecodeLeafIndex := congrArg (fun leafIndex => TargetSum.decodeDigest
    (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter leafIndex
      (execution.1.forgery.message, execution.1.forgery.signature.randomness))) hleafIndex
  have hforgedDecode' : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding := hdecodeLeafIndex.symm.trans hforgedDecode
  change Merkle.IsXmssPathCollisionAt
    (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter request.leafIndex)
    (Concrete.signaturePath execution.1.forgery.signature)
    (Concrete.signaturePath signature)
    (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter request.leafIndex
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep execution.2
          execution.1.secretKey.parameter request.leafIndex chain)
        forgedEncoding execution.1.forgery.signature.chainValue))
    (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter request.leafIndex
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep execution.2
          execution.1.secretKey.parameter request.leafIndex chain)
        signedEncoding signature.chainValue)) level at hevent
  refine merkle_path_collision_afterKeygen_orientation adversary keyResult hkeygen
    execution hafter hverified request.leafIndex hleafIndex forgedEncoding hforgedDecode'
      (Concrete.signaturePath signature)
      (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter
        request.leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep execution.2
            execution.1.secretKey.parameter request.leafIndex chain)
          signedEncoding signature.chainValue)) level hevent ?_ ?_
  ·
    rw [hsignature,
      Concrete.CacheReplay.leafHash_recovered_signWithEncoding]
    exact Concrete.CacheReplay.authenticationPath_ascends_to_treeNode execution.2
      execution.1.secretKey request.leafIndex signature.randomness signedEncoding level.val
      level.isLt.le
  · rw [hsignature]
    simp [Concrete.signaturePath, Concrete.CacheReplay.signWithEncoding,
      Concrete.CacheReplay.authenticationPath, level.isLt]

theorem fresh_merkle_witness_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (hverified : execution.1.verified = true)
    (forgedEncoding : Encoding)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some forgedEncoding)
    (level : MerkleLevel)
    (hevent : Concrete.FreshLeafIndexBadEventOccurs execution.2
      execution.1.secretKey.parameter execution.1.forgery.leafIndex forgedEncoding
      execution.1.forgery.signature
      (execution.1.secretKey.chainStart execution.1.forgery.leafIndex)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding execution.2 execution.1.secretKey
          execution.1.forgery.leafIndex execution.1.forgery.signature.randomness forgedEncoding))
      (TargetSum.decodeDigest_eq_some_iff.mp hforgedDecode).2 (.merkle level)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  let honestSignature := Concrete.CacheReplay.signWithEncoding execution.2
    execution.1.secretKey execution.1.forgery.leafIndex
    execution.1.forgery.signature.randomness forgedEncoding
  change Merkle.IsXmssPathCollisionAt
    (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
      execution.1.forgery.leafIndex)
    (Concrete.signaturePath execution.1.forgery.signature)
    (Concrete.signaturePath honestSignature)
    (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter
      execution.1.forgery.leafIndex
      (recoveredEndpoints
        (fun chain => Concrete.CacheView.chainStep execution.2
          execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
        forgedEncoding execution.1.forgery.signature.chainValue))
    (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter
      execution.1.forgery.leafIndex
      (fun chain => Wots.publicChain
        (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
          execution.1.forgery.leafIndex chain)
        (execution.1.secretKey.chainStart execution.1.forgery.leafIndex chain))) level at hevent
  refine merkle_path_collision_afterKeygen_orientation adversary keyResult hkeygen
    execution hafter hverified execution.1.forgery.leafIndex rfl forgedEncoding
      hforgedDecode (Concrete.signaturePath honestSignature)
      (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (fun chain => Wots.publicChain
          (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
            execution.1.forgery.leafIndex chain)
          (execution.1.secretKey.chainStart execution.1.forgery.leafIndex chain))) level
      hevent ?_ ?_
  ·
    change Merkle.ascend
      (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex)
      (Concrete.signaturePath honestSignature) 0 level.val
      (Concrete.CacheReplay.leafAt execution.2 execution.1.secretKey.parameter
        execution.1.secretKey.chainStart execution.1.forgery.leafIndex) = _
    exact Concrete.CacheReplay.authenticationPath_ascends_to_treeNode execution.2
      execution.1.secretKey execution.1.forgery.leafIndex
      execution.1.forgery.signature.randomness forgedEncoding level.val level.isLt.le
  · simp [honestSignature, Concrete.signaturePath,
      Concrete.CacheReplay.signWithEncoding, Concrete.CacheReplay.authenticationPath,
      level.isLt]

theorem merkle_event_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (level : MerkleLevel)
    (hevent : OutcomeBadEventOccurs execution.2 execution.1 (.merkle level)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  rcases hevent.2 with hsame | hfresh
  · obtain ⟨request, signature, signedEncoding, forgedEncoding, hsignedDecode,
      hforgedDecode, hreturned, hleafIndex, hmerkle⟩ := hsame
    exact same_merkle_witness_afterKeygen_orientation adversary keyResult hkeygen execution
      hafter hevent.1 request signature signedEncoding forgedEncoding hsignedDecode
      hforgedDecode hreturned hleafIndex level hmerkle
  · obtain ⟨forgedEncoding, hforgedValid, _hunsigned, hforgedDecode, hmerkle⟩ := hfresh
    exact fresh_merkle_witness_afterKeygen_orientation adversary keyResult hkeygen execution
      hafter hevent.1 forgedEncoding hforgedDecode level hmerkle

end XmssSecurity.CappedMerkle
end

end

-- XmssSecurity/Proof/CappedGlobalCollisionProbability.lean
section

@[expose] public section

/-!
# Fresh collisions after key generation, bounded by moved queries

An event of the detailed game that, after every supported key generation, is an adaptive fresh
digest collision against a target map has probability at most the expected number of queries after
key generation whose input the map moves, over `2^digestBits`
(`outcomePredicate_probability_le_expectedMovedQueries_of_afterKeygen_freshCollision`). The global
suffix-collision and Merkle bad events are such collisions
(`globalSuffixCollision_event_afterKeygen_orientation`,
`globalMerkle_event_afterKeygen_orientation`); `CappedUnifiedStructuralCollision` combines them.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

theorem outcomePredicate_probability_le_expectedMovedQueries_of_afterKeygen_freshCollision
    (adversary : Adversary)
    (event : GameOutcome × QueryCache HashSpec → Prop)
    (targetInput :
      (PublicKey × SecretKey) → QueryCache HashSpec → HashInput → HashInput)
    (horient : ∀ keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅),
      ∀ execution ∈ support
        ((simulateQ romImpl
          (detailedGameAfterKeygen Concrete.scheme adversary
            keyResult.1.1 keyResult.1.2)).run keyResult.2),
        event execution →
          Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
            (targetInput keyResult.1 keyResult.2)) :
    Pr{let x ← detailedGameWithCache Concrete.scheme adversary}[event x] ≤
      (∑' keyResult,
        Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          expectedSimulatedQueryCount romImpl
            (Rom.IsRelevantHashQuery fun input =>
              targetInput keyResult.1 keyResult.2 input ≠ input)
            (detailedGameAfterKeygen Concrete.scheme adversary
              keyResult.1.1 keyResult.1.2) keyResult.2) /
        ((2 ^ digestBits : Nat) : ENNReal) := by
  unfold detailedGameWithCache detailedGameCore
  apply Rom.mixed_adaptiveFreshDigestCollision_after_prefix_le_expectedMovedContinuation
    Concrete.scheme.keygen
    (fun key => detailedGameAfterKeygen Concrete.scheme adversary key.1 key.2)
    ∅ targetInput event
  exact horient

theorem globalSuffixCollision_event_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary
          keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (hevent : GlobalOutcomeBadEventOccurs execution.2 execution.1
      .suffixCollision) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenChainTargetInput keyResult.1.2 keyResult.2) := by
  obtain ⟨slot, hslot⟩ := hevent
  exact CappedSuffix.suffixCollision_event_afterKeygen_orientation adversary
    keyResult hkeygen execution hafter slot hslot

theorem globalMerkle_event_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary
          keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (hevent : GlobalOutcomeBadEventOccurs execution.2 execution.1 .merkle) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (CappedMerkle.keygenMerkleTargetInput keyResult.1.2 keyResult.2) := by
  obtain ⟨level, hlevel⟩ := hevent
  exact CappedMerkle.merkle_event_afterKeygen_orientation adversary keyResult
    hkeygen execution hafter level hlevel

end XmssSecurity
end

end

-- XmssSecurity/Proof/TopStructural.lean
section

@[expose] public section

/-!
# The top layer's bad events

A top bad event is either a guess, the forgery's top chain value at a coordinate the honest top
signature never reveals being the honest one (lane 1), or a hit, a query after key generation whose
output is the honest output key generation fixed at its address (lane 2).
-/

open OracleComp OracleSpec

namespace XmssSecurity

namespace CappedTop

/-- The honest input key generation used at an input's top address, or the input itself. The top
message digest's honest input is the selected trial of the top grinding. -/
noncomputable def keygenTopTargetInput (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (input : HashInput) : HashInput :=
  if h : ∃ address : TopIndex × ChainIndex × ChainStep, ∃ value,
      input = Concrete.CacheView.topChainInput secretKey.parameter address.1 address.2.1
        address.2.2 value then
    let address := h.choose
    Concrete.CacheView.topChainInput secretKey.parameter address.1 address.2.1 address.2.2
      (Wots.walk (Concrete.CacheView.topChainStep cache secretKey.parameter address.1 address.2.1)
        0 address.2.2.val (secretKey.topChainStart address.1 address.2.1))
  else if h : ∃ key endpoints,
      input = Concrete.CacheView.topLeafInput secretKey.parameter key endpoints then
    Concrete.CacheView.topLeafInput secretKey.parameter h.choose
      (Concrete.CacheReplay.topOneTimePublicKey cache secretKey.parameter secretKey.topChainStart
        h.choose)
  else if h : ∃ address : MerkleLevel × TopNode, ∃ left right,
      input = Concrete.CacheView.topMerkleInput secretKey.parameter address.1 address.2 left right then
    let address := h.choose
    Concrete.CacheView.topMerkleInput secretKey.parameter address.1 address.2
      (Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
        address.1.val (Concrete.topChildNode address.2 false))
      (Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
        address.1.val (Concrete.topChildNode address.2 true))
  else if h : ∃ key payload,
      input = Concrete.CacheView.topEncodingInput secretKey.parameter key payload then
    match secretKey.topSigned h.choose with
    | some (randomness, _) =>
        Concrete.CacheView.topEncodingInput secretKey.parameter h.choose
          (Concrete.bottomRoot cache secretKey h.choose, randomness)
    | none => input
  else input

theorem keygenTopTargetInput_bottom (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (domain : HashDomain) (message : HashInput) (hdomain : domain.isTop = false) :
    keygenTopTargetInput secretKey cache (tweakableHashInput secretKey.parameter domain message) =
      tweakableHashInput secretKey.parameter domain message := by
  unfold keygenTopTargetInput
  split_ifs with h1 h2 h3 h4
  · obtain ⟨_, _, h⟩ := h1
    cases domain_eq_of_tweakableHashInput_eq _ h; simp [HashDomain.isTop] at hdomain
  · obtain ⟨_, _, h⟩ := h2
    cases domain_eq_of_tweakableHashInput_eq _ h; simp [HashDomain.isTop] at hdomain
  · obtain ⟨_, _, _, h⟩ := h3
    cases domain_eq_of_tweakableHashInput_eq _ h; simp [HashDomain.isTop] at hdomain
  · obtain ⟨_, _, h⟩ := h4
    cases domain_eq_of_tweakableHashInput_eq _ h; simp [HashDomain.isTop] at hdomain
  · rfl

theorem top_of_keygenTopTargetInput_ne (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (input : HashInput) (hne : keygenTopTargetInput secretKey cache input ≠ input) :
    ∃ domain message, domain.isTop = true ∧
      input = tweakableHashInput secretKey.parameter domain message := by
  unfold keygenTopTargetInput at hne
  split_ifs at hne with h1 h2 h3 h4
  · obtain ⟨address, value, h⟩ := h1
    exact ⟨_, _, rfl, h⟩
  · obtain ⟨key, endpoints, h⟩ := h2
    exact ⟨_, _, rfl, h⟩
  · obtain ⟨address, left, right, h⟩ := h3
    exact ⟨_, _, rfl, h⟩
  · obtain ⟨key, payload, h⟩ := h4
    exact ⟨_, _, rfl, h⟩
  · exact (hne rfl).elim

@[simp] theorem keygenTopTargetInput_encodingInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (leafIndex : LeafIndex) (payload : Message × Randomness) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
      Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload :=
  keygenTopTargetInput_bottom _ _ _ _ rfl

@[simp] theorem keygenTopTargetInput_chainInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (value : Digest) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
      Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value :=
  keygenTopTargetInput_bottom _ _ _ _ rfl

@[simp] theorem keygenTopTargetInput_leafInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
      Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints :=
  keygenTopTargetInput_bottom _ _ _ _ rfl

@[simp] theorem keygenTopTargetInput_merkleInput (secretKey : SecretKey)
    (cache : QueryCache HashSpec) (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
      Concrete.CacheView.merkleInput secretKey.parameter level node left right :=
  keygenTopTargetInput_bottom _ _ _ _ rfl

theorem keygenTopTargetInput_topChainInput (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (key : TopIndex) (chain : ChainIndex) (step : ChainStep) (value : Digest) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.topChainInput secretKey.parameter key chain step value) =
      Concrete.CacheView.topChainInput secretKey.parameter key chain step
        (Wots.walk (Concrete.CacheView.topChainStep cache secretKey.parameter key chain)
          0 step.val (secretKey.topChainStart key chain)) := by
  have hex : ∃ address : TopIndex × ChainIndex × ChainStep, ∃ value',
      Concrete.CacheView.topChainInput secretKey.parameter key chain step value =
        Concrete.CacheView.topChainInput secretKey.parameter address.1 address.2.1 address.2.2
          value' := ⟨(key, chain, step), value, rfl⟩
  unfold keygenTopTargetInput
  rw [dite_eq_left hex]
  obtain ⟨_, hinput⟩ := hex.choose_spec
  have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter hinput
  simp only [HashDomain.topChain.injEq] at hdomain
  obtain ⟨hkey, hchain, hstep⟩ := hdomain
  dsimp only
  rw [← hkey, ← hchain, ← hstep]

theorem keygenTopTargetInput_topLeafInput (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (key : TopIndex) (endpoints : ChainIndex → Digest) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.topLeafInput secretKey.parameter key endpoints) =
      Concrete.CacheView.topLeafInput secretKey.parameter key
        (Concrete.CacheReplay.topOneTimePublicKey cache secretKey.parameter
          secretKey.topChainStart key) := by
  have hnot : ¬∃ address : TopIndex × ChainIndex × ChainStep, ∃ value,
      Concrete.CacheView.topLeafInput secretKey.parameter key endpoints =
        Concrete.CacheView.topChainInput secretKey.parameter address.1 address.2.1 address.2.2
          value := by
    rintro ⟨_, _, h⟩
    cases domain_eq_of_tweakableHashInput_eq _ h
  have hex : ∃ key' endpoints',
      Concrete.CacheView.topLeafInput secretKey.parameter key endpoints =
        Concrete.CacheView.topLeafInput secretKey.parameter key' endpoints' := ⟨key, endpoints, rfl⟩
  unfold keygenTopTargetInput
  rw [dite_eq_right hnot, dite_eq_left hex]
  obtain ⟨_, hinput⟩ := hex.choose_spec
  have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter hinput
  simp only [HashDomain.topLeaf.injEq] at hdomain
  rw [← hdomain]

theorem keygenTopTargetInput_topMerkleInput (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (level : MerkleLevel) (node : TopNode) (left right : Digest) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.topMerkleInput secretKey.parameter level node left right) =
      Concrete.CacheView.topMerkleInput secretKey.parameter level node
        (Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
          level.val (Concrete.topChildNode node false))
        (Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
          level.val (Concrete.topChildNode node true)) := by
  have hnot1 : ¬∃ address : TopIndex × ChainIndex × ChainStep, ∃ value,
      Concrete.CacheView.topMerkleInput secretKey.parameter level node left right =
        Concrete.CacheView.topChainInput secretKey.parameter address.1 address.2.1 address.2.2
          value := by
    rintro ⟨_, _, h⟩
    cases domain_eq_of_tweakableHashInput_eq _ h
  have hnot2 : ¬∃ key endpoints,
      Concrete.CacheView.topMerkleInput secretKey.parameter level node left right =
        Concrete.CacheView.topLeafInput secretKey.parameter key endpoints := by
    rintro ⟨_, _, h⟩
    cases domain_eq_of_tweakableHashInput_eq _ h
  have hex : ∃ address : MerkleLevel × TopNode, ∃ left' right',
      Concrete.CacheView.topMerkleInput secretKey.parameter level node left right =
        Concrete.CacheView.topMerkleInput secretKey.parameter address.1 address.2 left' right' :=
    ⟨(level, node), left, right, rfl⟩
  unfold keygenTopTargetInput
  rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left hex]
  obtain ⟨_, _, hinput⟩ := hex.choose_spec
  have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter hinput
  simp only [HashDomain.topMerkle.injEq] at hdomain
  obtain ⟨hlevel, hnode⟩ := hdomain
  dsimp only
  rw [← hlevel, ← hnode]

theorem keygenTopTargetInput_topEncodingInput (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (key : TopIndex) (payload : Digest × Randomness) (randomness : Randomness)
    (encoding : Encoding) (hsigned : secretKey.topSigned key = some (randomness, encoding)) :
    keygenTopTargetInput secretKey cache
        (Concrete.CacheView.topEncodingInput secretKey.parameter key payload) =
      Concrete.CacheView.topEncodingInput secretKey.parameter key
        (Concrete.bottomRoot cache secretKey key, randomness) := by
  have hnot1 : ¬∃ address : TopIndex × ChainIndex × ChainStep, ∃ value,
      Concrete.CacheView.topEncodingInput secretKey.parameter key payload =
        Concrete.CacheView.topChainInput secretKey.parameter address.1 address.2.1 address.2.2
          value := by
    rintro ⟨_, _, h⟩
    cases domain_eq_of_tweakableHashInput_eq _ h
  have hnot2 : ¬∃ key' endpoints,
      Concrete.CacheView.topEncodingInput secretKey.parameter key payload =
        Concrete.CacheView.topLeafInput secretKey.parameter key' endpoints := by
    rintro ⟨_, _, h⟩
    cases domain_eq_of_tweakableHashInput_eq _ h
  have hnot3 : ¬∃ address : MerkleLevel × TopNode, ∃ left right,
      Concrete.CacheView.topEncodingInput secretKey.parameter key payload =
        Concrete.CacheView.topMerkleInput secretKey.parameter address.1 address.2 left right := by
    rintro ⟨_, _, _, h⟩
    cases domain_eq_of_tweakableHashInput_eq _ h
  have hex : ∃ key' payload',
      Concrete.CacheView.topEncodingInput secretKey.parameter key payload =
        Concrete.CacheView.topEncodingInput secretKey.parameter key' payload' :=
    ⟨key, payload, rfl⟩
  unfold keygenTopTargetInput
  rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnot3, dite_eq_left hex]
  obtain ⟨_, hinput⟩ := hex.choose_spec
  have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter hinput
  simp only [HashDomain.topEncoding.injEq] at hdomain
  simp only [← hdomain, hsigned]


/-! ### Hits on a target key generation fixed -/

section Collisions

variable (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
  (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
  (finalCache : QueryCache HashSpec) (hle : keyResult.2 ≤ finalCache)

include hkeygen hle

/-- A cached top chain step that collides with the honest one at its address. -/
theorem topChainCollision_afterKeygen
    (key : TopIndex) (chain : ChainIndex) (step : ChainStep) (forgedValue : Digest)
    (forgedOutput : HashOutput)
    (hforgedCached : finalCache
      (Concrete.CacheView.topChainInput keyResult.1.2.parameter key chain step forgedValue) =
        some forgedOutput)
    (hne : forgedValue ≠ Wots.walk
      (Concrete.CacheView.topChainStep finalCache keyResult.1.2.parameter key chain)
      0 step.val (keyResult.1.2.topChainStart key chain))
    (hstepCollision : Concrete.CacheView.topChainStep finalCache keyResult.1.2.parameter key chain
        step.val forgedValue =
      Concrete.CacheView.topChainStep finalCache keyResult.1.2.parameter key chain step.val
        (Wots.walk (Concrete.CacheView.topChainStep finalCache keyResult.1.2.parameter key chain)
          0 step.val (keyResult.1.2.topChainStart key chain))) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  have hstable := Concrete.precomputedKeygen_topChainWalk_eq_of_cache_le keyResult hkeygen
    finalCache hle key chain step.val (Nat.le_of_lt step.isLt)
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.precomputedKeygen_cache_has_topChainInput keyResult hkeygen key chain step
  have hforgedInitial := Concrete.precomputedKeygen_cache_topChainInput_eq_none_of_ne keyResult
    hkeygen key chain step forgedValue (fun heq => hne (heq.trans hstable))
  refine ⟨Concrete.CacheView.topChainInput keyResult.1.2.parameter key chain step forgedValue,
    forgedOutput, honestOutput, hforgedCached, hforgedInitial, ?_, ?_⟩
  · rw [keygenTopTargetInput_topChainInput]
    exact hhonest
  · rw [keygenTopTargetInput_topChainInput, hstable]
    rwa [Concrete.CacheView.topChainStep_eq _ _ _ _ _ _ step.isLt,
      Concrete.CacheView.topChainStep_eq _ _ _ _ _ _ step.isLt] at hstepCollision

/-- A cached top leaf that collides with the honest one of its key. -/
theorem topLeafCollision_afterKeygen
    (key : TopIndex) (forgedEndpoints : ChainIndex → Digest) (forgedOutput : HashOutput)
    (hforgedCached : finalCache
      (Concrete.CacheView.topLeafInput keyResult.1.2.parameter key forgedEndpoints) =
        some forgedOutput)
    (hcollision : Wots.HasLeafCollision
      (Concrete.CacheView.topLeafHash finalCache keyResult.1.2.parameter key) forgedEndpoints
      (Concrete.CacheReplay.topOneTimePublicKey finalCache keyResult.1.2.parameter
        keyResult.1.2.topChainStart key)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  have hstable := Concrete.precomputedKeygen_topOneTimePublicKey_eq_of_cache_le keyResult hkeygen
    finalCache hle key
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.precomputedKeygen_cache_has_topLeafInput keyResult hkeygen key
  have hforgedInitial := Concrete.precomputedKeygen_cache_topLeafInput_eq_none_of_ne keyResult
    hkeygen key forgedEndpoints (fun heq => hcollision.1 (heq.trans hstable))
  refine ⟨Concrete.CacheView.topLeafInput keyResult.1.2.parameter key forgedEndpoints,
    forgedOutput, honestOutput, hforgedCached, hforgedInitial, ?_, ?_⟩
  · rw [keygenTopTargetInput_topLeafInput]
    exact hhonest
  · rw [keygenTopTargetInput_topLeafInput, hstable]
    exact hcollision.2

/-- The children of a top node, ordered as the path's bit at its level orders them. -/
def topOrderedNodePair (key : TopIndex) (level : Nat) (current sibling : Digest) :
    Digest × Digest :=
  if key.val.testBit level then (sibling, current) else (current, sibling)

omit hkeygen hle in
theorem topNodeInput_eq_topMerkleInput_ordered (parameter : PublicParameter) (key : TopIndex)
    (level : MerkleLevel) (current sibling : Digest) :
    Concrete.CacheView.topNodeInput parameter key level current sibling =
      Concrete.CacheView.topMerkleInput parameter level (Concrete.topNodeIndex key level.val)
        (topOrderedNodePair key level.val current sibling).1
        (topOrderedNodePair key level.val current sibling).2 := by
  by_cases hbit : key.val.testBit level.val = true
  · simp [Concrete.CacheView.topNodeInput, Concrete.CacheView.topMerkleInput,
      Concrete.CacheView.topAuthenticationNodePayload, topOrderedNodePair, hbit]
  · have hbitFalse := Bool.eq_false_of_not_eq_true hbit
    simp [Concrete.CacheView.topNodeInput, Concrete.CacheView.topMerkleInput,
      Concrete.CacheView.topAuthenticationNodePayload, topOrderedNodePair, hbitFalse]

omit hkeygen hle in
theorem topOrderedNodePair_injective (key : TopIndex) (level : Nat) :
    Function.Injective fun pair : Digest × Digest =>
      topOrderedNodePair key level pair.1 pair.2 := by
  intro left right heq
  by_cases hbit : key.val.testBit level = true
  · simp [topOrderedNodePair, hbit] at heq
    exact Prod.ext heq.2 heq.1
  · have hbitFalse := Bool.eq_false_of_not_eq_true hbit
    simpa [topOrderedNodePair, hbitFalse] using heq

omit hkeygen hle in
theorem topNodeIndex_lt (key : TopIndex) (level : MerkleLevel) :
    (Concrete.topNodeIndex key level.val).val < 2 ^ (treeHeight - (level.val + 1)) := by
  have hsum : (treeHeight - (level.val + 1)) + (level.val + 1) = treeHeight := by
    have := level.isLt
    omega
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (level.val + 1))).2
  calc
    key.val < 2 ^ treeHeight := key.isLt
    _ = 2 ^ (treeHeight - (level.val + 1)) * 2 ^ (level.val + 1) := by
      rw [← Nat.pow_add, hsum]

omit hkeygen hle in
theorem topOrdered_honestNodePair_eq_children (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (key : TopIndex) (level : MerkleLevel) :
    topOrderedNodePair key level.val
        (Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
          level.val (Concrete.CacheReplay.topPathNodeAt key level.val))
        (Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
          level.val (Concrete.topPathNode key level)) =
      (Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
          level.val (Concrete.topChildNode (Concrete.topNodeIndex key level.val) false),
        Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
          level.val (Concrete.topChildNode (Concrete.topNodeIndex key level.val) true)) := by
  rw [Concrete.CacheReplay.topNodeIndex_eq_topPathNodeAt_succ]
  have hchildren := Concrete.CacheReplay.topPathNode_children key level.val level.isLt
  by_cases hbit : key.val.testBit level.val = true
  · simp only [hbit, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [topOrderedNodePair, hbit, hleft, hright]
  · have hbitFalse := Bool.eq_false_of_not_eq_true hbit
    simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte] at hchildren
    rcases hchildren with ⟨hleft, hright⟩
    simp [topOrderedNodePair, hbitFalse, hleft, hright]

/-- A cached top node on a path that collides with the honest one at its address. -/
theorem topMerkleCollision_afterKeygen
    (key : TopIndex) (level : MerkleLevel)
    (forgedCurrent forgedSibling honestCurrent honestSibling : Digest)
    (forgedOutput : HashOutput)
    (hforgedCached : finalCache
      (Concrete.CacheView.topNodeInput keyResult.1.2.parameter key level
        forgedCurrent forgedSibling) = some forgedOutput)
    (hne : (forgedCurrent, forgedSibling) ≠ (honestCurrent, honestSibling))
    (heq : Concrete.CacheView.topNodeHash finalCache keyResult.1.2.parameter key level.val
        forgedCurrent forgedSibling =
      Concrete.CacheView.topNodeHash finalCache keyResult.1.2.parameter key level.val
        honestCurrent honestSibling)
    (hhonest : topOrderedNodePair key level.val honestCurrent honestSibling =
      (Concrete.CacheReplay.topTreeNode finalCache keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val
          (Concrete.topChildNode (Concrete.topNodeIndex key level.val) false),
        Concrete.CacheReplay.topTreeNode finalCache keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val
          (Concrete.topChildNode (Concrete.topNodeIndex key level.val) true))) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  let node := Concrete.topNodeIndex key level.val
  have hnode : node.val < 2 ^ (treeHeight - (level.val + 1)) := topNodeIndex_lt key level
  have hchild (right : Bool) :=
    Concrete.precomputedKeygen_topTreeNode_eq_of_cache_le keyResult hkeygen finalCache hle
      level.val level.isLt.le (Concrete.topChildNode node right)
      (Concrete.topChildNode_lt level.val node hnode level.isLt right)
  have hhonestInitial : topOrderedNodePair key level.val honestCurrent honestSibling =
      (Concrete.CacheReplay.topTreeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val (Concrete.topChildNode node false),
        Concrete.CacheReplay.topTreeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.topChainStart level.val (Concrete.topChildNode node true)) := by
    rw [hhonest, hchild false, hchild true]
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.precomputedKeygen_cache_has_topMerkleInput keyResult hkeygen level node hnode
  have hforgedInitial := Concrete.precomputedKeygen_cache_topMerkleInput_eq_none_of_ne keyResult
    hkeygen level node hnode
    (topOrderedNodePair key level.val forgedCurrent forgedSibling).1
    (topOrderedNodePair key level.val forgedCurrent forgedSibling).2 (by
      rw [← hhonestInitial]
      intro hordered
      exact hne (topOrderedNodePair_injective key level.val hordered))
  rw [← topNodeInput_eq_topMerkleInput_ordered] at hforgedInitial
  refine ⟨Concrete.CacheView.topNodeInput keyResult.1.2.parameter key level forgedCurrent
    forgedSibling, forgedOutput, honestOutput, hforgedCached, hforgedInitial, ?_, ?_⟩
  · rw [topNodeInput_eq_topMerkleInput_ordered, keygenTopTargetInput_topMerkleInput]
    exact hhonestCached
  · rw [topNodeInput_eq_topMerkleInput_ordered, keygenTopTargetInput_topMerkleInput]
    unfold Concrete.CacheView.topNodeHash at heq
    rw [dite_eq_left level.isLt, dite_eq_left level.isLt] at heq
    rw [topNodeInput_eq_topMerkleInput_ordered, topNodeInput_eq_topMerkleInput_ordered,
      hhonestInitial] at heq
    exact heq

/-- A cached top message digest input, other than the honest selected trial, with its digest. -/
theorem topEncodingCollision_afterKeygen
    (key : TopIndex) (randomness : Randomness) (encoding : Encoding)
    (hsigned : keyResult.1.2.topSigned key = some (randomness, encoding))
    (forgedInput : Digest × Randomness) (forgedOutput : HashOutput) (forgedEncoding : Encoding)
    (hforgedCached : finalCache
      (Concrete.CacheView.topEncodingInput keyResult.1.2.parameter key forgedInput) =
        some forgedOutput)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.topEncodingHash finalCache keyResult.1.2.parameter key forgedInput) =
        some forgedEncoding)
    (hne : (Concrete.bottomRoot finalCache keyResult.1.2 key, randomness) ≠ forgedInput)
    (heq : Concrete.CacheView.topEncodingHash finalCache keyResult.1.2.parameter key
        (Concrete.bottomRoot finalCache keyResult.1.2 key, randomness) =
      Concrete.CacheView.topEncodingHash finalCache keyResult.1.2.parameter key forgedInput) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  have hroot := Concrete.precomputedKeygen_bottomRoot_eq_of_cache_le keyResult hkeygen
    finalCache hle key
  obtain ⟨honestOutput, hhonest⟩ := Concrete.precomputedKeygen_cache_has_topEncodingInput
    keyResult hkeygen key randomness encoding hsigned
  have hforgedInitial : keyResult.2
      (Concrete.CacheView.topEncodingInput keyResult.1.2.parameter key forgedInput) = none := by
    cases hcached : keyResult.2
        (Concrete.CacheView.topEncodingInput keyResult.1.2.parameter key forgedInput) with
    | none => rfl
    | some output =>
        exfalso
        have hfinal := hle hcached
        rw [hforgedCached] at hfinal
        cases hfinal
        unfold Concrete.CacheView.topEncodingHash at hforgedDecode
        rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hforgedCached] at hforgedDecode
        obtain ⟨hselected, hforgedRoot⟩ := Concrete.precomputedKeygen_cache_topEncodingInput_decode
          keyResult hkeygen key forgedInput forgedOutput hcached forgedEncoding hforgedDecode
        rw [hsigned] at hselected
        simp only [Option.some.injEq, Prod.mk.injEq] at hselected
        apply hne
        rw [← hroot, ← hforgedRoot, hselected.1]
  refine ⟨Concrete.CacheView.topEncodingInput keyResult.1.2.parameter key forgedInput,
    forgedOutput, honestOutput, hforgedCached, hforgedInitial, ?_, ?_⟩
  · rw [keygenTopTargetInput_topEncodingInput _ _ _ _ randomness encoding hsigned]
    exact hhonest
  · rw [keygenTopTargetInput_topEncodingInput _ _ _ _ randomness encoding hsigned, hroot]
    exact heq.symm

end Collisions


/-! ### A forged chain value that is not the honest one at its digit -/

/-- The walk from a forged value at its digit first meets the honest walk at `offset` steps. -/
def ForgedStepCollision (step : ChainIndex → Nat → Digest → Digest) (encoding : Encoding)
    (forgedValue secret : ChainIndex → Digest) (chain : ChainIndex) (offset : Nat) : Prop :=
  Wots.walk (step chain) (encoding chain).val offset (forgedValue chain) ≠
      Wots.walk (step chain) 0 ((encoding chain).val + offset) (secret chain) ∧
    step chain ((encoding chain).val + offset)
        (Wots.walk (step chain) (encoding chain).val offset (forgedValue chain)) =
      step chain ((encoding chain).val + offset)
        (Wots.walk (step chain) 0 ((encoding chain).val + offset) (secret chain))

theorem forgedStepCollision_of_backward (step : ChainIndex → Nat → Digest → Digest)
    (signedEncoding forgedEncoding : Encoding) (forgedValue secret : ChainIndex → Digest)
    (chain : ChainIndex) (hlt : forgedEncoding chain < signedEncoding chain)
    (hcollision : Wots.HasStepCollision (step chain) (forgedEncoding chain).val
      ((signedEncoding chain).val - (forgedEncoding chain).val) (forgedValue chain)
      (Wots.signChain (step chain) (forgedEncoding chain) (secret chain))) :
    ∃ offset, offset < chainLength - 1 - (forgedEncoding chain).val ∧
      ForgedStepCollision step forgedEncoding forgedValue secret chain offset := by
  obtain ⟨offset, hoffset, hne, heq⟩ := hcollision
  rw [CappedSuffix.Wots.walk_signChain_eq_honest] at hne heq
  have hsigned := (signedEncoding chain).isLt
  have hltVal : (forgedEncoding chain).val < (signedEncoding chain).val := hlt
  exact ⟨offset, by simp only [chainLength] at hsigned ⊢; omega, hne, heq⟩

theorem forgedStepCollision_of_suffix (step : ChainIndex → Nat → Digest → Digest)
    (signedEncoding forgedEncoding : Encoding) (forgedValue secret : ChainIndex → Digest)
    (position : TargetSum.SuffixPosition signedEncoding)
    (hsuffix : Wots.IsSuffixCollisionAt step signedEncoding forgedEncoding
      (fun chain => Wots.signChain (step chain) (signedEncoding chain) (secret chain))
      forgedValue position) :
    ∃ chain offset, offset < chainLength - 1 - (forgedEncoding chain).val ∧
      ForgedStepCollision step forgedEncoding forgedValue secret chain offset := by
  obtain ⟨chain, suffixOffset⟩ := position
  dsimp only [Wots.IsSuffixCollisionAt] at hsuffix
  obtain ⟨hle, hne, heq⟩ := hsuffix
  have hleVal : (forgedEncoding chain).val ≤ (signedEncoding chain).val := hle
  have hsuffixLt := suffixOffset.isLt
  have hforgedWalk := Wots.walk_add (step chain) (forgedEncoding chain).val
    ((signedEncoding chain).val - (forgedEncoding chain).val) suffixOffset.val
    (forgedValue chain)
  rw [Nat.add_sub_cancel' hleVal] at hforgedWalk
  rw [CappedSuffix.Wots.walk_signChain_eq_honest, ← hforgedWalk] at hne heq
  have hposition : (forgedEncoding chain).val +
      ((signedEncoding chain).val - (forgedEncoding chain).val + suffixOffset.val) =
      (signedEncoding chain).val + suffixOffset.val := by omega
  refine ⟨chain, (signedEncoding chain).val - (forgedEncoding chain).val + suffixOffset.val,
    by omega, ?_, ?_⟩
  · rw [hposition]
    exact hne
  · rw [hposition]
    exact heq

section Collisions

variable (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
  (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
  (finalCache : QueryCache HashSpec) (hle : keyResult.2 ≤ finalCache)

include hkeygen hle

/-- A forged top chain value whose verification walk hits an honest step key generation cached. -/
theorem topForgedStep_afterKeygen (key : TopIndex) (encoding : Encoding)
    (forgedValue : ChainIndex → Digest)
    (hcached : ∀ chain offset (hoffset : offset < chainLength - 1 - (encoding chain).val),
      ∃ output, finalCache
        (Concrete.CacheView.topChainInput keyResult.1.2.parameter key chain
          ⟨(encoding chain).val + offset, by omega⟩
          (Wots.walk
            (Concrete.CacheView.topChainStep finalCache keyResult.1.2.parameter key chain)
            (encoding chain).val offset (forgedValue chain))) = some output)
    (chain : ChainIndex) (offset : Nat) (hoffset : offset < chainLength - 1 - (encoding chain).val)
    (hcollision : ForgedStepCollision
      (fun chain => Concrete.CacheView.topChainStep finalCache keyResult.1.2.parameter key chain)
      encoding forgedValue (keyResult.1.2.topChainStart key) chain offset) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  obtain ⟨output, hforged⟩ := hcached chain offset hoffset
  exact topChainCollision_afterKeygen keyResult hkeygen finalCache hle key chain
    ⟨(encoding chain).val + offset, by omega⟩ _ output hforged hcollision.1 hcollision.2

/-- A path collision of a forged top path with the honest one of its key. -/
theorem topPathCollision_afterKeygen (key : TopIndex) (part : LayerSignature)
    (forgedLeaf : Digest) (level : MerkleLevel)
    (hcached : ∃ output, finalCache
      (Concrete.CacheView.topNodeInput keyResult.1.2.parameter key level
        (Merkle.ascend (Concrete.CacheView.topNodeHash finalCache keyResult.1.2.parameter key)
          (Concrete.layerPath part) 0 level.val forgedLeaf)
        (Concrete.layerPath part level.val)) = some output)
    (hevent : Merkle.IsXmssPathCollisionAt
      (Concrete.CacheView.topNodeHash finalCache keyResult.1.2.parameter key)
      (Concrete.layerPath part) (Concrete.honestTopPath finalCache keyResult.1.2 key) forgedLeaf
      (Concrete.CacheReplay.topLeafAt finalCache keyResult.1.2.parameter
        keyResult.1.2.topChainStart key) level) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  obtain ⟨output, hforged⟩ := hcached
  obtain ⟨hne, heq⟩ := hevent
  have hcurrent := Concrete.CacheReplay.honestTopPath_ascends_to_topTreeNode finalCache
    keyResult.1.2 key level.val level.isLt.le
  have hsibling : Concrete.honestTopPath finalCache keyResult.1.2 key level.val =
      Concrete.CacheReplay.topTreeNode finalCache keyResult.1.2.parameter
        keyResult.1.2.topChainStart level.val (Concrete.topPathNode key level) := by
    simp [Concrete.honestTopPath, level.isLt]
  apply topMerkleCollision_afterKeygen keyResult hkeygen finalCache hle key level _ _ _ _ output
    hforged hne heq
  rw [hcurrent, hsibling]
  exact topOrdered_honestNodePair_eq_children finalCache keyResult.1.2 key level

end Collisions


/-- A top bad event that is not a guess, of a top signature whose check cached its queries. -/
theorem topBadEvent_afterKeygen
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (finalCache : QueryCache HashSpec) (hle : keyResult.2 ≤ finalCache)
    (secretKey : SecretKey) (hsecret : secretKey = keyResult.1.2)
    (key : TopIndex) (root : Digest) (part : LayerSignature) (forgedEncoding : Encoding)
    (hcached : Concrete.CacheReplay.TopQueriesCached finalCache secretKey.parameter key root part)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.topEncodingHash finalCache secretKey.parameter key
        (root, part.randomness)) = some forgedEncoding)
    (event : BadEvent)
    (hevent : Concrete.TopBadEventOccurs finalCache secretKey key root part forgedEncoding event)
    (hnotRevealed : ∀ chain, event = .chain chain →
      part.chainValue chain ≠ Wots.signChain
        (Concrete.CacheView.topChainStep finalCache secretKey.parameter key chain)
        (forgedEncoding chain) (secretKey.topChainStart key chain)) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 finalCache
      (keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  subst secretKey
  obtain ⟨encoding, hencodingDecode, hencodingCached, hchainCached, hleafCached, hnodeCached⟩ :=
    hcached
  have hencoding : encoding = forgedEncoding := by
    rw [hencodingDecode] at hdecode
    exact Option.some.inj hdecode
  subst encoding
  unfold Concrete.TopBadEventOccurs at hevent
  rcases hsigned : keyResult.1.2.topSigned key with _ | ⟨randomness, signedEncoding⟩
  · rw [hsigned] at hevent
    obtain ⟨_, hevent⟩ := hevent
    cases event with
    | encoding => exact hevent.elim
    | chain chain => exact (hnotRevealed chain rfl hevent).elim
    | suffixCollision slot =>
        obtain ⟨position, _, hsuffix⟩ := hevent
        obtain ⟨chain, offset, hoffset, hcollision⟩ := forgedStepCollision_of_suffix _ _ _ _ _
          position hsuffix
        exact topForgedStep_afterKeygen keyResult hkeygen finalCache hle key forgedEncoding
          part.chainValue hchainCached chain offset hoffset hcollision
    | leaf =>
        obtain ⟨output, hforged⟩ := hleafCached
        exact topLeafCollision_afterKeygen keyResult hkeygen finalCache hle key _ output hforged
          hevent
    | merkle level =>
        exact topPathCollision_afterKeygen keyResult hkeygen finalCache hle key part _ level
          (hnodeCached level) hevent
  · rw [hsigned] at hevent
    obtain ⟨_, hevent⟩ := hevent
    cases event with
    | encoding =>
        obtain ⟨output, hforged⟩ := hencodingCached
        exact topEncodingCollision_afterKeygen keyResult hkeygen finalCache hle key randomness
          signedEncoding hsigned (root, part.randomness) output forgedEncoding hforged hdecode
          hevent.1 hevent.2
    | chain chain =>
        rcases Wots.backwardWitness_eq_honest_or_hasStepCollision _ signedEncoding forgedEncoding
            _ part.chainValue (keyResult.1.2.topChainStart key) chain rfl hevent with
          hrevealed | hstep
        · exact (hnotRevealed chain rfl hrevealed).elim
        · obtain ⟨offset, hoffset, hcollision⟩ := forgedStepCollision_of_backward _ _ _ _ _ chain
            hevent.1 hstep
          exact topForgedStep_afterKeygen keyResult hkeygen finalCache hle key forgedEncoding
            part.chainValue hchainCached chain offset hoffset hcollision
    | suffixCollision slot =>
        obtain ⟨position, _, hsuffix⟩ := hevent
        obtain ⟨chain, offset, hoffset, hcollision⟩ := forgedStepCollision_of_suffix _ _ _ _ _
          position hsuffix
        exact topForgedStep_afterKeygen keyResult hkeygen finalCache hle key forgedEncoding
          part.chainValue hchainCached chain offset hoffset hcollision
    | leaf =>
        obtain ⟨output, hforged⟩ := hleafCached
        change Wots.HasLeafCollision _ _ (recoveredEndpoints _ signedEncoding
          (Concrete.honestTopValues finalCache keyResult.1.2 key signedEncoding)) at hevent
        rw [Concrete.CacheReplay.recover_honestTopValues] at hevent
        exact topLeafCollision_afterKeygen keyResult hkeygen finalCache hle key _ output hforged
          hevent
    | merkle level =>
        change Merkle.IsXmssPathCollisionAt _ _ _ _
          (Concrete.CacheView.topLeafHash finalCache keyResult.1.2.parameter key
            (recoveredEndpoints _ signedEncoding
              (Concrete.honestTopValues finalCache keyResult.1.2 key signedEncoding))) _ at hevent
        rw [Concrete.CacheReplay.recover_honestTopValues] at hevent
        exact topPathCollision_afterKeygen keyResult hkeygen finalCache hle key part _ level
          (hnodeCached level) hevent

end CappedTop

/-- A verified forgery's top check cached its queries, on the bottom root its bottom layer reaches. -/
theorem CappedTop.detailed_execution_topQueriesCached
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (hverified : execution.1.verified = true) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some encoding) :
    Concrete.CacheReplay.TopQueriesCached execution.2 execution.1.secretKey.parameter
      (topKeyOf execution.1.forgery.leafIndex)
      (Merkle.ascend
        (Concrete.CacheView.nodeHash execution.2 execution.1.secretKey.parameter
          execution.1.forgery.leafIndex)
        (Concrete.signaturePath execution.1.forgery.signature) 0 treeHeight
        (Concrete.CacheView.leafHash execution.2 execution.1.secretKey.parameter
          execution.1.forgery.leafIndex
          (recoveredEndpoints
            (fun chain => Concrete.CacheView.chainStep execution.2
              execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
            encoding execution.1.forgery.signature.chainValue)))
      execution.1.forgery.signature.top := by
  have hparameter :=
    (capped_detailed_execution_key_components_consistent adversary execution hmem).1
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hfinal
  cases hfinal
  simp only at hparameter hverified hdecode ⊢
  subst verified
  have hroute :
      simulateQ romImpl
          (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
            OracleComp HashSpec Bool) := by
    simp only [Concrete.scheme, romImpl]
    change simulateQ (unifFwdImpl HashSpec +
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)) = _
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)
  rw [hroute] at hverify
  have hdecodePublic : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash finalCache publicKey.parameter forgery.leafIndex
        (forgery.message, forgery.signature.randomness)) = some encoding := by
    rw [hparameter]
    exact hdecode
  obtain ⟨topCache, htop⟩ := Concrete.CacheReplay.verify_true_verifyTop_run publicKey
    forgery.leafIndex forgery.message forgery.signature encoding adversaryCache finalCache
    finalCache hverify hdecodePublic le_rfl
  have hcached := Concrete.CacheReplay.verifyTop_true_queries_cached publicKey _ _ _ topCache
    finalCache finalCache htop le_rfl
  rw [hparameter] at hcached
  exact hcached

/-- The forgery's top value at a chain is the honest one at its own digit. -/
noncomputable def OutcomeTopChainValueRevealed (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (chain : ChainIndex) : Prop :=
  ∃ encoding forgedTopEncoding,
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some encoding ∧
    TargetSum.decodeDigest
      (Concrete.CacheView.topEncodingHash cache outcome.secretKey.parameter
        (topKeyOf outcome.forgery.leafIndex)
        (Merkle.ascend
          (Concrete.CacheView.nodeHash cache outcome.secretKey.parameter outcome.forgery.leafIndex)
          (Concrete.signaturePath outcome.forgery.signature) 0 treeHeight
          (Concrete.CacheView.leafHash cache outcome.secretKey.parameter outcome.forgery.leafIndex
            (recoveredEndpoints
              (fun chain => Concrete.CacheView.chainStep cache outcome.secretKey.parameter
                outcome.forgery.leafIndex chain) encoding outcome.forgery.signature.chainValue)),
          outcome.forgery.signature.top.randomness)) = some forgedTopEncoding ∧
    outcome.forgery.signature.top.chainValue chain =
      Wots.signChain
        (Concrete.CacheView.topChainStep cache outcome.secretKey.parameter
          (topKeyOf outcome.forgery.leafIndex) chain)
        (forgedTopEncoding chain)
        (outcome.secretKey.topChainStart (topKeyOf outcome.forgery.leafIndex) chain)

/-- A winning top chain event whose forged value is a hidden honest one: a guess, charged to lane 1. -/
def WinningTopGuessOccurs (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  outcome.won = true ∧ ∃ chain,
    OutcomeTopBadEventOccurs cache outcome (.chain chain) ∧
      OutcomeTopChainValueRevealed cache outcome chain

/-- Every winning top bad event that is not a guess is a hit on a target key generation fixed. -/
theorem winningTopBadEvent_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary
          keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (hevent : WinningGlobalBadEventOccurs execution.2 execution.1 .top)
    (hnotGuess : ¬WinningTopGuessOccurs execution.2 execution.1) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (CappedTop.keygenTopTargetInput keyResult.1.2 keyResult.2) := by
  obtain ⟨hwon, event, hverified, encoding, forgedTopEncoding, hdecode, htopDecode, htop⟩ := hevent
  have hkeys := CappedLeaf.detailedGameAfterKeygen_keys_eq adversary keyResult.1.1 keyResult.1.2
    keyResult.2 execution hafter
  have hkeygen' : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  have hle := xmssRom_cache_le
    (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)
    keyResult.2 execution hafter
  have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary keyResult hkeygen
    execution hafter
  have hcached := CappedTop.detailed_execution_topQueriesCached adversary execution hgame
    hverified encoding hdecode
  refine CappedTop.topBadEvent_afterKeygen keyResult hkeygen' execution.2 hle
    execution.1.secretKey hkeys.2 _ _ _ forgedTopEncoding hcached htopDecode event htop ?_
  rintro chain rfl hrevealed
  exact hnotGuess ⟨hwon, chain, ⟨hverified, encoding, forgedTopEncoding, hdecode, htopDecode, htop⟩,
    encoding, forgedTopEncoding, hdecode, htopDecode, hrevealed⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedChain/CausalSigningKeygenCoupling.lean
section

@[expose] public section

/-!
# Signing from key generation's cache

Over any cache extending key generation's, an honest signature's chain values, authentication path
and top signature make no fresh query and return their replayed values
(`Concrete.keygen_signWithEncoding_run_eq_pure`). So capped signing from the precomputation
materialized from that cache equals capped signing in distribution
(`Concrete.evalDist_precomputedCappedSign_materialized_eq_cappedSign`), which
`CappedGlobalChainHighSetup` uses to couple the signer.
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

theorem simulate_sequenceFin_run_eq_pure {α : Type _}
    {n : Nat} (computation : Fin n → OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (values : Fin n → α)
    (hrun : ∀ index,
      (simulateQ randomOracle (computation index)).run cache =
        pure (values index, cache)) :
    (simulateQ randomOracle (Concrete.sequenceFin computation)).run cache =
      pure (values, cache) := by
  induction n with
  | zero =>
      have hvalues : (Fin.elim0 : Fin 0 → α) = values := by
        funext index
        exact Fin.elim0 index
      simp [Concrete.sequenceFin, hvalues]
  | succ n ih =>
      rw [Concrete.sequenceFin, simulateQ_bind, StateT.run_bind, hrun 0]
      simp only [pure_bind]
      rw [simulateQ_bind, StateT.run_bind,
        ih (fun index => computation index.succ)
          (fun index => values index.succ) (fun index => hrun index.succ)]
      simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      congr
      funext index
      exact Fin.cases rfl (fun _ => rfl) index

theorem Concrete.keygen_signedChainValues_run_eq_pure
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (encoding : Encoding) :
    (simulateQ randomOracle
      (Concrete.signedChainValues keyResult.1.2 leafIndex encoding)).run
        largerCache =
      pure (Concrete.CacheReplay.signedChainValues largerCache
        keyResult.1.2 leafIndex encoding, largerCache) := by
  let values : ChainIndex → Digest := fun chain =>
    keygenChainValueTable keyResult.2 keyResult.1.2 chain
      (.inl leafIndex, encoding chain)
  have hrun : ∀ chain,
      (simulateQ randomOracle
        (Concrete.chainWalk keyResult.1.2.parameter leafIndex chain 0
          (encoding chain).val
          (keyResult.1.2.chainStart leafIndex chain))).run largerCache =
        pure (values chain, largerCache) := by
    intro chain
    exact simulate_chainWalk_run_eq_pure_of_table_matches largerCache
      keyResult.1.2 chain
      (keygenChainValueTable keyResult.2 keyResult.1.2 chain)
      (keygenChainValueTable_seedsMatch keyResult.2 keyResult.1.2 chain)
      ((Concrete.keygenChainValueTable_edgesMatch
        keyResult hkeyResult chain).mono hle)
      leafIndex (encoding chain).val (encoding chain).isLt
  have hsequence := simulate_sequenceFin_run_eq_pure
    (fun chain => Concrete.chainWalk keyResult.1.2.parameter leafIndex chain 0
      (encoding chain).val (keyResult.1.2.chainStart leafIndex chain))
    largerCache values hrun
  have hvalues : values = Concrete.CacheReplay.signedChainValues
      largerCache keyResult.1.2 leafIndex encoding := by
    funext chain
    exact Concrete.keygen_chainWalk_eq_of_cache_le keyResult hkeyResult
      largerCache hle (.inl leafIndex) chain (encoding chain).val
        (Nat.le_pred_of_lt (encoding chain).isLt)
  simpa [Concrete.signedChainValues, hvalues] using hsequence

theorem TreeCacheStable.authenticationPath_run_eq_pure
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (hstable : TreeCacheStable secretKey.parameter secretKey.chainStart cache)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache)
    (leafIndex : LeafIndex) :
    (simulateQ randomOracle
      (Concrete.authenticationPath secretKey leafIndex)).run largerCache =
      pure (Concrete.CacheReplay.authenticationPath largerCache secretKey leafIndex,
        largerCache) := by
  have hrun : ∀ level,
      (simulateQ randomOracle
        (Concrete.treeNode secretKey.parameter secretKey.chainStart level.val
          (Concrete.authenticationPathNode leafIndex level) :
          OracleComp HashSpec Digest)).run largerCache =
        pure (Concrete.CacheReplay.treeNode cache secretKey.parameter
          secretKey.chainStart level.val
            (Concrete.authenticationPathNode leafIndex level), largerCache) := by
    intro level
    exact hstable level.val (Concrete.authenticationPathNode leafIndex level)
      (by omega) (authenticationPathNode_subtreeValid leafIndex level)
        largerCache hle
  have hsequence := simulate_sequenceFin_run_eq_pure
    (fun level => Concrete.treeNode secretKey.parameter secretKey.chainStart
      level.val (Concrete.authenticationPathNode leafIndex level)) largerCache
    (Concrete.CacheReplay.authenticationPath cache secretKey leafIndex) hrun
  rw [hstable.authenticationPath_eq secretKey cache largerCache hle leafIndex]
    at hsequence
  simpa [Concrete.authenticationPath] using hsequence

theorem topPathNode_val_lt (key : TopIndex) (level : MerkleLevel) :
    (Concrete.topPathNode key level).val < 2 ^ (treeHeight - level.val) := by
  have hkey := key.isLt
  have hlevel := level.isLt
  simp only [topLifetime, treeHeight] at hkey hlevel ⊢
  have hdiv : key.val / 2 ^ level.val < 2 ^ (16 - level.val) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_add, Nat.sub_add_cancel hlevel.le]
    exact hkey
  have hxor : Nat.xor (key.val / 2 ^ level.val) 1 < 2 ^ (16 - level.val) :=
    Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
  unfold Concrete.topPathNode Concrete.topNodeOfNat
  simp only [topLifetime, treeHeight]
  rw [Nat.mod_eq_of_lt (hxor.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
  exact hxor

attribute [local irreducible] Concrete.topTreeNode in
/-- Key generation's cache answers the honest top signature without a fresh query. -/
theorem Concrete.keygen_topSignature_run_eq_pure
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache) (key : TopIndex) :
    (simulateQ randomOracle (Concrete.topSignature keyResult.1.2 key)).run largerCache =
      pure (Concrete.CacheReplay.topPartFromCache largerCache keyResult.1.2 key, largerCache) := by
  obtain ⟨parameter, secret, topSecret, topBase, result, hkey, hrun⟩ :=
    Concrete.keygen_support_rootTree keyResult hkeyResult
  have hsk : keyResult.1.2 = SecretKey.withoutPrecomputation parameter secret topSecret result.2 :=
    congrArg Prod.snd hkey
  rw [hsk]
  unfold Concrete.topSignature Concrete.CacheReplay.topPartFromCache
  change (simulateQ randomOracle (match result.2 key with
    | some (randomness, encoding) => do
        let chainValue ← Concrete.sequenceFin fun chain =>
          Concrete.topChainWalk parameter key chain 0 (encoding chain).val (topSecret key chain)
        let authPath ← Concrete.sequenceFin fun level : Fin treeHeight =>
          Concrete.topTreeNode parameter topSecret level.val (Concrete.topPathNode key level)
        return ⟨randomness, chainValue, authPath⟩
    | none => pure ⟨0, fun _ => 0, fun _ => 0⟩ : OracleComp HashSpec LayerSignature)).run
      largerCache = pure (match result.2 key with
    | some (randomness, encoding) =>
        ⟨randomness, Concrete.honestTopValues largerCache
          (SecretKey.withoutPrecomputation parameter secret topSecret result.2) key encoding,
          fun level => Concrete.honestTopPath largerCache
            (SecretKey.withoutPrecomputation parameter secret topSecret result.2) key level.val⟩
    | none => ⟨0, fun _ => 0, fun _ => 0⟩, largerCache)
  cases result.2 key with
  | none => simp
  | some signed =>
      obtain ⟨randomness, encoding⟩ := signed
      simp only
      rw [simulateQ_bind, StateT.run_bind, sequenceFin_run_eq_pure _ largerCache
        (Concrete.honestTopValues largerCache
          (SecretKey.withoutPrecomputation parameter secret topSecret result.2) key encoding)]
      · simp only [pure_bind]
        rw [simulateQ_bind, StateT.run_bind, sequenceFin_run_eq_pure _ largerCache
          (fun level : Fin treeHeight => Concrete.honestTopPath largerCache
            (SecretKey.withoutPrecomputation parameter secret topSecret result.2) key level.val)]
        · simp
        · intro level
          have hrb := Concrete.CacheReplay.honestKeygen_runsBelow_topTreeNode hrun level.val
            (Concrete.topPathNode key level) level.isLt.le (topPathNode_val_lt key level)
          rw [hrb.run_eq largerCache hle, hrb.eval_eq largerCache hle,
            Concrete.CacheReplay.eval_topTreeNode]
          simp [Concrete.honestTopPath, level.isLt, SecretKey.withoutPrecomputation]
      · intro chain
        have hrb := Concrete.CacheReplay.honestKeygen_runsBelow_topChainWalk hrun key chain (encoding chain).val
          (Nat.le_pred_of_lt (encoding chain).isLt)
        rw [hrb.run_eq largerCache hle, hrb.eval_eq largerCache hle,
          Concrete.CacheReplay.eval_topChainWalk]
        rfl

theorem Concrete.keygen_signWithEncoding_run_eq_pure
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (hstable : TreeCacheStable keyResult.1.2.parameter
      keyResult.1.2.chainStart keyResult.2)
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (randomness : Randomness) (encoding : Encoding) :
    (simulateQ randomOracle
      (Concrete.signWithEncoding keyResult.1.2 leafIndex randomness encoding)).run
        largerCache =
      pure (Concrete.CacheReplay.signWithEncoding largerCache keyResult.1.2
        leafIndex randomness encoding, largerCache) := by
  unfold Concrete.signWithEncoding
  rw [simulateQ_bind, StateT.run_bind,
    Concrete.keygen_signedChainValues_run_eq_pure keyResult hkeyResult
      largerCache hle leafIndex encoding]
  simp only [pure_bind]
  rw [simulateQ_bind, StateT.run_bind,
    hstable.authenticationPath_run_eq_pure keyResult.1.2 keyResult.2
      largerCache hle leafIndex]
  simp only [pure_bind]
  rw [simulateQ_bind, StateT.run_bind,
    Concrete.keygen_topSignature_run_eq_pure keyResult hkeyResult largerCache hle]
  simp [Concrete.CacheReplay.signWithEncoding]

theorem Concrete.precomputedSignAttempt_materialized_run_eq_signAttempt
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (hstable : TreeCacheStable keyResult.1.2.parameter
      keyResult.1.2.chainStart keyResult.2)
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness) :
    ((simulateQ randomOracle
      (Concrete.precomputedSignAttempt
        (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
          leafIndex message randomness : OracleComp HashSpec (Option Signature))).run
        largerCache) =ᵈ
      ((simulateQ randomOracle
        (Concrete.signAttempt keyResult.1.2 leafIndex message randomness :
          OracleComp HashSpec (Option Signature))).run largerCache) := by
  have hmaterialized :=
    Concrete.oldKeygen_support_materializedPrecomputedKeygen keyResult hkeyResult
  have hconsistent := Concrete.precomputedKeygen_support_consistent
    (Concrete.materializeCachedKeyResult keyResult) hmaterialized
  unfold Concrete.precomputedSignAttempt Concrete.signAttempt
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  simp only [Concrete.materializePrecomputation,
    Concrete.precomputedSecretKey]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro digestResult hdigestResult
  have hdigestLe := Concrete.CacheReplay.randomOracle_cache_le
    (Concrete.encodingHash keyResult.1.2.parameter leafIndex message randomness)
      largerCache digestResult (by
        simpa [Concrete.materializePrecomputation] using hdigestResult)
  cases hdecode : TargetSum.decodeDigest digestResult.1 with
  | none =>
    simp only
    rfl
  | some encoding =>
    simp only
    rw [simulateQ_map, StateT.run_map]
    rw [Concrete.keygen_signWithEncoding_run_eq_pure keyResult hkeyResult
      hstable digestResult.2 (hle.trans hdigestLe)
      leafIndex randomness encoding]
    simp only [Functor.map]
    have hsignature := hconsistent digestResult.2 (hle.trans hdigestLe)
      leafIndex randomness encoding
    change Concrete.precomputedSignWithEncoding
      (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
        leafIndex randomness encoding =
      Concrete.CacheReplay.signWithEncoding digestResult.2 keyResult.1.2
        leafIndex randomness encoding at hsignature
    simp only [Concrete.materializePrecomputation,
      Concrete.precomputedSecretKey] at hsignature
    rw [hsignature]
    rfl

theorem Concrete.evalDist_precomputedSignBoundedAttempts_materialized_eq
    (attempts trial : Nat) (base : Randomness)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (hstable : TreeCacheStable keyResult.1.2.parameter
      keyResult.1.2.chainStart keyResult.2)
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (message : Message) :
    ((simulateQ romImpl
      (Concrete.precomputedSignBoundedAttempts
        (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
          leafIndex message base attempts trial)).run largerCache) =ᵈ
      ((simulateQ romImpl
        (Concrete.signBoundedAttempts keyResult.1.2 leafIndex message base attempts trial)).run
          largerCache) := by
  induction attempts generalizing trial largerCache with
  | zero => rfl
  | succ attempts ih =>
      rw [Concrete.precomputedSignBoundedAttempts_run_succ_eq,
        Concrete.signBoundedAttempts_run_succ_eq]
      set randomness := base + BitVec.ofNat randomnessBits trial
      calc
        ((simulateQ randomOracle
              (Concrete.precomputedSignAttempt
                (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
                  leafIndex message randomness :
                    OracleComp HashSpec (Option Signature))).run largerCache >>=
            Concrete.precomputedSignBoundedAttemptsContinuation attempts (trial + 1)
              (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
                leafIndex message base) =ᵈ
            ((simulateQ randomOracle
              (Concrete.signAttempt keyResult.1.2 leafIndex message randomness :
                OracleComp HashSpec (Option Signature))).run largerCache >>=
              Concrete.precomputedSignBoundedAttemptsContinuation attempts (trial + 1)
                (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
                  leafIndex message base) :=
          (Concrete.precomputedSignAttempt_materialized_run_eq_signAttempt
              keyResult hkeyResult hstable largerCache hle leafIndex message randomness).bind_left _
        _ =ᵈ ((simulateQ randomOracle
              (Concrete.signAttempt keyResult.1.2 leafIndex message randomness :
                OracleComp HashSpec (Option Signature))).run largerCache >>=
              Concrete.signBoundedAttemptsContinuation attempts (trial + 1) keyResult.1.2
                leafIndex message base) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro result hresult
          cases hoption : result.1 with
          | none =>
              simp only [Concrete.precomputedSignBoundedAttemptsContinuation,
                Concrete.signBoundedAttemptsContinuation]
              rw [hoption]
              apply ih (trial + 1) result.2
              exact hle.trans (Concrete.CacheReplay.randomOracle_cache_le
                (Concrete.signAttempt keyResult.1.2 leafIndex message randomness :
                  OracleComp HashSpec (Option Signature)) largerCache result hresult)
          | some signature =>
              simp only [Concrete.precomputedSignBoundedAttemptsContinuation,
                Concrete.signBoundedAttemptsContinuation]
              rw [hoption]

theorem Concrete.evalDist_precomputedCappedSign_materialized_eq_cappedSign
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (hstable : TreeCacheStable keyResult.1.2.parameter
      keyResult.1.2.chainStart keyResult.2)
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (message : Message) :
    ((simulateQ romImpl
      (Concrete.precomputedCappedSign
        (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
          leafIndex message)).run largerCache) =ᵈ
      ((simulateQ romImpl
        (Concrete.cappedSign keyResult.1.2 leafIndex message)).run
          largerCache) := by
  rw [Concrete.precomputedCappedSign, Concrete.cappedSign_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_bind, StateT.run_bind]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro sampled hsampled
  have hcache : sampled.2 = largerCache :=
    xmssRom_lift_probComp_cache_eq Concrete.signingRandomness largerCache sampled hsampled
  rw [hcache]
  have htop : Concrete.topSignedAt (Concrete.materializePrecomputation keyResult.2 keyResult.1.2)
      leafIndex = Concrete.topSignedAt keyResult.1.2 leafIndex := rfl
  rw [htop, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  exact (Concrete.evalDist_precomputedSignBoundedAttempts_materialized_eq
    signingAttemptLimit 0 sampled.1 keyResult hkeyResult hstable largerCache hle leafIndex
      message).bind_left _

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/ChainEventDecomposition.lean
section

@[expose] public section

/-!
# A chain event reveals the honest value or collides

After key generation, a chain bad event either makes the forgery's chain value the honest one at
the forged digit (`OutcomeChainValueRevealed`) or yields an adaptive fresh digest collision with
the honest chain input at the same address (`keygenChainTargetInput`,
`chain_event_afterKeygen_revealed_or_collision`). A revealed value is the chain's start at digit
`0` or an output key generation's cache holds (`chainValueRevealed_afterKeygen_has_origin`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.CappedChain

noncomputable def OutcomeChainValueRevealed (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (chain : ChainIndex) : Prop :=
  outcome.verified = true ∧
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter
          outcome.forgery.leafIndex
          (outcome.forgery.message, outcome.forgery.signature.randomness)) = some encoding ∧
      outcome.forgery.signature.chainValue chain =
        Wots.signChain
          (Concrete.CacheView.chainStep cache outcome.secretKey.parameter
            outcome.forgery.leafIndex chain)
          (encoding chain) (outcome.secretKey.chainStart outcome.forgery.leafIndex chain)

noncomputable def OutcomeChainValueHasKeygenOrigin (keygenCache finalCache : QueryCache HashSpec)
    (secretKey : SecretKey) (outcome : GameOutcome) (chain : ChainIndex) : Prop :=
  outcome.verified = true ∧
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache secretKey.parameter
          outcome.forgery.leafIndex
          (outcome.forgery.message, outcome.forgery.signature.randomness)) = some encoding ∧
      (((encoding chain).val = 0 ∧
          outcome.forgery.signature.chainValue chain =
            secretKey.chainStart outcome.forgery.leafIndex chain) ∨
        ∃ previous : ChainStep, ∃ output,
          previous.val + 1 = (encoding chain).val ∧
          keygenCache
            (Concrete.CacheView.chainInput secretKey.parameter
              outcome.forgery.leafIndex chain previous
              (Wots.walk
                (Concrete.CacheView.chainStep keygenCache secretKey.parameter
                  outcome.forgery.leafIndex chain)
                0 previous.val
                (secretKey.chainStart outcome.forgery.leafIndex chain))) = some output ∧
          truncateHash output = outcome.forgery.signature.chainValue chain)

theorem chainValueRevealed_afterKeygen_has_origin
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (chain : ChainIndex)
    (hrevealed : OutcomeChainValueRevealed execution.2 execution.1 chain) :
    OutcomeChainValueHasKeygenOrigin keyResult.2 execution.2 keyResult.1.2 execution.1 chain := by
  obtain ⟨hverified, encoding, hdecode, hvalue⟩ := hrevealed
  have hkeys := CappedLeaf.detailedGameAfterKeygen_keys_eq adversary keyResult.1.1 keyResult.1.2
    keyResult.2 execution hafter
  rw [hkeys.2] at hdecode hvalue
  have hcacheLe := xmssRom_cache_le
    (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)
    keyResult.2 execution hafter
  have hkeygen' : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  have hwalk := Concrete.precomputedKeygen_chainWalk_eq_of_cache_le keyResult hkeygen'
    execution.2
    hcacheLe execution.1.forgery.leafIndex chain (encoding chain).val
    (Nat.le_pred_of_lt (encoding chain).isLt)
  refine ⟨hverified, encoding, hdecode, ?_⟩
  by_cases hzero : (encoding chain).val = 0
  · left
    refine ⟨hzero, ?_⟩
    simpa [Wots.signChain, hzero] using hvalue
  · right
    have hpositive : 0 < (encoding chain).val := Nat.pos_of_ne_zero hzero
    obtain ⟨previous, output, hprevious, hcached, houtput⟩ :=
      Concrete.precomputedKeygen_cache_has_chainValue_preimage keyResult hkeygen'
        execution.1.forgery.leafIndex chain (encoding chain) hpositive
    refine ⟨previous, output, hprevious, ?_, ?_⟩
    · exact hcached
    · calc
        truncateHash output = Wots.signChain
            (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter
              execution.1.forgery.leafIndex chain)
            (encoding chain)
            (keyResult.1.2.chainStart execution.1.forgery.leafIndex chain) := houtput
        _ = Wots.signChain
            (Concrete.CacheView.chainStep execution.2 keyResult.1.2.parameter
              execution.1.forgery.leafIndex chain)
            (encoding chain)
            (keyResult.1.2.chainStart execution.1.forgery.leafIndex chain) := hwalk
        _ = execution.1.forgery.signature.chainValue chain := hvalue.symm

theorem chain_event_afterKeygen_revealed_or_collision
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run
          keyResult.2))
    (chain : ChainIndex)
    (hevent : OutcomeBadEventOccurs execution.2 execution.1 (.chain chain)) :
    OutcomeChainValueRevealed execution.2 execution.1 chain ∨
      Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
        (keygenChainTargetInput keyResult.1.2 keyResult.2) := by
  rcases hevent.2 with hsame | hfresh
  · obtain ⟨request, signature, signedEncoding, forgedEncoding, hsignedDecode,
      hforgedDecode, hreturned, hleafIndex, hchain⟩ := hsame
    have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary keyResult hkeygen
      execution hafter
    have hsignature := CappedLeaf.detailed_execution_returned_signature_eq adversary execution hgame
      request signature signedEncoding hsignedDecode hreturned
    change Wots.IsBackwardWitnessAt
      (fun candidateChain => Concrete.CacheView.chainStep execution.2
        execution.1.secretKey.parameter request.leafIndex candidateChain)
      signedEncoding forgedEncoding signature.chainValue
      execution.1.forgery.signature.chainValue chain at hchain
    have hsignedValue : signature.chainValue chain =
        Wots.signChain
          (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
            request.leafIndex chain)
          (signedEncoding chain) (execution.1.secretKey.chainStart request.leafIndex chain) := by
      rw [hsignature]
      rfl
    rcases Wots.backwardWitness_eq_honest_or_hasStepCollision
      (fun candidateChain => Concrete.CacheView.chainStep execution.2
        execution.1.secretKey.parameter request.leafIndex candidateChain)
      signedEncoding forgedEncoding signature.chainValue
      execution.1.forgery.signature.chainValue
      (execution.1.secretKey.chainStart request.leafIndex) chain hsignedValue hchain with
      hrevealed | hcollision
    · left
      refine ⟨hevent.1, forgedEncoding, ?_, ?_⟩
      · simpa [hleafIndex] using hforgedDecode
      · simpa [hleafIndex] using hrevealed
    · right
      obtain ⟨offset, hoffset, hne, heq⟩ := hcollision
      have hposition : offset < chainLength - 1 - (forgedEncoding chain).val := by
        have hsignedLt := (signedEncoding chain).isLt
        have hforgedLe := hchain.1.le
        omega
      let position : TargetSum.SuffixPosition forgedEncoding :=
        ⟨chain, ⟨offset, hposition⟩⟩
      have hsuffix : Wots.IsSuffixCollisionAt
          (fun candidateChain => Concrete.CacheView.chainStep execution.2
            execution.1.secretKey.parameter execution.1.forgery.leafIndex candidateChain)
          forgedEncoding forgedEncoding
          (fun candidateChain => Wots.signChain
            (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
              execution.1.forgery.leafIndex candidateChain)
            (forgedEncoding candidateChain)
            (execution.1.secretKey.chainStart execution.1.forgery.leafIndex candidateChain))
          execution.1.forgery.signature.chainValue position := by
        dsimp only [Wots.IsSuffixCollisionAt, position]
        simp only [Nat.sub_self, Wots.walk_zero]
        exact ⟨le_rfl, by simpa only [hleafIndex] using hne,
          by simpa only [hleafIndex] using heq⟩
      have hforgedDecode' : TargetSum.decodeDigest
          (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
            execution.1.forgery.leafIndex
            (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
          some forgedEncoding := by
        simpa [hleafIndex] using hforgedDecode
      exact CappedSuffix.fresh_suffix_witness_afterKeygen_orientation adversary keyResult hkeygen execution
        hafter forgedEncoding hevent.1 hforgedDecode' position hsuffix
  · left
    obtain ⟨forgedEncoding, _hforgedValid, _hunsigned, hforgedDecode, hchain⟩ := hfresh
    refine ⟨hevent.1, forgedEncoding, hforgedDecode, ?_⟩
    exact hchain

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedChain/ChainHiddenTable.lean
section

@[expose] public section

/-!
# A forged chain value from key generation is a table value

`WinningOutcomeChainValueHasKeygenOrigin` is a winning chain bad event whose forged value has its
origin in key generation (`OutcomeChainValueHasKeygenOrigin`). Such a value is the honest value
`keygenChainValueTable` at the forged leaf index's coordinate under the forgery's decoded encoding
(`winningOutcomeChainValueHasKeygenOrigin_eq_table`); `CappedGlobalChainHighCoverage` uses it.
-/

open OracleSpec

namespace XmssSecurity.CappedChain

noncomputable def WinningOutcomeChainValueHasKeygenOrigin
    (keygenCache finalCache : QueryCache HashSpec) (secretKey : SecretKey)
    (outcome : GameOutcome) (chain : ChainIndex) : Prop :=
  WinningOutcomeBadEventOccurs finalCache outcome (.chain chain) ∧
    OutcomeChainValueHasKeygenOrigin keygenCache finalCache secretKey outcome chain

theorem outcomeChainValueHasKeygenOrigin_eq_table
    (keygenCache finalCache : QueryCache HashSpec) (secretKey : SecretKey)
    (outcome : GameOutcome) (chain : ChainIndex)
    (horigin : OutcomeChainValueHasKeygenOrigin keygenCache finalCache secretKey
      outcome chain) :
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache secretKey.parameter
          outcome.forgery.leafIndex
          (outcome.forgery.message, outcome.forgery.signature.randomness)) =
        some encoding ∧
      outcome.forgery.signature.chainValue chain =
        keygenChainValueTable keygenCache secretKey chain
          (.inl outcome.forgery.leafIndex, encoding chain) := by
  obtain ⟨_verified, encoding, hdecode, hzero | hpositive⟩ := horigin
  · obtain ⟨hdigit, hvalue⟩ := hzero
    refine ⟨encoding, hdecode, ?_⟩
    rw [hvalue, keygenChainValueTable]
    simp [hdigit]
  · obtain ⟨previous, output, hprevious, hcached, houtput⟩ := hpositive
    refine ⟨encoding, hdecode, ?_⟩
    rw [keygenChainValueTable, ← hprevious]
    simp only [Wots.walk, zero_add, Concrete.CacheView.keyChainStep_inl,
      SecretKey.keyChainStart_inl]
    rw [Concrete.CacheView.chainStep_eq]
    · rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached]
      exact houtput.symm
    · exact previous.isLt

theorem winningOutcomeChainValueHasKeygenOrigin_eq_table
    (keygenCache finalCache : QueryCache HashSpec) (secretKey : SecretKey)
    (outcome : GameOutcome) (chain : ChainIndex)
    (horigin : WinningOutcomeChainValueHasKeygenOrigin keygenCache finalCache
      secretKey outcome chain) :
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache secretKey.parameter
          outcome.forgery.leafIndex
          (outcome.forgery.message, outcome.forgery.signature.randomness)) =
        some encoding ∧
      outcome.forgery.signature.chainValue chain =
        keygenChainValueTable keygenCache secretKey chain
          (.inl outcome.forgery.leafIndex, encoding chain) :=
  outcomeChainValueHasKeygenOrigin_eq_table keygenCache finalCache secretKey
    outcome chain horigin.2

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedUnifiedStructuralCollision.lean
section

@[expose] public section

/-!
# The structural collisions as one fresh collision

`keygenStructuralTargetInput` composes the chain, leaf, Merkle and top targets: it sends a chain
step, leaf, Merkle or top input to the honest input key generation cached at its address, and fixes
every other input. `WinningStructuralCollisionOccurs` is a winning game's chain event whose value
was not revealed, its suffix-collision, leaf or Merkle event, or its top event that is not a guess.
After a supported key generation each is an adaptive fresh digest collision against that one target
(`winningStructuralCollision_afterKeygen_orientation`), so its probability is at most the expected
number of moved queries after key generation (queries whose input the target moves) over
`2^digestBits` (`winningStructuralCollision_probability_le_expectedMovedQueries`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

def GlobalWinningChainValueRevealed
    (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  ∃ chain, WinningOutcomeBadEventOccurs cache outcome (.chain chain) ∧
    CappedChain.OutcomeChainValueRevealed cache outcome chain

noncomputable def keygenStructuralTargetInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (input : HashInput) : HashInput :=
  CappedTop.keygenTopTargetInput secretKey cache
    (CappedMerkle.keygenMerkleTargetInput secretKey cache
      (CappedLeaf.keygenLeafTargetInput secretKey cache
        (keygenChainTargetInput secretKey cache input)))

theorem keygenChainTargetInput_leafInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
    Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨value, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem keygenChainTargetInput_merkleInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
    Concrete.CacheView.merkleInput secretKey.parameter level node left right := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨value, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedLeaf.keygenLeafTargetInput_chainInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (value : Digest) :
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
    Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value := by
  unfold CappedLeaf.keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨endpoints, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedLeaf.keygenLeafTargetInput_merkleInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
    Concrete.CacheView.merkleInput secretKey.parameter level node left right := by
  unfold CappedLeaf.keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨endpoints, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedMerkle.keygenMerkleTargetInput_chainInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (value : Digest) :
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
    Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value := by
  unfold CappedMerkle.keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨left, right, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedMerkle.keygenMerkleTargetInput_leafInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
    Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints := by
  unfold CappedMerkle.keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨left, right, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

@[simp]
theorem keygenStructuralTargetInput_chainInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (value : Digest) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_chainInput,
    CappedLeaf.keygenLeafTargetInput_chainInput_eq_self,
    CappedMerkle.keygenMerkleTargetInput_chainInput_eq_self,
    CappedTop.keygenTopTargetInput_chainInput]
@[simp]
theorem keygenStructuralTargetInput_leafInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_leafInput_eq_self,
    CappedLeaf.keygenLeafTargetInput_leafInput,
    CappedMerkle.keygenMerkleTargetInput_leafInput_eq_self,
    CappedTop.keygenTopTargetInput_leafInput]
@[simp]
theorem keygenStructuralTargetInput_merkleInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_merkleInput_eq_self,
    CappedLeaf.keygenLeafTargetInput_merkleInput_eq_self,
    CappedMerkle.keygenMerkleTargetInput_merkleInput, CappedTop.keygenTopTargetInput_merkleInput]

theorem chainInput_exists_of_keygenChainTargetInput_ne
    (secretKey : SecretKey) (cache : QueryCache HashSpec) (input : HashInput)
    (hne : keygenChainTargetInput secretKey cache input ≠ input) :
    ∃ address : LeafIndex × ChainIndex × ChainStep, ∃ value,
      input = Concrete.CacheView.chainInput secretKey.parameter address.1
        address.2.1 address.2.2 value := by
  unfold keygenChainTargetInput at hne
  split at hne
  · assumption
  · exact (hne rfl).elim

theorem leafInput_exists_of_keygenLeafTargetInput_ne
    (secretKey : SecretKey) (cache : QueryCache HashSpec) (input : HashInput)
    (hne : CappedLeaf.keygenLeafTargetInput secretKey cache input ≠ input) :
    ∃ leafIndex endpoints,
      input = Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints := by
  unfold CappedLeaf.keygenLeafTargetInput at hne
  split at hne
  · assumption
  · exact (hne rfl).elim

theorem merkleInput_exists_of_keygenMerkleTargetInput_ne
    (secretKey : SecretKey) (cache : QueryCache HashSpec) (input : HashInput)
    (hne : CappedMerkle.keygenMerkleTargetInput secretKey cache input ≠ input) :
    ∃ address : MerkleLevel × MerkleNode, ∃ left right,
      input = Concrete.CacheView.merkleInput secretKey.parameter address.1
        address.2 left right := by
  unfold CappedMerkle.keygenMerkleTargetInput at hne
  split at hne
  · assumption
  · exact (hne rfl).elim

theorem adaptiveFreshDigestCollisionWith_of_target_eq
    (initialCache finalCache : QueryCache HashSpec)
    (sourceTarget target : HashInput → HashInput)
    (heq : ∀ input, sourceTarget input ≠ input →
      target input = sourceTarget input)
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      sourceTarget) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache target := by
  obtain ⟨input, output, targetOutput, hfinal, hfresh, htarget, hdigest⟩ :=
    hcollision
  have hne : sourceTarget input ≠ input := by
    intro hsame
    rw [hsame, hfresh] at htarget
    contradiction
  refine ⟨input, output, targetOutput, hfinal, hfresh, ?_, ?_⟩
  · rw [heq input hne]
    exact htarget
  · rw [heq input hne]
    exact hdigest

theorem adaptiveFreshChainCollision_implies_structural
    (initialCache finalCache : QueryCache HashSpec)
    (secretKey : SecretKey)
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenChainTargetInput secretKey initialCache)) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenStructuralTargetInput secretKey initialCache) := by
  apply adaptiveFreshDigestCollisionWith_of_target_eq initialCache finalCache
    (keygenChainTargetInput secretKey initialCache)
    (keygenStructuralTargetInput secretKey initialCache) _ hcollision
  intro input hne
  obtain ⟨address, value, rfl⟩ :=
    chainInput_exists_of_keygenChainTargetInput_ne secretKey initialCache
      input hne
  exact keygenStructuralTargetInput_chainInput secretKey initialCache
    address.1 address.2.1 address.2.2 value

theorem adaptiveFreshLeafCollision_implies_structural
    (initialCache finalCache : QueryCache HashSpec)
    (secretKey : SecretKey)
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (CappedLeaf.keygenLeafTargetInput secretKey initialCache)) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenStructuralTargetInput secretKey initialCache) := by
  apply adaptiveFreshDigestCollisionWith_of_target_eq initialCache finalCache
    (CappedLeaf.keygenLeafTargetInput secretKey initialCache)
    (keygenStructuralTargetInput secretKey initialCache) _ hcollision
  intro input hne
  obtain ⟨leafIndex, endpoints, rfl⟩ :=
    leafInput_exists_of_keygenLeafTargetInput_ne secretKey initialCache input hne
  exact keygenStructuralTargetInput_leafInput secretKey initialCache leafIndex endpoints

theorem adaptiveFreshMerkleCollision_implies_structural
    (initialCache finalCache : QueryCache HashSpec)
    (secretKey : SecretKey)
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (CappedMerkle.keygenMerkleTargetInput secretKey initialCache)) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenStructuralTargetInput secretKey initialCache) := by
  apply adaptiveFreshDigestCollisionWith_of_target_eq initialCache finalCache
    (CappedMerkle.keygenMerkleTargetInput secretKey initialCache)
    (keygenStructuralTargetInput secretKey initialCache) _ hcollision
  intro input hne
  obtain ⟨address, left, right, rfl⟩ :=
    merkleInput_exists_of_keygenMerkleTargetInput_ne secretKey initialCache
      input hne
  exact keygenStructuralTargetInput_merkleInput secretKey initialCache
    address.1 address.2 left right

theorem keygenChainTargetInput_top (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (domain : HashDomain) (message : HashInput) (hdomain : domain.isTop = true) :
    keygenChainTargetInput secretKey cache (tweakableHashInput secretKey.parameter domain message) =
      tweakableHashInput secretKey.parameter domain message := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨_, _, h⟩ := h
    cases domain_eq_of_tweakableHashInput_eq _ h; simp [HashDomain.isTop] at hdomain
  · rfl

theorem CappedLeaf.keygenLeafTargetInput_top (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (domain : HashDomain) (message : HashInput) (hdomain : domain.isTop = true) :
    CappedLeaf.keygenLeafTargetInput secretKey cache (tweakableHashInput secretKey.parameter domain message) =
      tweakableHashInput secretKey.parameter domain message := by
  unfold CappedLeaf.keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨_, _, h⟩ := h
    cases domain_eq_of_tweakableHashInput_eq _ h; simp [HashDomain.isTop] at hdomain
  · rfl

theorem CappedMerkle.keygenMerkleTargetInput_top (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (domain : HashDomain) (message : HashInput) (hdomain : domain.isTop = true) :
    CappedMerkle.keygenMerkleTargetInput secretKey cache (tweakableHashInput secretKey.parameter domain message) =
      tweakableHashInput secretKey.parameter domain message := by
  unfold CappedMerkle.keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨_, _, _, h⟩ := h
    cases domain_eq_of_tweakableHashInput_eq _ h; simp [HashDomain.isTop] at hdomain
  · rfl

theorem adaptiveFreshTopCollision_implies_structural
    (initialCache finalCache : QueryCache HashSpec)
    (secretKey : SecretKey)
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (CappedTop.keygenTopTargetInput secretKey initialCache)) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      (keygenStructuralTargetInput secretKey initialCache) := by
  apply adaptiveFreshDigestCollisionWith_of_target_eq initialCache finalCache
    (CappedTop.keygenTopTargetInput secretKey initialCache)
    (keygenStructuralTargetInput secretKey initialCache) _ hcollision
  intro input hne
  obtain ⟨domain, message, hdomain, rfl⟩ :=
    CappedTop.top_of_keygenTopTargetInput_ne secretKey initialCache input hne
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_top secretKey initialCache domain message hdomain,
    CappedLeaf.keygenLeafTargetInput_top secretKey initialCache domain message hdomain,
    CappedMerkle.keygenMerkleTargetInput_top secretKey initialCache domain message hdomain]

def WinningStructuralCollisionOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  (WinningGlobalBadEventOccurs cache outcome .chain ∧
      ¬GlobalWinningChainValueRevealed cache outcome) ∨
    WinningGlobalBadEventOccurs cache outcome .suffixCollision ∨
    WinningGlobalBadEventOccurs cache outcome .leaf ∨
    WinningGlobalBadEventOccurs cache outcome .merkle ∨
    (WinningGlobalBadEventOccurs cache outcome .top ∧ ¬WinningTopGuessOccurs cache outcome)

theorem winningStructuralCollision_afterKeygen_orientation
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary
          keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (hevent : WinningStructuralCollisionOccurs execution.2 execution.1) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (keygenStructuralTargetInput keyResult.1.2 keyResult.2) := by
  rcases hevent with hchain | hsuffix | hleaf | hmerkle | htop
  · obtain ⟨⟨hwin, chain, hchainEvent⟩, hnotRevealed⟩ := hchain
    rcases CappedChain.chain_event_afterKeygen_revealed_or_collision adversary
        keyResult hkeygen execution hafter chain hchainEvent with
      hrevealed | hcollision
    · exact (hnotRevealed ⟨chain, ⟨hwin, hchainEvent⟩, hrevealed⟩).elim
    · apply adaptiveFreshChainCollision_implies_structural
      exact hcollision
  · apply adaptiveFreshChainCollision_implies_structural
    exact globalSuffixCollision_event_afterKeygen_orientation adversary
      keyResult hkeygen execution hafter hsuffix.2
  · apply adaptiveFreshLeafCollision_implies_structural
    exact CappedLeaf.leaf_event_afterKeygen_orientation adversary keyResult
      hkeygen execution hafter hleaf.2
  · apply adaptiveFreshMerkleCollision_implies_structural
    exact globalMerkle_event_afterKeygen_orientation adversary keyResult
      hkeygen execution hafter hmerkle.2
  · apply adaptiveFreshTopCollision_implies_structural
    exact winningTopBadEvent_afterKeygen_orientation adversary keyResult hkeygen execution hafter
      htop.1 htop.2

theorem winningStructuralCollision_probability_le_expectedMovedQueries
    (adversary : Adversary) :
    Pr{let execution ← detailedGameWithCache Concrete.scheme adversary}[WinningStructuralCollisionOccurs execution.2 execution.1] ≤
      (∑' keyResult,
        Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          expectedSimulatedQueryCount romImpl
            (Rom.IsRelevantHashQuery fun input =>
              keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
            (detailedGameAfterKeygen Concrete.scheme adversary
              keyResult.1.1 keyResult.1.2) keyResult.2) /
        ((2 ^ digestBits : Nat) : ENNReal) := by
  apply outcomePredicate_probability_le_expectedMovedQueries_of_afterKeygen_freshCollision
    adversary _ (fun key cache => keygenStructuralTargetInput key.2 cache)
  exact winningStructuralCollision_afterKeygen_orientation adversary

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedUnifiedExpectedDigest.lean
section

@[expose] public section

/-!
# The structural collisions' bound on the source game

`keygenStructuralTargetInput` fixes every encoding input, so an encoding hash query is never a moved
query (`encodingHashQuery_structuralQuery_disjoint`). The structural collisions' probability is at
most `expectedPostKeygenStructuralQueries` over `2^digestBits`
(`winningStructuralCollision_probability_le_expectedPostKeygenStructuralQueries`), the expected
number of moved queries after key generation counted on the unlogged source game
(`cappedSourceUnloggedDetailedGameAfterKeygen`), a map of the detailed game and so with the same
count (`expectedStructuralQueries_detailed_eq_source`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

theorem keygenChainTargetInput_encodingInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨value, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter hinput
    cases hdomain
  · rfl

theorem CappedLeaf.keygenLeafTargetInput_encodingInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload := by
  unfold CappedLeaf.keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨endpoints, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter hinput
    cases hdomain
  · rfl

theorem CappedMerkle.keygenMerkleTargetInput_encodingInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload := by
  unfold CappedMerkle.keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨left, right, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter hinput
    cases hdomain
  · rfl

@[simp]
theorem keygenStructuralTargetInput_encodingInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_encodingInput_eq_self,
    CappedLeaf.keygenLeafTargetInput_encodingInput_eq_self,
    CappedMerkle.keygenMerkleTargetInput_encodingInput_eq_self,
    CappedTop.keygenTopTargetInput_encodingInput]

theorem encodingHashQuery_structuralQuery_disjoint
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (input : OracleWorld.Domain) :
    ¬(CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter input ∧
      Rom.IsRelevantHashQuery (fun hashInput =>
        keygenStructuralTargetInput secretKey cache hashInput ≠ hashInput) input) := by
  cases input with
  | inl index => simp [CappedEncodingMonitor.IsEncodingHashQuery]
  | inr hashInput =>
      intro hboth
      rcases hboth with ⟨hencoding, hstructural⟩
      change (encodingInputLeafIndex? secretKey.parameter hashInput).isSome at hencoding
      change keygenStructuralTargetInput secretKey cache hashInput ≠ hashInput at hstructural
      cases hleafIndex : encodingInputLeafIndex? secretKey.parameter hashInput with
      | none => simp [hleafIndex] at hencoding
      | some leafIndex =>
          obtain ⟨payload, hpayload⟩ :=
            exists_encodingInput_of_encodingInputLeafIndex?_eq_some
              secretKey.parameter hashInput leafIndex hleafIndex
          rw [← hpayload] at hstructural
          exact hstructural
            (keygenStructuralTargetInput_encodingInput secretKey cache leafIndex payload)

noncomputable def expectedPostKeygenStructuralQueries
    (adversary : Adversary) : ENNReal :=
  ∑' keyResult,
    Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
      expectedSimulatedQueryCount romImpl
        (Rom.IsRelevantHashQuery fun input =>
          keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
        (cappedSourceUnloggedDetailedGameAfterKeygen adversary
          keyResult.1.1 keyResult.1.2) keyResult.2

theorem expectedStructuralQueries_detailed_eq_source
    (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl
        (Rom.IsRelevantHashQuery fun input =>
          keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
        (detailedGameAfterKeygen Concrete.scheme adversary
          keyResult.1.1 keyResult.1.2) keyResult.2 =
      expectedSimulatedQueryCount romImpl
        (Rom.IsRelevantHashQuery fun input =>
          keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
        (cappedSourceUnloggedDetailedGameAfterKeygen adversary
          keyResult.1.1 keyResult.1.2) keyResult.2 := by
  have hprojection := congrArg
    (fun computation => expectedSimulatedQueryCount romImpl
      (Rom.IsRelevantHashQuery fun input =>
        keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
      computation keyResult.2)
    (cappedDetailedGameAfterKeygen_unloggedProjection adversary
      keyResult.1.1 keyResult.1.2)
  rw [expectedSimulatedQueryCount_map] at hprojection
  exact hprojection

theorem winningStructuralCollision_probability_le_expectedPostKeygenStructuralQueries
    (adversary : Adversary) :
    Pr{let execution ← detailedGameWithCache Concrete.scheme adversary}[WinningStructuralCollisionOccurs execution.2 execution.1] ≤
      expectedPostKeygenStructuralQueries adversary /
        ((2 ^ digestBits : Nat) : ENNReal) := by
  apply (winningStructuralCollision_probability_le_expectedMovedQueries
    adversary).trans_eq
  unfold expectedPostKeygenStructuralQueries
  congr 1
  apply tsum_congr
  intro keyResult
  congr 1
  exact expectedStructuralQueries_detailed_eq_source adversary keyResult

end XmssSecurity
end

end

-- XmssSecurity/Proof/UnifiedBadEvent.lean
section

@[expose] public section

/-!
# The unified bad event

`WinningUnifiedBadEventOccurs` is a winning encoding event, a winning chain event whose value was
revealed, a structural collision (`WinningStructuralCollisionOccurs`) or a top guess. Every
consistent winning outcome has one (`winning_outcome_has_unifiedBadEvent`): a chain event splits on
whether its value was revealed, a top event on whether it is a guess.
-/

open OracleComp OracleSpec

namespace XmssSecurity

def WinningEncodingEventOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  WinningGlobalBadEventOccurs cache outcome .encoding

def WinningUnifiedBadEventOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  WinningEncodingEventOccurs cache outcome ∨
    GlobalWinningChainValueRevealed cache outcome ∨
      WinningStructuralCollisionOccurs cache outcome ∨
        WinningTopGuessOccurs cache outcome

theorem winning_outcome_has_unifiedBadEvent
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (hconsistent : ConcreteOutcomeConsistent cache outcome)
    (hwin : outcome.won = true) :
    WinningUnifiedBadEventOccurs cache outcome := by
  obtain ⟨event, hevent⟩ :=
    winning_outcome_has_globalBadEvent cache outcome hconsistent hwin
  cases event with
  | encoding => exact Or.inl hevent
  | chain =>
      by_cases hrevealed : GlobalWinningChainValueRevealed cache outcome
      · exact Or.inr (Or.inl hrevealed)
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hevent, hrevealed⟩)))
  | suffixCollision =>
      exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hevent))))
  | leaf =>
      exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hevent)))))
  | merkle =>
      exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hevent))))))
  | top =>
      by_cases hguess : WinningTopGuessOccurs cache outcome
      · exact Or.inr (Or.inr (Or.inr hguess))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hevent, hguess⟩))))))

end XmssSecurity
end

end

-- XmssSecurity/Proof/LossDecomposition.lean
section

@[expose] public section

/-!
# A winning capped game is a cached selection or a digest bad event

In the capped game with its signing trace, a winning encoding event is a cached-selection collision,
a fresh signing collision or a post-signing fresh forged collision of one trace entry
(`cappedWinning_encoding_event_trace_postSigning_decomposition`). With the encoding trace, every
winning execution is a `WinningCachedSelectionOccurs` or a `WinningDigestBadEventOccurs` (an
encoding event that hits the capped encoding monitor, a revealed chain value, a structural collision
or a top guess) (`capped_winning_implies_cachedSelection_or_digestBad`), which
`CappedExactFirstLane` splits into lanes.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

theorem cappedWinning_encoding_event_trace_postSigning_decomposition
    (adversary : Adversary)
    (execution : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hmem : execution ∈ support (cappedDetailedGameWithSigningTrace adversary))
    (hevent : WinningOutcomeBadEventOccurs execution.2.1 execution.1 .encoding) :
    ∃ entry ∈ execution.2.2,
      entry.CachedSelectionCollision execution.1.secretKey execution.2.1 ∨
        entry.FreshSigningEncodingCollision execution.1.secretKey ∨
          entry.PostSigningFreshForgedEncodingCollision execution.1.secretKey
            execution.1.forgery execution.2.1 := by
  obtain ⟨hlog, hcaches, hcached⟩ :=
    cappedDetailedGameWithSigningTrace_invariants adversary execution hmem
  obtain ⟨entry, hentry, hcachedSelection | hsigning | ⟨hforged, signature, hsignature,
      hsignedFresh⟩⟩ :=
    winning_encoding_event_trace_monitor_decomposition execution.2.1 execution.1
      execution.2.2 hlog hcaches hcached hevent
  · exact ⟨entry, hentry, Or.inl hcachedSelection⟩
  · exact ⟨entry, hentry, Or.inr (Or.inl hsigning)⟩
  · obtain ⟨encoding, hdecode⟩ := hevent.forgery_decode
    exact ⟨entry, hentry, Or.inr (Or.inr
      (entry.postSigningFreshForgedEncodingCollision_of_valid_fresh
        execution.1.secretKey execution.1.forgery execution.2.1
        (cappedDetailedGameWithSigningTrace_preservesOtherValidEncodingInputs
          adversary execution hmem entry hentry)
        (hcaches entry hentry).2 hforged encoding hdecode
        signature hsignature hsignedFresh))⟩

abbrev CappedEncodingTraceExecution :=
  GameOutcome × ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)

def WinningCachedSelectionOccurs
    (execution : CappedEncodingTraceExecution) : Prop :=
  WinningOutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
    ∃ entry ∈ execution.2.1.2,
      entry.CachedSelectionCollision execution.1.secretKey execution.2.1.1

def WinningDigestBadEventOccurs
    (execution : CappedEncodingTraceExecution) : Prop :=
  (WinningOutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
      CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
        execution.2.2 = true) ∨
    GlobalWinningChainValueRevealed execution.2.1.1 execution.1 ∨
      WinningStructuralCollisionOccurs execution.2.1.1 execution.1 ∨
        WinningTopGuessOccurs execution.2.1.1 execution.1

theorem capped_winning_implies_cachedSelection_or_digestBad
    (adversary : Adversary)
    (execution : CappedEncodingTraceExecution)
    (hmem : execution ∈ support
      (cappedDetailedGameWithEncodingTrace adversary))
    (hwin : execution.1.won = true) :
    WinningCachedSelectionOccurs execution ∨
      WinningDigestBadEventOccurs execution := by
  have hcache : (execution.1, execution.2.1.1) ∈ support
      (detailedGameWithCache Concrete.scheme adversary) := by
    rw [← cappedDetailedGameWithEncodingTrace_cache_projection, support_map]
    exact ⟨execution, hmem, rfl⟩
  have hunified := winning_outcome_has_unifiedBadEvent execution.2.1.1
    execution.1 (capped_detailed_execution_consistent adversary _ hcache) hwin
  rcases hunified with hencoding | hchain | hstructural | htop
  · have hencoding' : WinningOutcomeBadEventOccurs execution.2.1.1
        execution.1 .encoding := by
      simpa [WinningEncodingEventOccurs, WinningGlobalBadEventOccurs,
        GlobalOutcomeBadEventOccurs, WinningOutcomeBadEventOccurs] using hencoding
    have hsigning : (execution.1, execution.2.1) ∈ support
        (cappedDetailedGameWithSigningTrace adversary) := by
      rw [← cappedDetailedGameWithEncodingTrace_projection, support_map]
      exact ⟨execution, hmem, rfl⟩
    obtain ⟨entry, hentry, hcachedSelection | hsigningCollision |
        hforgedCollision⟩ :=
      cappedWinning_encoding_event_trace_postSigning_decomposition adversary
        (execution.1, execution.2.1) hsigning hencoding'
    · exact Or.inl ⟨hencoding', entry, hentry, hcachedSelection⟩
    · exact Or.inr (Or.inl ⟨hencoding',
        cappedDetailedGameWithEncodingTrace_freshSigningCollision_monitorHit
          adversary execution hmem hencoding'
            ⟨entry, hentry, hsigningCollision⟩⟩)
    · obtain ⟨encoding, hdecode⟩ := hencoding'.forgery_decode
      exact Or.inr (Or.inl ⟨hencoding',
        cappedDetailedGameWithEncodingTrace_postSigningFreshForgedCollision_monitorHit
          adversary execution hmem hencoding' encoding hdecode
            ⟨entry, hentry, hforgedCollision⟩⟩)
  · exact Or.inr (Or.inr (Or.inl hchain))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hstructural)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr htop)))

end XmssSecurity
end

end

-- XmssSecurity/Proof/SecondLane.lean
section

@[expose] public section

/-!
# The second lane

`WinningSecondLaneBadEventOccurs` is a cached selection or a structural collision in the capped game
with the encoding trace, and `HasSecondLaneBound q adversary` says its probability is at most
`q / 2^digestBits`. `CappedExactFirstLane` splits a win into it and the exact first lane, and
`OwnSecondLane` proves the bound (`hasSecondLaneBound`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

def WinningSecondLaneBadEventOccurs
    (execution : CappedEncodingTraceExecution) : Prop :=
  WinningCachedSelectionOccurs execution ∨
    WinningStructuralCollisionOccurs execution.2.1.1 execution.1

def HasSecondLaneBound
    (q : Nat) (adversary : Adversary) : Prop :=
  Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningSecondLaneBadEventOccurs x] ≤
    q /
      ((2 ^ digestBits : Nat) : ENNReal)

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedExactFirstLane.lean
section

@[expose] public section

/-!
# A win is a first-lane or a second-lane event

`WinningExactFirstLaneBadEventOccurs` is a revealed chain value (`GlobalWinningChainValueRevealed`),
a top guess (`WinningTopGuessOccurs`), or a winning encoding event that is not a cached selection.
Every win of the capped game with the encoding trace is that or a second-lane event
(`capped_winning_implies_exactFirstLane_or_secondLane`), so the forging advantage is at most the sum
of their probabilities (`capped_forgeAdvantage_le_exactFirstLane_add_secondLane`), which `OwnModel`
bounds lane by lane.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

def WinningExactFirstLaneBadEventOccurs
    (execution : CappedEncodingTraceExecution) : Prop :=
  ((WinningOutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
      ¬WinningCachedSelectionOccurs execution) ∨
    GlobalWinningChainValueRevealed execution.2.1.1 execution.1 ∨
    WinningTopGuessOccurs execution.2.1.1 execution.1)

theorem capped_winning_implies_exactFirstLane_or_secondLane
    (adversary : Adversary)
    (execution : CappedEncodingTraceExecution)
    (hmem : execution ∈ support
      (cappedDetailedGameWithEncodingTrace adversary))
    (hwin : execution.1.won = true) :
    WinningExactFirstLaneBadEventOccurs execution ∨
      WinningSecondLaneBadEventOccurs execution := by
  by_cases hcachedSelection : WinningCachedSelectionOccurs execution
  · exact Or.inr (Or.inl hcachedSelection)
  · rcases capped_winning_implies_cachedSelection_or_digestBad
        adversary execution hmem hwin with hcachedSelection' | hdigest
    · exact (hcachedSelection hcachedSelection').elim
    · rcases hdigest with hencoding | hchain | hstructural | htop
      · exact Or.inl (Or.inl ⟨hencoding.1, hcachedSelection⟩)
      · exact Or.inl (Or.inr (Or.inl hchain))
      · exact Or.inr (Or.inr hstructural)
      · exact Or.inl (Or.inr (Or.inr htop))

theorem capped_forgeAdvantage_le_exactFirstLane_add_secondLane
    (adversary : Adversary) :
    forgeAdvantage Concrete.scheme adversary ≤
      Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningExactFirstLaneBadEventOccurs x] +
      Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningSecondLaneBadEventOccurs x] := by
  calc
    forgeAdvantage Concrete.scheme adversary =
        Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[execution.1.won = true] := by
      rw [forgeAdvantage_eq_detailedGameWithCache,
        ← cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map]

    _ ≤ Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[WinningExactFirstLaneBadEventOccurs execution ∨
            WinningSecondLaneBadEventOccurs execution] := by
      apply prEvent_mono_of_support
      intro execution hmem hwin
      exact capped_winning_implies_exactFirstLane_or_secondLane
        adversary execution hmem hwin
    _ ≤ _ := prEvent_or_le _ _ _

end XmssSecurity
end

end

-- XmssSecurity/Proof/Deterministic/Inputs.lean
section

@[expose] public section

/-!
# Hitting the master seed with one input

`DerivationSeedHit` says bytes 32 to 63 of a hash input are the master seed, where every
seed-derived input carries it. A uniform master seed hits a fixed input with probability at most
`2^-256` (`probEvent_derivationSeedHit_le`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- Every seed-derived input puts the complete seed in bytes 32 through 63. -/
def DerivationSeedHit (input : HashInput) (seed : MasterSeed) : Prop :=
  (input.drop 32).take 32 = bytesLE 32 seed

theorem derivationSeedHit_unique {input : HashInput} {left right : MasterSeed}
    (hl : DerivationSeedHit input left) (hr : DerivationSeedHit input right) : left = right :=
  bytesLE_injective 32 (hl.symm.trans hr)

theorem probEvent_derivationSeedHit_le (input : HashInput) :
    Pr{let x ← sampleMasterSeed}[(DerivationSeedHit input) x] ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  by_cases hexists : ∃ seed, DerivationSeedHit input seed
  · obtain ⟨seed, hseed⟩ := hexists
    have hevent : DerivationSeedHit input = fun other => other = seed := by
      funext other
      exact propext ⟨fun h => derivationSeedHit_unique h hseed, fun h => h ▸ hseed⟩
    rw [hevent]
    simp [sampleMasterSeed, MasterSeed, SampleableType.prEvent_uniformSample_eq_singleton]
  · have hempty : DerivationSeedHit input = fun _ => False := by
      funext seed
      exact propext ⟨fun h => hexists ⟨seed, h⟩, False.elim⟩
    simp [hempty]

end XmssSecurity
end

end
