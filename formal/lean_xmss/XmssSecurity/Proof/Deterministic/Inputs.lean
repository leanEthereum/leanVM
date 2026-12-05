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

-- XmssSecurity/Proof/TreeKeygenCache.lean
section

@[expose] public section

/-!
# The precomputed key generation's cache at the tree's nodes

What key generation caches at the tree's Merkle addresses (the address at `MerkleLevel ℓ` takes
nodes below `2^(h - ℓ - 1)`): the input made of the two honest children, and no other.
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem Concrete.precomputedKeygen_cache_has_forestMerkleInput_in_largerCache
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (treeHeight - (level.val + 1))) :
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
    (hnode : node.val < 2 ^ (treeHeight - (level.val + 1)))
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
    (hnode : node.val < 2 ^ (treeHeight - (level.val + 1))) :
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

end XmssSecurity
end

end

-- XmssSecurity/Proof/CappedMerkleOrientation.lean
section

@[expose] public section

/-!
# A Merkle bad event is a fresh collision with key generation's node

`keygenMerkleTargetInput` sends a Merkle input to the honest input key generation cached at its
address, made of the two honest children. After a supported key generation, a Merkle bad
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
  obtain ⟨adversaryCache, hverify⟩ := capped_detailed_execution_verify_mem adversary execution hmem
  rw [hverified] at hverify
  rw [← hparameter] at hdecode ⊢
  exact Concrete.CacheReplay.verify_true_merkle_query_cached_as_in_largerCache execution.1.publicKey
    execution.1.forgery.leafIndex execution.1.forgery.message execution.1.forgery.signature encoding
    level adversaryCache execution.2 execution.2 hverify hdecode le_rfl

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
      2 ^ (treeHeight - (level.val + 1)) := by
  have hsum : (treeHeight - (level.val + 1)) + (level.val + 1) = treeHeight := by
    have := level.isLt
    omega
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (level.val + 1))).2
  calc
    leafIndex.val < 2 ^ treeHeight := leafIndex.isLt
    _ = 2 ^ (treeHeight - (level.val + 1)) * 2 ^ (level.val + 1) := by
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

-- XmssSecurity/Proof/CappedChain/CausalSigningKeygenCoupling.lean
section

@[expose] public section

/-!
# Signing from key generation's cache

Over any cache extending key generation's, an honest signature's chain values and authentication
path make no fresh query and return their replayed values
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
      (leafIndex, encoding chain)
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
      largerCache hle leafIndex chain (encoding chain).val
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
  exact Concrete.evalDist_precomputedSignBoundedAttempts_materialized_eq
    signingAttemptLimit 0 sampled.1 keyResult hkeyResult hstable largerCache hle leafIndex
      message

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
          (outcome.forgery.leafIndex, encoding chain) := by
  obtain ⟨_verified, encoding, hdecode, hzero | hpositive⟩ := horigin
  · obtain ⟨hdigit, hvalue⟩ := hzero
    refine ⟨encoding, hdecode, ?_⟩
    rw [hvalue, keygenChainValueTable]
    simp [hdigit]
  · obtain ⟨previous, output, hprevious, hcached, houtput⟩ := hpositive
    refine ⟨encoding, hdecode, ?_⟩
    rw [keygenChainValueTable, ← hprevious]
    simp only [Wots.walk, zero_add, Concrete.CacheView.keyChainStep_eq_chainStep,
      SecretKey.keyChainStart_eq]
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
          (outcome.forgery.leafIndex, encoding chain) :=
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

`keygenStructuralTargetInput` composes the chain, leaf and Merkle targets: it sends a chain step,
leaf or Merkle input to the honest input key generation cached at its address, and fixes every
other input. `WinningStructuralCollisionOccurs` is a winning game's chain event whose value was not
revealed, or its suffix-collision, leaf or Merkle event.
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
  CappedMerkle.keygenMerkleTargetInput secretKey cache
    (CappedLeaf.keygenLeafTargetInput secretKey cache
      (keygenChainTargetInput secretKey cache input))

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
    CappedMerkle.keygenMerkleTargetInput_chainInput_eq_self]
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
    CappedMerkle.keygenMerkleTargetInput_leafInput_eq_self]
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
    CappedMerkle.keygenMerkleTargetInput_merkleInput]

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

def WinningStructuralCollisionOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  (WinningGlobalBadEventOccurs cache outcome .chain ∧
      ¬GlobalWinningChainValueRevealed cache outcome) ∨
    WinningGlobalBadEventOccurs cache outcome .suffixCollision ∨
    WinningGlobalBadEventOccurs cache outcome .leaf ∨
    WinningGlobalBadEventOccurs cache outcome .merkle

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
  rcases hevent with hchain | hsuffix | hleaf | hmerkle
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
    CappedMerkle.keygenMerkleTargetInput_encodingInput_eq_self]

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
revealed, or a structural collision (`WinningStructuralCollisionOccurs`). Every consistent winning
outcome has one (`winning_outcome_has_unifiedBadEvent`): a chain event splits on whether its value
was revealed.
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
      WinningStructuralCollisionOccurs cache outcome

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
      · exact Or.inr (Or.inr (Or.inl ⟨hevent, hrevealed⟩))
  | suffixCollision =>
      exact Or.inr (Or.inr (Or.inr (Or.inl hevent)))
  | leaf =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hevent))))
  | merkle =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hevent))))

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
encoding event that hits the capped encoding monitor, a revealed chain value or a structural
collision) (`capped_winning_implies_cachedSelection_or_digestBad`), which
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
      WinningStructuralCollisionOccurs execution.2.1.1 execution.1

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
  rcases hunified with hencoding | hchain | hstructural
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
  · exact Or.inr (Or.inr (Or.inr hstructural))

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

`WinningExactFirstLaneBadEventOccurs` is a revealed chain value (`GlobalWinningChainValueRevealed`)
or a winning encoding event that is not a cached selection.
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
    GlobalWinningChainValueRevealed execution.2.1.1 execution.1)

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
    · rcases hdigest with hencoding | hchain | hstructural
      · exact Or.inl (Or.inl ⟨hencoding.1, hcachedSelection⟩)
      · exact Or.inl (Or.inr hchain)
      · exact Or.inr (Or.inr hstructural)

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
