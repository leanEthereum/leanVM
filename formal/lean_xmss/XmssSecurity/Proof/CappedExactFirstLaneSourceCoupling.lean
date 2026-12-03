module

public import XmssSecurity.Proof.CappedGlobalChainHighReplay
public import XmssSecurity.Proof.CappedEncodingGameTrace
public import XmssSecurity.Proof.BoundedFirstLaneCoupling
public import XmssSecurity.Proof.Deterministic.Inputs

-- XmssSecurity/Proof/CappedGlobalChainHighCoverage.lean
section

@[expose] public section

/-!
# The game against the causal simulation, and what a forgery hits

`sourceGlobalTracedProgram` runs the traced game after key generation with presampled trajectories,
and `globalHighMonitoredProgram` runs the adversary and the verifier against the monitored causal
simulation; `SourceGlobalHighMonitoredProgramRelation` relates them (equal results and related
states, or a bad monitored state). Every value the causal simulation reveals is covered by the
signatures it returned (`globalHighMonitoredDetailedExecution_support_returnedCovered`, with
`GlobalReturnedChainValueCovered`). So a winning forgery whose bottom or top chain value is the
hidden honest value at a coordinate no returned signature revealed makes the public trace, followed
by the forgery's probes (`globalForgeryPrimaryProbeTrace`), hit
(`sourceGlobal_origin_implies_right_publicObservedHit`,
`sourceGlobal_topOrigin_implies_right_publicObservedHit`).
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

noncomputable def GlobalWinningOutcomeChainValueHasKeygenOrigin
    (keygenCache finalCache : QueryCache HashSpec) (secretKey : SecretKey)
    (outcome : GameOutcome) : Prop :=
  ∃ chain, WinningOutcomeChainValueHasKeygenOrigin keygenCache finalCache
    secretKey outcome chain

theorem relTriple_programmed_monitoredGlobalUniformQuery
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftCache : QueryCache HashSpec)
    (rightState : GlobalMonitoredCausalState)
    (hstate : GlobalMonitoredFilteredStateRelation left right leftCache
      rightState)
    (n : Nat) :
    RelTriple
      ((fun output : Fin (n + 1) => (output, leftCache)) <$>
        (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))))
      ((monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.2)
          ((globalCausalUniformImpl n).run causalState)).run).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredFilteredStateRelation left right leftResult.2
            rightResult.2) ∨ rightResult.2.bad right.2) := by
  rcases hstate with
    ⟨monitor, hmonitor, hmonitorAgrees, hrevealed, hcausal, hretained⟩
  apply relTriple_monitorGlobalCausalTrace_of_filtered_until_hit left right
    _ _ rightState monitor hmonitor hmonitorAgrees hrevealed
  · rw [simulate_eagerTrace_globalCausalUniformImpl]
    have hmapped : RelTriple
        ((fun output : Fin (n + 1) => (output, leftCache)) <$>
          (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))))
        ((fun output : Fin (n + 1) =>
          ((output, rightState.causal),
            ([] : RevealProbeOracleSimulation.ActionTrace
              GlobalChainValueIndex))) <$>
          (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))))
        (fun leftResult rightResult =>
          leftResult.1 = rightResult.1.1 ∧
            GlobalFilteredCausalStateRelation left right leftResult.2
              rightResult.1.2) := by
      apply relTriple_map
      apply relTriple_post_mono
        (relTriple_refl
          (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))))
      intro leftOutput rightOutput houtput
      subst rightOutput
      exact ⟨rfl, hcausal⟩
    apply relTriple_post_mono hmapped
    intro leftResult rightResult hresult
    exact Or.inl hresult
  · intro result hresult
    rw [simulate_eagerTrace_globalCausalUniformImpl, support_map] at hresult
    obtain ⟨output, _houtput, rfl⟩ := hresult
    exact ⟨by trivial, ReplaysCausalReveals.nil rightState.causal.revealed⟩
  · intro result hresult
    rw [simulate_eagerTrace_globalCausalUniformImpl, support_map] at hresult
    obtain ⟨output, _houtput, rfl⟩ := hresult
    exact hretained

abbrev GlobalMonitoredTracedState :=
  GlobalMonitoredCausalState × AttackerActionTrace

def GlobalMonitoredTracedStateRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftState : SourceTracedState)
    (rightState : GlobalMonitoredTracedState) : Prop :=
  GlobalMonitoredFilteredStateRelation left right leftState.1 rightState.1 ∧
    leftState.2 = rightState.2

noncomputable def globalHighMonitoredBaseMappedAdversaryImpl
    (right : KeygenViewWithBaseHigh) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT GlobalMonitoredCausalState ProbComp) := fun input =>
  match input with
  | .inl (.inl n) =>
      monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          ((globalCausalUniformImpl n).run causalState)).run
  | .inl (.inr hashInput) =>
      monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          ((globalCausalAttackerHashQueryFromHigh
            (globalChainValueHighTableOfEdges right.2)
              right.1.1.secretKey hashInput).run causalState)).run
  | .inr request =>
      monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          (globalFilteredCausalSigningQuery right.1.1 request
            causalState)).run

noncomputable def globalHighMonitoredMappedAdversaryImpl
    (right : KeygenViewWithBaseHigh) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT GlobalMonitoredTracedState ProbComp) :=
  actionTracedStateImpl (globalHighMonitoredBaseMappedAdversaryImpl right)
    attackerActionFragment

theorem relTriple_globalActionTracedState_until_bad
    (input : (OracleWorld + SigningSpec).Domain)
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftImpl : QueryImpl (OracleWorld + SigningSpec)
      (StateT (QueryCache HashSpec) ProbComp))
    (rightImpl : QueryImpl (OracleWorld + SigningSpec)
      (StateT GlobalMonitoredCausalState ProbComp))
    (leftState : SourceTracedState)
    (rightState : GlobalMonitoredTracedState)
    (htrace : leftState.2 = rightState.2)
    (hcouple : RelTriple
      ((leftImpl input).run leftState.1)
      ((rightImpl input).run rightState.1)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredFilteredStateRelation left right leftResult.2
            rightResult.2) ∨ rightResult.2.bad right.2)) :
    RelTriple
      ((actionTracedStateImpl leftImpl attackerActionFragment input).run
        leftState)
      ((actionTracedStateImpl rightImpl attackerActionFragment input).run
        rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredTracedStateRelation left right leftResult.2
            rightResult.2) ∨ rightResult.2.1.bad right.2) := by
  let wrapLeft := fun result : (OracleWorld + SigningSpec).Range input ×
      QueryCache HashSpec => (result.1,
    (result.2, leftState.2 ++ attackerActionFragment input result.1))
  let wrapRight := fun result : (OracleWorld + SigningSpec).Range input ×
      GlobalMonitoredCausalState => (result.1,
    (result.2, rightState.2 ++ attackerActionFragment input result.1))
  let post := fun leftResult : (OracleWorld + SigningSpec).Range input ×
      SourceTracedState => fun rightResult :
      (OracleWorld + SigningSpec).Range input × GlobalMonitoredTracedState =>
    (leftResult.1 = rightResult.1 ∧
      GlobalMonitoredTracedStateRelation left right leftResult.2
        rightResult.2) ∨ rightResult.2.1.bad right.2
  have hprepared : RelTriple
      ((leftImpl input).run leftState.1)
      ((rightImpl input).run rightState.1)
      (fun leftResult rightResult =>
        post (wrapLeft leftResult) (wrapRight rightResult)) := by
    apply relTriple_post_mono hcouple
    intro leftResult rightResult hresult
    rcases hresult with hgood | hbad
    · refine Or.inl ⟨hgood.1, hgood.2, ?_⟩
      change leftState.2 ++ attackerActionFragment input leftResult.1 =
        rightState.2 ++ attackerActionFragment input rightResult.1
      rw [htrace, hgood.1]
    · exact Or.inr hbad
  unfold actionTracedStateImpl
  simpa [wrapLeft, wrapRight, post, map_eq_bind_pure_comp] using
    (relTriple_map (R := post) (f := wrapLeft) (g := wrapRight) hprepared)

theorem relTriple_programmed_globalHighMonitored_action
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceTracedState)
    (rightState : GlobalMonitoredTracedState)
    (hstate : GlobalMonitoredTracedStateRelation left right.1 leftState
      rightState)
    (input : (OracleWorld + SigningSpec).Domain) :
    RelTriple
      ((sourceDirectTracedMappedAdversaryImpl left.publicKey
        (Concrete.materializePrecomputation left.cache left.secretKey)
          input).run leftState)
      ((globalHighMonitoredMappedAdversaryImpl right input).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredTracedStateRelation left right.1 leftResult.2
            rightResult.2) ∨ rightResult.2.1.bad right.1.2) := by
  have liftBase := relTriple_globalActionTracedState_until_bad input left
    right.1 (sourceDirectMappedAdversaryImpl left.publicKey
      (Concrete.materializePrecomputation left.cache left.secretKey))
      (globalHighMonitoredBaseMappedAdversaryImpl right) leftState rightState
        hstate.2
  rcases input with (worldInput | request)
  · rcases worldInput with n | hashInput
    · apply liftBase
      simpa [sourceDirectMappedAdversaryImpl,
        unloggedMappedAdversaryImpl_apply_inl,
        globalHighMonitoredBaseMappedAdversaryImpl, romImpl, unifFwdImpl,
        OracleComp.liftM_run_StateT] using
        (relTriple_programmed_monitoredGlobalUniformQuery left right.1
          leftState.1 rightState.1 hstate.1 n)
    · apply liftBase
      simpa [sourceDirectMappedAdversaryImpl,
        unloggedMappedAdversaryImpl_apply_inl,
        globalHighMonitoredBaseMappedAdversaryImpl, romImpl] using
        (relTriple_programmed_monitoredGlobalAttackerHashQuery_until_hit left
          right hrel hleftSupport hrightSupport leftState.1 rightState.1
            hstate.1 hashInput)
  · apply liftBase
    simpa [sourceDirectMappedAdversaryImpl,
      unloggedMappedAdversaryImpl_apply_inr,
      globalHighMonitoredBaseMappedAdversaryImpl] using
      (relTriple_programmed_monitoredGlobalSigningQuery left right hrel
        hleftSupport hrightSupport leftState.1 rightState.1 hstate.1 request)

noncomputable def globalHighMonitoredVerifierImpl
    (right : KeygenViewWithBaseHigh) :
    QueryImpl OracleWorld (StateT GlobalMonitoredTracedState ProbComp) :=
  fun input => StateT.mk fun state =>
    (fun result => (result.1, (result.2, state.2))) <$>
      ((globalHighMonitoredBaseMappedAdversaryImpl right (.inl input)).run
        state.1)

theorem relTriple_keepGlobalAttackerTrace_until_bad {α : Type _}
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftTrace rightTrace : AttackerActionTrace)
    (htrace : leftTrace = rightTrace)
    (leftComputation : ProbComp (α × QueryCache HashSpec))
    (rightComputation : ProbComp (α × GlobalMonitoredCausalState))
    (hcouple : RelTriple leftComputation rightComputation
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredFilteredStateRelation left right leftResult.2
            rightResult.2) ∨ rightResult.2.bad right.2)) :
    RelTriple
      ((fun result => (result.1, (result.2, leftTrace))) <$> leftComputation)
      ((fun result => (result.1, (result.2, rightTrace))) <$> rightComputation)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredTracedStateRelation left right leftResult.2
            rightResult.2) ∨ rightResult.2.1.bad right.2) := by
  let wrapLeft := fun result : α × QueryCache HashSpec =>
    (result.1, (result.2, leftTrace))
  let wrapRight := fun result : α × GlobalMonitoredCausalState =>
    (result.1, (result.2, rightTrace))
  let post := fun leftResult : α × SourceTracedState =>
    fun rightResult : α × GlobalMonitoredTracedState =>
      (leftResult.1 = rightResult.1 ∧
        GlobalMonitoredTracedStateRelation left right leftResult.2
          rightResult.2) ∨ rightResult.2.1.bad right.2
  have hprepared : RelTriple leftComputation rightComputation
      (fun leftResult rightResult =>
        post (wrapLeft leftResult) (wrapRight rightResult)) := by
    apply relTriple_post_mono hcouple
    intro leftResult rightResult hresult
    rcases hresult with hgood | hbad
    · exact Or.inl ⟨hgood.1, hgood.2, htrace⟩
    · exact Or.inr hbad
  simpa [wrapLeft, wrapRight, post] using
    (relTriple_map (R := post) (f := wrapLeft) (g := wrapRight) hprepared)

theorem relTriple_programmed_globalHighMonitored_verifier_query
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceTracedState)
    (rightState : GlobalMonitoredTracedState)
    (hstate : GlobalMonitoredTracedStateRelation left right.1 leftState
      rightState)
    (input : OracleWorld.Domain) :
    RelTriple
      ((sourceDirectTracedVerifierImpl input).run leftState)
      ((globalHighMonitoredVerifierImpl right input).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredTracedStateRelation left right.1 leftResult.2
            rightResult.2) ∨ rightResult.2.1.bad right.1.2) := by
  rw [sourceDirectTracedVerifierImpl_query_run_eq]
  unfold globalHighMonitoredVerifierImpl
  rw [StateT.run_mk]
  apply relTriple_keepGlobalAttackerTrace_until_bad left right.1 leftState.2
    rightState.2 hstate.2
  rcases input with n | hashInput
  · simpa [sourceDirectTracedVerifierImpl,
      globalHighMonitoredVerifierImpl,
      globalHighMonitoredBaseMappedAdversaryImpl, romImpl, unifFwdImpl,
      OracleComp.liftM_run_StateT] using
      (relTriple_programmed_monitoredGlobalUniformQuery left right.1
        leftState.1 rightState.1 hstate.1 n)
  · simpa [sourceDirectTracedVerifierImpl,
      globalHighMonitoredVerifierImpl,
      globalHighMonitoredBaseMappedAdversaryImpl, romImpl] using
      (relTriple_programmed_monitoredGlobalAttackerHashQuery_until_hit left
        right hrel hleftSupport hrightSupport leftState.1 rightState.1 hstate.1
          hashInput)

theorem globalMonitoredTracedStateRelation_initial
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen) :
    GlobalMonitoredTracedStateRelation left right.1 (left.cache, [])
      (⟨globalFilteredCausalKeygenState right.1.1, []⟩, []) := by
  refine ⟨globalMonitoredFilteredStateRelation_initial left right.1 left.cache
    (globalFilteredCausalKeygenState right.1.1) ?_ ?_ ?_, rfl⟩
  · exact programmedGlobal_filteredKeygen_stateRelation left right hrel
      hleftSupport hrightSupport
  · exact globalFilteredCausalKeygenState_merkleRetained right.1.1
  · intro index
    simp [globalFilteredCausalKeygenState]

noncomputable def sourceGlobalTracedDetailedExecution
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView) :
    ProbComp ((Forgery × Bool) × SourceTracedState) := do
  let handled ← (simulateQ
    (sourceDirectTracedMappedAdversaryImpl keyView.publicKey
      (Concrete.materializePrecomputation keyView.cache keyView.secretKey))
      (adversary.main keyView.publicKey)).run (keyView.cache, [])
  let verified ← (simulateQ sourceDirectTracedVerifierImpl
    (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
      handled.1.message handled.1.signature)).run handled.2
  pure ((handled.1, verified.1), verified.2)

noncomputable def globalHighMonitoredDetailedExecution
    (adversary : Adversary)
    (right : KeygenViewWithBaseHigh) :
    ProbComp ((Forgery × Bool) × GlobalMonitoredTracedState) := do
  let initial : GlobalMonitoredTracedState :=
    (⟨globalFilteredCausalKeygenState right.1.1, []⟩, [])
  let handled ← (simulateQ (globalHighMonitoredMappedAdversaryImpl right)
    (adversary.main right.1.1.publicKey)).run initial
  let verified ← (simulateQ (globalHighMonitoredVerifierImpl right)
    (Concrete.scheme.verify right.1.1.publicKey handled.1.leafIndex
      handled.1.message handled.1.signature)).run handled.2
  pure ((handled.1, verified.1), verified.2)

def sourceGlobalExecutionResult
    (keyView : ProgrammedGlobalChainKeygenView)
    (execution : (Forgery × Bool) × SourceTracedState) :
    (GameOutcome × QueryCache HashSpec) × AttackerActionTrace :=
  ((actionTraceOutcome keyView.publicKey
    (Concrete.materializePrecomputation keyView.cache keyView.secretKey)
    (execution.1, execution.2.2), execution.2.1), execution.2.2)

abbrev SourceGlobalTracedProgramResult :=
  ProgrammedGlobalChainKeygenView ×
    ((Forgery × Bool) × SourceTracedState)

abbrev GlobalHighMonitoredProgramResult :=
  KeygenViewWithBaseHigh × ((Forgery × Bool) × GlobalMonitoredTracedState)

noncomputable def sourceGlobalTracedProgram
    (adversary : Adversary) :
    ProbComp SourceGlobalTracedProgramResult := do
  let keyView ← trajectoryProgrammedGlobalChainKeygen
  let execution ← sourceGlobalTracedDetailedExecution adversary keyView
  pure (keyView, execution)

def sourceGlobalProgramResult
    (result : SourceGlobalTracedProgramResult) :
    GlobalChainActionTracedResult :=
  let execution := sourceGlobalExecutionResult result.1 result.2
  ((result.1, execution.1), execution.2)

noncomputable def globalHighMonitoredProgram
    (adversary : Adversary) :
    ProbComp GlobalHighMonitoredProgramResult := do
  let right ← coupledGlobalChainKeygenWithBaseHighFull
  let execution ← globalHighMonitoredDetailedExecution adversary right
  pure (right, execution)

def SourceGlobalHighMonitoredProgramRelation
    (left : SourceGlobalTracedProgramResult)
    (right : GlobalHighMonitoredProgramResult) : Prop :=
  ProgrammedGlobalChainKeygenBaseHighStableRelation left.1 right.1 ∧
    ((left.2.1 = right.2.1 ∧
      GlobalMonitoredTracedStateRelation left.1 right.1.1 left.2.2
        right.2.2) ∨ right.2.2.1.bad right.1.1.2)

def GlobalCausalRevealsCovered
    (covered : Set GlobalChainValueIndex)
    (state : GlobalCausalHashState) : Prop :=
  ∀ index value, state.revealed index = some value → index ∈ covered

def GlobalCausalTraceRevealsCovered
    (covered : Set GlobalChainValueIndex)
    (trace : RevealProbeOracleSimulation.ActionTrace
      GlobalChainValueIndex) : Prop :=
  ∀ index value,
    RevealProbeOracleSimulation.ObservedAction.reveal index value ∈ trace →
      index ∈ covered

def GlobalCausalResultCovered {α : Type _}
    (covered : Set GlobalChainValueIndex)
    (result : (α × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace
        GlobalChainValueIndex) : Prop :=
  GlobalCausalRevealsCovered covered result.1.2 ∧
    GlobalCausalTraceRevealsCovered covered result.2

def GlobalChainValueIndicesForwardClosed
    (covered : Set GlobalChainValueIndex) : Prop :=
  ∀ chain leafIndex earlier later,
    (chain, leafIndex, earlier) ∈ covered → earlier ≤ later →
      (chain, leafIndex, later) ∈ covered

theorem GlobalCausalTraceRevealsCovered.append
    {covered : Set GlobalChainValueIndex}
    {left right : RevealProbeOracleSimulation.ActionTrace
      GlobalChainValueIndex}
    (hleft : GlobalCausalTraceRevealsCovered covered left)
    (hright : GlobalCausalTraceRevealsCovered covered right) :
    GlobalCausalTraceRevealsCovered covered (left ++ right) := by
  intro index value hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hleft index value hmem
  · exact hright index value hmem

theorem GlobalCausalRevealsCovered.setCache
    {covered : Set GlobalChainValueIndex} {state : GlobalCausalHashState}
    (hcovered : GlobalCausalRevealsCovered covered state)
    (cache : QueryCache HashSpec) :
    GlobalCausalRevealsCovered covered { state with cache := cache } :=
  hcovered

theorem GlobalCausalRevealsCovered.recordedState
    {covered : Set GlobalChainValueIndex} {state : GlobalCausalHashState}
    (hcovered : GlobalCausalRevealsCovered covered state)
    (secretKey : SecretKey) (input : HashInput) :
    GlobalCausalRevealsCovered covered
      (globalCausalRecordedState secretKey input state) := by
  intro index value hrevealed
  apply hcovered index value
  simpa only [globalCausalRecordedState_revealed] using hrevealed

theorem GlobalCausalRevealsCovered.recordReveal
    {covered : Set GlobalChainValueIndex} {state : GlobalCausalHashState}
    (hcovered : GlobalCausalRevealsCovered covered state)
    (index : GlobalChainValueIndex) (value : Digest)
    (hindex : index ∈ covered) :
    GlobalCausalRevealsCovered covered (state.recordReveal index value) := by
  intro candidate candidateValue hrevealed
  by_cases heq : candidate = index
  · simpa [heq] using hindex
  · apply hcovered candidate candidateValue
    simpa [GlobalCausalHashState.recordReveal,
      Function.update_of_ne heq] using hrevealed

theorem GlobalCausalRevealsCovered.revealResultState
    {covered : Set GlobalChainValueIndex} {state : GlobalCausalHashState}
    (hcovered : GlobalCausalRevealsCovered covered state)
    (secretKey : SecretKey) (input : HashInput)
    (index : GlobalChainValueIndex) (value : Digest) (output : HashOutput)
    (hindex : index ∈ covered) :
    GlobalCausalRevealsCovered covered
      (globalFilteredCausalRevealResultState secretKey input state index value
        output) := by
  intro candidate candidateValue hrevealed
  by_cases heq : candidate = index
  · subst candidate
    exact hindex
  · apply hcovered candidate candidateValue
    simpa [globalFilteredCausalRevealResultState,
      Function.update_of_ne heq] using hrevealed

noncomputable def GlobalReturnedChainValueCovered
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) : Set GlobalChainValueIndex :=
  {index | index.2 ∈ ReturnedChainValueCovered cache secretKey log index.1}

theorem globalReturnedChainValueCovered_forwardClosed
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) :
    GlobalChainValueIndicesForwardClosed
      (GlobalReturnedChainValueCovered cache secretKey log) := by
  intro chain leafIndex earlier later hmem hle
  exact returnedChainValueCovered_forwardClosed cache secretKey log chain
    leafIndex earlier later hmem hle

theorem globalReturnedChainValueCovered_contains_returned
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (request : SignRequest)
    (signature : Signature) (encoding : Encoding)
    (hreturned : SigningTranscript.Returned log request signature)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache secretKey.parameter request.leafIndex
        (request.message, signature.randomness)) = some encoding)
    (chain : ChainIndex) :
    (chain, .inl request.leafIndex, encoding chain) ∈
      GlobalReturnedChainValueCovered cache secretKey log :=
  returnedChainValueCovered_contains_returned cache secretKey log chain
    request signature encoding hreturned hdecode

theorem globalReturnedChainValueCovered_contains_returnedTop
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (request : SignRequest)
    (signature : Signature) (randomness : Randomness) (topEncoding : Encoding)
    (hreturned : SigningTranscript.Returned log request signature)
    (htop : secretKey.topSigned (topKeyOf request.leafIndex) = some (randomness, topEncoding))
    (chain : ChainIndex) :
    (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈
      GlobalReturnedChainValueCovered cache secretKey log :=
  returnedChainValueCovered_contains_returnedTop cache secretKey log chain
    request signature randomness topEncoding hreturned htop

theorem globalReturnedChainValueCovered_of_comparableCaches
    (parameter : PublicParameter)
    (leftCache rightCache : QueryCache HashSpec)
    (leftSecret rightSecret : SecretKey)
    (leftLog rightLog : QueryLog SigningSpec)
    (hleftParameter : leftSecret.parameter = parameter)
    (hrightParameter : rightSecret.parameter = parameter)
    (hlogs : rightLog = leftLog)
    (htopSigned : leftSecret.topSigned = rightSecret.topSigned)
    (hcaches : HashCachesAgreeOn
      (GlobalSigningComparableHashInput parameter) leftCache rightCache)
    (index : GlobalChainValueIndex)
    (hindex : index ∈
      GlobalReturnedChainValueCovered rightCache rightSecret rightLog) :
    index ∈ GlobalReturnedChainValueCovered leftCache leftSecret
      leftLog := by
  change index.2 ∈ ReturnedChainValueCovered rightCache rightSecret
    rightLog index.1 at hindex
  change index.2 ∈ ReturnedChainValueCovered leftCache leftSecret
    leftLog index.1
  rw [returnedChainValueCovered_iff] at hindex ⊢
  rcases hindex with ⟨request, signature, encoding, hreturned, hdecode, hleafIndex,
    hdigit⟩ | ⟨request, signature, randomness, topEncoding, hreturned, htop, hkey, hdigit⟩
  · have hhash :
        Concrete.CacheView.encodingHash leftCache leftSecret.parameter
            request.leafIndex (request.message, signature.randomness) =
          Concrete.CacheView.encodingHash rightCache rightSecret.parameter
            request.leafIndex (request.message, signature.randomness) := by
      rw [hleftParameter, hrightParameter]
      unfold Concrete.CacheView.encodingHash Concrete.CacheView.digestAt
      rw [hcaches _ ⟨request.leafIndex, request.message, signature.randomness,
        rfl⟩]
    refine Or.inl ⟨request, signature, encoding, ?_, ?_, hleafIndex, hdigit⟩
    · simpa [hlogs] using hreturned
    · rw [hhash]
      exact hdecode
  · refine Or.inr ⟨request, signature, randomness, topEncoding, ?_, ?_, hkey, hdigit⟩
    · simpa [hlogs] using hreturned
    · rw [htopSigned]
      exact htop

theorem globalFilteredCausalLeafHashPlan_ne_reveal
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex) :
    globalFilteredCausalLeafHashPlan secretKey input state ≠ .reveal index := by
  unfold globalFilteredCausalLeafHashPlan
  split <;> try { intro h; cases h }
  split <;> try { intro h; cases h }
  split <;> try { intro h; cases h }
  split <;> intro h <;> cases h

theorem globalFilteredCausalUncachedHashPlan_reveal_has_predecessor
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (probe : Option (GlobalChainValueIndex × Digest))
    (index : GlobalChainValueIndex)
    (hplan : globalFilteredCausalUncachedAttackerHashPlan secretKey input state
      probe = .reveal index) :
    ∃ predecessor value,
      state.revealed predecessor = some value ∧
      predecessor.1 = index.1 ∧
      predecessor.2.1 = index.2.1 ∧
      predecessor.2.2.val + 1 = index.2.2.val := by
  cases probe with
  | none =>
      exact (globalFilteredCausalLeafHashPlan_ne_reveal secretKey input state
        index hplan).elim
  | some probe =>
      obtain ⟨predecessor, target⟩ := probe
      cases hrevealed : state.revealed predecessor with
      | none =>
          simp only [globalFilteredCausalUncachedAttackerHashPlan,
            hrevealed] at hplan
          split at hplan <;> cases hplan
      | some value =>
          by_cases htarget : value = target
          · subst target
            by_cases hnext : predecessor.2.2.val + 1 < chainLength
            · simp only [globalFilteredCausalUncachedAttackerHashPlan,
                hrevealed, dite_eq_left hnext] at hplan
              have hindex :
                  (predecessor.1, predecessor.2.1,
                    ⟨predecessor.2.2.val + 1, hnext⟩) = index :=
                GlobalFilteredCausalHashPlan.reveal.inj hplan
              subst index
              exact ⟨predecessor, value, hrevealed, rfl, rfl, rfl⟩
            · simp only [globalFilteredCausalUncachedAttackerHashPlan,
                hrevealed, dite_eq_right hnext] at hplan
              cases hplan
          · simp only [globalFilteredCausalUncachedAttackerHashPlan,
              hrevealed, ite_eq_right htarget] at hplan
            cases hplan

theorem globalFilteredCausalAttackerHashPlan_reveal_has_predecessor
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .reveal index) :
    ∃ predecessor value,
      state.revealed predecessor = some value ∧
      predecessor.1 = index.1 ∧
      predecessor.2.1 = index.2.1 ∧
      predecessor.2.2.val + 1 = index.2.2.val := by
  unfold globalFilteredCausalAttackerHashPlan at hplan
  cases hcache : state.cache input with
  | some output => simp only [hcache] at hplan; cases hplan
  | none =>
      simp only [hcache] at hplan
      exact globalFilteredCausalUncachedHashPlan_reveal_has_predecessor
        secretKey input state
          (globalChainInputProbe? secretKey.parameter input) index hplan

theorem globalFilteredCausalAttackerHashPlan_reveal_mem_of_covered
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (covered : Set GlobalChainValueIndex)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .reveal index)
    (hcovered : GlobalCausalRevealsCovered covered state)
    (hforward : GlobalChainValueIndicesForwardClosed covered) :
    index ∈ covered := by
  obtain ⟨predecessor, value, hrevealed, hchain, hleafIndex, hnext⟩ :=
    globalFilteredCausalAttackerHashPlan_reveal_has_predecessor secretKey input
      state index hplan
  apply hforward index.1 index.2.1 predecessor.2.2 index.2.2
  · rw [← hchain, ← hleafIndex]
    exact hcovered predecessor value hrevealed
  · change predecessor.2.2.val ≤ index.2.2.val
    omega

theorem simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_covered
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (covered : Set GlobalChainValueIndex)
    (hcovered : GlobalCausalRevealsCovered covered state)
    (hforward : GlobalChainValueIndicesForwardClosed covered)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    GlobalCausalResultCovered covered result := by
  generalize hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
    plan
  cases plan with
  | cached output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨hcovered.recordedState secretKey input,
        by simp [GlobalCausalTraceRevealsCovered]⟩
  | redirect output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨hcovered.recordedState secretKey input |>.setCache _,
        by simp [GlobalCausalTraceRevealsCovered]⟩
  | fresh =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
        simulate_eagerTrace_globalCausalHashQuery, support_map] at hresult
      obtain ⟨sample, _hsample, rfl⟩ := hresult
      exact ⟨hcovered.recordedState secretKey input |>.setCache _,
        by simp [GlobalCausalTraceRevealsCovered]⟩
  | reveal index =>
      have hindex :=
        globalFilteredCausalAttackerHashPlan_reveal_mem_of_covered secretKey
          input state index covered hplan hcovered hforward
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
        simulate_eagerTrace_globalCausalRevealHashQueryFromHigh] at hresult
      simp only [support_pure, Set.mem_singleton_iff] at hresult
      subst result
      constructor
      · exact hcovered.revealResultState secretKey input index (table index)
          _ hindex
      · intro candidate value hmem
        simp only [List.mem_singleton,
          RevealProbeOracleSimulation.ObservedAction.reveal.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact hindex
  | probeThenFresh index target =>
      rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
        table high secretKey input state index target hplan, support_map]
        at hresult
      obtain ⟨sample, _hsample, rfl⟩ := hresult
      exact ⟨hcovered.recordedState secretKey input |>.setCache _,
        by simp [GlobalCausalTraceRevealsCovered]⟩

theorem globalSignatureRevealResult_covered
    (table : GlobalChainValueIndex → Digest)
    (key : ChainKey) (encoding : ChainIndex → Digit)
    (chains : List ChainIndex) (signature : Signature)
    (state : GlobalCausalHashState)
    (covered : Set GlobalChainValueIndex)
    (hcovered : GlobalCausalRevealsCovered covered state)
    (hindices : ∀ chain ∈ chains, (chain, key, encoding chain) ∈ covered) :
    GlobalCausalRevealsCovered covered
        (globalSignatureRevealResult table key encoding chains signature state).2 ∧
      GlobalCausalTraceRevealsCovered covered
        (globalSignatureRevealTrace table key encoding chains) := by
  induction chains generalizing signature state with
  | nil => exact ⟨hcovered, by simp [globalSignatureRevealTrace, GlobalCausalTraceRevealsCovered]⟩
  | cons chain chains ih =>
      let index : GlobalChainValueIndex := (chain, key, encoding chain)
      have hindex : index ∈ covered := hindices chain (by simp)
      rw [globalSignatureRevealResult, globalSignatureRevealTrace]
      have htail := ih
        (replaceSignatureChainValue key signature chain (table index))
        (state.recordReveal index (table index))
        (hcovered.recordReveal index (table index) hindex)
        (fun candidate hcandidate => hindices candidate (List.mem_cons_of_mem chain hcandidate))
      refine ⟨htail.1, fun candidate value hmem => ?_⟩
      rcases List.mem_cons.1 hmem with hhead | htailMem
      · cases hhead
        exact hindex
      · exact htail.2 candidate value htailMem

theorem globalSignatureFullRevealResult_covered
    (table : GlobalChainValueIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState)
    (covered : Set GlobalChainValueIndex)
    (hcovered : GlobalCausalRevealsCovered covered state)
    (hindices : ∀ randomness topEncoding,
      topSigned (topKeyOf request.leafIndex) = some (randomness, topEncoding) →
      (∀ chain, (chain, .inl request.leafIndex, encoding chain) ∈ covered) ∧
      ∀ chain, (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered) :
    GlobalCausalRevealsCovered covered
        (globalSignatureFullRevealResult table topSigned request encoding signature
          state).2 ∧
      GlobalCausalTraceRevealsCovered covered
        (globalSignatureFullRevealTrace table topSigned request encoding) := by
  unfold globalSignatureFullRevealResult globalSignatureFullRevealTrace
  cases htop : topSigned (topKeyOf request.leafIndex) with
  | none => exact ⟨hcovered, by simp [GlobalCausalTraceRevealsCovered]⟩
  | some signed =>
      obtain ⟨randomness, topEncoding⟩ := signed
      obtain ⟨hbottom, htopIndices⟩ := hindices randomness topEncoding htop
      have hfirst := globalSignatureRevealResult_covered table (.inl request.leafIndex) encoding
        allChains signature state covered hcovered (fun chain _ => hbottom chain)
      have hsecond := globalSignatureRevealResult_covered table (.inr (topKeyOf request.leafIndex))
        topEncoding allChains
        (globalSignatureRevealResult table (.inl request.leafIndex) encoding allChains signature
          state).1 _ covered hfirst.1 (fun chain _ => htopIndices chain)
      exact ⟨hsecond.1, hfirst.2.append hsecond.2⟩

theorem simulate_eagerTrace_globalFilteredCausalSigningAttempt_support_covered_of_final
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState)
    (covered : Set GlobalChainValueIndex)
    (finalCache : QueryCache HashSpec)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hcovered : GlobalCausalRevealsCovered covered state)
    (hcacheLe : result.1.2.cache ≤ finalCache)
    (hdirect : ∀ returnedSignature encoding chain,
      result.1.1 = some returnedSignature →
      Concrete.topSignedAt keyView.secretKey request.leafIndex = true →
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache
          keyView.secretKey.parameter request.leafIndex
          (request.message, returnedSignature.randomness)) = some encoding →
      (chain, .inl request.leafIndex, encoding chain) ∈ covered)
    (htopDirect : ∀ returnedSignature topRandomness topEncoding chain,
      result.1.1 = some returnedSignature →
      keyView.secretKey.topSigned (topKeyOf request.leafIndex) =
        some (topRandomness, topEncoding) →
      (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningAttempt keyView request randomness state)).run)) :
    GlobalCausalResultCovered covered result := by
  unfold globalFilteredCausalSigningAttempt at hresult
  rw [simulateQ_bind, WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp,
    mem_support_bind_iff] at hresult
  obtain ⟨encodedTrace, hencodedTrace, hresult⟩ := hresult
  rw [support_map] at hencodedTrace
  obtain ⟨encoded, hencoded, rfl⟩ := hencodedTrace
  simp only [List.nil_append] at hresult
  cases hdecode : TargetSum.decodeDigest encoded.1 with
  | none =>
      simp only [hdecode, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      exact ⟨hcovered.setCache encoded.2,
        by simp [GlobalCausalTraceRevealsCovered]⟩
  | some encoding =>
      rw [hdecode, simulateQ_bind, WriterT.run_bind',
        simulate_eagerTrace_revealGlobalSignature] at hresult
      simp only [pure_bind, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      let initialSignature := Concrete.CacheReplay.signWithEncoding
        keyView.cache keyView.secretKey request.leafIndex randomness encoding
      let encodedState : GlobalCausalHashState := { state with cache := encoded.2 }
      let returned := globalSignatureFullRevealResult table keyView.secretKey.topSigned request
        encoding initialSignature encodedState
      have hstable : Concrete.CacheView.encodingHash finalCache
          keyView.secretKey.parameter request.leafIndex
          (request.message, randomness) = encoded.1 := by
        apply Concrete.CacheReplay.encodingHash_eq_of_run_support_of_cache_le
          keyView.secretKey.parameter state.cache encoded.2 finalCache
            request.leafIndex request.message randomness encoded.1 hencoded
        simpa [Prod.map, returned, encodedState,
          globalSignatureFullRevealResult_cache]
          using hcacheLe
      have hindices : ∀ topRandomness topEncoding,
          keyView.secretKey.topSigned (topKeyOf request.leafIndex) =
            some (topRandomness, topEncoding) →
          (∀ chain, (chain, .inl request.leafIndex, encoding chain) ∈ covered) ∧
          ∀ chain, (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered := by
        intro topRandomness topEncoding htop
        refine ⟨fun chain => ?_, fun chain => htopDirect returned.1 topRandomness topEncoding
          chain rfl htop⟩
        apply hdirect returned.1 encoding chain
        · rfl
        · simp [Concrete.topSignedAt, htop]
        · simpa [returned, initialSignature,
            Concrete.CacheReplay.signWithEncoding,
            globalSignatureFullRevealResult_randomness, hstable] using hdecode
      simpa [GlobalCausalResultCovered, returned, initialSignature,
        encodedState] using
        (globalSignatureFullRevealResult_covered table keyView.secretKey.topSigned request
          encoding initialSignature encodedState covered (hcovered.setCache encoded.2)
            hindices)

theorem simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_support_covered_of_final
    (attempts trial : Nat) (base : Randomness) (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState)
    (covered : Set GlobalChainValueIndex)
    (finalCache : QueryCache HashSpec)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hcovered : GlobalCausalRevealsCovered covered state)
    (hcacheLe : result.1.2.cache ≤ finalCache)
    (hdirect : ∀ returnedSignature encoding chain,
      result.1.1 = some returnedSignature →
      Concrete.topSignedAt keyView.secretKey request.leafIndex = true →
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache
          keyView.secretKey.parameter request.leafIndex
          (request.message, returnedSignature.randomness)) = some encoding →
      (chain, .inl request.leafIndex, encoding chain) ∈ covered)
    (htopDirect : ∀ returnedSignature topRandomness topEncoding chain,
      result.1.1 = some returnedSignature →
      keyView.secretKey.topSigned (topKeyOf request.leafIndex) =
        some (topRandomness, topEncoding) →
      (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSignBoundedAttempts keyView request base attempts trial
          state)).run)) :
    GlobalCausalResultCovered covered result := by
  induction attempts generalizing trial state result with
  | zero =>
      simp only [globalFilteredCausalSignBoundedAttempts, simulateQ_pure,
        WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨hcovered, by simp [GlobalCausalTraceRevealsCovered]⟩
  | succ attempts ih =>
      rw [simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_succ,
        mem_support_bind_iff] at hresult
      obtain ⟨attemptResult, hattempt, hcontinuation⟩ := hresult
      cases hoption : attemptResult.1.1 with
      | some signature =>
          unfold globalFilteredCausalSignTraceContinuation at hcontinuation
          rw [hoption] at hcontinuation
          simp only [support_pure, Set.mem_singleton_iff] at hcontinuation
          subst result
          exact
            simulate_eagerTrace_globalFilteredCausalSigningAttempt_support_covered_of_final
              table keyView request _ state covered finalCache attemptResult
                hcovered hcacheLe hdirect htopDirect hattempt
      | none =>
          unfold globalFilteredCausalSignTraceContinuation at hcontinuation
          rw [hoption, support_map] at hcontinuation
          obtain ⟨rest, hrest, rfl⟩ := hcontinuation
          have hrestCacheLe : rest.1.2.cache ≤ finalCache := hcacheLe
          have hattemptCacheLe : attemptResult.1.2.cache ≤ finalCache :=
            (simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_stateExtends
              attempts (trial + 1) base table keyView request attemptResult.1.2 rest hrest).1.trans
                hrestCacheLe
          have hattemptCovered :=
            simulate_eagerTrace_globalFilteredCausalSigningAttempt_support_covered_of_final
              table keyView request _ state covered finalCache attemptResult
                hcovered hattemptCacheLe (by
                  intro returnedSignature encoding chain hreturned _htop _hdecode
                  rw [hoption] at hreturned
                  contradiction) (by
                  intro returnedSignature topRandomness topEncoding chain hreturned _htop
                  rw [hoption] at hreturned
                  contradiction) hattempt
          have hrestCovered := ih (trial + 1) attemptResult.1.2 rest hattemptCovered.1
            hrestCacheLe hdirect htopDirect hrest
          exact ⟨hrestCovered.1,
            hattemptCovered.2.append hrestCovered.2⟩

theorem simulate_eagerTrace_globalFilteredCausalSigningQuery_support_covered_of_final
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState)
    (covered : Set GlobalChainValueIndex)
    (finalCache : QueryCache HashSpec)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hcovered : GlobalCausalRevealsCovered covered state)
    (hcacheLe : result.1.2.cache ≤ finalCache)
    (hdirect : ∀ returnedSignature encoding chain,
      result.1.1 = some returnedSignature →
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache
          keyView.secretKey.parameter request.leafIndex
          (request.message, returnedSignature.randomness)) = some encoding →
      (chain, .inl request.leafIndex, encoding chain) ∈ covered)
    (htopDirect : ∀ returnedSignature topRandomness topEncoding chain,
      result.1.1 = some returnedSignature →
      keyView.secretKey.topSigned (topKeyOf request.leafIndex) =
        some (topRandomness, topEncoding) →
      (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningQuery keyView request state)).run)) :
    GlobalCausalResultCovered covered result := by
  obtain ⟨base, attemptResult, hattempt, rfl⟩ :=
    mem_support_globalFilteredCausalSigningQuery hresult
  have hcovered' :=
    simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_support_covered_of_final
      signingAttemptLimit 0 base table keyView request state covered finalCache attemptResult
        hcovered hcacheLe
        (by
          intro returnedSignature encoding chain hreturned htopAt hdecode
          apply hdirect returnedSignature encoding chain _ hdecode
          simp [topSignedResult, htopAt, hreturned])
        (by
          intro returnedSignature topRandomness topEncoding chain hreturned htop
          apply htopDirect returnedSignature topRandomness topEncoding chain _ htop
          simp [topSignedResult, Concrete.topSignedAt, htop, hreturned])
        hattempt
  exact hcovered'

theorem globalFilteredCausalAttackerHashPlan_cache_none_of_noncached
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (plan : GlobalFilteredCausalHashPlan)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state = plan)
    (hnoncached : ∀ output, plan ≠ .cached output) :
    state.cache input = none := by
  unfold globalFilteredCausalAttackerHashPlan at hplan
  cases hcache : state.cache input with
  | none => rfl
  | some output =>
      simp only [hcache] at hplan
      exact (hnoncached output hplan.symm).elim

theorem simulate_eagerTrace_globalCausalHashQuery_support_cache_le
    (table : GlobalChainValueIndex → Digest) (input : HashInput)
    (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalHashQuery input).run state)).run)) :
    state.cache ≤ result.1.2.cache := by
  rw [simulate_eagerTrace_globalCausalHashQuery, support_map] at hresult
  obtain ⟨sample, hsample, rfl⟩ := hresult
  have hsample' : sample ∈ support
      ((uniformSampleImpl.withCaching input).run state.cache) := by
    simpa [randomOracle] using hsample
  exact QueryImpl.withCaching_cache_le uniformSampleImpl input state.cache
    sample hsample'

theorem simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_cache_le
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    state.cache ≤ result.1.2.cache := by
  generalize hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
    plan
  cases plan with
  | cached output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      simpa only [globalCausalRecordedState_cache] using
        (le_rfl : state.cache ≤ state.cache)
  | redirect output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      have habsent := globalFilteredCausalAttackerHashPlan_cache_none_of_noncached
        secretKey input state (.redirect output) hplan (by intro; simp)
      simpa [globalFilteredCausalRedirectResultState,
        globalCausalRecordedState_cache] using
          QueryCache.le_cacheQuery state.cache habsent
  | fresh =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simpa only [globalCausalRecordedState_cache] using
        (simulate_eagerTrace_globalCausalHashQuery_support_cache_le table
          input (globalCausalRecordedState secretKey input state) result hresult)
  | reveal index =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
        simulate_eagerTrace_globalCausalRevealHashQueryFromHigh] at hresult
      simp only [support_pure, Set.mem_singleton_iff] at hresult
      subst result
      have habsent := globalFilteredCausalAttackerHashPlan_cache_none_of_noncached
        secretKey input state (.reveal index) hplan (by intro; simp)
      simpa [globalFilteredCausalRevealResultState] using
        QueryCache.le_cacheQuery state.cache habsent
  | probeThenFresh index target =>
      rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
        table high secretKey input state index target hplan, support_map]
        at hresult
      obtain ⟨sample, hsample, rfl⟩ := hresult
      have hsample' : sample ∈ support
          ((uniformSampleImpl.withCaching input).run state.cache) := by
        simpa [randomOracle] using hsample
      simpa [globalCausalRecordedState_cache,
        GlobalCausalHashState.setCache] using
          (QueryImpl.withCaching_cache_le uniformSampleImpl input state.cache
            sample hsample')

def GlobalMonitoredCausalStateCovered
    (covered : Set GlobalChainValueIndex)
    (state : GlobalMonitoredCausalState) : Prop :=
  GlobalCausalRevealsCovered covered state.causal ∧
    GlobalCausalTraceRevealsCovered covered state.trace

theorem simulate_eagerTrace_globalCausalUniformImpl_support_state_trace
    (table : GlobalChainValueIndex → Digest) (n : Nat)
    (state : GlobalCausalHashState)
    (result : (Fin (n + 1) × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalUniformImpl n).run state)).run)) :
    result.1.2 = state ∧ result.2 = [] := by
  rw [simulate_eagerTrace_globalCausalUniformImpl, support_map] at hresult
  obtain ⟨output, _houtput, rfl⟩ := hresult
  exact ⟨rfl, rfl⟩

theorem monitorGlobalCausalTrace_support_covered {α : Type _}
    (computation : GlobalCausalHashState → ProbComp
      ((α × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))
    (state : GlobalMonitoredCausalState)
    (covered : Set GlobalChainValueIndex)
    (hcovered : GlobalMonitoredCausalStateCovered covered state)
    (result : α × GlobalMonitoredCausalState)
    (hresult : result ∈ support
      ((monitorGlobalCausalTrace computation).run state))
    (hstep : ∀ raw ∈ support (computation state.causal),
      GlobalCausalResultCovered covered raw) :
    GlobalMonitoredCausalStateCovered covered result.2 := by
  rw [monitorGlobalCausalTrace_run, support_map] at hresult
  obtain ⟨raw, hraw, rfl⟩ := hresult
  have hrawCovered := hstep raw hraw
  exact ⟨hrawCovered.1, hcovered.2.append hrawCovered.2⟩

theorem globalHighMonitoredBaseMappedAdversaryImpl_support_cache_le
    (right : KeygenViewWithBaseHigh)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredCausalState)
    (result : (OracleWorld + SigningSpec).Range input ×
      GlobalMonitoredCausalState)
    (hresult : result ∈ support
      ((globalHighMonitoredBaseMappedAdversaryImpl right input).run state)) :
    state.causal.cache ≤ result.2.causal.cache := by
  rcases input with (n | hashInput) | request
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    rw [monitorGlobalCausalTrace_run, support_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := hresult
    have hstate :=
      simulate_eagerTrace_globalCausalUniformImpl_support_state_trace
        right.1.2 n state.causal raw hraw
    simp [globalMonitoredCausalResult, hstate.1]
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    rw [monitorGlobalCausalTrace_run, support_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := hresult
    exact
      simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_cache_le
        right.1.2 (globalChainValueHighTableOfEdges right.2)
          right.1.1.secretKey hashInput state.causal raw hraw
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    rw [monitorGlobalCausalTrace_run, support_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := hresult
    exact
      (simulate_eagerTrace_globalFilteredCausalSigningQuery_stateExtends
        right.1.2 right.1.1 request state.causal raw hraw).1

theorem globalHighMonitoredBaseMappedAdversaryImpl_support_covered_of_final
    (right : KeygenViewWithBaseHigh)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredCausalState)
    (covered : Set GlobalChainValueIndex)
    (finalCache : QueryCache HashSpec)
    (hcovered : GlobalMonitoredCausalStateCovered covered state)
    (hforward : GlobalChainValueIndicesForwardClosed covered)
    (result : (OracleWorld + SigningSpec).Range input ×
      GlobalMonitoredCausalState)
    (hcacheLe : result.2.causal.cache ≤ finalCache)
    (hdirect : ∀ request signature encoding chain,
      AttackerAction.sign request (some signature) ∈
        attackerActionFragment input result.1 →
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache
          right.1.1.secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding →
      (chain, .inl request.leafIndex, encoding chain) ∈ covered)
    (htopDirect : ∀ request signature topRandomness topEncoding chain,
      AttackerAction.sign request (some signature) ∈ attackerActionFragment input result.1 →
      right.1.1.secretKey.topSigned (topKeyOf request.leafIndex) =
        some (topRandomness, topEncoding) →
      (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered)
    (hresult : result ∈ support
      ((globalHighMonitoredBaseMappedAdversaryImpl right input).run state)) :
    GlobalMonitoredCausalStateCovered covered result.2 := by
  rcases input with (n | hashInput) | request
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    apply monitorGlobalCausalTrace_support_covered _ state covered
      hcovered result hresult
    intro raw hraw
    have hstate :=
      simulate_eagerTrace_globalCausalUniformImpl_support_state_trace
        right.1.2 n state.causal raw hraw
    constructor
    · simpa [hstate.1] using hcovered.1
    · simp [hstate.2, GlobalCausalTraceRevealsCovered]
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    apply monitorGlobalCausalTrace_support_covered _ state covered
      hcovered result hresult
    intro raw hraw
    exact
      simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_covered
        right.1.2 (globalChainValueHighTableOfEdges right.2)
          right.1.1.secretKey hashInput state.causal covered hcovered.1 hforward
            raw hraw
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    rw [monitorGlobalCausalTrace_run, support_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := hresult
    have hrawCovered :=
      simulate_eagerTrace_globalFilteredCausalSigningQuery_support_covered_of_final
        right.1.2 right.1.1 request state.causal covered finalCache raw
          hcovered.1 (by
            simpa [globalMonitoredCausalResult] using hcacheLe)
          (by
            intro returnedSignature encoding chain hreturned hdecode
            apply hdirect request returnedSignature encoding chain
            · simp [globalMonitoredCausalResult, attackerActionFragment,
                hreturned]
            · exact hdecode)
          (by
            intro returnedSignature topRandomness topEncoding chain hreturned htop
            apply htopDirect request returnedSignature topRandomness topEncoding chain
            · simp [globalMonitoredCausalResult, attackerActionFragment,
                hreturned]
            · exact htop)
          hraw
    exact ⟨hrawCovered.1, hcovered.2.append hrawCovered.2⟩

theorem globalHighMonitoredMappedAdversaryImpl_support_cache_le
    (right : KeygenViewWithBaseHigh)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredTracedState)
    (result : (OracleWorld + SigningSpec).Range input ×
      GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((globalHighMonitoredMappedAdversaryImpl right input).run state)) :
    state.1.causal.cache ≤ result.2.1.causal.cache := by
  unfold globalHighMonitoredMappedAdversaryImpl actionTracedStateImpl at hresult
  change result ∈ support (do
    let baseResult ←
      (globalHighMonitoredBaseMappedAdversaryImpl right input).run state.1
    pure (baseResult.1,
      (baseResult.2, state.2 ++ attackerActionFragment input baseResult.1)))
      at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨baseResult, hbaseResult, hfinal⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  exact globalHighMonitoredBaseMappedAdversaryImpl_support_cache_le right
    input state.1 baseResult hbaseResult

theorem globalHighMonitoredMappedAdversaryImpl_support_covered_of_final
    (right : KeygenViewWithBaseHigh)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredTracedState)
    (covered : Set GlobalChainValueIndex)
    (finalCache : QueryCache HashSpec)
    (hcovered : GlobalMonitoredCausalStateCovered covered state.1)
    (hforward : GlobalChainValueIndicesForwardClosed covered)
    (result : (OracleWorld + SigningSpec).Range input ×
      GlobalMonitoredTracedState)
    (hcacheLe : result.2.1.causal.cache ≤ finalCache)
    (hdirect : ∀ request signature encoding chain,
      AttackerAction.sign request (some signature) ∈ result.2.2 →
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache
          right.1.1.secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding →
      (chain, .inl request.leafIndex, encoding chain) ∈ covered)
    (htopDirect : ∀ request signature topRandomness topEncoding chain,
      AttackerAction.sign request (some signature) ∈ result.2.2 →
      right.1.1.secretKey.topSigned (topKeyOf request.leafIndex) =
        some (topRandomness, topEncoding) →
      (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered)
    (hresult : result ∈ support
      ((globalHighMonitoredMappedAdversaryImpl right input).run state)) :
    GlobalMonitoredCausalStateCovered covered result.2.1 := by
  unfold globalHighMonitoredMappedAdversaryImpl actionTracedStateImpl at hresult
  change result ∈ support (do
    let baseResult ←
      (globalHighMonitoredBaseMappedAdversaryImpl right input).run state.1
    pure (baseResult.1,
      (baseResult.2, state.2 ++ attackerActionFragment input baseResult.1)))
      at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨baseResult, hbaseResult, hfinal⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  apply globalHighMonitoredBaseMappedAdversaryImpl_support_covered_of_final
    right input state.1 covered finalCache hcovered hforward baseResult hcacheLe
  · intro request signature encoding chain haction hdecode
    apply hdirect request signature encoding chain
    · exact List.mem_append_right state.2 haction
    · exact hdecode
  · intro request signature topRandomness topEncoding chain haction htop
    exact htopDirect request signature topRandomness topEncoding chain
      (List.mem_append_right state.2 haction) htop
  · exact hbaseResult

theorem globalHighMonitoredMappedAdversaryImpl_preserves_cache_extension
    (right : KeygenViewWithBaseHigh)
    (initialCache : QueryCache HashSpec) :
    QueryImpl.PreservesInv (globalHighMonitoredMappedAdversaryImpl right)
      (fun state : GlobalMonitoredTracedState =>
        initialCache ≤ state.1.causal.cache) := by
  intro input state hstate result hresult
  exact hstate.trans
    (globalHighMonitoredMappedAdversaryImpl_support_cache_le right input state
      result hresult)

theorem globalHighMonitoredMappedAdversaryImpl_preserves_trace_extension
    (right : KeygenViewWithBaseHigh)
    (initialTrace : AttackerActionTrace) :
    QueryImpl.PreservesInv (globalHighMonitoredMappedAdversaryImpl right)
      (fun state : GlobalMonitoredTracedState =>
        ∀ action ∈ initialTrace, action ∈ state.2) := by
  intro input state hstate result hresult
  unfold globalHighMonitoredMappedAdversaryImpl actionTracedStateImpl at hresult
  change result ∈ support (do
    let baseResult ←
      (globalHighMonitoredBaseMappedAdversaryImpl right input).run state.1
    pure (baseResult.1,
      (baseResult.2, state.2 ++ attackerActionFragment input baseResult.1)))
      at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨baseResult, _hbaseResult, hfinal⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  intro action haction
  exact List.mem_append_left _ (hstate action haction)

theorem simulate_globalHighMonitoredMappedAdversary_support_cache_le {α : Type _}
    (right : KeygenViewWithBaseHigh)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (state : GlobalMonitoredTracedState)
    (result : α × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((simulateQ (globalHighMonitoredMappedAdversaryImpl right)
        computation).run state)) :
    state.1.causal.cache ≤ result.2.1.causal.cache :=
  OracleComp.simulateQ_run_preservesInv
    (globalHighMonitoredMappedAdversaryImpl right)
    (fun current : GlobalMonitoredTracedState =>
      state.1.causal.cache ≤ current.1.causal.cache)
    (globalHighMonitoredMappedAdversaryImpl_preserves_cache_extension right
      state.1.causal.cache) computation state le_rfl result hresult

theorem simulate_globalHighMonitoredMappedAdversary_support_trace_le {α : Type _}
    (right : KeygenViewWithBaseHigh)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (state : GlobalMonitoredTracedState)
    (result : α × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((simulateQ (globalHighMonitoredMappedAdversaryImpl right)
        computation).run state)) :
    ∀ action ∈ state.2, action ∈ result.2.2 :=
  OracleComp.simulateQ_run_preservesInv
    (globalHighMonitoredMappedAdversaryImpl right)
    (fun current : GlobalMonitoredTracedState =>
      ∀ action ∈ state.2, action ∈ current.2)
    (globalHighMonitoredMappedAdversaryImpl_preserves_trace_extension right
      state.2) computation state (by simp) result hresult

theorem simulate_globalHighMonitoredMappedAdversary_support_covered_of_final {α : Type _}
    (right : KeygenViewWithBaseHigh)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (state : GlobalMonitoredTracedState)
    (covered : Set GlobalChainValueIndex)
    (finalCache : QueryCache HashSpec)
    (finalTrace : AttackerActionTrace)
    (hcovered : GlobalMonitoredCausalStateCovered covered state.1)
    (hforward : GlobalChainValueIndicesForwardClosed covered)
    (hdirect : ∀ request signature encoding chain,
      AttackerAction.sign request (some signature) ∈ finalTrace →
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash finalCache
          right.1.1.secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding →
      (chain, .inl request.leafIndex, encoding chain) ∈ covered)
    (htopDirect : ∀ request signature topRandomness topEncoding chain,
      AttackerAction.sign request (some signature) ∈ finalTrace →
      right.1.1.secretKey.topSigned (topKeyOf request.leafIndex) =
        some (topRandomness, topEncoding) →
      (chain, .inr (topKeyOf request.leafIndex), topEncoding chain) ∈ covered)
    (result : α × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((simulateQ (globalHighMonitoredMappedAdversaryImpl right)
        computation).run state))
    (hcacheLe : result.2.1.causal.cache ≤ finalCache)
    (htraceLe : ∀ action, action ∈ result.2.2 → action ∈ finalTrace) :
    GlobalMonitoredCausalStateCovered covered result.2.1 := by
  induction computation using OracleComp.inductionOn generalizing state result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact hcovered
  | query_bind input next ih =>
      simp only [simulateQ_query_bind, StateT.run_bind] at hresult
      rw [mem_support_bind_iff] at hresult
      obtain ⟨head, hhead, htail⟩ := hresult
      have hheadCacheLe : head.2.1.causal.cache ≤ finalCache :=
        (simulate_globalHighMonitoredMappedAdversary_support_cache_le right
          (next head.1) head.2 result htail).trans hcacheLe
      have hheadTraceLe : ∀ action, action ∈ head.2.2 →
          action ∈ finalTrace := by
        intro action haction
        apply htraceLe action
        exact simulate_globalHighMonitoredMappedAdversary_support_trace_le right
          (next head.1) head.2 result htail action haction
      have hheadCovered :=
        globalHighMonitoredMappedAdversaryImpl_support_covered_of_final right
          input state covered finalCache hcovered hforward head hheadCacheLe
            (fun request signature encoding chain haction hdecode =>
              hdirect request signature encoding chain
                (hheadTraceLe _ haction) hdecode)
            (fun request signature topRandomness topEncoding chain haction htop =>
              htopDirect request signature topRandomness topEncoding chain
                (hheadTraceLe _ haction) htop)
            hhead
      exact ih head.1 head.2 hheadCovered result htail hcacheLe htraceLe

theorem globalHighMonitoredVerifierImpl_support_cache_le
    (right : KeygenViewWithBaseHigh)
    (input : OracleWorld.Domain) (state : GlobalMonitoredTracedState)
    (result : OracleWorld.Range input × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((globalHighMonitoredVerifierImpl right input).run state)) :
    state.1.causal.cache ≤ result.2.1.causal.cache := by
  unfold globalHighMonitoredVerifierImpl at hresult
  simp only [StateT.run_mk] at hresult
  rw [support_map] at hresult
  obtain ⟨baseResult, hbaseResult, rfl⟩ := hresult
  exact globalHighMonitoredBaseMappedAdversaryImpl_support_cache_le right
    (.inl input) state.1 baseResult hbaseResult

theorem globalHighMonitoredVerifierImpl_support_covered
    (right : KeygenViewWithBaseHigh)
    (input : OracleWorld.Domain) (state : GlobalMonitoredTracedState)
    (covered : Set GlobalChainValueIndex)
    (hcovered : GlobalMonitoredCausalStateCovered covered state.1)
    (hforward : GlobalChainValueIndicesForwardClosed covered)
    (result : OracleWorld.Range input × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((globalHighMonitoredVerifierImpl right input).run state)) :
    GlobalMonitoredCausalStateCovered covered result.2.1 := by
  unfold globalHighMonitoredVerifierImpl at hresult
  simp only [StateT.run_mk] at hresult
  rw [support_map] at hresult
  obtain ⟨baseResult, hbaseResult, rfl⟩ := hresult
  apply globalHighMonitoredBaseMappedAdversaryImpl_support_covered_of_final
    right (.inl input) state.1 covered baseResult.2.causal.cache hcovered
      hforward baseResult le_rfl
  · intro request signature encoding chain haction _hdecode
    rcases input with n | hashInput
    · simp [attackerActionFragment] at haction
    · simp [attackerActionFragment] at haction
  · intro request signature topRandomness topEncoding chain haction _htop
    rcases input with n | hashInput
    · simp [attackerActionFragment] at haction
    · simp [attackerActionFragment] at haction
  · exact hbaseResult

theorem globalHighMonitoredVerifierImpl_preserves_cache_extension
    (right : KeygenViewWithBaseHigh)
    (initialCache : QueryCache HashSpec) :
    QueryImpl.PreservesInv (globalHighMonitoredVerifierImpl right)
      (fun state : GlobalMonitoredTracedState =>
        initialCache ≤ state.1.causal.cache) := by
  intro input state hstate result hresult
  exact hstate.trans
    (globalHighMonitoredVerifierImpl_support_cache_le right input state result
      hresult)

theorem globalHighMonitoredVerifierImpl_preserves_covered
    (right : KeygenViewWithBaseHigh)
    (covered : Set GlobalChainValueIndex)
    (hforward : GlobalChainValueIndicesForwardClosed covered) :
    QueryImpl.PreservesInv (globalHighMonitoredVerifierImpl right)
      (fun state : GlobalMonitoredTracedState =>
        GlobalMonitoredCausalStateCovered covered state.1) := by
  intro input state hstate result hresult
  exact globalHighMonitoredVerifierImpl_support_covered right input state
    covered hstate hforward result hresult

theorem globalHighMonitoredVerifierImpl_preserves_attacker_trace
    (right : KeygenViewWithBaseHigh)
    (initialTrace : AttackerActionTrace) :
    QueryImpl.PreservesInv (globalHighMonitoredVerifierImpl right)
      (fun state : GlobalMonitoredTracedState => state.2 = initialTrace) := by
  intro input state hstate result hresult
  unfold globalHighMonitoredVerifierImpl at hresult
  simp only [StateT.run_mk] at hresult
  rw [support_map] at hresult
  obtain ⟨baseResult, _hbaseResult, rfl⟩ := hresult
  exact hstate

theorem simulate_globalHighMonitoredVerifier_support_cache_le {α : Type _}
    (right : KeygenViewWithBaseHigh)
    (computation : OracleComp OracleWorld α)
    (state : GlobalMonitoredTracedState)
    (result : α × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((simulateQ (globalHighMonitoredVerifierImpl right) computation).run
        state)) :
    state.1.causal.cache ≤ result.2.1.causal.cache :=
  OracleComp.simulateQ_run_preservesInv
    (globalHighMonitoredVerifierImpl right)
    (fun current : GlobalMonitoredTracedState =>
      state.1.causal.cache ≤ current.1.causal.cache)
    (globalHighMonitoredVerifierImpl_preserves_cache_extension right
      state.1.causal.cache) computation state le_rfl result hresult

theorem simulate_globalHighMonitoredVerifier_support_covered {α : Type _}
    (right : KeygenViewWithBaseHigh)
    (computation : OracleComp OracleWorld α)
    (state : GlobalMonitoredTracedState)
    (covered : Set GlobalChainValueIndex)
    (hcovered : GlobalMonitoredCausalStateCovered covered state.1)
    (hforward : GlobalChainValueIndicesForwardClosed covered)
    (result : α × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((simulateQ (globalHighMonitoredVerifierImpl right) computation).run
        state)) :
    GlobalMonitoredCausalStateCovered covered result.2.1 :=
  OracleComp.simulateQ_run_preservesInv
    (globalHighMonitoredVerifierImpl right)
    (fun current : GlobalMonitoredTracedState =>
      GlobalMonitoredCausalStateCovered covered current.1)
    (globalHighMonitoredVerifierImpl_preserves_covered right covered hforward)
      computation state hcovered result hresult

theorem simulate_globalHighMonitoredVerifier_support_attacker_trace_eq {α : Type _}
    (right : KeygenViewWithBaseHigh)
    (computation : OracleComp OracleWorld α)
    (state : GlobalMonitoredTracedState)
    (result : α × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((simulateQ (globalHighMonitoredVerifierImpl right) computation).run
        state)) :
    result.2.2 = state.2 :=
  OracleComp.simulateQ_run_preservesInv
    (globalHighMonitoredVerifierImpl right)
    (fun current : GlobalMonitoredTracedState => current.2 = state.2)
    (globalHighMonitoredVerifierImpl_preserves_attacker_trace right state.2)
      computation state rfl result hresult

theorem globalHighMonitoredDetailedExecution_support_returnedCovered
    (adversary : Adversary)
    (right : KeygenViewWithBaseHigh)
    (result : (Forgery × Bool) × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      (globalHighMonitoredDetailedExecution adversary right)) :
    GlobalMonitoredCausalStateCovered
      (GlobalReturnedChainValueCovered result.2.1.causal.cache
        right.1.1.secretKey result.2.2.toSigningLog) result.2.1 := by
  unfold globalHighMonitoredDetailedExecution at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨handled, hhandled, hresult⟩ := hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨verified, hvertified, hresult⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hresult
  subst result
  let covered := GlobalReturnedChainValueCovered
    verified.2.1.causal.cache right.1.1.secretKey
      verified.2.2.toSigningLog
  have hforward : GlobalChainValueIndicesForwardClosed covered :=
    globalReturnedChainValueCovered_forwardClosed verified.2.1.causal.cache
      right.1.1.secretKey verified.2.2.toSigningLog
  have hinitial : GlobalMonitoredCausalStateCovered covered
      ⟨globalFilteredCausalKeygenState right.1.1, []⟩ := by
    constructor
    · intro index value hrevealed
      simp [globalFilteredCausalKeygenState] at hrevealed
    · simp [GlobalCausalTraceRevealsCovered]
  have hhandledCacheLe : handled.2.1.causal.cache ≤
      verified.2.1.causal.cache :=
    simulate_globalHighMonitoredVerifier_support_cache_le right
      (Concrete.scheme.verify right.1.1.publicKey handled.1.leafIndex
        handled.1.message handled.1.signature) handled.2 verified hvertified
  have hhandledCovered : GlobalMonitoredCausalStateCovered covered
      handled.2.1 := by
    apply simulate_globalHighMonitoredMappedAdversary_support_covered_of_final
      right (adversary.main right.1.1.publicKey)
        (⟨globalFilteredCausalKeygenState right.1.1, []⟩, [])
        covered verified.2.1.causal.cache verified.2.2 hinitial hforward
    · intro request signature encoding chain haction hdecode
      exact globalReturnedChainValueCovered_contains_returned
        verified.2.1.causal.cache right.1.1.secretKey
          verified.2.2.toSigningLog request signature encoding
            (verified.2.2.sign_mem_toSigningLog request signature haction)
              hdecode chain
    · intro request signature topRandomness topEncoding chain haction htop
      exact globalReturnedChainValueCovered_contains_returnedTop
        verified.2.1.causal.cache right.1.1.secretKey
          verified.2.2.toSigningLog request signature topRandomness topEncoding
            (verified.2.2.sign_mem_toSigningLog request signature haction)
              htop chain
    · exact hhandled
    · exact hhandledCacheLe
    · intro action haction
      rw [simulate_globalHighMonitoredVerifier_support_attacker_trace_eq right
        (Concrete.scheme.verify right.1.1.publicKey handled.1.leafIndex
          handled.1.message handled.1.signature) handled.2 verified hvertified]
      exact haction
  exact simulate_globalHighMonitoredVerifier_support_covered right
    (Concrete.scheme.verify right.1.1.publicKey handled.1.leafIndex
      handled.1.message handled.1.signature) handled.2 covered hhandledCovered
        hforward verified hvertified

theorem globalRunObserved_eq_true_of_probe_mem_of_no_reveal
    (table : GlobalChainValueIndex → Digest)
    (state : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (index : GlobalChainValueIndex) (target : Digest)
    (hhidden : state.revealed index = none)
    (hprobe : RevealProbeOracleSimulation.ObservedAction.probe index target ∈
      trace)
    (hhit : table index = target)
    (hnoreveal : ∀ value,
      RevealProbeOracleSimulation.ObservedAction.reveal index value ∉ trace) :
    RevealProbeOracleSimulation.runObserved table state trace = true := by
  induction trace generalizing state with
  | nil => simp at hprobe
  | cons action trace ih =>
      cases action with
      | probe candidate candidateTarget =>
          rw [List.mem_cons] at hprobe
          rcases hprobe with heq | htail
          · cases heq
            rw [RevealProbeOracleSimulation.runObserved, hhidden]
            apply RevealProbeOracleSimulation.runObserved_eq_true_of_initial_tableHit
            rw [RevealProbeOracleSimulation.tableHits, decide_eq_true_eq]
            refine ⟨index, ?_⟩
            simp [AdaptiveRevealMonitor.State.addPending, hhit]
          · simp only [RevealProbeOracleSimulation.runObserved]
            cases hrevealed : state.revealed candidate with
            | some value =>
                apply ih state hhidden htail
                intro revealValue hmem
                exact hnoreveal revealValue (by simp [hmem])
            | none =>
                apply ih (state.addPending candidate candidateTarget)
                · exact hhidden
                · exact htail
                · intro revealValue hmem
                  exact hnoreveal revealValue (by simp [hmem])
      | reveal candidate value =>
          have hne : candidate ≠ index := by
            intro heq
            subst candidate
            exact hnoreveal value (by simp)
          have htail :
              RevealProbeOracleSimulation.ObservedAction.probe index target ∈
                trace := by
            simpa using hprobe
          simp only [RevealProbeOracleSimulation.runObserved]
          cases hrevealed : state.revealed candidate with
          | some previous =>
              apply ih state hhidden htail
              intro revealValue hmem
              exact hnoreveal revealValue (by simp [hmem])
          | none =>
              by_cases hearly : table candidate ∈ state.pending candidate
              · simp [hearly]
              · rw [ite_eq_right hearly]
                apply ih (state.install candidate (table candidate))
                · simpa [AdaptiveRevealMonitor.State.install,
                    Function.update_of_ne (Ne.symm hne)] using hhidden
                · exact htail
                · intro revealValue hmem
                  exact hnoreveal revealValue (by simp [hmem])

def globalHighMonitoredErasedResult
    (result : GlobalHighMonitoredProgramResult) :
    ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace) :=
  let keyView := result.1.1.1
  let execution := result.2
  ((((keyView.publicKey, keyView.secretKey), keyView.cache),
    (actionTraceOutcome keyView.publicKey keyView.secretKey
      (execution.1, execution.2.2), execution.2.1.causal.cache)),
    execution.2.2)

/-- A probe of the forgery's top value at every digit of every top chain of its top key. -/
def globalForgeryTopProbeTrace (forgery : Forgery) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  (List.ofFn fun chain : ChainIndex => List.ofFn fun digit : Digit =>
    RevealProbeOracleSimulation.ObservedAction.probe
      (chain, .inr (topKeyOf forgery.leafIndex), digit)
      (forgery.signature.top.chainValue chain)).flatten

/-- The number of probes the forgery's primary trace makes. -/
def forgeryProbeCount : Nat := numChains + numChains * chainLength

noncomputable def globalForgeryPrimaryProbeTrace
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  let encoding := actionTracedForgeryEncoding result
  (List.ofFn fun chain : ChainIndex =>
    RevealProbeOracleSimulation.ObservedAction.probe
      (chain, .inl result.1.2.1.forgery.leafIndex, encoding chain)
      (result.1.2.1.forgery.signature.chainValue chain)) ++
    globalForgeryTopProbeTrace result.1.2.1.forgery

theorem globalForgeryPrimaryProbeTrace_all_probes
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace))
    (action : RevealProbeOracleSimulation.ObservedAction GlobalChainValueIndex)
    (haction : action ∈ globalForgeryPrimaryProbeTrace result) :
    ∃ index target, action = .probe index target := by
  unfold globalForgeryPrimaryProbeTrace globalForgeryTopProbeTrace at haction
  simp only [List.mem_append, List.mem_ofFn, List.mem_flatten] at haction
  rcases haction with ⟨chain, rfl⟩ | ⟨_, ⟨chain, rfl⟩, haction⟩
  · exact ⟨_, _, rfl⟩
  · simp only [List.mem_ofFn] at haction
    obtain ⟨digit, rfl⟩ := haction
    exact ⟨_, _, rfl⟩

theorem globalForgeryPrimaryProbeTrace_length
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)) :
    (globalForgeryPrimaryProbeTrace result).length = forgeryProbeCount := by
  unfold globalForgeryPrimaryProbeTrace globalForgeryTopProbeTrace forgeryProbeCount
  simp only [List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem globalForgeryTopProbeTrace_mem
    (forgery : Forgery) (chain : ChainIndex) (digit : Digit) :
    RevealProbeOracleSimulation.ObservedAction.probe
        (chain, .inr (topKeyOf forgery.leafIndex), digit)
        (forgery.signature.top.chainValue chain) ∈
      globalForgeryTopProbeTrace forgery := by
  unfold globalForgeryTopProbeTrace
  exact List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨chain, rfl⟩, List.mem_ofFn.2 ⟨digit, rfl⟩⟩

noncomputable def globalHighMonitoredPublicProjection
    (result : GlobalHighMonitoredProgramResult) :
    (GlobalChainValueIndex → Digest) ×
      (Unit × RevealProbeOracleSimulation.ActionTrace
        GlobalChainValueIndex) :=
  (result.1.1.2,
    ((), result.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
      (globalHighMonitoredErasedResult result)))

theorem globalForgeryPrimaryProbeTrace_mem
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace))
    (chain : ChainIndex) :
    RevealProbeOracleSimulation.ObservedAction.probe
        (chain, .inl result.1.2.1.forgery.leafIndex,
          actionTracedForgeryEncoding result chain)
        (result.1.2.1.forgery.signature.chainValue chain) ∈
      globalForgeryPrimaryProbeTrace result := by
  unfold globalForgeryPrimaryProbeTrace
  exact List.mem_append_left _ (by simp)

theorem sourceGlobalTracedProgram_support_keyView
    (adversary : Adversary)
    (result : SourceGlobalTracedProgramResult)
    (hresult : result ∈ support (sourceGlobalTracedProgram adversary)) :
    result.1 ∈ support trajectoryProgrammedGlobalChainKeygen := by
  unfold sourceGlobalTracedProgram at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨keyView, hkeyView, hrest⟩ := hresult
  rw [mem_support_bind_iff] at hrest
  obtain ⟨execution, _hexecution, hpure⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact hkeyView

theorem globalHighMonitoredProgram_support_info
    (adversary : Adversary)
    (result : GlobalHighMonitoredProgramResult)
    (hresult : result ∈ support (globalHighMonitoredProgram adversary)) :
    result.1.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen ∧
      result.2 ∈ support
        (globalHighMonitoredDetailedExecution adversary result.1) := by
  unfold globalHighMonitoredProgram at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨right, hright, hrest⟩ := hresult
  rw [mem_support_bind_iff] at hrest
  obtain ⟨execution, hexecution, hpure⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact ⟨coupledGlobalChainKeygenWithBaseHighFull_support_keyView right
    hright, hexecution⟩

theorem sourceGlobal_origin_implies_right_publicObservedHit
    (adversary : Adversary)
    (left : SourceGlobalTracedProgramResult)
    (right : GlobalHighMonitoredProgramResult)
    (hleftSupport : left ∈ support (sourceGlobalTracedProgram adversary))
    (hrightSupport : right ∈ support (globalHighMonitoredProgram adversary))
    (hrel : SourceGlobalHighMonitoredProgramRelation left right)
    (horigin : GlobalWinningOutcomeChainValueHasKeygenOrigin
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.1.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.1) :
    RevealProbeOracleSimulation.ObservedHit
      (globalHighMonitoredPublicProjection right) := by
  rcases hrel.2 with hgood | hbad
  · obtain ⟨chain, hchainOrigin⟩ := horigin
    obtain ⟨encoding, hdecode, hvalue⟩ :=
      winningOutcomeChainValueHasKeygenOrigin_eq_table
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.2
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.2
        (eraseGlobalChainKeygenView
          (sourceGlobalProgramResult left)).1.1.1.2
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.1
        chain hchainOrigin
    have hleftKeySupport :=
      sourceGlobalTracedProgram_support_keyView adversary left hleftSupport
    obtain ⟨hrightKeySupport, hrightExecutionSupport⟩ :=
      globalHighMonitoredProgram_support_info adversary right hrightSupport
    obtain ⟨_monitor, _hmonitor, _hagrees, _hrevealed, hcausal,
      _hretained⟩ := hgood.2.1
    have hparameter : left.1.secretKey.parameter =
        right.1.1.1.secretKey.parameter :=
      (programmedGlobal_secretKey_parameter_eq left.1 right.1 hrel.1
        hleftKeySupport hrightKeySupport).symm
    have hforgery : left.2.1.1 = right.2.1.1 :=
      congrArg Prod.fst hgood.1
    have htrace : left.2.2.2 = right.2.2.2 := hgood.2.2
    have hdecodeLeft : TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash left.2.2.1
          left.1.secretKey.parameter left.2.1.1.leafIndex
          (left.2.1.1.message, left.2.1.1.signature.randomness)) =
        some encoding := by
      simpa [sourceGlobalProgramResult, sourceGlobalExecutionResult,
        eraseGlobalChainKeygenView, actionTraceOutcome,
        Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey] using hdecode
    have hsourceUnrevealed :
        (chain, .inl left.2.1.1.leafIndex, encoding chain) ∉
          GlobalReturnedChainValueCovered left.2.2.1 left.1.secretKey
            left.2.2.2.toSigningLog := by
      change (_, _) ∉ ReturnedChainValueCovered _ _ _ chain
      rw [returnedChainValueCovered_iff_mem_indices]
      exact hchainOrigin.1.forged_chain_coordinate_not_mem_returned encoding
        hdecodeLeft
    have hhash : Concrete.CacheView.encodingHash left.2.2.1
          left.1.secretKey.parameter left.2.1.1.leafIndex
          (left.2.1.1.message, left.2.1.1.signature.randomness) =
        Concrete.CacheView.encodingHash right.2.2.1.causal.cache
          left.1.secretKey.parameter left.2.1.1.leafIndex
          (left.2.1.1.message, left.2.1.1.signature.randomness) := by
      unfold Concrete.CacheView.encodingHash Concrete.CacheView.digestAt
      rw [hcausal.1 _ ⟨left.2.1.1.leafIndex, left.2.1.1.message,
        left.2.1.1.signature.randomness, rfl⟩]
    have hrightDecode : TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash right.2.2.1.causal.cache
          right.1.1.1.secretKey.parameter right.2.1.1.leafIndex
          (right.2.1.1.message, right.2.1.1.signature.randomness)) =
        some encoding := by
      rw [← hparameter, ← hforgery, ← hhash]
      exact hdecodeLeft
    have hencoding : actionTracedForgeryEncoding
        (globalHighMonitoredErasedResult right) = encoding := by
      unfold actionTracedForgeryEncoding
      rw [show Concrete.CacheView.encodingHash
          (globalHighMonitoredErasedResult right).1.2.2
          (globalHighMonitoredErasedResult right).1.1.1.2.parameter
          (globalHighMonitoredErasedResult right).1.2.1.forgery.leafIndex
          ((globalHighMonitoredErasedResult right).1.2.1.forgery.message,
            (globalHighMonitoredErasedResult
              right).1.2.1.forgery.signature.randomness) =
          Concrete.CacheView.encodingHash right.2.2.1.causal.cache
            right.1.1.1.secretKey.parameter right.2.1.1.leafIndex
            (right.2.1.1.message, right.2.1.1.signature.randomness) by
        rfl]
      rw [hrightDecode]
      rfl
    have hleftTable := trajectoryProgrammedGlobalChainKeygen_support_table
      left.1 hleftKeySupport
    have htables : left.1.table = right.1.1.2 :=
      hrel.1.1.toStable.1.1
    have hvalueLeft : left.2.1.1.signature.chainValue chain =
        globalKeygenChainValueTable left.1.cache left.1.secretKey
          (chain, .inl left.2.1.1.leafIndex, encoding chain) := by
      simpa [sourceGlobalProgramResult, sourceGlobalExecutionResult,
        eraseGlobalChainKeygenView, actionTraceOutcome,
        globalKeygenChainValueTable, Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey, keygenChainValueTable] using hvalue
    have hrightValue : right.1.1.2
        (chain, .inl right.2.1.1.leafIndex, encoding chain) =
          right.2.1.1.signature.chainValue chain := by
      rw [hforgery, hleftTable, htables] at hvalueLeft
      exact hvalueLeft.symm
    have hrightUnrevealed :
        (chain, .inl right.2.1.1.leafIndex, encoding chain) ∉
          GlobalReturnedChainValueCovered right.2.2.1.causal.cache
            right.1.1.1.secretKey right.2.2.2.toSigningLog := by
      intro hmem
      apply hsourceUnrevealed
      apply globalReturnedChainValueCovered_of_comparableCaches
        left.1.secretKey.parameter left.2.2.1 right.2.2.1.causal.cache
          left.1.secretKey right.1.1.1.secretKey left.2.2.2.toSigningLog
            right.2.2.2.toSigningLog
      · rfl
      · exact hparameter.symm
      · exact congrArg AttackerActionTrace.toSigningLog htrace.symm
      · exact hrel.1.1.toStable.1.2.2.1
      · exact hcausal.1
      · simpa [hforgery] using hmem
    have hcovered :=
      globalHighMonitoredDetailedExecution_support_returnedCovered adversary
        right.1 right.2 hrightExecutionSupport
    let index : GlobalChainValueIndex :=
      (chain, .inl right.2.1.1.leafIndex, encoding chain)
    let target := right.2.1.1.signature.chainValue chain
    have hprobe : RevealProbeOracleSimulation.ObservedAction.probe index target ∈
        right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
          (globalHighMonitoredErasedResult right) := by
      apply List.mem_append_right
      change RevealProbeOracleSimulation.ObservedAction.probe
          (chain, .inl right.2.1.1.leafIndex, encoding chain)
          (right.2.1.1.signature.chainValue chain) ∈
        globalForgeryPrimaryProbeTrace
          (globalHighMonitoredErasedResult right)
      have hprimary := globalForgeryPrimaryProbeTrace_mem
        (globalHighMonitoredErasedResult right) chain
      rw [congrFun hencoding chain] at hprimary
      simpa [globalHighMonitoredErasedResult, actionTraceOutcome] using hprimary
    have hnoreveal : ∀ value,
        RevealProbeOracleSimulation.ObservedAction.reveal index value ∉
          right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
            (globalHighMonitoredErasedResult right) := by
      intro value hmem
      rcases List.mem_append.mp hmem with hprefix | hsuffix
      · exact hrightUnrevealed
          (hcovered.2 index value (by simpa [index] using hprefix))
      · obtain ⟨_, _, hprobe⟩ := globalForgeryPrimaryProbeTrace_all_probes _ _ hsuffix
        cases hprobe
    unfold RevealProbeOracleSimulation.ObservedHit
    dsimp only [globalHighMonitoredPublicProjection]
    apply globalRunObserved_eq_true_of_probe_mem_of_no_reveal
      right.1.1.2 AdaptiveRevealMonitor.State.empty
        (right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
          (globalHighMonitoredErasedResult right)) index target
    · simp [AdaptiveRevealMonitor.State.empty]
    · exact hprobe
    · simpa [index, target] using hrightValue
    · exact hnoreveal
  · unfold RevealProbeOracleSimulation.ObservedHit
    dsimp only [globalHighMonitoredPublicProjection]
    apply RevealProbeOracleSimulation.runObserved_append_eq_true_of_prefix
    exact right.2.2.1.bad_implies_runObserved right.1.1.2 hbad

/-- A forged top chain value that is the hidden honest value at a coordinate no returned signature
revealed. -/
noncomputable def GlobalWinningOutcomeTopChainValueHasKeygenOrigin
    (keygenCache finalCache : QueryCache HashSpec) (secretKey : SecretKey)
    (outcome : GameOutcome) : Prop :=
  ∃ chain digit,
    outcome.forgery.signature.top.chainValue chain =
      globalKeygenChainValueTable keygenCache secretKey
        (chain, .inr (topKeyOf outcome.forgery.leafIndex), digit) ∧
    (.inr (topKeyOf outcome.forgery.leafIndex), digit) ∉
      returnedChainValueIndices finalCache secretKey outcome.signingLog chain

theorem sourceGlobal_topOrigin_implies_right_publicObservedHit
    (adversary : Adversary)
    (left : SourceGlobalTracedProgramResult)
    (right : GlobalHighMonitoredProgramResult)
    (hleftSupport : left ∈ support (sourceGlobalTracedProgram adversary))
    (hrightSupport : right ∈ support (globalHighMonitoredProgram adversary))
    (hrel : SourceGlobalHighMonitoredProgramRelation left right)
    (horigin : GlobalWinningOutcomeTopChainValueHasKeygenOrigin
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.1.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.1) :
    RevealProbeOracleSimulation.ObservedHit
      (globalHighMonitoredPublicProjection right) := by
  rcases hrel.2 with hgood | hbad
  · obtain ⟨chain, digit, hvalue, hnotReturned⟩ := horigin
    have hleftKeySupport :=
      sourceGlobalTracedProgram_support_keyView adversary left hleftSupport
    obtain ⟨hrightKeySupport, hrightExecutionSupport⟩ :=
      globalHighMonitoredProgram_support_info adversary right hrightSupport
    obtain ⟨_monitor, _hmonitor, _hagrees, _hrevealed, hcausal,
      _hretained⟩ := hgood.2.1
    have hparameter : left.1.secretKey.parameter =
        right.1.1.1.secretKey.parameter :=
      (programmedGlobal_secretKey_parameter_eq left.1 right.1 hrel.1
        hleftKeySupport hrightKeySupport).symm
    have hforgery : left.2.1.1 = right.2.1.1 :=
      congrArg Prod.fst hgood.1
    have htrace : left.2.2.2 = right.2.2.2 := hgood.2.2
    have hsourceUnrevealed :
        (chain, .inr (topKeyOf left.2.1.1.leafIndex), digit) ∉
          GlobalReturnedChainValueCovered left.2.2.1 left.1.secretKey
            left.2.2.2.toSigningLog := by
      change (_, _) ∉ ReturnedChainValueCovered _ _ _ chain
      rw [returnedChainValueCovered_iff_mem_indices]
      exact hnotReturned
    have hleftTable := trajectoryProgrammedGlobalChainKeygen_support_table
      left.1 hleftKeySupport
    have htables : left.1.table = right.1.1.2 :=
      hrel.1.1.toStable.1.1
    have hvalueLeft : left.2.1.1.signature.top.chainValue chain =
        globalKeygenChainValueTable left.1.cache left.1.secretKey
          (chain, .inr (topKeyOf left.2.1.1.leafIndex), digit) := by
      simpa [sourceGlobalProgramResult, sourceGlobalExecutionResult,
        eraseGlobalChainKeygenView, actionTraceOutcome,
        Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey, globalKeygenChainValueTable,
        keygenChainValueTable] using hvalue
    have hrightValue : right.1.1.2
        (chain, .inr (topKeyOf right.2.1.1.leafIndex), digit) =
          right.2.1.1.signature.top.chainValue chain := by
      rw [hforgery, hleftTable, htables] at hvalueLeft
      exact hvalueLeft.symm
    have hrightUnrevealed :
        (chain, .inr (topKeyOf right.2.1.1.leafIndex), digit) ∉
          GlobalReturnedChainValueCovered right.2.2.1.causal.cache
            right.1.1.1.secretKey right.2.2.2.toSigningLog := by
      intro hmem
      apply hsourceUnrevealed
      apply globalReturnedChainValueCovered_of_comparableCaches
        left.1.secretKey.parameter left.2.2.1 right.2.2.1.causal.cache
          left.1.secretKey right.1.1.1.secretKey left.2.2.2.toSigningLog
            right.2.2.2.toSigningLog
      · rfl
      · exact hparameter.symm
      · exact congrArg AttackerActionTrace.toSigningLog htrace.symm
      · exact hrel.1.1.toStable.1.2.2.1
      · exact hcausal.1
      · simpa [hforgery] using hmem
    have hcovered :=
      globalHighMonitoredDetailedExecution_support_returnedCovered adversary
        right.1 right.2 hrightExecutionSupport
    let index : GlobalChainValueIndex :=
      (chain, .inr (topKeyOf right.2.1.1.leafIndex), digit)
    let target := right.2.1.1.signature.top.chainValue chain
    have hprobe : RevealProbeOracleSimulation.ObservedAction.probe index target ∈
        right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
          (globalHighMonitoredErasedResult right) := by
      apply List.mem_append_right
      unfold globalForgeryPrimaryProbeTrace
      apply List.mem_append_right
      exact globalForgeryTopProbeTrace_mem right.2.1.1 chain digit
    have hnoreveal : ∀ value,
        RevealProbeOracleSimulation.ObservedAction.reveal index value ∉
          right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
            (globalHighMonitoredErasedResult right) := by
      intro value hmem
      rcases List.mem_append.mp hmem with hprefix | hsuffix
      · exact hrightUnrevealed
          (hcovered.2 index value (by simpa [index] using hprefix))
      · obtain ⟨_, _, hprobe⟩ := globalForgeryPrimaryProbeTrace_all_probes _ _ hsuffix
        cases hprobe
    unfold RevealProbeOracleSimulation.ObservedHit
    dsimp only [globalHighMonitoredPublicProjection]
    apply globalRunObserved_eq_true_of_probe_mem_of_no_reveal
      right.1.1.2 AdaptiveRevealMonitor.State.empty
        (right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
          (globalHighMonitoredErasedResult right)) index target
    · simp [AdaptiveRevealMonitor.State.empty]
    · exact hprobe
    · simpa [index, target] using hrightValue
    · exact hnoreveal
  · unfold RevealProbeOracleSimulation.ObservedHit
    dsimp only [globalHighMonitoredPublicProjection]
    apply RevealProbeOracleSimulation.runObserved_append_eq_true_of_prefix
    exact right.2.2.1.bad_implies_runObserved right.1.1.2 hbad

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalChainHighReduction.lean
section

@[expose] public section

/-!
# The monitored causal game as one oracle computation

`globalHighDirectBaseMappedAdversaryImpl` and `globalHighDirectVerifierImpl` run the causal
simulation as a computation in `RevealProbeOracleSimulation.World`, its reveals and probes being
oracle queries, from the key generation `globalHighDirectKeygen` samples. The projections
(`map_globalHighMonitored_adversary_full_query`,
`map_simulate_globalHighMonitored_verifier_full_projection`) show that the monitored game of
`CappedGlobalChainHighCoverage` projects onto that computation run
against `eagerTraceImpl` on the base table, with the trace it logs; so its public trace is the
direct one followed by the forgery's probes
(`globalHighMonitoredPublicProjection_eq_append_direct`), `forgeryProbeCount` of them
(`observedProbeCount_globalHighDirectForgeryPrimaryProbeTrace`). `CappedGlobalFirstLaneExperiment`
builds on it.
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

variable (table : GlobalChainValueIndex → Digest) (keyView : ProgrammedGlobalChainKeygenView)
  (edgeHigh : GlobalChainEdgeIndex → Digest)

noncomputable def globalHighDirectUniformImpl :
    QueryImpl unifSpec
      (StateT GlobalCausalHashState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  globalCausalUniformImpl

noncomputable def globalHighDirectOracleExecution
    (input : OracleWorld.Domain) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (OracleWorld.Range input × GlobalCausalHashState) :=
  match input with
  | .inl n => (globalHighDirectUniformImpl n).run state
  | .inr hashInput =>
      (globalCausalAttackerHashQueryFromHigh
        (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey
          hashInput).run state

noncomputable def globalHighDirectOracleImpl :
    QueryImpl OracleWorld
      (StateT GlobalCausalHashState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  fun input state => globalHighDirectOracleExecution keyView edgeHigh input state

noncomputable def globalHighDirectSigningImpl :
    QueryImpl SigningSpec
      (StateT GlobalCausalHashState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  fun request state => globalFilteredCausalSigningQuery keyView request state

noncomputable def globalHighDirectBaseMappedAdversaryImpl :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT GlobalCausalHashState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  globalHighDirectOracleImpl keyView edgeHigh +
    globalHighDirectSigningImpl keyView

noncomputable def globalHighDirectVerifierImpl :
    QueryImpl OracleWorld
      (StateT GlobalCausalHashState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  globalHighDirectOracleImpl keyView edgeHigh

abbrev GlobalHighDirectKeyResult :=
  ProgrammedGlobalChainKeygenView × (GlobalChainEdgeIndex → Digest)

noncomputable def globalHighDirectKeygenAfterMaterial
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (edgeHigh : GlobalChainEdgeIndex → Digest) :
    ProbComp GlobalHighDirectKeyResult := do
  let topBase ← Concrete.sampleTopBase
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1 topBase)).run
    material.2.2
  let view : ProgrammedGlobalChainKeygenView :=
    (({
      start := material.1
      table := globalChainTrajectoryMaterialTable material
      run := run
    } : CoupledGlobalChainKeygenView).toProgrammedView parameter)
  pure (view, edgeHigh)

noncomputable def globalHighDirectKeygenAfterParameter
    (parameter : PublicParameter) : ProbComp GlobalHighDirectKeyResult := do
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  let edgeHigh ← independentGlobalChainHigh
  globalHighDirectKeygenAfterMaterial parameter material edgeHigh

noncomputable def globalHighDirectKeygen :
    ProbComp GlobalHighDirectKeyResult := do
  let parameter ← Concrete.samplePublicParameter
  globalHighDirectKeygenAfterParameter parameter

abbrev GlobalHighDirectResult :=
  GlobalHighDirectKeyResult ×
    ((Forgery × Bool) × GlobalCausalHashState)

attribute [local irreducible]
  programmedGlobalChainTrajectoryMaterial
  independentGlobalChainHigh
  globalChainTrajectoryMaterialTable
  CoupledGlobalChainKeygenView.toProgrammedView

theorem coupledGlobalChainKeygenWithBaseHighFull_eq_direct :
    coupledGlobalChainKeygenWithBaseHighFull = (do
      let parameter ← Concrete.samplePublicParameter
      let base ← independentGlobalChainValueTable
      let keyResult ← globalHighDirectKeygenAfterParameter parameter
      pure ((keyResult.1, base), keyResult.2)) := by
  unfold coupledGlobalChainKeygenWithBaseHighFull
    coupledGlobalChainKeygenWithBaseHigh
    programmedGlobalChainTrajectoryMaterialWithBaseHigh
    programmedGlobalChainTrajectoryMaterialWithBase
    globalHighDirectKeygenAfterParameter globalHighDirectKeygenAfterMaterial
    independentGlobalChainValueTable
  simp only [bind_assoc, pure_bind]

theorem map_monitorGlobalCausalTrace_projection {α : Type _}
    (computation : GlobalCausalHashState → ProbComp
      ((α × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))
    (state : GlobalMonitoredCausalState) :
    (fun result : α × GlobalMonitoredCausalState =>
      ((result.1, result.2.causal), result.2.trace)) <$>
        (monitorGlobalCausalTrace computation).run state =
      (fun result : (α × GlobalCausalHashState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex =>
        (result.1, state.trace ++ result.2)) <$>
          computation state.causal := by
  rw [monitorGlobalCausalTrace_run, Functor.map_map]
  apply map_congr
  intro result
  simp [globalMonitoredCausalResult]

theorem map_simulate_globalMonitoredTraced_projection_of_query {ι : Type _} {α : Type _}
    {spec : OracleSpec ι}
    (table : GlobalChainValueIndex → Digest)
    (left : QueryImpl spec (StateT GlobalMonitoredTracedState ProbComp))
    (right : QueryImpl spec
      (StateT GlobalCausalHashState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))))
    (hquery : ∀ (input : spec.Domain) (state : GlobalMonitoredCausalState)
      (attackerTrace : AttackerActionTrace),
      (fun result : spec.Range input × GlobalMonitoredTracedState =>
        ((result.1, result.2.1.causal), result.2.1.trace)) <$>
          (left input).run (state, attackerTrace) =
        (fun result : ((spec.Range input × GlobalCausalHashState) ×
            RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
          (result.1, state.trace ++ result.2)) <$>
          (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
            ((right input).run state.causal)).run)
    (computation : OracleComp spec α)
    (state : GlobalMonitoredCausalState)
    (attackerTrace : AttackerActionTrace) :
    (fun result : α × GlobalMonitoredTracedState =>
      ((result.1, result.2.1.causal), result.2.1.trace)) <$>
        (simulateQ left computation).run (state, attackerTrace) =
      (fun result : ((α × GlobalCausalHashState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
          ((simulateQ right computation).run state.causal)).run := by
  induction computation using OracleComp.inductionOn generalizing state
      attackerTrace with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, StateT.run_bind, WriterT.run_bind', map_bind,
        simulateQ_spec_query]
      simp_rw [ih]
      let project := fun result : spec.Range input × GlobalMonitoredTracedState =>
        ((result.1, result.2.1.causal), result.2.1.trace)
      let tail := fun head : ((spec.Range input × GlobalCausalHashState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (fun result => (result.1, head.2 ++ result.2)) <$>
          (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
            ((simulateQ right (next head.1.1)).run head.1.2)).run
      change (do
        let head ← (left input).run (state, attackerTrace)
        tail (project head)) = _
      rw [← bind_map_left project]
      have hhead := hquery input state attackerTrace
      change project <$> (left input).run (state, attackerTrace) = _ at hhead
      rw [hhead, bind_map_left]
      apply bind_congr
      intro head
      simp [tail, Functor.map_map, List.append_assoc]

theorem map_actionTracedStateImpl_globalMonitor_erased_step {ι : Type _}
    {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT GlobalMonitoredCausalState ProbComp))
    (fragment : (input : spec.Domain) → spec.Range input →
      AttackerActionTrace)
    (input : spec.Domain) (state : GlobalMonitoredCausalState)
    (attackerTrace : AttackerActionTrace) :
    (fun result : spec.Range input × GlobalMonitoredTracedState =>
      (result.1, result.2.1)) <$>
        (actionTracedStateImpl impl fragment input).run
          (state, attackerTrace) =
      (impl input).run state := by
  unfold actionTracedStateImpl
  simp [StateT.run_mk, map_eq_bind_pure_comp, bind_assoc]

/-- Erasing the attacker trace leaves the base mapped adversary's step. -/
theorem map_globalHighMonitored_erased_base
    (right : KeygenViewWithBaseHigh) (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredCausalState) (attackerTrace : AttackerActionTrace) :
    (fun result : (OracleWorld + SigningSpec).Range input × GlobalMonitoredTracedState =>
      ((result.1, result.2.1.causal), result.2.1.trace)) <$>
        (globalHighMonitoredMappedAdversaryImpl right input).run (state, attackerTrace) =
      (fun result : (OracleWorld + SigningSpec).Range input × GlobalMonitoredCausalState =>
        ((result.1, result.2.causal), result.2.trace)) <$>
        (globalHighMonitoredBaseMappedAdversaryImpl right input).run state := by
  have herase := map_actionTracedStateImpl_globalMonitor_erased_step
    (globalHighMonitoredBaseMappedAdversaryImpl right) attackerActionFragment input state
    attackerTrace
  simpa [globalHighMonitoredMappedAdversaryImpl, Functor.map_map, Function.comp_def] using
    congrArg (fun candidate =>
      (fun result : (OracleWorld + SigningSpec).Range input × GlobalMonitoredCausalState =>
        ((result.1, result.2.causal), result.2.trace)) <$> candidate) herase

theorem map_simulate_globalHighMonitored_verifier_erased_projection {α : Type _}
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → Digest)
    (computation : OracleComp OracleWorld α)
    (state : GlobalMonitoredCausalState)
    (attackerTrace : AttackerActionTrace) :
    (fun result : α × GlobalMonitoredTracedState =>
      ((result.1, result.2.1.causal), result.2.1.trace)) <$>
        (simulateQ (globalHighMonitoredVerifierImpl
          ((keyView, base), edgeHigh)) computation).run
            (state, attackerTrace) =
      (fun result : ((α × GlobalCausalHashState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
          ((simulateQ (globalHighDirectVerifierImpl keyView edgeHigh)
            computation).run state.causal)).run := by
  apply map_simulate_globalMonitoredTraced_projection_of_query
  intro input current trace
  unfold globalHighMonitoredVerifierImpl globalHighDirectVerifierImpl
  simp only [StateT.run_mk, Functor.map_map]
  unfold globalHighMonitoredBaseMappedAdversaryImpl
    globalHighDirectOracleImpl globalHighDirectOracleExecution
  rcases input with n | hashInput
  · exact map_monitorGlobalCausalTrace_projection _ current
  · exact map_monitorGlobalCausalTrace_projection _ current

def globalHighMonitoredDirectProjection
    (result : GlobalHighMonitoredProgramResult) :
    (GlobalChainValueIndex → Digest) ×
      (GlobalHighDirectResult ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :=
  (result.1.1.2,
    (((result.1.1.1, result.1.2),
      (result.2.1, result.2.2.1.causal)), result.2.2.1.trace))

def globalHighDirectErasedResult
    (result : GlobalHighDirectResult) :
    ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace) :=
  let keyView := result.1.1
  let execution := result.2
  ((((keyView.publicKey, keyView.secretKey), keyView.cache),
    (actionTraceOutcome keyView.publicKey keyView.secretKey
      (execution.1, []), execution.2.cache)), [])

noncomputable def globalHighDirectForgeryPrimaryProbeTrace
    (result : GlobalHighDirectResult) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  globalForgeryPrimaryProbeTrace (globalHighDirectErasedResult result)

theorem observedProbeCount_globalForgeryPrimaryProbeTrace
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)) :
    RevealProbeOracleSimulation.observedProbeCount
      (globalForgeryPrimaryProbeTrace result) = forgeryProbeCount := by
  have hcount : ∀ trace : RevealProbeOracleSimulation.ActionTrace
      GlobalChainValueIndex,
      (∀ action ∈ trace, ∃ index target, action = .probe index target) →
      RevealProbeOracleSimulation.observedProbeCount trace = trace.length := by
    intro trace hprobes
    induction trace with
    | nil => rfl
    | cons action rest ih =>
        obtain ⟨index, target, rfl⟩ := hprobes action (by simp)
        simp only [RevealProbeOracleSimulation.observedProbeCount,
          List.length_cons, Nat.succ.injEq]
        apply ih
        intro candidate hcandidate
        exact hprobes candidate (by simp [hcandidate])
  rw [hcount _ (globalForgeryPrimaryProbeTrace_all_probes result),
    globalForgeryPrimaryProbeTrace_length]

theorem observedProbeCount_globalHighDirectForgeryPrimaryProbeTrace
    (result : GlobalHighDirectResult) :
    RevealProbeOracleSimulation.observedProbeCount
        (globalHighDirectForgeryPrimaryProbeTrace result) = forgeryProbeCount := by
  unfold globalHighDirectForgeryPrimaryProbeTrace
  exact observedProbeCount_globalForgeryPrimaryProbeTrace _

theorem traceAgrees_of_all_probes {Index : Type _}
    (table : Index → Digest)
    (trace : RevealProbeOracleSimulation.ActionTrace Index)
    (hprobes : ∀ action ∈ trace, ∃ index target,
      action = .probe index target) :
    RevealProbeOracleSimulation.TraceAgrees table trace := by
  induction trace with
  | nil => trivial
  | cons action rest ih =>
      obtain ⟨index, target, rfl⟩ := hprobes action (by simp)
      simp only [RevealProbeOracleSimulation.TraceAgrees]
      apply ih
      intro candidate hcandidate
      exact hprobes candidate (by simp [hcandidate])

theorem globalHighDirectForgeryPrimaryProbeTrace_all_probes
    (result : GlobalHighDirectResult) (action :
      RevealProbeOracleSimulation.ObservedAction GlobalChainValueIndex)
    (haction : action ∈ globalHighDirectForgeryPrimaryProbeTrace result) :
    ∃ index target, action = .probe index target :=
  globalForgeryPrimaryProbeTrace_all_probes _ action haction

theorem globalHighDirectForgeryPrimaryProbeTrace_agrees
    (result : GlobalHighDirectResult) :
    RevealProbeOracleSimulation.TraceAgrees table
      (globalHighDirectForgeryPrimaryProbeTrace result) := by
  apply traceAgrees_of_all_probes
  intro action haction
  exact globalHighDirectForgeryPrimaryProbeTrace_all_probes result action
    haction

noncomputable def appendGlobalHighDirectPublicTrace
    (result : (GlobalChainValueIndex → Digest) ×
      (GlobalHighDirectResult ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)) :
    (GlobalChainValueIndex → Digest) ×
      (Unit × RevealProbeOracleSimulation.ActionTrace
        GlobalChainValueIndex) :=
  (result.1, ((), result.2.2 ++
    globalHighDirectForgeryPrimaryProbeTrace result.2.1))

theorem globalForgeryPrimaryProbeTrace_eq_of_public_fields
    (left right : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace))
    (hsecret : left.1.1.1.2 = right.1.1.1.2)
    (hforgery : left.1.2.1.forgery = right.1.2.1.forgery)
    (hcache : left.1.2.2 = right.1.2.2) :
    globalForgeryPrimaryProbeTrace left =
      globalForgeryPrimaryProbeTrace right := by
  unfold globalForgeryPrimaryProbeTrace actionTracedForgeryEncoding
  rw [hsecret, hforgery, hcache]

theorem globalHighMonitored_forgeryProbeTrace_eq_direct
    (result : GlobalHighMonitoredProgramResult) :
    globalForgeryPrimaryProbeTrace (globalHighMonitoredErasedResult result) =
      globalHighDirectForgeryPrimaryProbeTrace
        (globalHighMonitoredDirectProjection result).2.1 := by
  unfold globalHighDirectForgeryPrimaryProbeTrace
  apply globalForgeryPrimaryProbeTrace_eq_of_public_fields <;> rfl

theorem globalHighMonitoredPublicProjection_eq_append_direct
    (result : GlobalHighMonitoredProgramResult) :
    globalHighMonitoredPublicProjection result =
      appendGlobalHighDirectPublicTrace
        (globalHighMonitoredDirectProjection result) := by
  unfold globalHighMonitoredPublicProjection appendGlobalHighDirectPublicTrace
    globalHighMonitoredDirectProjection
  rw [globalHighMonitored_forgeryProbeTrace_eq_direct result]
  rfl

abbrev GlobalHighDirectTracedState :=
  GlobalCausalHashState × AttackerActionTrace

noncomputable def globalHighDirectTracedMappedAdversaryImpl :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT GlobalHighDirectTracedState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  fun input => StateT.mk fun state => do
    let result ←
      (globalHighDirectBaseMappedAdversaryImpl keyView edgeHigh input).run state.1
    pure (result.1,
      (result.2, state.2 ++ attackerActionFragment input result.1))

noncomputable def globalHighDirectTracedVerifierImpl :
    QueryImpl OracleWorld
      (StateT GlobalHighDirectTracedState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))) :=
  fun input => StateT.mk fun state =>
    (fun result => (result.1, (result.2, state.2))) <$>
      (globalHighDirectVerifierImpl keyView edgeHigh input).run state.1

theorem globalHighMonitoredMappedAdversaryImpl_support_actionTrace_eq
    (right : KeygenViewWithBaseHigh)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredTracedState)
    (result : (OracleWorld + SigningSpec).Range input ×
      GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((globalHighMonitoredMappedAdversaryImpl right input).run state)) :
    result.2.2 = state.2 ++ attackerActionFragment input result.1 := by
  unfold globalHighMonitoredMappedAdversaryImpl actionTracedStateImpl at hresult
  change result ∈ support (do
    let baseResult ←
      (globalHighMonitoredBaseMappedAdversaryImpl right input).run state.1
    pure (baseResult.1,
      (baseResult.2, state.2 ++ attackerActionFragment input baseResult.1)))
      at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨baseResult, _hbaseResult, hfinal⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  rfl

theorem map_globalHighMonitored_adversary_full_query
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → Digest)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredCausalState)
    (attackerTrace : AttackerActionTrace) :
    (fun result : (OracleWorld + SigningSpec).Range input ×
        GlobalMonitoredTracedState =>
      ((result.1, (result.2.1.causal, result.2.2)), result.2.1.trace)) <$>
        (globalHighMonitoredMappedAdversaryImpl
          ((keyView, base), edgeHigh) input).run (state, attackerTrace) =
      (fun result : (((OracleWorld + SigningSpec).Range input ×
          GlobalHighDirectTracedState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
          ((globalHighDirectTracedMappedAdversaryImpl keyView edgeHigh input
            ).run (state.causal, attackerTrace))).run := by
  let addAttackerTrace := fun result :
      (((OracleWorld + SigningSpec).Range input × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
    ((result.1.1,
      (result.1.2, attackerTrace ++ attackerActionFragment input result.1.1)),
      result.2)
  have herased :
      (fun result : (OracleWorld + SigningSpec).Range input ×
          GlobalMonitoredTracedState =>
        ((result.1, result.2.1.causal), result.2.1.trace)) <$>
          (globalHighMonitoredMappedAdversaryImpl
            ((keyView, base), edgeHigh) input).run (state, attackerTrace) =
        (fun result : (((OracleWorld + SigningSpec).Range input ×
            GlobalCausalHashState) ×
            RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
          (result.1, state.trace ++ result.2)) <$>
          (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
            ((globalHighDirectBaseMappedAdversaryImpl keyView edgeHigh input
              ).run state.causal)).run := by
    rw [map_globalHighMonitored_erased_base]
    rcases input with (n | hashInput) | request
    · unfold globalHighMonitoredBaseMappedAdversaryImpl globalHighDirectBaseMappedAdversaryImpl
        globalHighDirectOracleImpl globalHighDirectOracleExecution globalHighDirectUniformImpl
      exact map_monitorGlobalCausalTrace_projection _ state
    · unfold globalHighMonitoredBaseMappedAdversaryImpl globalHighDirectBaseMappedAdversaryImpl
        globalHighDirectOracleImpl globalHighDirectOracleExecution
      exact map_monitorGlobalCausalTrace_projection _ state
    · unfold globalHighMonitoredBaseMappedAdversaryImpl globalHighDirectBaseMappedAdversaryImpl
        globalHighDirectSigningImpl
      exact map_monitorGlobalCausalTrace_projection _ state
  have hlifted := congrArg (fun candidate => addAttackerTrace <$> candidate)
    herased
  simpa [addAttackerTrace, globalHighMonitoredMappedAdversaryImpl,
    actionTracedStateImpl, globalHighDirectTracedMappedAdversaryImpl,
    StateT.run_mk, Functor.map_map, Function.comp_def, simulateQ_bind,
    bind_map_left, List.append_assoc] using hlifted

theorem globalHighDirectTracedVerifierImpl_run_eq {α : Type _}
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Digest)
    (computation : OracleComp OracleWorld α)
    (initialState : GlobalHighDirectTracedState) :
    (simulateQ (globalHighDirectTracedVerifierImpl keyView edgeHigh)
        computation).run initialState =
      (fun result => (result.1, (result.2, initialState.2))) <$>
        (simulateQ (globalHighDirectVerifierImpl keyView edgeHigh)
          computation).run initialState.1 := by
  apply (StateLens.fst : StateLens GlobalHighDirectTracedState
    GlobalCausalHashState).simulateQ_run_eq
  intro input state
  rfl

noncomputable def globalHighMonitoredVerifierBaseImpl
    (right : KeygenViewWithBaseHigh) :
    QueryImpl OracleWorld (StateT GlobalMonitoredCausalState ProbComp) :=
  fun input => globalHighMonitoredBaseMappedAdversaryImpl right (.inl input)

theorem globalHighMonitoredVerifierImpl_run_eq {α : Type _}
    (right : KeygenViewWithBaseHigh)
    (computation : OracleComp OracleWorld α)
    (initialState : GlobalMonitoredTracedState) :
    (simulateQ (globalHighMonitoredVerifierImpl right)
        computation).run initialState =
      (fun result => (result.1, (result.2, initialState.2))) <$>
        (simulateQ (globalHighMonitoredVerifierBaseImpl right)
          computation).run initialState.1 := by
  apply (StateLens.fst : StateLens GlobalMonitoredTracedState
    GlobalMonitoredCausalState).simulateQ_run_eq
  intro input state
  rfl

theorem map_simulate_globalHighMonitored_verifier_full_projection {α : Type _}
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → Digest)
    (computation : OracleComp OracleWorld α)
    (state : GlobalMonitoredCausalState)
    (attackerTrace : AttackerActionTrace) :
    (fun result : α × GlobalMonitoredTracedState =>
      ((result.1, (result.2.1.causal, result.2.2)), result.2.1.trace)) <$>
        (simulateQ (globalHighMonitoredVerifierImpl
          ((keyView, base), edgeHigh)) computation).run
            (state, attackerTrace) =
      (fun result : ((α × GlobalHighDirectTracedState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
          ((simulateQ
            (globalHighDirectTracedVerifierImpl keyView edgeHigh)
            computation).run (state.causal, attackerTrace))).run := by
  let addAttackerTrace := fun result :
      ((α × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
    ((result.1.1, (result.1.2, attackerTrace)), result.2)
  have herased := map_simulate_globalHighMonitored_verifier_erased_projection
    keyView base edgeHigh computation state attackerTrace
  have hlifted := congrArg (fun candidate => addAttackerTrace <$> candidate)
    herased
  rw [globalHighMonitoredVerifierImpl_run_eq] at hlifted
  rw [globalHighMonitoredVerifierImpl_run_eq]
  rw [globalHighDirectTracedVerifierImpl_run_eq]
  simpa [addAttackerTrace, Functor.map_map, Function.comp_def,
    simulateQ_map, bind_map_left] using hlifted

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalFirstLaneExperiment.lean
section

@[expose] public section

/-!
# The causal simulation in the first-lane oracle

The adversary's and the signer's oracles of the causal simulation
(`globalHighDirectOracleExecution`, `globalFilteredCausalSigningQuery`), rewritten into the
first-lane oracle over the global chain values (`GlobalFirstLaneWorld`): an adversary's fresh hash
query at an encoding input becomes an encoding query (`globalFirstLaneOracleImpl`), the signer's
fresh encoding query an encoding signing attempt (`globalFirstLaneSigningImpl`), and every other
query keeps its reveals and probes. An adversary's hash query costs at most one hazard and a signing
request none (`globalFirstLaneOracleImpl_hazardBound`, `globalFirstLaneSigningImpl_hazardBound`).
Answering the encoding queries with uniform outputs (`globalFirstLaneErase`) gives back the causal
simulation's oracles (`globalFirstLaneOracleErasure`, `globalFirstLaneErase_directSigningImpl`), and
the eager trace's chain actions are the reveal-probe trace of the erased run
(`simulate_globalFirstLaneEagerTrace_chainProjection`). On the game side,
`cappedDetailedGameWithKeygenCacheAndBothTraces` runs the detailed game with both the encoding trace
and the attacker's action trace, and projects to the game with the encoding trace alone
(`cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq`).
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

variable (table : GlobalChainValueIndex → Digest) (keyView : ProgrammedGlobalChainKeygenView)
  (edgeHigh : GlobalChainEdgeIndex → Digest)

abbrev GlobalFirstLaneWorld :=
  FirstLaneOracleSimulation.World GlobalChainValueIndex

def globalFirstLaneRevealProbeImpl :
    QueryImpl (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (OracleComp GlobalFirstLaneWorld) := fun input =>
  match input with
  | .uniform n => FirstLaneOracleSimulation.uniformQuery n
  | .probe index target => FirstLaneOracleSimulation.probeQuery index target
  | .reveal index => FirstLaneOracleSimulation.revealQuery index

def globalFirstLaneLiftRevealProbe {α : Type _}
    (computation : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α) :
    OracleComp GlobalFirstLaneWorld α :=
  simulateQ globalFirstLaneRevealProbeImpl computation

noncomputable def globalFirstLaneFreshEncodingQuery
    (kind : EncodingSampleKind) (leafIndex : LeafIndex) (input : HashInput)
    (state : GlobalCausalHashState) :
    OracleComp GlobalFirstLaneWorld (HashOutput × GlobalCausalHashState) := do
  let output ← match kind with
    | .query => FirstLaneOracleSimulation.encodingQuery leafIndex
    | .sign => FirstLaneOracleSimulation.encodingSignAttemptQuery leafIndex
    | .side => FirstLaneOracleSimulation.liftProbComp uniformHashOutput
  pure (output, state.setCache (state.cache.cacheQuery input output))

@[irreducible]
noncomputable def globalFirstLaneAttackerHashQueryAtLeafIndex
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex) :
    OracleComp GlobalFirstLaneWorld (HashOutput × GlobalCausalHashState) :=
  let recorded := globalCausalRecordedState secretKey input state
  match state.cache input with
  | some output => pure (output, recorded)
  | none => globalFirstLaneFreshEncodingQuery .query leafIndex input recorded

@[irreducible]
noncomputable def globalFirstLaneAttackerHashQueryByLeafIndex
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) : Option LeafIndex →
      OracleComp GlobalFirstLaneWorld (HashOutput × GlobalCausalHashState)
  | some leafIndex => globalFirstLaneAttackerHashQueryAtLeafIndex secretKey input state leafIndex
  | none =>
      globalFirstLaneLiftRevealProbe
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run state)

@[irreducible]
noncomputable def globalFirstLaneAttackerHashQueryFromHighRun
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput) :
    GlobalCausalHashState →
      OracleComp GlobalFirstLaneWorld (HashOutput × GlobalCausalHashState) :=
  fun state => globalFirstLaneAttackerHashQueryByLeafIndex high secretKey input state
    (encodingInputLeafIndex? secretKey.parameter input)

theorem globalFirstLaneAttackerHashQueryFromHighRun_eq_some
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex)
    (hleafIndex : encodingInputLeafIndex? secretKey.parameter input = some leafIndex) :
    globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state =
      globalFirstLaneAttackerHashQueryAtLeafIndex secretKey input state leafIndex := by
  unfold globalFirstLaneAttackerHashQueryFromHighRun
  rw [hleafIndex]
  unfold globalFirstLaneAttackerHashQueryByLeafIndex
  rfl

theorem globalFirstLaneAttackerHashQueryFromHighRun_eq_none
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hleafIndex : encodingInputLeafIndex? secretKey.parameter input = none) :
    globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state =
      globalFirstLaneLiftRevealProbe
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run state) := by
  unfold globalFirstLaneAttackerHashQueryFromHighRun
  rw [hleafIndex]
  unfold globalFirstLaneAttackerHashQueryByLeafIndex
  rfl

theorem globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex) (output : HashOutput)
    (hcache : state.cache input = some output) :
    globalFirstLaneAttackerHashQueryAtLeafIndex secretKey input state leafIndex =
      pure (output, globalCausalRecordedState secretKey input state) := by
  unfold globalFirstLaneAttackerHashQueryAtLeafIndex
  rw [hcache]

theorem globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex)
    (hcache : state.cache input = none) :
    globalFirstLaneAttackerHashQueryAtLeafIndex secretKey input state leafIndex =
      globalFirstLaneFreshEncodingQuery .query leafIndex input
        (globalCausalRecordedState secretKey input state) := by
  unfold globalFirstLaneAttackerHashQueryAtLeafIndex
  rw [hcache]

noncomputable def globalFirstLaneEncodingHashQuery
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp GlobalFirstLaneWorld (HashOutput × GlobalCausalHashState) :=
  let input := Concrete.CacheView.encodingInput secretKey.parameter leafIndex
    (message, randomness)
  match state.cache input with
  | some output => pure (output, state)
  | none => globalFirstLaneFreshEncodingQuery .sign leafIndex input state

noncomputable def globalFirstLaneSigningAttempt
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp GlobalFirstLaneWorld
      (Option Signature × GlobalCausalHashState) := do
  let encoded ← globalFirstLaneEncodingHashQuery keyView.secretKey
    request.leafIndex request.message randomness state
  match TargetSum.decodeDigest (truncateHash encoded.1) with
  | none => pure (none, encoded.2)
  | some encoding => do
      let result ← globalFirstLaneLiftRevealProbe
        ((revealGlobalSignature keyView.secretKey.topSigned request encoding
          (Concrete.CacheReplay.signWithEncoding keyView.cache keyView.secretKey
            request.leafIndex randomness encoding)).run encoded.2)
      pure (some result.1, result.2)

noncomputable def globalFirstLaneSignBoundedAttempts
    (keyView : ProgrammedGlobalChainKeygenView) (request : SignRequest) (base : Randomness) :
    Nat → Nat → GlobalCausalHashState →
    OracleComp GlobalFirstLaneWorld
      (Option Signature × GlobalCausalHashState)
  | 0, _trial, state => pure (none, state)
  | attempts + 1, trial, state => do
      let result ← globalFirstLaneSigningAttempt keyView request
        (base + BitVec.ofNat randomnessBits trial) state
      match result.1 with
      | some signature => pure (some signature, result.2)
      | none =>
          globalFirstLaneSignBoundedAttempts keyView request base attempts (trial + 1) result.2

noncomputable def globalFirstLaneSigningQuery
    (request : SignRequest) (state : GlobalCausalHashState) :
    OracleComp GlobalFirstLaneWorld
      (Option Signature × GlobalCausalHashState) := do
  let base ← FirstLaneOracleSimulation.liftProbComp Concrete.signingRandomness
  let result ← globalFirstLaneSignBoundedAttempts keyView request base signingAttemptLimit 0
    state
  pure (topSignedResult keyView request result)

def globalFirstLaneUniformImpl :
    QueryImpl unifSpec
      (StateT GlobalCausalHashState
        (OracleComp GlobalFirstLaneWorld)) := fun n state => do
  let output ← FirstLaneOracleSimulation.uniformQuery n
  pure (output, state)

noncomputable abbrev globalFirstLaneHashFromHighImpl
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) :
    QueryImpl HashSpec
      (StateT GlobalCausalHashState
        (OracleComp GlobalFirstLaneWorld)) :=
  fun input state =>
    globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state

noncomputable abbrev globalFirstLaneHashImpl :
    QueryImpl HashSpec
      (StateT GlobalCausalHashState
        (OracleComp GlobalFirstLaneWorld)) :=
  globalFirstLaneHashFromHighImpl
    (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey

noncomputable def globalFirstLaneOracleExecution
    (input : OracleWorld.Domain) (state : GlobalCausalHashState) :
    OracleComp GlobalFirstLaneWorld
      (OracleWorld.Range input × GlobalCausalHashState) :=
  match input with
  | .inl n => (globalFirstLaneUniformImpl n).run state
  | .inr hashInput =>
      globalFirstLaneAttackerHashQueryFromHighRun
        (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey hashInput
          state

noncomputable def globalFirstLaneOracleImpl :
    QueryImpl OracleWorld
      (StateT GlobalCausalHashState
        (OracleComp GlobalFirstLaneWorld)) :=
  fun input state => globalFirstLaneOracleExecution keyView edgeHigh input state

noncomputable def globalFirstLaneSigningImpl :
    QueryImpl SigningSpec
      (StateT GlobalCausalHashState
        (OracleComp GlobalFirstLaneWorld)) :=
  globalFirstLaneSigningQuery keyView

noncomputable def globalFirstLaneVerifierImpl :
    QueryImpl OracleWorld
      (StateT GlobalCausalHashState
        (OracleComp GlobalFirstLaneWorld)) :=
  globalFirstLaneOracleImpl keyView edgeHigh

theorem globalFirstLaneUniformQuery_hazardBound (n : Nat) :
    (FirstLaneOracleSimulation.uniformQuery
      (Index := GlobalChainValueIndex) n).IsQueryBoundP
        FirstLaneOracleSimulation.IsHazardQuery 0 := by
  rw [FirstLaneOracleSimulation.uniformQuery,
    OracleComp.isQueryBoundP_query_iff]
  simp [FirstLaneOracleSimulation.IsHazardQuery]

theorem globalFirstLaneEncodingQuery_hazardBound (leafIndex : LeafIndex) :
    (FirstLaneOracleSimulation.encodingQuery
      (Index := GlobalChainValueIndex) leafIndex).IsQueryBoundP
        FirstLaneOracleSimulation.IsHazardQuery 1 := by
  rw [FirstLaneOracleSimulation.encodingQuery,
    OracleComp.isQueryBoundP_query_iff]
  simp [FirstLaneOracleSimulation.IsHazardQuery]

theorem globalFirstLaneEncodingSignAttemptQuery_hazardBound (leafIndex : LeafIndex) :
    (FirstLaneOracleSimulation.encodingSignAttemptQuery
      (Index := GlobalChainValueIndex) leafIndex).IsQueryBoundP
        FirstLaneOracleSimulation.IsHazardQuery 0 := by
  rw [FirstLaneOracleSimulation.encodingSignAttemptQuery,
    OracleComp.isQueryBoundP_query_iff]
  simp [FirstLaneOracleSimulation.IsHazardQuery]

theorem globalFirstLaneProbeQuery_hazardBound
    (index : GlobalChainValueIndex) (target : Digest) :
    (FirstLaneOracleSimulation.probeQuery index target).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery 1 := by
  rw [FirstLaneOracleSimulation.probeQuery,
    OracleComp.isQueryBoundP_query_iff]
  simp [FirstLaneOracleSimulation.IsHazardQuery]

theorem globalFirstLaneRevealQuery_hazardBound
    (index : GlobalChainValueIndex) :
    (FirstLaneOracleSimulation.revealQuery index).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery 0 := by
  rw [FirstLaneOracleSimulation.revealQuery,
    OracleComp.isQueryBoundP_query_iff]
  simp [FirstLaneOracleSimulation.IsHazardQuery]

theorem globalFirstLaneLiftProbComp_hazardBound {α : Type _}
    (computation : ProbComp α) :
    (FirstLaneOracleSimulation.liftProbComp
      (Index := GlobalChainValueIndex) computation).IsQueryBoundP
        FirstLaneOracleSimulation.IsHazardQuery 0 := by
  unfold FirstLaneOracleSimulation.liftProbComp
  apply OracleComp.IsQueryBoundP.simulateQ_of_step
    (p := fun _ : unifSpec.Domain => False)
    (q := FirstLaneOracleSimulation.IsHazardQuery)
    (OracleComp.isQueryBoundP_false computation 0)
  · intro input hfalse
    exact hfalse.elim
  · intro input _
    exact globalFirstLaneUniformQuery_hazardBound input

theorem globalFirstLaneLiftRevealProbe_hazardBound {α : Type _}
    (computation : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α)
    (fuel : Nat)
    (hbound : computation.IsQueryBoundP
      RevealProbeOracleSimulation.IsProbeQuery fuel) :
    (globalFirstLaneLiftRevealProbe computation).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery fuel := by
  unfold globalFirstLaneLiftRevealProbe
  apply OracleComp.IsQueryBoundP.simulateQ_of_step hbound
  · intro input hprobe
    cases input with
    | uniform n => simp [RevealProbeOracleSimulation.IsProbeQuery] at hprobe
    | probe index target => exact globalFirstLaneProbeQuery_hazardBound index target
    | reveal index => simp [RevealProbeOracleSimulation.IsProbeQuery] at hprobe
  · intro input hnotProbe
    cases input with
    | uniform n => exact globalFirstLaneUniformQuery_hazardBound n
    | probe index target =>
        simp [RevealProbeOracleSimulation.IsProbeQuery] at hnotProbe
    | reveal index => exact globalFirstLaneRevealQuery_hazardBound index

theorem globalFirstLaneFreshEncodingQuery_hazardBound
    (kind : EncodingSampleKind) (leafIndex : LeafIndex) (input : HashInput)
    (state : GlobalCausalHashState) :
    (globalFirstLaneFreshEncodingQuery kind leafIndex input state).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery
        (if kind = .query then 1 else 0) := by
  unfold globalFirstLaneFreshEncodingQuery
  cases kind with
  | side =>
      apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (globalFirstLaneLiftProbComp_hazardBound uniformHashOutput)
      intro output _
      exact OracleComp.isQueryBoundP_pure
        (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0
  | query =>
      apply OracleComp.isQueryBoundP_bind (n := 1) (m := 0)
        (globalFirstLaneEncodingQuery_hazardBound leafIndex)
      intro output _
      exact OracleComp.isQueryBoundP_pure
        (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0
  | sign =>
      apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (globalFirstLaneEncodingSignAttemptQuery_hazardBound leafIndex)
      intro output _
      exact OracleComp.isQueryBoundP_pure
        (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem globalFirstLaneAttackerHashQueryFromHigh_hazardBound
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    (globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery 1 := by
  cases hleafIndex : encodingInputLeafIndex? secretKey.parameter input with
  | none =>
      rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_none high secretKey
        input state hleafIndex]
      exact globalFirstLaneLiftRevealProbe_hazardBound
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run state) 1
        (globalCausalAttackerHashQueryFromHigh_isProbeQueryBoundP high secretKey
          input state)
  | some leafIndex =>
      rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some high secretKey
        input state leafIndex hleafIndex]
      cases hcache : state.cache input with
      | none =>
          rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh secretKey input
            state leafIndex hcache]
          exact globalFirstLaneFreshEncodingQuery_hazardBound .query leafIndex
            input (globalCausalRecordedState secretKey input state)
      | some output =>
          rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached secretKey input
            state leafIndex output hcache]
          exact (OracleComp.isQueryBoundP_pure
            (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0).mono (by omega)

theorem globalFirstLaneEncodingHashQuery_hazardBound
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState) :
    (globalFirstLaneEncodingHashQuery secretKey leafIndex message randomness state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery 0 := by
  unfold globalFirstLaneEncodingHashQuery
  let input := Concrete.CacheView.encodingInput secretKey.parameter leafIndex
    (message, randomness)
  change (match state.cache input with
    | some output => pure (output, state)
    | none => globalFirstLaneFreshEncodingQuery .sign leafIndex input state
    ).IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery 0
  cases hcache : state.cache input with
  | none =>
      exact globalFirstLaneFreshEncodingQuery_hazardBound .sign leafIndex input state
  | some output =>
      exact OracleComp.isQueryBoundP_pure
        (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem globalFirstLaneSigningAttempt_hazardBound
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    (globalFirstLaneSigningAttempt keyView request randomness state).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery 0 := by
  unfold globalFirstLaneSigningAttempt
  apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
    (globalFirstLaneEncodingHashQuery_hazardBound keyView.secretKey
      request.leafIndex request.message randomness state)
  intro encoded _
  cases hdecode : TargetSum.decodeDigest (truncateHash encoded.1) with
  | none =>
      exact OracleComp.isQueryBoundP_pure
        (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0
  | some encoding =>
      apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
      · apply globalFirstLaneLiftRevealProbe_hazardBound
        exact revealGlobalSignature_run_isProbeQueryBoundP keyView.secretKey.topSigned request
          encoding (Concrete.CacheReplay.signWithEncoding keyView.cache
            keyView.secretKey request.leafIndex randomness encoding) encoded.2
      · intro result _
        exact OracleComp.isQueryBoundP_pure
          (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem globalFirstLaneSignBoundedAttempts_hazardBound
    (attempts trial : Nat) (base : Randomness) (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState) :
    (globalFirstLaneSignBoundedAttempts keyView request base attempts trial state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery 0 := by
  induction attempts generalizing trial state with
  | zero =>
      exact OracleComp.isQueryBoundP_pure
        (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0
  | succ attempts ih =>
      rw [globalFirstLaneSignBoundedAttempts]
      apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (globalFirstLaneSigningAttempt_hazardBound keyView request _ state)
      intro result _
      cases hsignature : result.1 with
      | none =>
          exact ih (trial + 1) result.2
      | some signature =>
          exact OracleComp.isQueryBoundP_pure
            (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem globalFirstLaneSigningQuery_hazardBound
    (request : SignRequest) (state : GlobalCausalHashState) :
    (globalFirstLaneSigningQuery keyView request state).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery 0 := by
  unfold globalFirstLaneSigningQuery
  apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
    (globalFirstLaneLiftProbComp_hazardBound Concrete.signingRandomness)
  intro base _
  apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
    (globalFirstLaneSignBoundedAttempts_hazardBound signingAttemptLimit 0 base
      keyView request state)
  intro result _
  exact OracleComp.isQueryBoundP_pure
    (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem globalFirstLaneUniformImpl_hazardBound
    (n : Nat) (state : GlobalCausalHashState) :
    ((globalFirstLaneUniformImpl n).run state).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery 0 := by
  unfold globalFirstLaneUniformImpl
  apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
    (globalFirstLaneUniformQuery_hazardBound n)
  intro output _
  exact OracleComp.isQueryBoundP_pure
    (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem globalFirstLaneOracleExecution_hazardBound
    (input : OracleWorld.Domain) (state : GlobalCausalHashState) :
    (globalFirstLaneOracleExecution keyView edgeHigh input state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery
        (if input matches .inr _ then 1 else 0) := by
  cases input with
  | inl n =>
      exact globalFirstLaneUniformImpl_hazardBound n state
  | inr input =>
      exact globalFirstLaneAttackerHashQueryFromHigh_hazardBound
        (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey input state

theorem globalFirstLaneOracleImpl_hazardBound
    (input : OracleWorld.Domain) (state : GlobalCausalHashState) :
    ((globalFirstLaneOracleImpl keyView edgeHigh input).run state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery
        (if input matches .inr _ then 1 else 0) :=
  globalFirstLaneOracleExecution_hazardBound keyView edgeHigh input state

theorem globalFirstLaneSigningImpl_hazardBound
    (request : SigningSpec.Domain) (state : GlobalCausalHashState) :
    ((globalFirstLaneSigningImpl keyView request).run state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery 0 :=
  globalFirstLaneSigningQuery_hazardBound keyView request state

noncomputable def globalFirstLaneEraseImpl :
    QueryImpl GlobalFirstLaneWorld
      (OracleComp
        (RevealProbeOracleSimulation.World GlobalChainValueIndex)) := fun input =>
  match input with
  | .uniform n => RevealProbeOracleSimulation.uniformQuery n
  | .encodingQuery _ =>
      RevealProbeOracleSimulation.liftProbComp uniformHashOutput
  | .encodingSignAttempt _ =>
      RevealProbeOracleSimulation.liftProbComp uniformHashOutput
  | .probe index target => RevealProbeOracleSimulation.probeQuery index target
  | .reveal index => RevealProbeOracleSimulation.revealQuery index

noncomputable def globalFirstLaneErase {α : Type _}
    (computation : OracleComp GlobalFirstLaneWorld α) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex) α :=
  simulateQ globalFirstLaneEraseImpl computation

abbrev GlobalFirstLaneErases {α : Type _}
    (source : OracleComp GlobalFirstLaneWorld α)
    (target : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α) : Prop :=
  globalFirstLaneErase source = target

theorem GlobalFirstLaneErases.bind {α β : Type} {source : OracleComp GlobalFirstLaneWorld α}
    {target : OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex) α}
    {nextSource : α → OracleComp GlobalFirstLaneWorld β}
    {nextTarget : α → OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex) β}
    (hsource : GlobalFirstLaneErases source target)
    (hnext : ∀ result, GlobalFirstLaneErases (nextSource result)
      (nextTarget result)) :
    GlobalFirstLaneErases (source >>= nextSource) (target >>= nextTarget) := by
  change globalFirstLaneErase (source >>= nextSource) = target >>= nextTarget
  rw [globalFirstLaneErase, simulateQ_bind]
  change globalFirstLaneErase source >>= _ = _
  rw [hsource]
  apply bind_congr
  exact hnext

theorem GlobalFirstLaneErases.pure {α : Type _} (result : α) :
    GlobalFirstLaneErases (pure result) (pure result) := by
  unfold GlobalFirstLaneErases
  simp [globalFirstLaneErase]

theorem globalFirstLaneErases_simulateQ_run {ι : Type _} {spec : OracleSpec ι} {stateType α : Type}
    (sourceImpl : QueryImpl spec
      (StateT stateType (OracleComp GlobalFirstLaneWorld)))
    (targetImpl : QueryImpl spec
      (StateT stateType
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))))
    (himpl : ∀ input state,
      GlobalFirstLaneErases ((sourceImpl input).run state)
        ((targetImpl input).run state))
    (computation : OracleComp spec α) (state : stateType) :
    GlobalFirstLaneErases
      ((simulateQ sourceImpl computation).run state)
      ((simulateQ targetImpl computation).run state) := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure result => exact GlobalFirstLaneErases.pure _
  | query_bind input next ih =>
      simp only [simulateQ_query_bind, StateT.run_bind]
      apply (himpl input state).bind
      intro result
      exact ih result.1 result.2

theorem globalFirstLaneErase_liftProbComp {α : Type _} (computation : ProbComp α) :
    globalFirstLaneErase
      (FirstLaneOracleSimulation.liftProbComp
        (Index := GlobalChainValueIndex) computation) =
    RevealProbeOracleSimulation.liftProbComp computation := by
  unfold globalFirstLaneErase FirstLaneOracleSimulation.liftProbComp
    RevealProbeOracleSimulation.liftProbComp
  rw [← QueryImpl.simulateQ_compose]
  congr 1

theorem globalFirstLaneErases_liftProbComp {α : Type _} (computation : ProbComp α) :
    GlobalFirstLaneErases
      (FirstLaneOracleSimulation.liftProbComp
        (Index := GlobalChainValueIndex) computation)
      (RevealProbeOracleSimulation.liftProbComp computation) :=
  globalFirstLaneErase_liftProbComp computation

theorem globalFirstLaneErases_uniformQuery (n : Nat) :
    GlobalFirstLaneErases
      (FirstLaneOracleSimulation.uniformQuery
        (Index := GlobalChainValueIndex) n)
      (RevealProbeOracleSimulation.uniformQuery
        (Index := GlobalChainValueIndex) n) := by
  unfold GlobalFirstLaneErases
  simp [globalFirstLaneErase, globalFirstLaneEraseImpl,
    FirstLaneOracleSimulation.uniformQuery,
    RevealProbeOracleSimulation.uniformQuery]

theorem globalFirstLaneErase_liftRevealProbe {α : Type _}
    (computation : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α) :
    globalFirstLaneErase (globalFirstLaneLiftRevealProbe computation) =
      computation := by
  unfold globalFirstLaneErase globalFirstLaneLiftRevealProbe
  rw [← QueryImpl.simulateQ_compose]
  have himpl : globalFirstLaneEraseImpl ∘ₛ globalFirstLaneRevealProbeImpl =
      QueryImpl.id'
        (RevealProbeOracleSimulation.World GlobalChainValueIndex) := by
    funext input
    cases input <;>
      simp [globalFirstLaneEraseImpl, globalFirstLaneRevealProbeImpl,
        FirstLaneOracleSimulation.uniformQuery,
        RevealProbeOracleSimulation.uniformQuery,
        FirstLaneOracleSimulation.probeQuery,
        RevealProbeOracleSimulation.probeQuery,
        FirstLaneOracleSimulation.revealQuery,
        RevealProbeOracleSimulation.revealQuery, QueryImpl.id']
  rw [himpl]
  simp

theorem globalFirstLaneErases_liftRevealProbe {α : Type _}
    (computation : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α) :
    GlobalFirstLaneErases (globalFirstLaneLiftRevealProbe computation)
      computation :=
  globalFirstLaneErase_liftRevealProbe computation

theorem GlobalFirstLaneErases.of_eq_liftRevealProbe {α : Type _}
    (source : OracleComp GlobalFirstLaneWorld α)
    (target : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α)
    (hsource : source = globalFirstLaneLiftRevealProbe target) :
    GlobalFirstLaneErases source target := by
  rw [hsource]
  exact globalFirstLaneErases_liftRevealProbe target

noncomputable def globalFirstLaneErasedFreshQuery
    (input : HashInput) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (HashOutput × GlobalCausalHashState) := do
  let output ← RevealProbeOracleSimulation.liftProbComp uniformHashOutput
  pure (output, state.setCache (state.cache.cacheQuery input output))

theorem globalFirstLaneErase_freshEncodingQuery
    (kind : EncodingSampleKind) (leafIndex : LeafIndex) (input : HashInput)
    (state : GlobalCausalHashState) :
    globalFirstLaneErase
      (globalFirstLaneFreshEncodingQuery kind leafIndex input state) =
      globalFirstLaneErasedFreshQuery input state := by
  unfold globalFirstLaneErasedFreshQuery
  unfold globalFirstLaneFreshEncodingQuery
  cases kind with
  | side =>
      change globalFirstLaneErase
        (FirstLaneOracleSimulation.liftProbComp uniformHashOutput >>= fun output =>
          pure (output,
            state.setCache (state.cache.cacheQuery input output))) = _
      rw [globalFirstLaneErase, simulateQ_bind]
      change globalFirstLaneErase
          (FirstLaneOracleSimulation.liftProbComp uniformHashOutput) >>= _ = _
      rw [globalFirstLaneErase_liftProbComp]
      simp
  | query =>
      simp [globalFirstLaneErase, globalFirstLaneEraseImpl,
        FirstLaneOracleSimulation.encodingQuery]
  | sign =>
      simp [globalFirstLaneErase, globalFirstLaneEraseImpl,
        FirstLaneOracleSimulation.encodingSignAttemptQuery]

@[simp]
theorem globalFirstLane_globalLeafInputData_encodingInput
    (parameter : PublicParameter) (leafIndex : LeafIndex)
    (payload : Message × Randomness) :
    globalLeafInputData? parameter
      (Concrete.CacheView.encodingInput parameter leafIndex payload) = none := by
  unfold globalLeafInputData?
  split
  · rename_i hexists
    obtain ⟨data, hdata⟩ := hexists
    have hdomain := domain_eq_of_tweakableHashInput_eq parameter hdata.symm
    generalize data.leafIndex = key at hdomain
    cases key <;> cases hdomain
  · rfl

theorem globalFirstLaneErase_attackerHashQueryFromHigh_encoding_cached
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (payload : Message × Randomness)
    (state : GlobalCausalHashState) (output : HashOutput)
    (hcache : state.cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
        some output) :
    globalFirstLaneErase
      (globalFirstLaneAttackerHashQueryFromHighRun high secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          state) =
      ((globalCausalAttackerHashQueryFromHigh high secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          ).run state) := by
  rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some high secretKey
    (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) state
    leafIndex (encodingInputLeafIndex?_encodingInput secretKey.parameter leafIndex payload)]
  rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ _ hcache]
  have hplan : globalFilteredCausalAttackerHashPlan secretKey
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
        state = .cached output := by
    rw [globalFilteredCausalAttackerHashPlan, hcache]
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan]
  change globalFirstLaneErase
      (pure (output, globalCausalRecordedState secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          state)) = _
  simp [globalFirstLaneErase]

theorem globalFirstLaneErase_attackerHashQueryFromHigh_encoding_fresh_source
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (payload : Message × Randomness)
    (state : GlobalCausalHashState)
    (hcache : state.cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
        none) :
    globalFirstLaneErase
      (globalFirstLaneAttackerHashQueryFromHighRun high secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          state) = globalFirstLaneErasedFreshQuery
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
        (globalCausalRecordedState secretKey
          (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
            state) := by
  rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some high secretKey
    (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) state
    leafIndex (encodingInputLeafIndex?_encodingInput secretKey.parameter leafIndex payload)]
  rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ hcache]
  rw [globalFirstLaneErase_freshEncodingQuery]

theorem globalCausalHashQuery_eq_globalFirstLaneErasedFreshQuery
    (input : HashInput) (state : GlobalCausalHashState)
    (hcache : state.cache input = none) :
    (globalCausalHashQuery input).run state =
      globalFirstLaneErasedFreshQuery input state := by
  rw [globalCausalHashQuery_run,
    randomOracle_run_none_eq_uniformHashOutput _ _ hcache]
  unfold globalFirstLaneErasedFreshQuery
  simp [RevealProbeOracleSimulation.liftProbComp, simulateQ_map,
    Functor.map_map]

theorem globalCausalAttackerHashQueryFromHigh_fresh_eq_hashQuery
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .fresh) :
    (globalCausalAttackerHashQueryFromHigh high secretKey input).run state =
      (globalCausalHashQuery input).run
        (globalCausalRecordedState secretKey input state) := by
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan]

theorem globalCausalAttackerHashQueryFromHigh_fresh_eq_erasedFresh
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .fresh)
    (hcache : state.cache input = none) :
    (globalCausalAttackerHashQueryFromHigh high secretKey input).run state =
      globalFirstLaneErasedFreshQuery input
        (globalCausalRecordedState secretKey input state) :=
  (globalCausalAttackerHashQueryFromHigh_fresh_eq_hashQuery high secretKey input
    state hplan).trans
      (globalCausalHashQuery_eq_globalFirstLaneErasedFreshQuery input
        (globalCausalRecordedState secretKey input state) (by simpa using hcache))

theorem globalFirstLaneErase_attackerHashQueryFromHigh_encoding_fresh_target
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (payload : Message × Randomness)
    (state : GlobalCausalHashState)
    (hcache : state.cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
        none) :
    ((globalCausalAttackerHashQueryFromHigh high secretKey
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
        ).run state) = globalFirstLaneErasedFreshQuery
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
      (globalCausalRecordedState secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          state) := by
  let input := Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload
  change (globalCausalAttackerHashQueryFromHigh high secretKey input).run state =
    globalFirstLaneErasedFreshQuery input
      (globalCausalRecordedState secretKey input state)
  have hcache' : state.cache input = none := by simpa [input] using hcache
  have hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .fresh := by
    apply globalFilteredCausalAttackerHashPlan_eq_ordinaryFresh secretKey state
      input hcache'
    · simp [input]
    · simp [input]
  exact globalCausalAttackerHashQueryFromHigh_fresh_eq_erasedFresh high secretKey
    input state hplan hcache'

theorem globalFirstLaneErase_attackerHashQueryFromHigh_encoding_fresh
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (payload : Message × Randomness)
    (state : GlobalCausalHashState)
    (hcache : state.cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) =
        none) :
    globalFirstLaneErase
      (globalFirstLaneAttackerHashQueryFromHighRun high secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          state) =
      ((globalCausalAttackerHashQueryFromHigh high secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          ).run state) := by
  rw [globalFirstLaneErase_attackerHashQueryFromHigh_encoding_fresh_source
    high secretKey leafIndex payload state hcache]
  exact (globalFirstLaneErase_attackerHashQueryFromHigh_encoding_fresh_target
    high secretKey leafIndex payload state hcache).symm

theorem globalFirstLaneErase_attackerHashQueryFromHigh_encoding
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (leafIndex : LeafIndex) (payload : Message × Randomness)
    (state : GlobalCausalHashState) :
    GlobalFirstLaneErases (α := HashOutput × GlobalCausalHashState)
      (globalFirstLaneAttackerHashQueryFromHighRun high secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          state)
      ((globalCausalAttackerHashQueryFromHigh high secretKey
        (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload)
          ).run state) := by
  unfold GlobalFirstLaneErases
  cases hcache : state.cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex payload) with
  | some output =>
      exact globalFirstLaneErase_attackerHashQueryFromHigh_encoding_cached
        high secretKey leafIndex payload state output hcache
  | none =>
      exact globalFirstLaneErase_attackerHashQueryFromHigh_encoding_fresh
        high secretKey leafIndex payload state hcache

noncomputable def globalFirstLaneErasedEncodingHashQuery
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (HashOutput × GlobalCausalHashState) := do
  let input := Concrete.CacheView.encodingInput secretKey.parameter leafIndex
    (message, randomness)
  let result ← RevealProbeOracleSimulation.liftProbComp
    ((randomOracle input).run state.cache)
  pure (result.1, state.setCache result.2)

theorem globalFirstLaneErase_encodingHashQuery
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases (α := HashOutput × GlobalCausalHashState)
      (globalFirstLaneEncodingHashQuery secretKey leafIndex message randomness state)
      (globalFirstLaneErasedEncodingHashQuery secretKey leafIndex message randomness
        state) := by
  unfold GlobalFirstLaneErases
  unfold globalFirstLaneEncodingHashQuery
  unfold globalFirstLaneErasedEncodingHashQuery
  dsimp only
  cases hcache : state.cache
      (Concrete.CacheView.encodingInput secretKey.parameter leafIndex
        (message, randomness)) with
  | some output =>
      simp [hcache, randomOracle, globalFirstLaneErase,
        RevealProbeOracleSimulation.liftProbComp,
        GlobalCausalHashState.setCache]
  | none =>
      simp only
      rw [globalFirstLaneErase_freshEncodingQuery]
      unfold globalFirstLaneErasedFreshQuery
      rw [randomOracle_run_none_eq_uniformHashOutput _ _ hcache]
      simp [RevealProbeOracleSimulation.liftProbComp, simulateQ_map,
        Functor.map_map, GlobalCausalHashState.setCache]

noncomputable def globalFirstLaneErasedEncodingDigestQuery
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (Digest × GlobalCausalHashState) := do
  let result ← globalFirstLaneErasedEncodingHashQuery secretKey leafIndex message
    randomness state
  pure (truncateHash result.1, result.2)

noncomputable def globalFirstLaneOriginalEncodingDigestQuery
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (Digest × GlobalCausalHashState) := do
  let result ← RevealProbeOracleSimulation.liftProbComp
    ((simulateQ randomOracle
      (Concrete.encodingHash secretKey.parameter leafIndex message randomness)).run
        state.cache)
  pure (result.1, state.setCache result.2)

theorem globalFirstLaneErasedEncodingDigestQuery_eq_original
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState) :
    globalFirstLaneErasedEncodingDigestQuery secretKey leafIndex message randomness
      state =
    globalFirstLaneOriginalEncodingDigestQuery secretKey leafIndex message randomness
      state := by
  simp [globalFirstLaneErasedEncodingDigestQuery,
    globalFirstLaneErasedEncodingHashQuery,
    globalFirstLaneOriginalEncodingDigestQuery, Concrete.encodingHash,
    Concrete.tweakableHash, Concrete.oracleHash, Concrete.CacheView.encodingInput,
    RevealProbeOracleSimulation.liftProbComp,
    map_eq_bind_pure_comp, GlobalCausalHashState.setCache]

theorem globalFirstLaneOriginalEncodingDigestQuery_bind {α : Type _}
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState)
    (next : Digest × GlobalCausalHashState →
      OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex) α) :
    globalFirstLaneOriginalEncodingDigestQuery secretKey leafIndex message
        randomness state >>= next =
      RevealProbeOracleSimulation.liftProbComp
          ((simulateQ randomOracle
            (Concrete.encodingHash secretKey.parameter leafIndex message
              randomness)).run state.cache) >>= fun encoded =>
        next (encoded.1, state.setCache encoded.2) := by
  simp [globalFirstLaneOriginalEncodingDigestQuery]

noncomputable def globalFirstLaneErasedSigningAttemptRaw
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (Option Signature × GlobalCausalHashState) := do
  let encoded ← globalFirstLaneErasedEncodingHashQuery keyView.secretKey
    request.leafIndex request.message randomness state
  match TargetSum.decodeDigest (truncateHash encoded.1) with
  | none => pure (none, encoded.2)
  | some encoding => do
      let result ← (revealGlobalSignature keyView.secretKey.topSigned request encoding
        (Concrete.CacheReplay.signWithEncoding keyView.cache keyView.secretKey
          request.leafIndex randomness encoding)).run encoded.2
      pure (some result.1, result.2)

theorem globalFirstLaneErase_signingAttempt_raw
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      (globalFirstLaneSigningAttempt keyView request randomness state)
      (globalFirstLaneErasedSigningAttemptRaw keyView request randomness state) := by
  unfold globalFirstLaneSigningAttempt
  unfold globalFirstLaneErasedSigningAttemptRaw
  apply (globalFirstLaneErase_encodingHashQuery keyView.secretKey request.leafIndex
    request.message randomness state).bind
  intro encoded
  cases hdecode : TargetSum.decodeDigest (truncateHash encoded.1) with
  | none => exact GlobalFirstLaneErases.pure _
  | some encoding =>
      apply (globalFirstLaneErases_liftRevealProbe
        ((revealGlobalSignature keyView.secretKey.topSigned request encoding
          (Concrete.CacheReplay.signWithEncoding keyView.cache keyView.secretKey
            request.leafIndex randomness encoding)).run encoded.2)).bind
      exact fun result => GlobalFirstLaneErases.pure _

noncomputable def globalFirstLaneErasedSigningAttempt
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (Option Signature × GlobalCausalHashState) := do
  let encoded ← globalFirstLaneErasedEncodingDigestQuery keyView.secretKey
    request.leafIndex request.message randomness state
  match TargetSum.decodeDigest encoded.1 with
  | none => pure (none, encoded.2)
  | some encoding => do
      let result ← (revealGlobalSignature keyView.secretKey.topSigned request encoding
        (Concrete.CacheReplay.signWithEncoding keyView.cache keyView.secretKey
          request.leafIndex randomness encoding)).run encoded.2
      pure (some result.1, result.2)

theorem globalFirstLaneErasedSigningAttemptRaw_eq
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    globalFirstLaneErasedSigningAttemptRaw keyView request randomness state =
      globalFirstLaneErasedSigningAttempt keyView request randomness state := by
  simp [globalFirstLaneErasedSigningAttemptRaw,
    globalFirstLaneErasedSigningAttempt,
    globalFirstLaneErasedEncodingDigestQuery]

theorem globalFirstLaneErasedSigningAttempt_eq_original
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    globalFirstLaneErasedSigningAttempt keyView request randomness state =
      globalFilteredCausalSigningAttempt keyView request randomness state := by
  unfold globalFirstLaneErasedSigningAttempt
  unfold globalFilteredCausalSigningAttempt
  rw [globalFirstLaneErasedEncodingDigestQuery_eq_original]
  rw [globalFirstLaneOriginalEncodingDigestQuery_bind]
  rfl

theorem globalFirstLaneErase_signingAttempt
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      (globalFirstLaneSigningAttempt keyView request randomness state)
      (globalFilteredCausalSigningAttempt keyView request randomness state) := by
  unfold GlobalFirstLaneErases
  rw [globalFirstLaneErase_signingAttempt_raw keyView request randomness state,
    globalFirstLaneErasedSigningAttemptRaw_eq,
    globalFirstLaneErasedSigningAttempt_eq_original]

theorem globalFirstLaneErase_signBoundedAttempts
    (attempts trial : Nat) (base : Randomness) (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      (globalFirstLaneSignBoundedAttempts keyView request base attempts trial state)
      (globalFilteredCausalSignBoundedAttempts keyView request base attempts trial state) := by
  induction attempts generalizing trial state with
  | zero => exact GlobalFirstLaneErases.pure _
  | succ attempts ih =>
      unfold globalFirstLaneSignBoundedAttempts
      unfold globalFilteredCausalSignBoundedAttempts
      apply (globalFirstLaneErase_signingAttempt keyView request _ state).bind
      intro result
      cases result.1 with
      | none => exact ih (trial + 1) result.2
      | some signature => exact GlobalFirstLaneErases.pure _

theorem globalFirstLaneErase_signingQuery
    (request : SignRequest) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      (globalFirstLaneSigningQuery keyView request state)
      (globalFilteredCausalSigningQuery keyView request state) := by
  unfold globalFirstLaneSigningQuery globalFilteredCausalSigningQuery
  apply (globalFirstLaneErases_liftProbComp Concrete.signingRandomness).bind
  intro base
  apply (globalFirstLaneErase_signBoundedAttempts signingAttemptLimit 0 base keyView
    request state).bind
  exact fun result => GlobalFirstLaneErases.pure _

theorem globalFirstLaneAttackerHashQueryFromHighRun_eq_lift_of_none
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hleafIndex : encodingInputLeafIndex? secretKey.parameter input = none) :
    globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state =
      globalFirstLaneLiftRevealProbe
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state) :=
  globalFirstLaneAttackerHashQueryFromHighRun_eq_none high secretKey input
    state hleafIndex

theorem globalFirstLaneErase_attackerHashQueryFromHigh
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    GlobalFirstLaneErases (α := HashOutput × GlobalCausalHashState)
      (globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state)
      ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
        state) := by
  cases hleafIndex : encodingInputLeafIndex? secretKey.parameter input with
  | none =>
      apply GlobalFirstLaneErases.of_eq_liftRevealProbe
      exact globalFirstLaneAttackerHashQueryFromHighRun_eq_lift_of_none high
        secretKey input state hleafIndex
  | some leafIndex =>
      obtain ⟨payload, hinput⟩ :=
        exists_encodingInput_of_encodingInputLeafIndex?_eq_some secretKey.parameter
          input leafIndex hleafIndex
      subst input
      exact globalFirstLaneErase_attackerHashQueryFromHigh_encoding high
        secretKey leafIndex payload state

theorem globalFirstLaneErase_uniformImpl
    (n : Nat) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      ((globalFirstLaneUniformImpl n).run state)
      ((globalCausalUniformImpl n).run state) := by
  unfold globalFirstLaneUniformImpl
  unfold globalCausalUniformImpl
  apply (globalFirstLaneErases_uniformQuery n).bind
  exact fun output => GlobalFirstLaneErases.pure _

theorem globalFirstLaneErase_signingImpl
    (request : SignRequest) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      ((globalFirstLaneSigningImpl keyView request).run state)
      (globalFilteredCausalSigningQuery keyView request state) :=
  globalFirstLaneErase_signingQuery keyView request state

theorem globalFirstLaneErase_directUniformImpl
    (n : Nat) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      ((globalFirstLaneUniformImpl n).run state)
      ((globalHighDirectUniformImpl n).run state) := by
  unfold globalHighDirectUniformImpl
  exact globalFirstLaneErase_uniformImpl n state

theorem globalFirstLaneErase_directSigningImpl
    (request : SignRequest) (state : GlobalCausalHashState) :
    GlobalFirstLaneErases
      ((globalFirstLaneSigningImpl keyView request).run state)
      ((globalHighDirectSigningImpl keyView request).run state) := by
  unfold globalHighDirectSigningImpl
  exact globalFirstLaneErase_signingImpl keyView request state

abbrev GlobalFirstLaneOracleErasure : Prop :=
  ∀ input state, GlobalFirstLaneErases
    (globalFirstLaneOracleExecution keyView edgeHigh input state)
    (globalHighDirectOracleExecution keyView edgeHigh input state)

theorem globalFirstLaneOracleErasure :
    GlobalFirstLaneOracleErasure keyView edgeHigh := by
  intro input state
  cases input with
  | inl n =>
      unfold globalFirstLaneOracleExecution globalHighDirectOracleExecution
      exact globalFirstLaneErase_directUniformImpl n state
  | inr hashInput =>
      unfold globalFirstLaneOracleExecution globalHighDirectOracleExecution
      exact globalFirstLaneErase_attackerHashQueryFromHigh
        (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey hashInput
          state

theorem globalFirstLaneVerifierImpl_hash
    (input : HashInput) :
    globalFirstLaneVerifierImpl keyView edgeHigh (.inr input) =
      globalFirstLaneHashImpl keyView edgeHigh input := by
  unfold globalFirstLaneVerifierImpl globalFirstLaneOracleImpl
    globalFirstLaneOracleExecution
  rfl

def appendAttackerActionTrace
    (input : (OracleWorld + SigningSpec).Domain)
    (_initialState : (QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (_finalState : (QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace)
    (trace : AttackerActionTrace) : AttackerActionTrace :=
  trace ++ attackerActionFragment input output

noncomputable def cappedBothTracedMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT ((((QueryCache HashSpec × SigningCacheTrace) ×
        EncodingActionTrace) × AttackerActionTrace)) ProbComp) :=
  QueryImpl.extendState
    (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
      appendAttackerActionTrace

theorem cappedBothTracedMappedAdversaryImpl_projection {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace)
    (initialTrace : AttackerActionTrace) :
    Prod.map id Prod.fst <$>
        (simulateQ (cappedBothTracedMappedAdversaryImpl publicKey secretKey)
          computation).run (initialState, initialTrace) =
      (simulateQ (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
        computation).run initialState :=
  OracleComp.extendState_run_proj_eq
    (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
    appendAttackerActionTrace computation initialState initialTrace

theorem cappedUnloggedMappedAdversaryImpl_eq_sourceDirectMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    cappedUnloggedMappedAdversaryImpl publicKey secretKey =
      sourceDirectMappedAdversaryImpl publicKey secretKey := by
  funext input
  cases input with
  | inl worldInput => rfl
  | inr request => rfl

theorem cappedEncodingTracedMappedAdversaryImpl_actionProjection {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace) :
    Prod.map id (fun state => state.1.1) <$>
        (simulateQ (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
          computation).run initialState =
      (simulateQ (sourceDirectMappedAdversaryImpl publicKey secretKey)
        computation).run initialState.1.1 := by
  calc
    _ = Prod.map id Prod.fst <$>
        (simulateQ (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
          computation).run initialState.1 := by
      rw [← cappedEncodingTracedMappedAdversaryImpl_projection publicKey
        secretKey computation initialState.1 initialState.2]
      simp only [Functor.map_map]
      rfl
    _ = (simulateQ (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
          computation).run initialState.1.1 :=
      cappedCacheTracedMappedAdversaryImpl_cache_projection publicKey secretKey
        computation initialState.1.1 initialState.1.2
    _ = _ := by
      rw [cappedUnloggedMappedAdversaryImpl_eq_sourceDirectMappedAdversaryImpl]

theorem cappedBothTracedMappedAdversaryImpl_eq_actionTracedStateImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    cappedBothTracedMappedAdversaryImpl publicKey secretKey =
      actionTracedStateImpl
        (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
        attackerActionFragment := by
  funext input
  unfold cappedBothTracedMappedAdversaryImpl appendAttackerActionTrace
    QueryImpl.extendState actionTracedStateImpl
  rfl

theorem cappedBothTracedMappedAdversaryImpl_query_logs_eq
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : ((QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace) × AttackerActionTrace)
    (result : (OracleWorld + SigningSpec).Range input ×
      (((QueryCache HashSpec × SigningCacheTrace) ×
        EncodingActionTrace) × AttackerActionTrace))
    (hlogs : initialState.1.1.2.toSigningLog =
      initialState.2.toSigningLog)
    (hmem : result ∈ support
      ((cappedBothTracedMappedAdversaryImpl publicKey secretKey input).run
        initialState)) :
    result.2.1.1.2.toSigningLog = result.2.2.toSigningLog := by
  rw [cappedBothTracedMappedAdversaryImpl, QueryImpl.extendState_apply,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨output, encodingState⟩, hencoding, hpure⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  rw [cappedEncodingTracedMappedAdversaryImpl,
    QueryImpl.extendState_apply, mem_support_bind_iff] at hencoding
  obtain ⟨⟨cacheOutput, finalState⟩, hbase, hencodingPure⟩ := hencoding
  simp only [support_pure, Set.mem_singleton_iff] at hencodingPure
  have houtput : output = cacheOutput := congrArg Prod.fst hencodingPure
  have hstate : encodingState =
      (finalState,
        encodingActionTraceUpdate secretKey input initialState.1.1 cacheOutput
          finalState initialState.1.2) :=
    congrArg Prod.snd hencodingPure
  subst output
  subst encodingState
  have htraceEq :=
    cappedCacheTracedMappedAdversaryImpl_query_signingTrace_eq
      publicKey secretKey input initialState.1.1 (cacheOutput, finalState) hbase
  have htraceEq' : finalState.2 = signingCacheTraceUpdate input
      initialState.1.1.1 cacheOutput finalState.1 initialState.1.1.2 := by
    simpa using htraceEq
  change finalState.2.toSigningLog =
    (initialState.2 ++ attackerActionFragment input cacheOutput).toSigningLog
  rw [htraceEq', signingCacheTraceUpdate_toSigningLog,
    signingLogUpdate, AttackerActionTrace.toSigningLog_append,
    attackerActionFragment_toSigningLog, hlogs]

theorem cappedBothTracedMappedAdversaryImpl_logs_eq {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : ((QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace) × AttackerActionTrace)
    (result : α × (((QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace) × AttackerActionTrace))
    (hlogs : initialState.1.1.2.toSigningLog =
      initialState.2.toSigningLog)
    (hmem : result ∈ support
      ((simulateQ (cappedBothTracedMappedAdversaryImpl publicKey secretKey)
        computation).run initialState)) :
    result.2.1.1.2.toSigningLog = result.2.2.toSigningLog :=
  OracleComp.simulateQ_run_preservesInv
    (cappedBothTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => state.1.1.2.toSigningLog = state.2.toSigningLog)
    (by
      intro input state hstate result hresult
      exact cappedBothTracedMappedAdversaryImpl_query_logs_eq
        publicKey secretKey input state result hstate hresult)
    computation initialState hlogs result hmem

theorem cappedBothTracedMappedAdversaryImpl_actionProjection {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : (QueryCache HashSpec × SigningCacheTrace) ×
      EncodingActionTrace)
    (initialTrace : AttackerActionTrace) :
    Prod.map id (fun state => (state.1.1.1, state.2)) <$>
        (simulateQ (cappedBothTracedMappedAdversaryImpl publicKey secretKey)
          computation).run (initialState, initialTrace) =
      (simulateQ (sourceDirectTracedMappedAdversaryImpl publicKey secretKey)
        computation).run (initialState.1.1, initialTrace) := by
  rw [cappedBothTracedMappedAdversaryImpl_eq_actionTracedStateImpl]
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (actionTracedStateImpl
      (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey)
      attackerActionFragment)
    (sourceDirectTracedMappedAdversaryImpl publicKey secretKey)
    (fun state => (state.1.1.1, state.2))
  intro input state
  have hbase := cappedEncodingTracedMappedAdversaryImpl_actionProjection
    publicKey secretKey
      (liftM (OracleSpec.query input) :
        OracleComp (OracleWorld + SigningSpec) _) state.1
  have hbase' :
      Prod.map id (fun state => state.1.1) <$>
          (cappedEncodingTracedMappedAdversaryImpl publicKey secretKey input).run
            state.1 =
        (sourceDirectMappedAdversaryImpl publicKey secretKey input).run
          state.1.1.1 := by
    simpa [simulateQ_query] using hbase
  unfold sourceDirectTracedMappedAdversaryImpl
  unfold actionTracedStateImpl
  simp only [StateT.run_mk, map_bind]
  rw [← hbase']
  simp only [bind_map_left, map_pure]
  rfl

abbrev CappedBothTraceExecution :=
  GameOutcome × (((QueryCache HashSpec × SigningCacheTrace) ×
    EncodingActionTrace) × AttackerActionTrace)

abbrev CappedEncodingTraceExecution :=
  GameOutcome × ((QueryCache HashSpec × SigningCacheTrace) ×
    EncodingActionTrace)

noncomputable def cappedDetailedGameAfterKeygenWithBothTraces
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec) :
    ProbComp CappedBothTraceExecution := do
  let result ←
    (simulateQ (cappedBothTracedMappedAdversaryImpl publicKey secretKey)
      (adversary.main publicKey)).run ((((initialCache, []), []), []))
  let forgery := result.1
  let state := result.2
  let verified ← (simulateQ romImpl
    (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
      forgery.signature)).run state.1.1.1
  let finalEncodingTrace := appendVerificationEncodingObservation secretKey
    forgery state.1.1.1 verified.2 state.1.2
  pure (⟨publicKey, secretKey, forgery, state.1.1.2.toSigningLog,
      verified.1⟩,
    (((verified.2, state.1.1.2), finalEncodingTrace), state.2))

theorem cappedDetailedGameAfterKeygenWithBothTraces_logs_eq
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (result : CappedBothTraceExecution)
    (hresult : result ∈ support
      (cappedDetailedGameAfterKeygenWithBothTraces adversary publicKey
        secretKey initialCache)) :
    result.1.signingLog = result.2.2.toSigningLog := by
  unfold cappedDetailedGameAfterKeygenWithBothTraces at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨⟨forgery, adversaryState⟩, hadversary, hverifyRest⟩ := hresult
  rw [mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hverifyRest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  exact cappedBothTracedMappedAdversaryImpl_logs_eq publicKey secretKey
    (adversary.main publicKey) ((((initialCache, []), []), []))
      (forgery, adversaryState) rfl hadversary

theorem cappedDetailedGameAfterKeygenWithBothTraces_outcome_eq_actionTraceOutcome
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec)
    (result : CappedBothTraceExecution)
    (hresult : result ∈ support
      (cappedDetailedGameAfterKeygenWithBothTraces adversary publicKey
        secretKey initialCache)) :
    result.1 = actionTraceOutcome publicKey secretKey
      ((result.1.forgery, result.1.verified), result.2.2) := by
  have hlogs := cappedDetailedGameAfterKeygenWithBothTraces_logs_eq
    adversary publicKey secretKey initialCache result hresult
  unfold cappedDetailedGameAfterKeygenWithBothTraces at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨⟨forgery, adversaryState⟩, hadversary, hverifyRest⟩ := hresult
  rw [mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hverifyRest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  simp only [actionTraceOutcome]
  have hlogs' : adversaryState.1.1.2.toSigningLog =
      adversaryState.2.toSigningLog := by
    simpa using hlogs
  rw [hlogs']

theorem cappedDetailedGameAfterKeygenWithBothTraces_encodingProjection
    (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey)
    (initialCache : QueryCache HashSpec) :
    (fun result : CappedBothTraceExecution => (result.1, result.2.1)) <$>
        cappedDetailedGameAfterKeygenWithBothTraces adversary publicKey
          secretKey initialCache =
      cappedDetailedGameAfterKeygenWithEncodingTrace adversary publicKey
        secretKey initialCache := by
  let finish : Forgery ×
      ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace) →
      ProbComp CappedEncodingTraceExecution := fun result => do
    let verified ← (simulateQ romImpl
      (Concrete.scheme.verify publicKey result.1.leafIndex result.1.message
        result.1.signature)).run result.2.1.1
    let finalEncodingTrace := appendVerificationEncodingObservation secretKey
      result.1 result.2.1.1 verified.2 result.2.2
    pure (⟨publicKey, secretKey, result.1, result.2.1.2.toSigningLog,
      verified.1⟩, ((verified.2, result.2.1.2), finalEncodingTrace))
  have hprojection := cappedBothTracedMappedAdversaryImpl_projection
    publicKey secretKey (adversary.main publicKey) (((initialCache, []), [])) []
  have hbound := congrArg (fun computation => computation >>= finish) hprojection
  simpa [cappedDetailedGameAfterKeygenWithBothTraces,
    cappedDetailedGameAfterKeygenWithEncodingTrace, finish, map_bind,
    bind_map_left, bind_assoc, Prod.map] using hbound

abbrev CappedBothTraceGameResult :=
  ((PublicKey × SecretKey) × QueryCache HashSpec) ×
    CappedBothTraceExecution

abbrev CappedActionTraceGameResult :=
  ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
    (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)

def cappedBothEncodingProjection
    (result : CappedBothTraceGameResult) : CappedEncodingTraceExecution :=
  (result.2.1, result.2.2.1)

def cappedBothActionProjection
    (result : CappedBothTraceGameResult) : CappedActionTraceGameResult :=
  ((result.1,
    (actionTraceOutcome result.1.1.1 result.1.1.2
      ((result.2.1.forgery, result.2.1.verified), result.2.2.2),
      result.2.2.1.1.1)), result.2.2.2)

noncomputable def cappedDetailedGameWithKeygenCacheAndBothTraces
    (adversary : Adversary) :
    ProbComp CappedBothTraceGameResult := do
  let keyResult ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
  let execution ← cappedDetailedGameAfterKeygenWithBothTraces adversary
    keyResult.1.1 keyResult.1.2 keyResult.2
  pure (keyResult, execution)

theorem cappedDetailedGameWithKeygenCacheAndBothTraces_support_execution
    (adversary : Adversary)
    (result : CappedBothTraceGameResult)
    (hresult : result ∈ support
      (cappedDetailedGameWithKeygenCacheAndBothTraces adversary)) :
    result.2 ∈ support
      (cappedDetailedGameAfterKeygenWithBothTraces adversary result.1.1.1
        result.1.1.2 result.1.2) := by
  unfold cappedDetailedGameWithKeygenCacheAndBothTraces at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨keyResult, _hkeyResult, hrest⟩ := hresult
  rw [mem_support_bind_iff] at hrest
  obtain ⟨execution, hexecution, hfinal⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  exact hexecution

theorem cappedDetailedGameWithKeygenCacheAndBothTraces_outcome_eq
    (adversary : Adversary)
    (result : CappedBothTraceGameResult)
    (hresult : result ∈ support
      (cappedDetailedGameWithKeygenCacheAndBothTraces adversary)) :
    result.2.1 = (cappedBothActionProjection result).1.2.1 :=
  cappedDetailedGameAfterKeygenWithBothTraces_outcome_eq_actionTraceOutcome
    adversary result.1.1.1 result.1.1.2 result.1.2 result.2
      (cappedDetailedGameWithKeygenCacheAndBothTraces_support_execution
        adversary result hresult)

theorem cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection
    (adversary : Adversary) :
    (fun result : CappedBothTraceGameResult =>
        (result.2.1, result.2.2.1)) <$>
        cappedDetailedGameWithKeygenCacheAndBothTraces adversary =
      cappedDetailedGameWithEncodingTrace adversary := by
  unfold cappedDetailedGameWithKeygenCacheAndBothTraces
    cappedDetailedGameWithEncodingTrace
  simp only [map_bind]
  apply bind_congr
  intro keyResult
  rw [← cappedDetailedGameAfterKeygenWithBothTraces_encodingProjection
    adversary keyResult.1.1 keyResult.1.2 keyResult.2]
  simp

theorem cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq
    (adversary : Adversary) :
    cappedBothEncodingProjection <$>
        cappedDetailedGameWithKeygenCacheAndBothTraces adversary =
      cappedDetailedGameWithEncodingTrace adversary :=
  cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection adversary

theorem simulate_globalFirstLaneEagerTrace_chainProjection {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (computation : OracleComp GlobalFirstLaneWorld α) :
    (fun result => (result.1, result.2.chainActions)) <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          computation).run =
      (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneErase computation)).run := by
  rw [globalFirstLaneErase, ← QueryImpl.simulateQ_compose]
  change Prod.map id FirstLaneOracleSimulation.ActionTrace.chainActions <$>
      (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        computation).run = _
  apply QueryImpl.mapLog_run_simulateQ_of_query
  · rfl
  · exact FirstLaneOracleSimulation.ActionTrace.chainActions_append
  · intro input
    cases input with
    | encodingQuery leafIndex | encodingSignAttempt leafIndex =>
        simp [globalFirstLaneEraseImpl,
          FirstLaneOracleSimulation.eagerTraceImpl,
          FirstLaneOracleSimulation.eagerImpl,
          FirstLaneOracleSimulation.traceFragment,
          FirstLaneOracleSimulation.ActionTrace.chainActions,
          WriterT.run_tell]
        rw [RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp]
    | uniform n | probe _ _ | reveal _ =>
        simp [globalFirstLaneEraseImpl,
          FirstLaneOracleSimulation.eagerTraceImpl,
          FirstLaneOracleSimulation.eagerImpl,
          FirstLaneOracleSimulation.traceFragment,
          FirstLaneOracleSimulation.ActionTrace.chainActions,
          RevealProbeOracleSimulation.uniformQuery,
          RevealProbeOracleSimulation.probeQuery,
          RevealProbeOracleSimulation.revealQuery,
          RevealProbeOracleSimulation.eagerTraceImpl,
          RevealProbeOracleSimulation.eagerImpl,
          RevealProbeOracleSimulation.traceFragment,
          WriterT.run_tell]

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedExactFirstLaneSourceCoupling.lean
section

@[expose] public section

/-!
# The exact first lane on the source side

The source side of the first lane's coupling: `sourceGlobalExactTracedProgram` presamples key
generation's chain trajectories (`trajectoryProgrammedGlobalChainKeygen`) and runs the detailed game
from the programmed key with the encoding trace and the attacker's action trace. Its distribution is
the game's (`evalDist_sourceGlobalExact_eq_cappedBothTraces`), so the exact first-lane event has the
same probability on both (`cappedExactFirstLane_probability_eq_sourceGlobalExact`). Each of its
oracle steps couples with the monitored causal oracle (`globalHighMonitoredMappedAdversaryImpl`,
`relTriple_programmed_globalHighMonitored_sourceExact_action`), the encoding observations agreeing
while the signing caches do. The encoding branch of the event, a winning encoding event that is not
a cached selection, makes the capped encoding monitor hit
(`cappedExactEncodingBranch_implies_monitorHit`).
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

abbrev SourceSigningTracedState :=
  (QueryCache HashSpec × SigningCacheTrace) × AttackerActionTrace

def sourceSigningTracedStateProjection
    (state : SourceSigningTracedState) : SourceTracedState :=
  (state.1.1, state.2)

noncomputable def sourceSigningTracedMappedAdversaryImpl
    (publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT SourceSigningTracedState ProbComp) :=
  actionTracedStateImpl
    (cappedCacheTracedMappedAdversaryImpl publicKey secretKey)
    attackerActionFragment

def sourceSigningTracedQueryResult
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : SourceSigningTracedState)
    (result : (OracleWorld + SigningSpec).Range input × SourceTracedState) :
    (OracleWorld + SigningSpec).Range input × SourceSigningTracedState :=
  (result.1,
    ((result.2.1,
      signingCacheTraceUpdate input initialState.1.1 result.1 result.2.1
        initialState.1.2), result.2.2))

theorem sourceSigningTracedMappedAdversaryImpl_query_eq_map
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : SourceSigningTracedState) :
    (sourceSigningTracedMappedAdversaryImpl publicKey secretKey input).run
        initialState =
      sourceSigningTracedQueryResult input initialState <$>
        (sourceDirectTracedMappedAdversaryImpl publicKey secretKey input).run
          (sourceSigningTracedStateProjection initialState) := by
  unfold sourceSigningTracedMappedAdversaryImpl actionTracedStateImpl
    sourceSigningTracedQueryResult sourceSigningTracedStateProjection
  unfold cappedCacheTracedMappedAdversaryImpl QueryImpl.extendState
  rw [cappedUnloggedMappedAdversaryImpl_eq_sourceDirectMappedAdversaryImpl]
  unfold sourceDirectTracedMappedAdversaryImpl actionTracedStateImpl
  simp only [StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro result
  rfl

def GlobalSigningMonitoredTracedStateRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftState : SourceSigningTracedState)
    (rightState : GlobalMonitoredTracedState) : Prop :=
  GlobalMonitoredTracedStateRelation left right
    (sourceSigningTracedStateProjection leftState) rightState

theorem relTriple_programmed_globalHighMonitored_signingAction
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceSigningTracedState)
    (rightState : GlobalMonitoredTracedState)
    (hstate : GlobalSigningMonitoredTracedStateRelation left right.1
      leftState rightState)
    (input : (OracleWorld + SigningSpec).Domain) :
    RelTriple
      ((sourceSigningTracedMappedAdversaryImpl left.publicKey
        (Concrete.materializePrecomputation left.cache left.secretKey)
          input).run leftState)
      ((globalHighMonitoredMappedAdversaryImpl right input).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            leftResult.2 rightResult.2) ∨
          rightResult.2.1.bad right.1.2) := by
  let enrich := sourceSigningTracedQueryResult input leftState
  let project := sourceSigningTracedStateProjection leftState
  have hbase := relTriple_programmed_globalHighMonitored_action left right hrel
    hleftSupport hrightSupport project rightState hstate input
  have hlifted : RelTriple
      (enrich <$> (sourceDirectTracedMappedAdversaryImpl left.publicKey
        (Concrete.materializePrecomputation left.cache left.secretKey)
          input).run project)
      (id <$> (globalHighMonitoredMappedAdversaryImpl right input).run
        rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            leftResult.2 rightResult.2) ∨
          rightResult.2.1.bad right.1.2) := by
    apply relTriple_map
    apply relTriple_post_mono hbase
    intro leftResult rightResult hresult
    rcases hresult with hgood | hbad
    · exact Or.inl ⟨hgood.1, hgood.2⟩
    · exact Or.inr hbad
  rw [id_map] at hlifted
  rw [sourceSigningTracedMappedAdversaryImpl_query_eq_map]
  exact hlifted

noncomputable def sourceSigningTracedVerifierImpl :
    QueryImpl OracleWorld (StateT SourceSigningTracedState ProbComp) :=
  fun input => StateT.mk fun state =>
    (fun result => (result.1, ((result.2.1, state.1.2), result.2.2))) <$>
      (sourceDirectTracedVerifierImpl input).run
        (sourceSigningTracedStateProjection state)

theorem sourceSigningTracedVerifierImpl_query_run_eq
    (input : OracleWorld.Domain) (initialState : SourceSigningTracedState) :
    (sourceSigningTracedVerifierImpl input).run initialState =
      (fun result =>
        (result.1, ((result.2, initialState.1.2), initialState.2))) <$>
        (romImpl input).run initialState.1.1 := by
  unfold sourceSigningTracedVerifierImpl
  rw [StateT.run_mk, sourceDirectTracedVerifierImpl_query_run_eq]
  simp [Functor.map_map, sourceSigningTracedStateProjection]

theorem sourceSigningTracedVerifierImpl_run_eq {α : Type _}
    (computation : OracleComp OracleWorld α)
    (initialState : SourceSigningTracedState) :
    (simulateQ sourceSigningTracedVerifierImpl computation).run initialState =
      (fun result =>
        (result.1, ((result.2, initialState.1.2), initialState.2))) <$>
        (simulateQ romImpl computation).run initialState.1.1 := by
  let lens : StateLens SourceSigningTracedState (QueryCache HashSpec) :=
    ⟨fun state => state.1.1,
      fun state nextCache => ((nextCache, state.1.2), state.2),
      by intro state; rcases state with ⟨⟨cache, signingTrace⟩, actionTrace⟩; rfl,
      by simp, by simp⟩
  exact lens.simulateQ_run_eq sourceSigningTracedVerifierImpl romImpl
    sourceSigningTracedVerifierImpl_query_run_eq computation initialState

theorem relTriple_programmed_globalHighMonitored_signingVerifierQuery
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceSigningTracedState)
    (rightState : GlobalMonitoredTracedState)
    (hstate : GlobalSigningMonitoredTracedStateRelation left right.1
      leftState rightState)
    (input : OracleWorld.Domain) :
    RelTriple
      ((sourceSigningTracedVerifierImpl input).run leftState)
      ((globalHighMonitoredVerifierImpl right input).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            leftResult.2 rightResult.2) ∨
          rightResult.2.1.bad right.1.2) := by
  let project := sourceSigningTracedStateProjection leftState
  let enrich := fun result : OracleWorld.Range input × SourceTracedState =>
    (result.1, ((result.2.1, leftState.1.2), result.2.2))
  have hbase := relTriple_programmed_globalHighMonitored_verifier_query left
    right hrel hleftSupport hrightSupport project rightState hstate input
  have hlifted : RelTriple
      (enrich <$> (sourceDirectTracedVerifierImpl input).run project)
      (id <$> (globalHighMonitoredVerifierImpl right input).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            leftResult.2 rightResult.2) ∨
          rightResult.2.1.bad right.1.2) := by
    apply relTriple_map
    apply relTriple_post_mono hbase
    intro leftResult rightResult hresult
    rcases hresult with hgood | hbad
    · exact Or.inl ⟨hgood.1, hgood.2⟩
    · exact Or.inr hbad
  rw [id_map] at hlifted
  have hleft : (sourceSigningTracedVerifierImpl input).run leftState =
      enrich <$> (sourceDirectTracedVerifierImpl input).run project := by
    rfl
  rw [hleft]
  exact hlifted

theorem globalSigningMonitoredTracedStateRelation_initial
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen) :
    GlobalSigningMonitoredTracedStateRelation left right.1
      ((left.cache, []), [])
      (⟨globalFilteredCausalKeygenState right.1.1, []⟩, []) :=
  globalMonitoredTracedStateRelation_initial left right hrel
    hleftSupport hrightSupport

theorem evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen :
    ((fun view : ProgrammedGlobalChainKeygenView =>
          Concrete.materializeCachedKeyResult view.keyResult) <$>
            trajectoryProgrammedGlobalChainKeygen) =ᵈ
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅) := by
  calc
    _ =ᵈ ((fun view : ProgrammedGlobalChainKeygenView =>
          Concrete.materializeCachedKeyResult view.keyResult) <$>
            actualGlobalChainKeygen) :=
      evalDist_actualGlobalChainKeygen_eq_trajectoryProgrammed.symm.map _
    _ =ᵈ (Concrete.materializeCachedKeyResult <$>
          (simulateQ romImpl Concrete.keygen).run ∅) := by
      unfold actualGlobalChainKeygen
      simp [ProgrammedGlobalChainKeygenView.keyResult,
        map_eq_bind_pure_comp]
    _ =ᵈ ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) :=
      Concrete.evalDist_materialized_keygen_eq_precomputedKeygen
    _ = _ := by rfl

theorem probEvent_eq_of_evalDist_eq {α : Type _}
    {computation₁ computation₂ : ProbComp α}
    (event : α → Prop)
    (heval : computation₁ =ᵈ computation₂) :
    Pr{let x ← computation₁}[event x] = Pr{let x ← computation₂}[event x] :=
  heval.prEvent_eq event


theorem encodingObservation?_eq_of_globalSigningCachesAgree
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialLeft initialRight finalLeft finalRight : QueryCache HashSpec)
    (hinitial : HashCachesAgreeOn
      (GlobalSigningComparableHashInput secretKey.parameter)
      initialLeft initialRight)
    (hfinal : HashCachesAgreeOn
      (GlobalSigningComparableHashInput secretKey.parameter)
      finalLeft finalRight)
    (output : (OracleWorld + SigningSpec).Range input) :
    encodingObservation? secretKey input (initialLeft, []) output
        (finalLeft, []) =
      encodingObservation? secretKey input (initialRight, []) output
        (finalRight, []) := by
  classical
  rcases input with (uniformOrHash | request)
  · rcases uniformOrHash with n | hashInput
    · rfl
    · cases hleafIndex : encodingInputLeafIndex? secretKey.parameter hashInput with
      | none => simp [encodingObservation?, hleafIndex]
      | some leafIndex =>
          obtain ⟨payload, hpayload⟩ :=
            exists_encodingInput_of_encodingInputLeafIndex?_eq_some
              secretKey.parameter hashInput leafIndex hleafIndex
          subst hashInput
          have hcache := hinitial _
            ⟨leafIndex, payload.1, payload.2, rfl⟩
          simp [encodingObservation?, hcache]
  · cases output with
    | none => rfl
    | some signature =>
        let hashInput := Concrete.CacheView.encodingInput
          secretKey.parameter request.leafIndex
          (request.message, signature.randomness)
        have hinitialCache : initialLeft hashInput = initialRight hashInput :=
          hinitial hashInput ⟨request.leafIndex, request.message,
            signature.randomness, rfl⟩
        have hfinalCache : finalLeft hashInput = finalRight hashInput :=
          hfinal hashInput ⟨request.leafIndex, request.message,
            signature.randomness, rfl⟩
        simp [encodingObservation?, hashInput, hinitialCache, hfinalCache]

theorem encodingActionTraceUpdate_eq_of_globalSigningCachesAgree
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialLeft initialRight finalLeft finalRight : QueryCache HashSpec)
    (hinitial : HashCachesAgreeOn
      (GlobalSigningComparableHashInput secretKey.parameter)
      initialLeft initialRight)
    (hfinal : HashCachesAgreeOn
      (GlobalSigningComparableHashInput secretKey.parameter)
      finalLeft finalRight)
    (output : (OracleWorld + SigningSpec).Range input)
    (trace : EncodingActionTrace) :
    encodingActionTraceUpdate secretKey input (initialLeft, []) output
        (finalLeft, []) trace =
      encodingActionTraceUpdate secretKey input (initialRight, []) output
        (finalRight, []) trace := by
  unfold encodingActionTraceUpdate
  rw [encodingObservation?_eq_of_globalSigningCachesAgree secretKey input
    initialLeft initialRight finalLeft finalRight hinitial hfinal output]

abbrev SourceExactTracedState :=
  (((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace) ×
    AttackerActionTrace)

def sourceExactSigningProjection
    (state : SourceExactTracedState) : SourceSigningTracedState :=
  ((state.1.1.1, state.1.1.2), state.2)

noncomputable def sourceExactQueryResult
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : SourceExactTracedState)
    (result : (OracleWorld + SigningSpec).Range input ×
      SourceSigningTracedState) :
    (OracleWorld + SigningSpec).Range input × SourceExactTracedState :=
  (result.1,
    (((result.2.1,
      encodingActionTraceUpdate secretKey input
        (initialState.1.1.1, []) result.1 (result.2.1.1, [])
          initialState.1.2)), result.2.2))

theorem cappedBothTracedMappedAdversaryImpl_query_eq_sourceExactMap
    (publicKey : PublicKey) (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : SourceExactTracedState) :
    (cappedBothTracedMappedAdversaryImpl publicKey secretKey input).run
        initialState =
      sourceExactQueryResult secretKey input initialState <$>
        (sourceSigningTracedMappedAdversaryImpl publicKey secretKey input).run
          (sourceExactSigningProjection initialState) := by
  unfold cappedBothTracedMappedAdversaryImpl
    QueryImpl.extendState appendAttackerActionTrace
    sourceSigningTracedMappedAdversaryImpl actionTracedStateImpl
    sourceExactQueryResult sourceExactSigningProjection
    cappedEncodingTracedMappedAdversaryImpl QueryImpl.extendState
  simp only [StateT.run_mk, map_bind, bind_assoc, pure_bind]
  apply bind_congr
  intro result
  rfl

theorem encodingActionTraceUpdate_eq_of_parameter_eq
    (leftSecret rightSecret : SecretKey)
    (hparameter : leftSecret.parameter = rightSecret.parameter)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialCache finalCache : QueryCache HashSpec)
    (output : (OracleWorld + SigningSpec).Range input)
    (trace : EncodingActionTrace) :
    encodingActionTraceUpdate leftSecret input (initialCache, []) output
        (finalCache, []) trace =
      encodingActionTraceUpdate rightSecret input (initialCache, []) output
        (finalCache, []) trace := by
  unfold encodingActionTraceUpdate encodingObservation?
  rcases input with (uniformOrHash | request)
  · rcases uniformOrHash with n | hashInput
    · rfl
    · rw [hparameter]
  · cases output with
    | none => rfl
    | some signature => rw [hparameter]

theorem relTriple_programmed_globalHighMonitored_sourceExact_action
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceExactTracedState)
    (rightState : GlobalMonitoredTracedState)
    (hstate : GlobalSigningMonitoredTracedStateRelation left right.1
      (sourceExactSigningProjection leftState) rightState)
    (input : (OracleWorld + SigningSpec).Domain) :
    RelTriple
      ((cappedBothTracedMappedAdversaryImpl left.publicKey
        (Concrete.materializePrecomputation left.cache left.secretKey)
          input).run leftState)
      ((globalHighMonitoredMappedAdversaryImpl right input).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            (sourceExactSigningProjection leftResult.2) rightResult.2 ∧
          leftResult.2.1.2 =
            encodingActionTraceUpdate right.1.1.secretKey input
              (rightState.1.causal.cache, []) rightResult.1
              (rightResult.2.1.causal.cache, []) leftState.1.2) ∨
        rightResult.2.1.bad right.1.2) := by
  let leftSecret :=
    Concrete.materializePrecomputation left.cache left.secretKey
  have hbase := relTriple_programmed_globalHighMonitored_signingAction left
    right hrel hleftSupport hrightSupport
    (sourceExactSigningProjection leftState) rightState hstate input
  have hlifted : RelTriple
      (sourceExactQueryResult leftSecret input leftState <$>
        (sourceSigningTracedMappedAdversaryImpl left.publicKey leftSecret
          input).run (sourceExactSigningProjection leftState))
      (id <$> (globalHighMonitoredMappedAdversaryImpl right input).run
        rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            (sourceExactSigningProjection leftResult.2) rightResult.2 ∧
          leftResult.2.1.2 =
            encodingActionTraceUpdate right.1.1.secretKey input
              (rightState.1.causal.cache, []) rightResult.1
              (rightResult.2.1.causal.cache, []) leftState.1.2) ∨
        rightResult.2.1.bad right.1.2) := by
    apply relTriple_map
    apply relTriple_post_mono hbase
    intro leftResult rightResult hresult
    rcases hresult with hgood | hbad
    · apply Or.inl
      refine ⟨hgood.1, hgood.2, ?_⟩
      obtain ⟨_monitorInitial, _hmonitorInitial, _hagreesInitial,
        _hrevealedInitial, hinitialCausal, _hretainedInitial⟩ := hstate.1
      obtain ⟨_monitorFinal, _hmonitorFinal, _hagreesFinal,
        _hrevealedFinal, hfinalCausal, _hretainedFinal⟩ := hgood.2.1
      have hcacheUpdate :=
        encodingActionTraceUpdate_eq_of_globalSigningCachesAgree
          leftSecret input leftState.1.1.1 rightState.1.causal.cache
          leftResult.2.1.1 rightResult.2.1.causal.cache
          (by simpa [leftSecret, Concrete.materializePrecomputation,
            Concrete.precomputedSecretKey, sourceSigningTracedStateProjection,
            sourceExactSigningProjection] using hinitialCausal.1)
          (by simpa [leftSecret, Concrete.materializePrecomputation,
            Concrete.precomputedSecretKey, sourceSigningTracedStateProjection,
            sourceExactSigningProjection] using hfinalCausal.1)
          leftResult.1 leftState.1.2
      have hparameter := programmedGlobal_secretKey_parameter_eq left right
        hrel hleftSupport hrightSupport
      have hsecretUpdate := encodingActionTraceUpdate_eq_of_parameter_eq
        leftSecret right.1.1.secretKey
        (by simpa [leftSecret, Concrete.materializePrecomputation,
          Concrete.precomputedSecretKey] using hparameter.symm)
        input rightState.1.causal.cache rightResult.2.1.causal.cache
        leftResult.1 leftState.1.2
      simpa [sourceExactQueryResult, hgood.1] using
        hcacheUpdate.trans hsecretUpdate
    · exact Or.inr hbad
  rw [cappedBothTracedMappedAdversaryImpl_query_eq_sourceExactMap]
  simpa using hlifted


theorem appendVerificationEncodingObservation_eq_of_globalSigningCachesAgree
    (leftSecret rightSecret : SecretKey)
    (hparameter : leftSecret.parameter = rightSecret.parameter)
    (forgery : Forgery)
    (initialLeft initialRight finalLeft finalRight : QueryCache HashSpec)
    (hinitial : HashCachesAgreeOn
      (GlobalSigningComparableHashInput leftSecret.parameter)
      initialLeft initialRight)
    (hfinal : HashCachesAgreeOn
      (GlobalSigningComparableHashInput leftSecret.parameter)
      finalLeft finalRight)
    (trace : EncodingActionTrace) :
    appendVerificationEncodingObservation leftSecret forgery
        initialLeft finalLeft trace =
      appendVerificationEncodingObservation rightSecret forgery
        initialRight finalRight trace := by
  let input := Concrete.CacheView.encodingInput leftSecret.parameter
    forgery.leafIndex (forgery.message, forgery.signature.randomness)
  let rightInput := Concrete.CacheView.encodingInput rightSecret.parameter
    forgery.leafIndex (forgery.message, forgery.signature.randomness)
  have hinput : input = rightInput := by simp [input, rightInput, hparameter]
  have hinitialCache : initialLeft input = initialRight input :=
    hinitial input ⟨forgery.leafIndex, forgery.message,
      forgery.signature.randomness, rfl⟩
  have hfinalCache : finalLeft input = finalRight input :=
    hfinal input ⟨forgery.leafIndex, forgery.message,
      forgery.signature.randomness, rfl⟩
  unfold appendVerificationEncodingObservation
  change (if initialLeft input = none then
      match finalLeft input with
      | none => trace
      | some output => trace ++ [.query forgery.leafIndex output]
    else trace) =
    (if initialRight rightInput = none then
      match finalRight rightInput with
      | none => trace
      | some output => trace ++ [.query forgery.leafIndex output]
    else trace)
  rw [← hinput, hinitialCache, hfinalCache]

noncomputable def sourceGlobalExactTracedDetailedExecution
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView) :
    ProbComp ((Forgery × Bool) × SourceExactTracedState) := do
  let handled ← (simulateQ
    (cappedBothTracedMappedAdversaryImpl keyView.publicKey
      (Concrete.materializePrecomputation keyView.cache keyView.secretKey))
      (adversary.main keyView.publicKey)).run ((((keyView.cache, []), []), []))
  let verified ← (simulateQ sourceSigningTracedVerifierImpl
    (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
      handled.1.message handled.1.signature)).run
        (sourceExactSigningProjection handled.2)
  let finalEncodingTrace := appendVerificationEncodingObservation
    (Concrete.materializePrecomputation keyView.cache keyView.secretKey)
    handled.1 handled.2.1.1.1 verified.2.1.1 handled.2.1.2
  pure ((handled.1, verified.1),
    ((verified.2.1, finalEncodingTrace), verified.2.2))

def sourceGlobalExactErasedExecution
    (result : (Forgery × Bool) × SourceExactTracedState) :
    (Forgery × Bool) × SourceTracedState :=
  (result.1, (result.2.1.1.1, result.2.2))

abbrev SourceGlobalExactTracedProgramResult :=
  ProgrammedGlobalChainKeygenView ×
    ((Forgery × Bool) × SourceExactTracedState)

noncomputable def sourceGlobalExactTracedProgram
    (adversary : Adversary) :
    ProbComp SourceGlobalExactTracedProgramResult := do
  let keyView ← trajectoryProgrammedGlobalChainKeygen
  let execution ← sourceGlobalExactTracedDetailedExecution adversary keyView
  pure (keyView, execution)

def sourceGlobalExactErasedResult
    (result : SourceGlobalExactTracedProgramResult) :
    SourceGlobalTracedProgramResult :=
  (result.1, sourceGlobalExactErasedExecution result.2)

theorem sourceGlobalExactTracedDetailedExecution_projection
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView) :
    sourceGlobalExactErasedExecution <$>
        sourceGlobalExactTracedDetailedExecution adversary keyView =
      sourceGlobalTracedDetailedExecution adversary keyView := by
  unfold sourceGlobalExactTracedDetailedExecution
    sourceGlobalTracedDetailedExecution
  let secretKey :=
    Concrete.materializePrecomputation keyView.cache keyView.secretKey
  let finish : Forgery × SourceTracedState →
      ProbComp ((Forgery × Bool) × SourceTracedState) := fun handled => do
    let verified ← (simulateQ sourceDirectTracedVerifierImpl
      (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
        handled.1.message handled.1.signature)).run handled.2
    pure ((handled.1, verified.1), verified.2)
  have hprojection := cappedBothTracedMappedAdversaryImpl_actionProjection
    keyView.publicKey secretKey (adversary.main keyView.publicKey)
      (((keyView.cache, []), [])) []
  have hbound := congrArg (fun computation => computation >>= finish)
    hprojection
  simpa [secretKey, finish, sourceGlobalExactErasedExecution, map_bind,
    bind_map_left, bind_assoc, sourceSigningTracedVerifierImpl_run_eq,
    sourceDirectTracedVerifierImpl_run_eq, sourceExactSigningProjection,
    Prod.map]
    using hbound

theorem sourceGlobalExactTracedProgram_projection
    (adversary : Adversary) :
    sourceGlobalExactErasedResult <$>
        sourceGlobalExactTracedProgram adversary =
      sourceGlobalTracedProgram adversary := by
  unfold sourceGlobalExactTracedProgram sourceGlobalTracedProgram
  simp only [map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro keyView
  rw [← sourceGlobalExactTracedDetailedExecution_projection]
  simp [sourceGlobalExactErasedResult, map_eq_bind_pure_comp]

theorem sourceGlobalExactErasedResult_mem_support
    (adversary : Adversary)
    {left : SourceGlobalExactTracedProgramResult}
    (hleft : left ∈ support (sourceGlobalExactTracedProgram adversary)) :
    sourceGlobalExactErasedResult left ∈
      support (sourceGlobalTracedProgram adversary) := by
  rw [← sourceGlobalExactTracedProgram_projection, support_map]
  exact ⟨left, hleft, rfl⟩

def sourceGlobalExactExecutionResult
    (keyView : ProgrammedGlobalChainKeygenView)
    (execution : (Forgery × Bool) × SourceExactTracedState) :
    CappedBothTraceExecution :=
  (⟨keyView.publicKey,
    Concrete.materializePrecomputation keyView.cache keyView.secretKey,
    execution.1.1, execution.2.1.1.2.toSigningLog, execution.1.2⟩,
    execution.2)

def sourceGlobalExactProgramResult
    (result : SourceGlobalExactTracedProgramResult) :
    CappedBothTraceGameResult :=
  (Concrete.materializeCachedKeyResult result.1.keyResult,
    sourceGlobalExactExecutionResult result.1 result.2)

theorem sourceGlobalExactTracedDetailedExecution_eq_bothTraces
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView) :
    sourceGlobalExactExecutionResult keyView <$>
        sourceGlobalExactTracedDetailedExecution adversary keyView =
      cappedDetailedGameAfterKeygenWithBothTraces adversary keyView.publicKey
        (Concrete.materializePrecomputation keyView.cache keyView.secretKey)
        keyView.cache := by
  unfold sourceGlobalExactTracedDetailedExecution
    cappedDetailedGameAfterKeygenWithBothTraces
  simp only [map_bind, map_pure]
  apply bind_congr
  intro handled
  rw [sourceSigningTracedVerifierImpl_run_eq]
  simp [sourceGlobalExactExecutionResult, sourceExactSigningProjection,
    map_eq_bind_pure_comp]

theorem sourceGlobalExactTracedProgram_eq_trajectoryBothTraces
    (adversary : Adversary) :
    sourceGlobalExactProgramResult <$>
        sourceGlobalExactTracedProgram adversary = (do
      let keyView ← trajectoryProgrammedGlobalChainKeygen
      let execution ← cappedDetailedGameAfterKeygenWithBothTraces adversary
        keyView.publicKey
        (Concrete.materializePrecomputation keyView.cache keyView.secretKey)
        keyView.cache
      pure (Concrete.materializeCachedKeyResult keyView.keyResult,
        execution)) := by
  unfold sourceGlobalExactTracedProgram
  simp only [map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro keyView
  rw [← sourceGlobalExactTracedDetailedExecution_eq_bothTraces]
  simp [sourceGlobalExactProgramResult, map_eq_bind_pure_comp]

theorem evalDist_sourceGlobalExact_eq_cappedBothTraces
    (adversary : Adversary) :
    (sourceGlobalExactProgramResult <$>
        sourceGlobalExactTracedProgram adversary) =ᵈ
      (cappedDetailedGameWithKeygenCacheAndBothTraces adversary) := by
  rw [sourceGlobalExactTracedProgram_eq_trajectoryBothTraces]
  unfold cappedDetailedGameWithKeygenCacheAndBothTraces
  let project := fun view : ProgrammedGlobalChainKeygenView =>
    Concrete.materializeCachedKeyResult view.keyResult
  calc
    _ =ᵈ ((project <$> trajectoryProgrammedGlobalChainKeygen) >>=
        fun keyResult =>
          (fun execution => (keyResult, execution)) <$>
            cappedDetailedGameAfterKeygenWithBothTraces adversary
              keyResult.1.1 keyResult.1.2 keyResult.2) := by
      refine .of_eq ?_
      simp [project, ProgrammedGlobalChainKeygenView.keyResult,
        Concrete.materializeCachedKeyResult, map_eq_bind_pure_comp]
    _ =ᵈ (((simulateQ romImpl Concrete.scheme.keygen).run ∅) >>=
        fun keyResult =>
          (fun execution => (keyResult, execution)) <$>
            cappedDetailedGameAfterKeygenWithBothTraces adversary
              keyResult.1.1 keyResult.1.2 keyResult.2) :=
      evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen.bind_left _
    _ = _ := by
      simp only [bind_pure_comp]

def SourceWinningExactFirstLaneEvent
    (result : SourceGlobalExactTracedProgramResult) : Prop :=
  WinningExactFirstLaneBadEventOccurs
    (cappedBothEncodingProjection (sourceGlobalExactProgramResult result))

theorem cappedExactFirstLane_probability_eq_sourceGlobalExact
    (adversary : Adversary) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningExactFirstLaneBadEventOccurs x] =
      Pr{let x ← sourceGlobalExactTracedProgram adversary}[SourceWinningExactFirstLaneEvent x] := by
  calc
    _ = Pr{let x ← cappedDetailedGameWithKeygenCacheAndBothTraces adversary}[(WinningExactFirstLaneBadEventOccurs ∘ cappedBothEncodingProjection) x] := by
      rw [← cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq adversary,
        prEvent_map]
      rfl


    _ = Pr{let x ← (sourceGlobalExactProgramResult <$>
          sourceGlobalExactTracedProgram adversary)}[(WinningExactFirstLaneBadEventOccurs ∘ cappedBothEncodingProjection) x] :=
      probEvent_eq_of_evalDist_eq _
        (evalDist_sourceGlobalExact_eq_cappedBothTraces adversary).symm
    _ = _ := by
      rw [prEvent_map]
      rfl

theorem cappedExactEncodingBranch_implies_monitorHit
    (adversary : Adversary)
    (execution : CappedEncodingTraceExecution)
    (hmem : execution ∈ support
      (cappedDetailedGameWithEncodingTrace adversary))
    (hbranch : WinningOutcomeBadEventOccurs execution.2.1.1 execution.1
        .encoding ∧ ¬WinningCachedSelectionOccurs execution) :
    CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
      execution.2.2 = true := by
  have hsigningMem : (execution.1, execution.2.1) ∈
      support (cappedDetailedGameWithSigningTrace adversary) := by
    rw [← cappedDetailedGameWithEncodingTrace_projection, support_map]
    exact ⟨execution, hmem, rfl⟩
  obtain ⟨entry, hentry, hprehit | hsigning | hpostSigning⟩ :=
    cappedWinning_encoding_event_trace_postSigning_decomposition adversary
      (execution.1, execution.2.1) hsigningMem hbranch.1
  · exact (hbranch.2 ⟨hbranch.1, entry, hentry, hprehit⟩).elim
  · exact cappedDetailedGameWithEncodingTrace_freshSigningCollision_monitorHit
      adversary execution hmem hbranch.1 ⟨entry, hentry, hsigning⟩
  · obtain ⟨encoding, hdecode⟩ := hbranch.1.forgery_decode
    exact
      cappedDetailedGameWithEncodingTrace_postSigningFreshForgedCollision_monitorHit
        adversary execution hmem hbranch.1 encoding hdecode
          ⟨entry, hentry, hpostSigning⟩

theorem cappedBothTraceGameResult_keyResult_mem_support
    (adversary : Adversary)
    (result : CappedBothTraceGameResult)
    (hresult : result ∈ support
      (cappedDetailedGameWithKeygenCacheAndBothTraces adversary)) :
    result.1 ∈ support
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅) := by
  unfold cappedDetailedGameWithKeygenCacheAndBothTraces at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨keyResult, hkeyResult, hrest⟩ := hresult
  rw [mem_support_bind_iff] at hrest
  obtain ⟨execution, _hexecution, hpure⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact hkeyResult

theorem cappedBothTraceGameResult_cacheExecution_mem_support
    (adversary : Adversary)
    (result : CappedBothTraceGameResult)
    (hresult : result ∈ support
      (cappedDetailedGameWithKeygenCacheAndBothTraces adversary)) :
    (result.2.1, result.2.2.1.1.1) ∈ support
      ((simulateQ romImpl
        (detailedGameAfterKeygen Concrete.scheme adversary result.1.1.1
          result.1.1.2)).run result.1.2) := by
  have hboth :=
    cappedDetailedGameWithKeygenCacheAndBothTraces_support_execution
      adversary result hresult
  have hencoding : (result.2.1, result.2.2.1) ∈ support
      (cappedDetailedGameAfterKeygenWithEncodingTrace adversary
        result.1.1.1 result.1.1.2 result.1.2) := by
    rw [← cappedDetailedGameAfterKeygenWithBothTraces_encodingProjection,
      support_map]
    exact ⟨result.2, hboth, rfl⟩
  have hsigning : (result.2.1, result.2.2.1.1) ∈ support
      (cappedDetailedGameAfterKeygenWithSigningTrace adversary
        result.1.1.1 result.1.1.2 result.1.2) := by
    rw [← cappedDetailedGameAfterKeygenWithEncodingTrace_projection,
      support_map]
    exact ⟨(result.2.1, result.2.2.1), hencoding, rfl⟩
  rw [← cappedDetailedGameAfterKeygenWithSigningTrace_cache_projection,
    support_map]
  exact ⟨(result.2.1, result.2.2.1.1), hsigning, rfl⟩

end XmssSecurity.CappedChain
end

end
