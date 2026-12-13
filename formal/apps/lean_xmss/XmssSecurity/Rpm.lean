module

public import XmssSecurity.Proof.CappedEncodingGameTrace
public import XmssSecurity.Proof.BoundedFirstLaneCoupling
public import XmssSecurity.Proof.CappedExactFirstLaneSourceCoupling
public import XmssSecurity.Proof.Deterministic.Inputs
public import XmssSecurity.Proof.ConsistentQueryBound
public import XmssSecurity.Proof.ForgeryCases
public import XmssSecurity.Proof.OwnSecondLane
public import XmssSecurity.Proof.Bridge.Seed
public import XmssSecurity.Proof.Bridge.Ticks
public import LeanXmss.Statement.LeanXmss
public import LeanXmss.WithHash
public import HashSignatures.AdvBudget
public import LeanXmss.Cost
public import LeanXmss.WithHashBridge
public import Common.Rerun
public import HashSignatures.TwoHash.AdvBudget
public import HashSignatures.TwoHash.KeptKey
public import HashSignatures.Transport
public import LeanXmss.Codec
public import LeanXmss.Vcv

/-!
# Rpm

In parts:

* The exact first lane, transported into the first-lane oracle
* The exact first lane's pieces: the coupling and the eager bound
* The first lane at the adversary's own budget
* The model at the adversary's own count
* The clean game's extra-shaped queries in the model
* The adversary's own count, from the statement to the model
* leanXMSS in the random-permutation model
-/

@[expose] public section

/-!
## The exact first lane, transported into the first-lane oracle

`globalFirstLaneExactTracedProgram` is the causal simulation's detailed game, with the attacker's
action trace, run in the first-lane oracle. It erases to the causal simulation's traced execution
(`globalHighDirectTracedDetailedExecution`, `globalFirstLaneErase_exactTracedDetailedExecution`),
and each adversary query costs at most its `directHashActionCost` in hazards, the verifier's at most
one (`globalFirstLaneExactTracedMappedAdversaryImpl_hazardBound`,
`globalFirstLaneExactTracedVerifierImpl_hazardBound`). Along its eager trace, every encoding action
the game's encoding trace records is among the first-lane trace's encoding actions
(`globalFirstLaneExactTracedMappedAdversaryImpl_query_trace_sublist`), and its valid signed leaf
indices form a sublist of the signing log's
(`globalFirstLaneExactTracedMappedAdversary_validSignLeafIndices_sublist`), so a hit of the capped
encoding monitor on the game's trace is a combined hit
(`globalHighExactEncodingEvent_implies_combinedHit`). `globalFirstLaneExactPublicEagerExperiment`
runs the program, then emits the forgery's primary probes, in the eager experiment;
`CappedExactFirstLaneBound` bounds it.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

variable (table : GlobalChainValueIndex → Digest) (keyView : ProgrammedGlobalChainKeygenView)
  (edgeHigh : GlobalChainEdgeIndex → HighPart)

namespace GlobalHighDirectTracedState

abbrev mk (causalState : GlobalCausalHashState)
    (attackerTrace : AttackerActionTrace) : GlobalHighDirectTracedState :=
  (causalState, attackerTrace)

abbrev causalState (state : GlobalHighDirectTracedState) :
    GlobalCausalHashState := state.1

abbrev attackerTrace (state : GlobalHighDirectTracedState) :
    AttackerActionTrace := state.2

@[simp] theorem causalState_mk
    (causal : GlobalCausalHashState) (trace : AttackerActionTrace) :
    causalState (mk causal trace) = causal := rfl

@[simp] theorem attackerTrace_mk
    (causal : GlobalCausalHashState) (trace : AttackerActionTrace) :
    attackerTrace (mk causal trace) = trace := rfl

end GlobalHighDirectTracedState

/-- `h` at a set and element that are definitionally `t` and `b`. The kernel checks `HEq s t` on the
arguments of `support`; matching `a ∈ s` with `b ∈ t` directly, it unfolds the `Set.Mem`
projection and with it the computation under `support`. -/
theorem mem_of_heq_set.{u} {α β : Type u} {s : Set α} {t : Set β} {a : α} {b : β} (h : a ∈ s)
    (hType : α = β) (hs : HEq s t) (hab : HEq a b) : b ∈ t := by
  subst hType
  cases hs
  cases hab
  exact h

@[simp] def GlobalHighDirectTracedState.initial (causalState : GlobalCausalHashState) :
    GlobalHighDirectTracedState :=
  ⟨causalState, []⟩

@[simp] def GlobalHighDirectTracedState.withCausalState (state : GlobalHighDirectTracedState)
    (causalState : GlobalCausalHashState) : GlobalHighDirectTracedState :=
  (causalState, state.2)

def globalExactTracedCausalLens :
    StateLens GlobalHighDirectTracedState GlobalCausalHashState where
  get := GlobalHighDirectTracedState.causalState
  set := GlobalHighDirectTracedState.withCausalState
  set_get state := by cases state; rfl
  get_set state nextCausal := by cases state; rfl
  set_set state left right := by cases state; rfl

@[irreducible]
noncomputable def globalExactTracedNextState
    (_keyView : ProgrammedGlobalChainKeygenView)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalHighDirectTracedState)
    (output : (OracleWorld + SigningSpec).Range input)
    (causalState : GlobalCausalHashState) : GlobalHighDirectTracedState :=
  GlobalHighDirectTracedState.mk causalState
    (state.attackerTrace ++ attackerActionFragment input output)

noncomputable def globalExactTracedLift {ι : Type} {world : OracleSpec ι}
    (keyView : ProgrammedGlobalChainKeygenView)
    (input : (OracleWorld + SigningSpec).Domain)
    (base : StateT GlobalCausalHashState
      (OracleComp world)
      ((OracleWorld + SigningSpec).Range input)) :
    StateT GlobalHighDirectTracedState
      (OracleComp world)
      ((OracleWorld + SigningSpec).Range input) :=
  StateT.mk fun state =>
    (fun result => (result.1,
      globalExactTracedNextState keyView input state result.1 result.2)) <$>
      base.run state.causalState

noncomputable def globalFirstLaneExactTracedSigningImpl : QueryImpl SigningSpec
      (StateT GlobalHighDirectTracedState
        (OracleComp GlobalFirstLaneWorld)) :=
  fun request => globalExactTracedLift keyView (.inr request)
    (globalFirstLaneSigningImpl keyView request)

noncomputable def globalFirstLaneExactTracedOracleImpl : QueryImpl OracleWorld
      (StateT GlobalHighDirectTracedState
        (OracleComp GlobalFirstLaneWorld)) :=
  fun input => globalExactTracedLift keyView (.inl input)
    (StateT.mk fun state =>
      globalFirstLaneOracleExecution keyView edgeHigh input state)

noncomputable def globalFirstLaneExactTracedMappedAdversaryImpl :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT GlobalHighDirectTracedState
        (OracleComp GlobalFirstLaneWorld)) :=
  globalFirstLaneExactTracedOracleImpl keyView edgeHigh +
    globalFirstLaneExactTracedSigningImpl keyView

noncomputable def globalFirstLaneExactTracedVerifierImpl :
    QueryImpl OracleWorld
      (StateT GlobalHighDirectTracedState
        (OracleComp GlobalFirstLaneWorld)) :=
  fun input => StateT.mk fun state =>
    (fun result => (result.1, state.withCausalState result.2)) <$>
      (globalFirstLaneVerifierImpl keyView edgeHigh input).run
        state.causalState

noncomputable def globalHighDirectTracedDetailedExecution
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart) :
    StateT GlobalHighDirectTracedState
      (OracleComp
        (RevealProbeOracleSimulation.World GlobalChainValueIndex))
      (Forgery × Bool) := StateT.mk fun initial => do
  let handled ← (simulateQ
    (globalHighDirectTracedMappedAdversaryImpl keyView edgeHigh)
      (adversary.main keyView.publicKey)).run initial
  let verified ← (simulateQ
    (globalHighDirectTracedVerifierImpl keyView edgeHigh)
      (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
        handled.1.message handled.1.signature)).run handled.2
  pure ((handled.1, verified.1), verified.2)

noncomputable def globalFirstLaneExactTracedDetailedExecution
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart) :
    StateT GlobalHighDirectTracedState
      (OracleComp GlobalFirstLaneWorld) (Forgery × Bool) :=
  StateT.mk fun initial => do
    let handled ← (simulateQ
      (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
        (adversary.main keyView.publicKey)).run initial
    let verified ← (simulateQ
      (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
        (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
          handled.1.message handled.1.signature)).run handled.2
    pure ((handled.1, verified.1), verified.2)

abbrev GlobalExactTracedResult :=
  GlobalHighDirectKeyResult ×
    ((Forgery × Bool) × GlobalHighDirectTracedState)

noncomputable def globalFirstLaneExactTracedProgram
    (adversary : Adversary) :
    OracleComp GlobalFirstLaneWorld GlobalExactTracedResult := do
  let keyResult ← FirstLaneOracleSimulation.liftProbComp
    globalHighDirectKeygen
  let execution ← (globalFirstLaneExactTracedDetailedExecution adversary
    keyResult.1 keyResult.2).run
      (GlobalHighDirectTracedState.initial
        (globalFilteredCausalKeygenState keyResult.1))
  pure (keyResult, execution)

theorem globalFirstLaneErase_exactTracedLift
    (input : (OracleWorld + SigningSpec).Domain)
    (sourceBase : StateT GlobalCausalHashState
      (OracleComp GlobalFirstLaneWorld)
      ((OracleWorld + SigningSpec).Range input))
    (targetBase : StateT GlobalCausalHashState
      (OracleComp
        (RevealProbeOracleSimulation.World GlobalChainValueIndex))
      ((OracleWorld + SigningSpec).Range input))
    (state : GlobalHighDirectTracedState)
    (hbase : GlobalFirstLaneErases
      (sourceBase.run state.causalState)
      (targetBase.run state.causalState)) :
    GlobalFirstLaneErases
      ((globalExactTracedLift keyView input sourceBase).run state)
      ((globalExactTracedLift keyView input targetBase).run state) := by
  unfold globalExactTracedLift
  simp only [StateT.run_mk, ← bind_pure_comp]
  apply hbase.bind
  intro result
  exact GlobalFirstLaneErases.pure _

theorem globalExactTracedLift_highDirectMapped_eq
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalHighDirectTracedState) :
    (globalExactTracedLift keyView input
      (globalHighDirectBaseMappedAdversaryImpl keyView edgeHigh input)).run
        state =
      (globalHighDirectTracedMappedAdversaryImpl keyView edgeHigh input).run
        state := by
  simp [globalHighDirectTracedMappedAdversaryImpl,
    globalExactTracedLift, globalExactTracedNextState,
    map_eq_bind_pure_comp]

theorem globalFirstLaneErase_exactTracedMappedAdversaryImpl
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalHighDirectTracedState) :
    GlobalFirstLaneErases
      ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh input
        ).run state)
      ((globalHighDirectTracedMappedAdversaryImpl keyView edgeHigh input
        ).run state) := by
  rcases input with worldInput | request
  · have hbase : GlobalFirstLaneErases
        ((StateT.mk fun causalState =>
          globalFirstLaneOracleExecution keyView edgeHigh worldInput
            causalState).run state.causalState)
        ((globalHighDirectBaseMappedAdversaryImpl keyView edgeHigh
          (.inl worldInput)).run state.causalState) := by
      change GlobalFirstLaneErases
        (globalFirstLaneOracleExecution keyView edgeHigh worldInput
          state.causalState)
        (globalHighDirectOracleExecution keyView edgeHigh worldInput
          state.causalState)
      exact globalFirstLaneOracleErasure keyView edgeHigh worldInput
        state.causalState
    have herasure := globalFirstLaneErase_exactTracedLift keyView
      (.inl worldInput)
      (StateT.mk fun causalState =>
        globalFirstLaneOracleExecution keyView edgeHigh worldInput causalState)
      (globalHighDirectBaseMappedAdversaryImpl keyView edgeHigh
        (.inl worldInput)) state hbase
    rw [globalExactTracedLift_highDirectMapped_eq] at herasure
    exact herasure
  · have hbase : GlobalFirstLaneErases
        ((globalFirstLaneSigningImpl keyView request).run state.causalState)
        ((globalHighDirectBaseMappedAdversaryImpl keyView edgeHigh
          (.inr request)).run state.causalState) := by
      simpa [globalHighDirectBaseMappedAdversaryImpl] using
        globalFirstLaneErase_directSigningImpl keyView request
          state.causalState
    have herasure := globalFirstLaneErase_exactTracedLift keyView
      (.inr request) (globalFirstLaneSigningImpl keyView request)
      (globalHighDirectBaseMappedAdversaryImpl keyView edgeHigh
        (.inr request)) state hbase
    rw [globalExactTracedLift_highDirectMapped_eq] at herasure
    exact herasure

theorem globalFirstLaneErase_exactTracedVerifierImpl
    (input : OracleWorld.Domain)
    (state : GlobalHighDirectTracedState) :
    GlobalFirstLaneErases
      ((globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run
        state)
      ((globalHighDirectTracedVerifierImpl keyView edgeHigh input).run
        state) := by
  unfold globalFirstLaneExactTracedVerifierImpl
    globalHighDirectTracedVerifierImpl
  simp only [StateT.run_mk, ← bind_pure_comp]
  apply (globalFirstLaneOracleErasure keyView edgeHigh input
    state.causalState).bind
  intro result
  exact GlobalFirstLaneErases.pure _

theorem globalFirstLaneErase_exactTracedDetailedExecution
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (state : GlobalHighDirectTracedState) :
    GlobalFirstLaneErases
      ((globalFirstLaneExactTracedDetailedExecution adversary keyView edgeHigh
        ).run state)
      ((globalHighDirectTracedDetailedExecution adversary keyView
        edgeHigh).run state) := by
  unfold globalFirstLaneExactTracedDetailedExecution
    globalHighDirectTracedDetailedExecution
  simp only [StateT.run_mk]
  apply (globalFirstLaneErases_simulateQ_run _ _
    (globalFirstLaneErase_exactTracedMappedAdversaryImpl keyView edgeHigh)
    (adversary.main keyView.publicKey) state).bind
  intro handled
  apply (globalFirstLaneErases_simulateQ_run _ _
    (globalFirstLaneErase_exactTracedVerifierImpl keyView edgeHigh)
    (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
      handled.1.message handled.1.signature) handled.2).bind
  intro verified
  exact GlobalFirstLaneErases.pure _

noncomputable def firstLaneValidEncodingActions
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) :
    EncodingActionTrace :=
  CappedEncodingMonitor.validActions trace.encodingActions

theorem globalFirstLaneEncodingHashQuery_validTrace
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneEncodingHashQuery secretKey leafIndex message randomness
          state)).run)) :
    firstLaneValidEncodingActions result.2 =
      CappedEncodingMonitor.validActions
        (if state.cache (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root
            leafIndex (message, randomness)) = none then
          [.sign leafIndex result.1.1]
        else []) := by
  unfold globalFirstLaneEncodingHashQuery at hresult
  cases hcache : state.cache
      (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex
        (message, randomness)) with
  | some output =>
      simp [hcache, firstLaneValidEncodingActions] at hresult ⊢
      exact hresult ▸ rfl
  | none =>
      simp only [ite_eq_left]
      dsimp only at hresult
      simp only [hcache] at hresult
      unfold globalFirstLaneFreshEncodingQuery at hresult
      simp [FirstLaneOracleSimulation.encodingSignAttemptQuery,
        FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl,
        FirstLaneOracleSimulation.traceFragment,
        WriterT.run_tell,
        firstLaneValidEncodingActions] at hresult ⊢
      obtain ⟨output, _houtput, rfl⟩ := hresult
      rfl

theorem globalFirstLaneEncodingHashQuery_cacheGrowth
    (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneEncodingHashQuery secretKey leafIndex message randomness
          state)).run)) :
    CacheGrowthRepresented
      (fun payload => Concrete.CacheView.encodingInput secretKey.parameter secretKey.root
        leafIndex payload)
      (fun _ output => EncodingMonitor.ObservedAction.sign leafIndex output)
      state.cache result.1.2.cache result.2.encodingActions ∧
    result.1.2.cache
      (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex
        (message, randomness)) = some result.1.1 := by
  let sampledInput := Concrete.CacheView.encodingInput secretKey.parameter secretKey.root
    leafIndex (message, randomness)
  unfold globalFirstLaneEncodingHashQuery at hresult
  cases hcache : state.cache sampledInput with
  | some output =>
      simp [sampledInput, hcache] at hresult
      subst result
      exact ⟨CacheGrowthRepresented.refl _ _ _, hcache⟩
  | none =>
      dsimp only at hresult
      simp only [sampledInput] at hcache
      simp only [hcache] at hresult
      unfold globalFirstLaneFreshEncodingQuery at hresult
      simp [FirstLaneOracleSimulation.encodingSignAttemptQuery,
        FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl,
        FirstLaneOracleSimulation.traceFragment,
        WriterT.run_tell] at hresult
      obtain ⟨output, _houtput, rfl⟩ := hresult
      exact ⟨CacheGrowthRepresented.cacheQuery state.cache
        (message, randomness) output hcache (by simp),
        QueryCache.cacheQuery_self _ _ _⟩

theorem globalFirstLaneLiftRevealProbe_encodingProjection {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (computation : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α) :
    Prod.map id FirstLaneOracleSimulation.ActionTrace.encodingActions <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneLiftRevealProbe computation)).run =
      (fun result => (result, ([] : EncodingActionTrace))) <$>
        simulateQ (RevealProbeOracleSimulation.eagerImpl table) computation := by
  rw [globalFirstLaneLiftRevealProbe, ← QueryImpl.simulateQ_compose]
  have htarget :
      (simulateQ ((RevealProbeOracleSimulation.eagerImpl table).withTraceAppend
        (fun _ _ => ([] : EncodingActionTrace))) computation).run =
        (fun result => (result, ([] : EncodingActionTrace))) <$>
          simulateQ (RevealProbeOracleSimulation.eagerImpl table) computation :=
    QueryImpl.run_simulateQ_withTraceAppend_const_empty
      (RevealProbeOracleSimulation.eagerImpl table) computation
  rw [← htarget]
  apply QueryImpl.mapLog_run_simulateQ_of_query
  · rfl
  · exact FirstLaneOracleSimulation.ActionTrace.encodingActions_append
  · intro input
    cases input <;>
      simp [globalFirstLaneRevealProbeImpl,
        FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl,
        FirstLaneOracleSimulation.traceFragment,
        FirstLaneOracleSimulation.ActionTrace.encodingActions,
        FirstLaneOracleSimulation.uniformQuery,
        FirstLaneOracleSimulation.probeQuery,
        FirstLaneOracleSimulation.revealQuery,
        RevealProbeOracleSimulation.eagerImpl,
        WriterT.run_tell]

theorem globalFirstLaneLiftRevealProbe_encodingActions_eq_nil {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (computation : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α)
    (result : α ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneLiftRevealProbe computation)).run)) :
    result.2.encodingActions = [] := by
  have hmapped : (result.1, result.2.encodingActions) ∈ support
      (Prod.map id FirstLaneOracleSimulation.ActionTrace.encodingActions <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneLiftRevealProbe computation)).run) := by
    rw [support_map]
    exact ⟨result, hresult, rfl⟩
  rw [globalFirstLaneLiftRevealProbe_encodingProjection] at hmapped
  rw [support_map] at hmapped
  obtain ⟨value, _hvalue, heq⟩ := hmapped
  exact congrArg Prod.snd heq.symm

theorem globalFirstLaneSignatureReveal_result_eq
    (request : SignRequest) (encoding : Encoding)
    (signature : Signature) (state : GlobalCausalHashState)
    (result : (Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneLiftRevealProbe
          ((revealGlobalSignature request encoding signature).run
            state))).run)) :
    result.1 = globalSignatureFullRevealResult table request encoding
      signature state := by
  have hprojected : (result.1, result.2.chainActions) ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneErase
          (globalFirstLaneLiftRevealProbe
            ((revealGlobalSignature request encoding
              signature).run state)))).run) := by
    rw [← simulate_globalFirstLaneEagerTrace_chainProjection, support_map]
    exact ⟨result, hresult, rfl⟩
  rw [globalFirstLaneErase_liftRevealProbe,
    simulate_eagerTrace_revealGlobalSignature] at hprojected
  simp only [support_pure, Set.mem_singleton_iff] at hprojected
  exact congrArg Prod.fst hprojected

theorem mem_support_globalFirstLaneSigningQuery
    {table : GlobalChainValueIndex → Digest} {keyView : ProgrammedGlobalChainKeygenView}
    {request : SignRequest} {state : GlobalCausalHashState}
    {result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex}
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSigningQuery keyView request state)).run)) :
    ∃ base, result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSignBoundedAttempts keyView request base signingAttemptLimit 0
          state)).run) := by
  unfold globalFirstLaneSigningQuery at hresult
  rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff,
    FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp] at hresult
  obtain ⟨baseTrace, hbaseTrace, hresult⟩ := hresult
  rw [support_map] at hbaseTrace
  obtain ⟨base, _hbase, rfl⟩ := hbaseTrace
  rw [support_map] at hresult
  obtain ⟨attemptTrace, hattempt, rfl⟩ := hresult
  exact ⟨base, hattempt⟩

theorem globalFirstLaneSigningAttempt_support_decompose
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSigningAttempt keyView request randomness state)).run)) :
    ∃ encodedHead,
      encodedHead ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneEncodingHashQuery keyView.secretKey request.leafIndex
            request.message randomness state)).run) ∧
      ((TargetSum.decodeDigest (truncateHash encodedHead.1.1) = none ∧
          result = ((none, encodedHead.1.2), encodedHead.2)) ∨
        ∃ encoding revealedHead,
          TargetSum.decodeDigest (truncateHash encodedHead.1.1) =
              some encoding ∧
            revealedHead ∈ support
              ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                (globalFirstLaneLiftRevealProbe
                  ((revealGlobalSignature request encoding
                    (Concrete.CacheReplay.signWithEncoding keyView.cache
                      keyView.secretKey request.leafIndex randomness encoding)).run
                        encodedHead.1.2))).run) ∧
            revealedHead.1 =
              globalSignatureFullRevealResult table request encoding
                (Concrete.CacheReplay.signWithEncoding keyView.cache
                  keyView.secretKey request.leafIndex randomness encoding)
                encodedHead.1.2 ∧
            result = ((some revealedHead.1.1, revealedHead.1.2),
              encodedHead.2 ++ revealedHead.2)) := by
  unfold globalFirstLaneSigningAttempt at hresult
  rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hresult
  obtain ⟨encodedHead, hencoded, htail⟩ := hresult
  rw [support_map] at htail
  obtain ⟨tailResult, htail, rfl⟩ := htail
  refine ⟨encodedHead, hencoded, ?_⟩
  cases hdecode : TargetSum.decodeDigest (truncateHash encodedHead.1.1) with
  | none =>
      simp [hdecode] at htail
      subst tailResult
      refine Or.inl ⟨rfl, ?_⟩
      simp [Prod.map]
  | some encoding =>
      simp only [hdecode] at htail
      rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at htail
      obtain ⟨revealedHead, hrevealed, hpure⟩ := htail
      simp only [simulateQ_pure, WriterT.run_pure, map_pure, mem_support_pure_iff] at hpure
      subst tailResult
      have hrevealedResult := globalFirstLaneSignatureReveal_result_eq table
        request encoding
          (Concrete.CacheReplay.signWithEncoding keyView.cache keyView.secretKey
            request.leafIndex randomness encoding)
          encodedHead.1.2 revealedHead hrevealed
      refine Or.inr
        ⟨encoding, revealedHead, rfl, hrevealed, hrevealedResult, ?_⟩
      simp [Prod.map]

theorem globalFirstLaneAttackerHashQueryAtLeafIndex_trace
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneAttackerHashQueryAtLeafIndex secretKey input state leafIndex)
        ).run)) :
    result.2.encodingActions =
      if state.cache input = none then [.query leafIndex result.1.1] else [] := by
  cases hcache : state.cache input with
  | some output =>
      rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ _ hcache]
        at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      simp [FirstLaneOracleSimulation.ActionTrace.encodingActions]
  | none =>
      rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ hcache]
        at hresult
      unfold globalFirstLaneFreshEncodingQuery at hresult
      simp [FirstLaneOracleSimulation.encodingQuery,
        FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl,
        FirstLaneOracleSimulation.traceFragment,
        WriterT.run_tell] at hresult
      obtain ⟨output, _houtput, rfl⟩ := hresult
      simp [FirstLaneOracleSimulation.ActionTrace.encodingActions]

theorem globalFirstLaneAttackerHashQueryAtLeafIndex_cacheGrowth
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneAttackerHashQueryAtLeafIndex secretKey input state leafIndex)
        ).run)) :
    CacheGrowthRepresented
      (fun _ : Unit => input)
      (fun _ output => EncodingMonitor.ObservedAction.query leafIndex output)
      state.cache result.1.2.cache result.2.encodingActions ∧
    result.1.2.cache input = some result.1.1 := by
  cases hcache : state.cache input with
  | some output =>
      rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ _ hcache]
        at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      constructor
      · simpa [globalCausalRecordedState_cache,
          FirstLaneOracleSimulation.ActionTrace.encodingActions] using
          (CacheGrowthRepresented.refl
            (fun _ : Unit => input)
            (fun _ output => EncodingMonitor.ObservedAction.query leafIndex output)
            state.cache)
      · simpa only [globalCausalRecordedState_cache] using hcache
  | none =>
      rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ hcache]
        at hresult
      unfold globalFirstLaneFreshEncodingQuery at hresult
      simp [FirstLaneOracleSimulation.encodingQuery,
        FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl,
        FirstLaneOracleSimulation.traceFragment,
        WriterT.run_tell] at hresult
      obtain ⟨output, _houtput, rfl⟩ := hresult
      constructor
      · constructor
        · simpa [GlobalCausalHashState.setCache,
            globalCausalRecordedState_cache] using
            QueryCache.le_cacheQuery state.cache hcache
        · intro _ targetOutput _hfresh hfinal
          change (state.cache.cacheQuery input output) input =
            some targetOutput at hfinal
          rw [QueryCache.cacheQuery_self] at hfinal
          have : output = targetOutput := Option.some.inj hfinal
          subst targetOutput
          simp [FirstLaneOracleSimulation.ActionTrace.encodingActions]
      · exact QueryCache.cacheQuery_self _ _ _

def GlobalFirstLaneSigningSummary
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  CacheGrowthRepresented
      (fun payload => Concrete.CacheView.encodingInput
        keyView.secretKey.parameter keyView.secretKey.root request.leafIndex payload)
      (fun _ output => EncodingMonitor.ObservedAction.sign
        request.leafIndex output)
      state.cache result.1.2.cache result.2.encodingActions ∧
    List.Sublist (CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions) [request.leafIndex] ∧
    (result.1.1 = none →
      CappedEncodingMonitor.validObservedSignLeafIndices
        result.2.encodingActions = [])

theorem globalFirstLaneSigningAttempt_summary
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSigningAttempt keyView request randomness state)).run)) :
    GlobalFirstLaneSigningSummary keyView request state result := by
  obtain ⟨encodedHead, hencoded, hcases⟩ :=
    globalFirstLaneSigningAttempt_support_decompose table keyView request randomness state
      result hresult
  have hgrowth := globalFirstLaneEncodingHashQuery_cacheGrowth table
    keyView.secretKey request.leafIndex request.message randomness state
      encodedHead hencoded
  have htrace := globalFirstLaneEncodingHashQuery_validTrace table
    keyView.secretKey request.leafIndex request.message randomness state
      encodedHead hencoded
  have htrace' : CappedEncodingMonitor.validActions
      encodedHead.2.encodingActions =
        CappedEncodingMonitor.validActions
          (if state.cache
              (Concrete.CacheView.encodingInput keyView.secretKey.parameter keyView.secretKey.root
                request.leafIndex (request.message, randomness)) = none then
            [.sign request.leafIndex encodedHead.1.1]
          else []) := by
    simpa [firstLaneValidEncodingActions] using htrace
  rcases hcases with hreject | haccept
  · obtain ⟨hdecode, hresultEq⟩ := hreject
    subst result
    have hinvalidDigest :
        ¬TargetSum.ValidDigest (truncateHash encodedHead.1.1) := by
      intro ⟨encoding, hencoding⟩
      rw [hdecode] at hencoding
      contradiction
    have hleafIndices : CappedEncodingMonitor.validObservedSignLeafIndices
        encodedHead.2.encodingActions = [] := by
      unfold CappedEncodingMonitor.validObservedSignLeafIndices
      rw [htrace']
      by_cases hcache : state.cache
          (Concrete.CacheView.encodingInput keyView.secretKey.parameter keyView.secretKey.root
            request.leafIndex (request.message, randomness)) = none
      · simp [hcache, CappedEncodingMonitor.validActions,
          CappedEncodingMonitor.ActionValid, hinvalidDigest,
          EncodingMonitor.observedSignLeafIndices]
      · simp [hcache, CappedEncodingMonitor.validActions,
          EncodingMonitor.observedSignLeafIndices]
    refine ⟨hgrowth.1, ?_, ?_⟩
    · rw [hleafIndices]
      simp
    · intro _hnone
      exact hleafIndices
  · obtain ⟨encoding, revealedHead, _hdecode, hrevealed,
      hrevealedResult, hresultEq⟩ := haccept
    subst result
    have hrevealTrace : revealedHead.2.encodingActions = [] :=
      globalFirstLaneLiftRevealProbe_encodingActions_eq_nil table _ _ hrevealed
    have hfinalCache : revealedHead.1.2.cache = encodedHead.1.2.cache := by
      rw [hrevealedResult, globalSignatureFullRevealResult_cache]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rw [hfinalCache]
        exact hgrowth.1.1
      · intro payload output hfresh hfinal
        rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
        apply List.mem_append_left
        apply hgrowth.1.2 payload output hfresh
        rw [← hfinalCache]
        exact hfinal
    · unfold CappedEncodingMonitor.validObservedSignLeafIndices
      rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
        hrevealTrace, List.append_nil, htrace']
      by_cases hcache : state.cache
          (Concrete.CacheView.encodingInput keyView.secretKey.parameter keyView.secretKey.root
            request.leafIndex (request.message, randomness)) = none
      · simp only [hcache, ite_eq_left]
        change List.Sublist
          (CappedEncodingMonitor.validObservedSignLeafIndices
            [.sign request.leafIndex encodedHead.1.1]) [request.leafIndex]
        rw [CappedEncodingMonitor.validObservedSignLeafIndices_singleton_sign]
        split <;> simp
      · simp [hcache, CappedEncodingMonitor.validActions,
          EncodingMonitor.observedSignLeafIndices]
    · intro hnone
      contradiction

theorem globalFirstLaneSignBoundedAttempts_summary
    (attempts trial : Nat) (base : Randomness)
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSignBoundedAttempts keyView request base attempts trial state)
        ).run)) :
    GlobalFirstLaneSigningSummary keyView request state result := by
  induction attempts generalizing trial state result with
  | zero =>
      simp [globalFirstLaneSignBoundedAttempts] at hresult
      subst result
      refine ⟨CacheGrowthRepresented.refl _ _ _, ?_, ?_⟩ <;>
        simp [CappedEncodingMonitor.validObservedSignLeafIndices,
          FirstLaneOracleSimulation.ActionTrace.encodingActions,
          CappedEncodingMonitor.validActions,
          EncodingMonitor.observedSignLeafIndices]
  | succ attempts ih =>
      rw [globalFirstLaneSignBoundedAttempts, simulateQ_bind,
        WriterT.run_bind', mem_support_bind_iff] at hresult
      obtain ⟨attemptHead, hattempt, hcontinuation⟩ := hresult
      rw [support_map] at hcontinuation
      obtain ⟨tailResult, htail, rfl⟩ := hcontinuation
      have hhead := globalFirstLaneSigningAttempt_summary table keyView
        request _ state attemptHead hattempt
      cases hoption : attemptHead.1.1 with
      | some signature =>
          simp [hoption] at htail
          subst tailResult
          simpa [GlobalFirstLaneSigningSummary,
            FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
              using And.intro hhead.1 hhead.2.1
      | none =>
          simp only [hoption] at htail
          have htailSummary := ih (trial + 1) attemptHead.1.2 tailResult htail
          refine ⟨?_, ?_, ?_⟩
          · simpa [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
              using hhead.1.trans htailSummary.1
          · change List.Sublist
              (CappedEncodingMonitor.validObservedSignLeafIndices
                (attemptHead.2 ++ tailResult.2).encodingActions)
              [request.leafIndex]
            rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
              CappedEncodingMonitor.validObservedSignLeafIndices_append,
              hhead.2.2 hoption]
            simpa using htailSummary.2.1
          · intro hfinal
            have htailNone : tailResult.1.1 = none := by
              simpa using hfinal
            change CappedEncodingMonitor.validObservedSignLeafIndices
              (attemptHead.2 ++ tailResult.2).encodingActions = []
            rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
              CappedEncodingMonitor.validObservedSignLeafIndices_append,
              hhead.2.2 hoption, htailSummary.2.2 htailNone]
            rfl

theorem globalFirstLaneSigningQuery_cacheGrowth
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSigningQuery keyView request state)).run)) :
    CacheGrowthRepresented
      (fun payload => Concrete.CacheView.encodingInput
        keyView.secretKey.parameter keyView.secretKey.root request.leafIndex payload)
      (fun _ output => EncodingMonitor.ObservedAction.sign
        request.leafIndex output)
      state.cache result.1.2.cache result.2.encodingActions := by
  obtain ⟨base, hattempt⟩ := mem_support_globalFirstLaneSigningQuery hresult
  exact (globalFirstLaneSignBoundedAttempts_summary signingAttemptLimit 0 base table
    keyView request state result hattempt).1

theorem globalFirstLaneSigningQuery_validSignLeafIndices_sublist_singleton
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSigningQuery keyView request state)).run)) :
    List.Sublist (CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions) [request.leafIndex] := by
  obtain ⟨base, hattempt⟩ := mem_support_globalFirstLaneSigningQuery hresult
  exact (globalFirstLaneSignBoundedAttempts_summary signingAttemptLimit 0 base table
    keyView request state result hattempt).2.1

theorem encodingActionTraceUpdate_sublist_of_observation_mem
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState finalState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (initialTrace externalTrace : EncodingActionTrace)
    (hrepresented : ∀ observation,
      encodingObservation? secretKey input initialState output finalState =
          some observation →
        observation ∈ externalTrace) :
    List.Sublist
      (encodingActionTraceUpdate secretKey input initialState output finalState
        initialTrace)
      (initialTrace ++ externalTrace) := by
  unfold encodingActionTraceUpdate
  cases hobservation : encodingObservation? secretKey input initialState output
      finalState with
  | none => exact List.sublist_append_left initialTrace externalTrace
  | some observation =>
      exact (List.Sublist.refl initialTrace).append
        (List.singleton_sublist.mpr (hrepresented observation hobservation))

theorem globalFirstLaneHashQuery_observation_mem (hashInput : HashInput)
    (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneAttackerHashQueryFromHighRun
          (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey
            hashInput state)).run))
    (observation : EncodingMonitor.ObservedAction)
    (hobservation : encodingObservation? keyView.secretKey
      (.inl (.inr hashInput) : (OracleWorld + SigningSpec).Domain)
      (state.cache, []) result.1.1 (result.1.2.cache, []) = some observation) :
    observation ∈ result.2.encodingActions := by
  cases hleafIndex : encodingInputLeafIndex? keyView.secretKey.parameter keyView.secretKey.root hashInput with
  | none =>
      by_cases hfresh : state.cache hashInput = none
      <;> simp [encodingObservation?, hfresh, hleafIndex] at hobservation
  | some leafIndex =>
      by_cases hfresh : state.cache hashInput = none
      · rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ leafIndex
          hleafIndex] at hresult
        have htrace := globalFirstLaneAttackerHashQueryAtLeafIndex_trace table
          keyView.secretKey hashInput state leafIndex result hresult
        have haction : EncodingMonitor.ObservedAction.query leafIndex result.1.1 ∈
            result.2.encodingActions := by
          simp [htrace, hfresh]
        have hobservation' : EncodingMonitor.ObservedAction.query leafIndex
            result.1.1 = observation :=
          Option.some.inj (by simpa [encodingObservation?, hfresh, hleafIndex]
            using hobservation)
        simpa [← hobservation'] using haction
      · simp [encodingObservation?, hfresh] at hobservation

theorem globalFirstLaneSigningQuery_observation_mem (request : SignRequest)
    (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSigningQuery keyView request state)).run))
    (observation : EncodingMonitor.ObservedAction)
    (hobservation : encodingObservation? keyView.secretKey
      (.inr request : (OracleWorld + SigningSpec).Domain) (state.cache, [])
      result.1.1 (result.1.2.cache, []) = some observation) :
    observation ∈ result.2.encodingActions := by
  cases houtput : result.1.1 with
  | none => simp [encodingObservation?, houtput] at hobservation
  | some signature =>
      let signedInput := Concrete.CacheView.encodingInput
        keyView.secretKey.parameter keyView.secretKey.root request.leafIndex
          (request.message, signature.randomness)
      by_cases hfresh : state.cache signedInput = none
      · cases hfinal : result.1.2.cache signedInput with
        | none =>
            simp [encodingObservation?, signedInput, hfresh, hfinal, houtput]
              at hobservation
        | some hashOutput =>
            have hgrowth := globalFirstLaneSigningQuery_cacheGrowth table
              keyView request state result hresult
            have haction := hgrowth.2
              (request.message, signature.randomness) hashOutput
              (by simpa [signedInput] using hfresh)
              (by simpa [signedInput] using hfinal)
            have hobservation' : EncodingMonitor.ObservedAction.sign
                request.leafIndex hashOutput = observation :=
              Option.some.inj (by simpa [encodingObservation?, signedInput,
                hfresh, hfinal, houtput] using hobservation)
            simpa [← hobservation'] using haction
      · simp [encodingObservation?, signedInput, hfresh, houtput]
          at hobservation

theorem globalFirstLaneUniformQuery_trace_sublist (n : Nat)
    (state : GlobalCausalHashState) (initialTrace : EncodingActionTrace)
    (result : (Fin (n + 1) × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) :
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey
        (.inl (.inl n) : (OracleWorld + SigningSpec).Domain) (state.cache, [])
          result.1.1 (result.1.2.cache, []) initialTrace)
      (initialTrace ++ result.2.encodingActions) := by
  simp [encodingActionTraceUpdate, encodingObservation?]

theorem globalFirstLaneHashQuery_trace_sublist
    (hashInput : HashInput)
    (state : GlobalCausalHashState) (initialTrace : EncodingActionTrace)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneAttackerHashQueryFromHighRun
          (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey
            hashInput state)).run)) :
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey
        (.inl (.inr hashInput) : (OracleWorld + SigningSpec).Domain)
          (state.cache, []) result.1.1 (result.1.2.cache, []) initialTrace)
      (initialTrace ++ result.2.encodingActions) := by
  apply encodingActionTraceUpdate_sublist_of_observation_mem
  intro observation hobservation
  exact globalFirstLaneHashQuery_observation_mem table keyView edgeHigh
    hashInput state result hresult observation hobservation

theorem globalFirstLaneSigningQuery_trace_sublist (request : SignRequest)
    (state : GlobalCausalHashState) (initialTrace : EncodingActionTrace)
    (result : (Option Signature × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneSigningQuery keyView request state)).run)) :
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey
        (.inr request : (OracleWorld + SigningSpec).Domain) (state.cache, [])
          result.1.1 (result.1.2.cache, []) initialTrace)
      (initialTrace ++ result.2.encodingActions) := by
  apply encodingActionTraceUpdate_sublist_of_observation_mem
  intro observation hobservation
  exact globalFirstLaneSigningQuery_observation_mem table keyView request
    state result hresult observation hobservation

theorem globalExactTracedLift_trace_sublist
    (input : (OracleWorld + SigningSpec).Domain)
    (base : StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld)
      ((OracleWorld + SigningSpec).Range input))
    (state : GlobalHighDirectTracedState)
    (initialTrace : EncodingActionTrace)
    (result : ((OracleWorld + SigningSpec).Range input ×
      GlobalHighDirectTracedState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalExactTracedLift keyView input base).run state)).run))
    (hbaseSub : ∀ baseResult,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (base.run state.causalState)).run) →
      List.Sublist
        (encodingActionTraceUpdate keyView.secretKey input
          (state.causalState.cache, []) baseResult.1.1
            (baseResult.1.2.cache, []) initialTrace)
        (initialTrace ++ baseResult.2.encodingActions)) :
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey input
        (state.causalState.cache, []) result.1.1
          (result.1.2.causalState.cache, []) initialTrace)
      (initialTrace ++ result.2.encodingActions) := by
  unfold globalExactTracedLift at hresult
  rw [StateT.run_mk, simulateQ_map, WriterT.run_map', support_map] at hresult
  obtain ⟨baseResult, hbase, heq⟩ := hresult
  subst result
  unfold globalExactTracedNextState
  simpa using hbaseSub baseResult hbase

abbrev GlobalFirstLaneOracleTraceSublist : Prop :=
  ∀ (input : OracleWorld.Domain)
    (state : GlobalCausalHashState) (encodingTrace : EncodingActionTrace)
    (result : (OracleWorld.Range input × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
    result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneOracleExecution keyView edgeHigh input state)).run) →
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey (.inl input)
        (state.cache, []) result.1.1 (result.1.2.cache, []) encodingTrace)
      (encodingTrace ++ result.2.encodingActions)

theorem globalFirstLaneOracleTraceSublist_holds :
    GlobalFirstLaneOracleTraceSublist table keyView edgeHigh := by
  intro input state encodingTrace result hresult
  cases input with
  | inl n =>
      exact globalFirstLaneUniformQuery_trace_sublist keyView n state
        encodingTrace result
  | inr hashInput =>
      exact globalFirstLaneHashQuery_trace_sublist table keyView edgeHigh
        hashInput state encodingTrace result (mem_of_heq_set hresult rfl HEq.rfl HEq.rfl)

abbrev GlobalFirstLaneExactTracedOracleTraceSublist : Prop :=
  ∀ (input : OracleWorld.Domain)
    (state : GlobalHighDirectTracedState)
    (initialTrace : EncodingActionTrace)
    (result : (OracleWorld.Range input × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
    result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalFirstLaneExactTracedOracleImpl keyView edgeHigh input).run
          state)).run) →
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey (.inl input)
        (state.causalState.cache, []) result.1.1
          (result.1.2.causalState.cache, []) initialTrace)
      (initialTrace ++ result.2.encodingActions)

theorem globalFirstLaneExactTracedOracleTraceSublist_holds :
    GlobalFirstLaneExactTracedOracleTraceSublist table keyView edgeHigh := by
  intro input state initialTrace result hresult
  unfold globalFirstLaneExactTracedOracleImpl at hresult
  apply globalExactTracedLift_trace_sublist table keyView
    (.inl input)
    (StateT.mk fun causalState =>
      globalFirstLaneOracleExecution keyView edgeHigh input causalState)
    state initialTrace result hresult
  exact globalFirstLaneOracleTraceSublist_holds table keyView edgeHigh
    input state.causalState initialTrace

theorem globalFirstLaneExactTracedSigningImpl_trace_sublist (request : SignRequest)
    (state : GlobalHighDirectTracedState)
    (initialTrace : EncodingActionTrace)
    (result : (SigningSpec.Range request × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalFirstLaneExactTracedSigningImpl keyView request).run state)
          ).run)) :
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey (.inr request)
        (state.causalState.cache, []) result.1.1
          (result.1.2.causalState.cache, []) initialTrace)
      (initialTrace ++ result.2.encodingActions) := by
  unfold globalFirstLaneExactTracedSigningImpl at hresult
  apply globalExactTracedLift_trace_sublist table keyView
    (.inr request) (globalFirstLaneSigningImpl keyView request) state
      initialTrace result hresult
  intro baseResult hbase
  exact globalFirstLaneSigningQuery_trace_sublist table keyView request
    state.causalState initialTrace baseResult hbase

theorem globalFirstLaneExactTracedMappedAdversaryImpl_query_trace_sublist
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalHighDirectTracedState)
    (initialTrace : EncodingActionTrace)
    (result : ((OracleWorld + SigningSpec).Range input ×
      GlobalHighDirectTracedState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh input
          ).run state)).run)) :
    List.Sublist
      (encodingActionTraceUpdate keyView.secretKey input
        (state.causalState.cache, []) result.1.1
          (result.1.2.causalState.cache, []) initialTrace)
      (initialTrace ++ result.2.encodingActions) := by
  cases input with
  | inl worldInput =>
      exact globalFirstLaneExactTracedOracleTraceSublist_holds table keyView
        edgeHigh worldInput state initialTrace result hresult
  | inr request =>
      exact globalFirstLaneExactTracedSigningImpl_trace_sublist table keyView
        request state initialTrace result hresult

theorem globalFirstLaneLiftRevealProbe_mem_eagerTrace_support {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (computation : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex) α)
    (result : α ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneLiftRevealProbe computation)).run)) :
    (result.1, result.2.chainActions) ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        computation).run) := by
  rw [← globalFirstLaneErase_liftRevealProbe computation,
    ← simulate_globalFirstLaneEagerTrace_chainProjection, support_map]
  exact ⟨result, hresult, rfl⟩

theorem globalFirstLaneHashQuery_cache_le (hashInput : HashInput)
    (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneAttackerHashQueryFromHighRun
          (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey
            hashInput state)).run)) :
    state.cache ≤ result.1.2.cache := by
  cases hleafIndex : encodingInputLeafIndex? keyView.secretKey.parameter keyView.secretKey.root hashInput with
  | some leafIndex =>
      rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ leafIndex
        hleafIndex] at hresult
      exact (globalFirstLaneAttackerHashQueryAtLeafIndex_cacheGrowth table
        keyView.secretKey hashInput state leafIndex result hresult).1.1
  | none =>
      rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_none _ _ _ _ hleafIndex]
        at hresult
      have hprojected := globalFirstLaneLiftRevealProbe_mem_eagerTrace_support
        table ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey
            hashInput).run state) result hresult
      exact
        simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_cache_le
          table (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey
            hashInput state (result.1, result.2.chainActions) hprojected

@[irreducible]
noncomputable def globalFirstLaneVerifierHashExecution (hashInput : HashInput)
    (state : GlobalCausalHashState) : OracleComp GlobalFirstLaneWorld
      (HashOutput × GlobalCausalHashState) :=
  globalFirstLaneAttackerHashQueryFromHighRun
    (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey hashInput
      state

theorem globalFirstLaneVerifierHashExecution_cache_le
    (hashInput : HashInput) (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput
          state)).run)) :
    state.cache ≤ result.1.2.cache :=
  globalFirstLaneHashQuery_cache_le table keyView edgeHigh hashInput state result
    (mem_of_heq_set hresult rfl (by unfold globalFirstLaneVerifierHashExecution; exact HEq.rfl)
      HEq.rfl)

theorem simulateQ_eagerTrace_state_cache_le {ι : Type _} {α : Type _}
    {spec : OracleSpec ι} {State : Type}
    (table : GlobalChainValueIndex → Digest)
    (implRun : ∀ input : spec.Domain, State →
      OracleComp GlobalFirstLaneWorld (spec.Range input × State))
    (stateCache : State → QueryCache HashSpec)
    (hstep : ∀ (input : spec.Domain) (state : State)
      (result : (spec.Range input × State) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      result ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (implRun input state)).run) →
      stateCache state ≤ stateCache result.1.2)
    (computation : OracleComp spec α) (initialState : State)
    (result : (α × State) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (fun input => StateT.mk (implRun input)) computation).run
          initialState)).run)) :
    stateCache initialState ≤ stateCache result.1.2 := by
  apply simulateQ_eagerTrace_support_invariant table
    (fun input => StateT.mk (implRun input))
    (fun initial _trace final => stateCache initial ≤ stateCache final)
  · intro state
    exact le_rfl
  · intro initial middle final _ _ hhead htail
    exact hhead.trans htail
  · exact hstep
  · exact hresult

theorem globalFirstLaneVerifierHashExecution_simulateQ_cache_le {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp HashSpec α)
    (initialState : GlobalCausalHashState)
    (result : (α × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (fun hashInput => StateT.mk
          (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput))
            computation).run initialState)).run)) :
    initialState.cache ≤ result.1.2.cache :=
  simulateQ_eagerTrace_state_cache_le table
    (globalFirstLaneVerifierHashExecution keyView edgeHigh)
      (fun state : GlobalCausalHashState => state.cache)
      (fun hashInput state result h => globalFirstLaneVerifierHashExecution_cache_le table keyView
        edgeHigh hashInput state result (mem_of_heq_set h rfl HEq.rfl HEq.rfl))
      computation initialState result (mem_of_heq_set hresult rfl HEq.rfl HEq.rfl)

@[irreducible]
noncomputable def concreteVerificationAfterDigest
    (publicKey : PublicKey) (leafIndex : LeafIndex) (signature : Signature)
    (digest : Digest) : OracleComp HashSpec Bool :=
  match TargetSum.decodeDigest digest with
  | none => pure false
  | some encoding => do
      let endpoints ← Concrete.recoverEndpoints publicKey.parameter leafIndex
        encoding signature
      let leaf ← Concrete.leafHash publicKey.parameter leafIndex endpoints
      Concrete.verifyAfterLeaf publicKey leafIndex signature leaf

theorem concreteVerify_eq_encodingHash_bind_afterDigest
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    (Concrete.verify publicKey leafIndex message signature :
        OracleComp HashSpec Bool) = (do
      let digest ← Concrete.encodingHash publicKey.parameter publicKey.root leafIndex message
        signature.randomness
      concreteVerificationAfterDigest publicKey leafIndex signature digest) := by
  unfold Concrete.verify concreteVerificationAfterDigest
  apply bind_congr
  intro digest
  cases TargetSum.decodeDigest digest <;> rfl

theorem globalFirstLaneVerifier_eq_hashExecution (forgery : Forgery) :
    simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
        (Concrete.scheme.verify keyView.publicKey forgery.leafIndex
          forgery.message forgery.signature) =
      simulateQ (fun hashInput => StateT.mk
        (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput))
        (Concrete.verify keyView.publicKey forgery.leafIndex forgery.message
          forgery.signature : OracleComp HashSpec Bool) := by
  change simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
      (liftM (Concrete.verify keyView.publicKey forgery.leafIndex
        forgery.message forgery.signature : OracleComp HashSpec Bool)) = _
  rw [← OracleComp.liftComp_eq_liftM]
  trans simulateQ (globalFirstLaneHashImpl keyView edgeHigh)
    (Concrete.verify keyView.publicKey forgery.leafIndex forgery.message
      forgery.signature : OracleComp HashSpec Bool)
  · apply QueryImpl.simulateQ_liftComp_right_eq_of_apply
    intro hashInput
    exact globalFirstLaneVerifierImpl_hash keyView edgeHigh hashInput
  · congr 1
    funext hashInput
    unfold globalFirstLaneVerifierHashExecution
    rfl

theorem concreteEncodingHash_eq_query
    (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) :
    (Concrete.encodingHash parameter root leafIndex message randomness :
        OracleComp HashSpec Digest) = (do
      let output ← HasQuery.query (spec := HashSpec)
        (Concrete.encodingHashInput parameter root leafIndex message randomness)
      pure (truncateHash output)) := by
  unfold Concrete.encodingHash Concrete.oracleHash
  rfl

theorem simulateQ_eagerTrace_query_pure_support_decompose {ι : Type _}
    {spec : OracleSpec ι} {State β : Type}
    (table : GlobalChainValueIndex → Digest)
    (implRun : ∀ input : spec.Domain, State →
      OracleComp GlobalFirstLaneWorld (spec.Range input × State))
    (input : spec.Domain) (finish : spec.Range input → β)
    (initialState : State)
    (result : (β × State) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (fun queryInput => StateT.mk (implRun queryInput)) (do
          let output ← (OracleSpec.query input :
            OracleComp spec (spec.Range input))
          pure (finish output))).run initialState)).run)) :
    ∃ queryHead : (spec.Range input × State) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex,
      queryHead ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (implRun input initialState)).run) ∧
      result = ((finish queryHead.1.1, queryHead.1.2), queryHead.2) := by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind,
    WriterT.run_bind', mem_support_bind_iff] at hresult
  obtain ⟨queryHead, hquery, hrest⟩ := hresult
  rw [support_map] at hrest
  obtain ⟨tail, htail, rfl⟩ := hrest
  simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure',
    support_pure, Set.mem_singleton_iff] at htail
  subst tail
  rw [simulateQ_spec_query] at hquery
  refine ⟨queryHead, hquery, ?_⟩
  simp only [Prod.map_apply, id_eq]
  rw [show (∅ : FirstLaneOracleSimulation.ActionTrace
    GlobalChainValueIndex) = [] by rfl, List.append_nil]

theorem globalFirstLaneEncodingHash_support_decompose
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness)
    (initialState : GlobalCausalHashState)
    (result : (Digest × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (fun hashInput => StateT.mk
          (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput))
            (Concrete.encodingHash keyView.publicKey.parameter keyView.publicKey.root leafIndex message
              randomness : OracleComp HashSpec Digest)).run initialState)
                ).run)) :
    ∃ queryHead : (HashOutput × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex,
      queryHead ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneVerifierHashExecution keyView edgeHigh
            (Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root leafIndex message
        randomness) initialState)).run) ∧
      result = ((truncateHash queryHead.1.1, queryHead.1.2), queryHead.2) := by
  rw [concreteEncodingHash_eq_query] at hresult
  obtain ⟨queryHead, hquery, hresultEq⟩ := simulateQ_eagerTrace_query_pure_support_decompose table
    (globalFirstLaneVerifierHashExecution keyView edgeHigh)
      (Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root leafIndex message
        randomness) truncateHash
      initialState result (mem_of_heq_set hresult rfl HEq.rfl HEq.rfl)
  exact ⟨queryHead, mem_of_heq_set hquery rfl HEq.rfl HEq.rfl, hresultEq⟩

/-- A run of `first >>= next` splits into a run of `first` and one of `next`. -/
theorem simulateQ_eagerTrace_bind_support_decompose {ι : Type _}
    {spec : OracleSpec ι} {State α β : Type}
    (table : GlobalChainValueIndex → Digest)
    (implRun : ∀ input : spec.Domain, State →
      OracleComp GlobalFirstLaneWorld (spec.Range input × State))
    (first : OracleComp spec α) (next : α → OracleComp spec β) (initialState : State)
    (result : (β × State) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (fun queryInput => StateT.mk (implRun queryInput))
          (first >>= next)).run initialState)).run)) :
    ∃ (head : (α × State) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
      (tail : (β × State) × FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      head ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((simulateQ (fun queryInput => StateT.mk (implRun queryInput)) first).run
            initialState)).run) ∧
      tail ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((simulateQ (fun queryInput => StateT.mk (implRun queryInput)) (next head.1.1)).run
            head.1.2)).run) ∧
      result = (tail.1, head.2 ++ tail.2) := by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind,
    WriterT.run_bind', mem_support_bind_iff] at hresult
  obtain ⟨head, hhead, htail⟩ := hresult
  rw [support_map] at htail
  obtain ⟨tail, htail, rfl⟩ := htail
  refine ⟨head, tail, hhead, htail, ?_⟩
  cases tail
  rfl

theorem globalFirstLaneVerifier_support_decompose_raw
    (forgery : Forgery) (initialState : GlobalCausalHashState)
    (result : (Bool × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
          (Concrete.scheme.verify keyView.publicKey forgery.leafIndex
            forgery.message forgery.signature)).run initialState)).run)) :
    ∃ (queryHead : (HashOutput × GlobalCausalHashState) ×
          FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
      (tail : (Bool × GlobalCausalHashState) ×
          FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      queryHead ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneVerifierHashExecution keyView edgeHigh
            (Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root forgery.leafIndex forgery.message
        forgery.signature.randomness) initialState)).run) ∧
      tail ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((simulateQ (fun hashInput => StateT.mk
            (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput))
              (concreteVerificationAfterDigest keyView.publicKey forgery.leafIndex
                forgery.signature (truncateHash queryHead.1.1))).run
                  queryHead.1.2)).run) ∧
      result = (tail.1, queryHead.2 ++ tail.2) := by
  rw [globalFirstLaneVerifier_eq_hashExecution keyView edgeHigh forgery]
    at hresult
  rw [concreteVerify_eq_encodingHash_bind_afterDigest] at hresult
  obtain ⟨head, tail, hhead, htail, rfl⟩ := simulateQ_eagerTrace_bind_support_decompose table
    (globalFirstLaneVerifierHashExecution keyView edgeHigh) _ _ initialState result
    (mem_of_heq_set hresult rfl HEq.rfl HEq.rfl)
  obtain ⟨queryHead, hquery, rfl⟩ :=
    globalFirstLaneEncodingHash_support_decompose table keyView edgeHigh
      forgery.leafIndex forgery.message forgery.signature.randomness initialState
        head (mem_of_heq_set hhead rfl HEq.rfl HEq.rfl)
  exact ⟨queryHead, tail, hquery, mem_of_heq_set htail rfl HEq.rfl HEq.rfl, rfl⟩

theorem globalFirstLaneVerifier_support_decompose
    (forgery : Forgery) (initialState : GlobalCausalHashState)
    (hparameter : keyView.publicKey.parameter = keyView.secretKey.parameter)
    (hroot : keyView.publicKey.root = keyView.secretKey.root)
    (result : (Bool × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
          (Concrete.scheme.verify keyView.publicKey forgery.leafIndex
            forgery.message forgery.signature)).run initialState)).run)) :
    ∃ (queryHead : (HashOutput × GlobalCausalHashState) ×
          FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
      (tail : (Bool × GlobalCausalHashState) ×
          FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      queryHead ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneAttackerHashQueryAtLeafIndex keyView.secretKey
            (Concrete.CacheView.encodingInput keyView.secretKey.parameter keyView.secretKey.root
              forgery.leafIndex
                (forgery.message, forgery.signature.randomness))
            initialState forgery.leafIndex)).run) ∧
      tail ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((simulateQ (fun hashInput => StateT.mk
            (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput))
              (concreteVerificationAfterDigest keyView.publicKey forgery.leafIndex
                forgery.signature (truncateHash queryHead.1.1))).run
                  queryHead.1.2)).run) ∧
      result = (tail.1, queryHead.2 ++ tail.2) := by
  obtain ⟨queryHead, tail, hquery, htail, hresultEq⟩ :=
    globalFirstLaneVerifier_support_decompose_raw table keyView edgeHigh
      forgery initialState result hresult
  let targetInput := Concrete.CacheView.encodingInput
    keyView.secretKey.parameter keyView.secretKey.root forgery.leafIndex
      (forgery.message, forgery.signature.randomness)
  have hqueryInput :
      Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root forgery.leafIndex forgery.message
        forgery.signature.randomness = targetInput := by
    simp [targetInput, Concrete.CacheView.encodingInput, hparameter, hroot]
  have hleafIndex : encodingInputLeafIndex? keyView.secretKey.parameter keyView.secretKey.root targetInput =
      some forgery.leafIndex := by
    simp [targetInput]
  have hexecution : globalFirstLaneVerifierHashExecution keyView edgeHigh
      (Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root forgery.leafIndex forgery.message
        forgery.signature.randomness) initialState =
      globalFirstLaneAttackerHashQueryAtLeafIndex keyView.secretKey targetInput initialState
        forgery.leafIndex := by
    rw [hqueryInput]
    unfold globalFirstLaneVerifierHashExecution
    exact globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ forgery.leafIndex hleafIndex
  exact ⟨queryHead, tail, mem_of_heq_set hquery rfl (by rw [hexecution]) HEq.rfl, htail, hresultEq⟩

theorem globalFirstLaneVerifier_freshEncoding_mem_trace
    (forgery : Forgery) (initialState : GlobalCausalHashState)
    (hparameter : keyView.publicKey.parameter = keyView.secretKey.parameter)
    (hroot : keyView.publicKey.root = keyView.secretKey.root)
    (result : (Bool × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (targetOutput : HashOutput)
    (hfresh : initialState.cache
      (Concrete.CacheView.encodingInput keyView.secretKey.parameter keyView.secretKey.root
        forgery.leafIndex (forgery.message, forgery.signature.randomness)) = none)
    (hfinal : result.1.2.cache
      (Concrete.CacheView.encodingInput keyView.secretKey.parameter keyView.secretKey.root
        forgery.leafIndex (forgery.message, forgery.signature.randomness)) =
          some targetOutput)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
          (Concrete.scheme.verify keyView.publicKey forgery.leafIndex
            forgery.message forgery.signature)).run initialState)).run)) :
    .query forgery.leafIndex targetOutput ∈ result.2.encodingActions := by
  obtain ⟨queryHead, tail, hquery, htail, rfl⟩ :=
    globalFirstLaneVerifier_support_decompose table keyView edgeHigh forgery
      initialState hparameter hroot result hresult
  let targetInput := Concrete.CacheView.encodingInput
    keyView.secretKey.parameter keyView.secretKey.root forgery.leafIndex
      (forgery.message, forgery.signature.randomness)
  have hhead := globalFirstLaneAttackerHashQueryAtLeafIndex_cacheGrowth table
    keyView.secretKey targetInput initialState forgery.leafIndex queryHead hquery
  have htailLe := globalFirstLaneVerifierHashExecution_simulateQ_cache_le
    table keyView edgeHigh
      (concreteVerificationAfterDigest keyView.publicKey forgery.leafIndex
        forgery.signature (truncateHash queryHead.1.1))
      queryHead.1.2 tail htail
  have htailGrowth : CacheGrowthRepresented
      (fun _ : Unit => targetInput)
      (fun _ output => EncodingMonitor.ObservedAction.query forgery.leafIndex output)
      queryHead.1.2.cache tail.1.2.cache tail.2.encodingActions := by
    constructor
    · exact htailLe
    · intro _ output hfreshMiddle _hfinal
      have hcached := (globalFirstLaneAttackerHashQueryAtLeafIndex_cacheGrowth
        table keyView.secretKey targetInput initialState forgery.leafIndex
          queryHead hquery).2
      rw [hcached] at hfreshMiddle
      contradiction
  have hgrowth := hhead.1.trans htailGrowth
  simpa [FirstLaneOracleSimulation.ActionTrace.encodingActions_append] using
    hgrowth.2 () targetOutput
      (by simpa [targetInput] using hfresh)
      (by simpa [targetInput] using hfinal)

theorem globalFirstLaneExactTracedVerifierImpl_run_eq_map
    (input : OracleWorld.Domain)
    (state : GlobalHighDirectTracedState) :
    (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run state =
      (fun result => (result.1, state.withCausalState result.2)) <$>
        (globalFirstLaneVerifierImpl keyView edgeHigh input).run
          state.causalState := by
  unfold globalFirstLaneExactTracedVerifierImpl
  rfl

theorem globalFirstLaneExactTracedVerifier_simulateQ_run_eq_map {α : Type _}
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp OracleWorld α)
    (state : GlobalHighDirectTracedState) :
    (simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
        computation).run state =
      (fun result => (result.1, state.withCausalState result.2)) <$>
        (simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
          computation).run state.causalState :=
  globalExactTracedCausalLens.simulateQ_run_eq
    (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
    (globalFirstLaneVerifierImpl keyView edgeHigh)
    (globalFirstLaneExactTracedVerifierImpl_run_eq_map keyView edgeHigh)
    computation state

theorem globalFirstLaneExactTracedVerifier_eager_support_decompose {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp OracleWorld α)
    (state : GlobalHighDirectTracedState)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ
          (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
            computation).run state)).run)) :
    ∃ baseResult : (α × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
            computation).run state.causalState)).run) ∧
      result = ((baseResult.1.1, state.withCausalState baseResult.1.2),
        baseResult.2) := by
  rw [globalFirstLaneExactTracedVerifier_simulateQ_run_eq_map] at hresult
  rw [simulateQ_map, WriterT.run_map', support_map] at hresult
  obtain ⟨baseResult, hbase, heq⟩ := hresult
  exact ⟨baseResult, hbase, heq.symm⟩

theorem globalFirstLaneExactTracedVerifier_append_trace_sublist
    (forgery : Forgery)
    (state : GlobalHighDirectTracedState)
    (initialTrace : EncodingActionTrace)
    (hparameter : keyView.publicKey.parameter = keyView.secretKey.parameter)
    (hroot : keyView.publicKey.root = keyView.secretKey.root)
    (result : (Bool × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
          (Concrete.scheme.verify keyView.publicKey forgery.leafIndex
            forgery.message forgery.signature)).run state)).run)) :
    List.Sublist
      (appendVerificationEncodingObservation keyView.secretKey forgery
        state.causalState.cache result.1.2.causalState.cache
          initialTrace)
      (initialTrace ++ result.2.encodingActions) := by
  obtain ⟨baseResult, hbase, heq⟩ :=
    globalFirstLaneExactTracedVerifier_eager_support_decompose table keyView
      edgeHigh
      (Concrete.scheme.verify keyView.publicKey forgery.leafIndex
        forgery.message forgery.signature)
      state result hresult
  subst result
  let forgedInput := Concrete.CacheView.encodingInput
    keyView.secretKey.parameter keyView.secretKey.root forgery.leafIndex
      (forgery.message, forgery.signature.randomness)
  by_cases hfresh : state.causalState.cache forgedInput = none
  · cases houtput : baseResult.1.2.cache forgedInput with
    | none =>
        simp [appendVerificationEncodingObservation, forgedInput, hfresh,
          houtput]
    | some output =>
        have haction := globalFirstLaneVerifier_freshEncoding_mem_trace table
          keyView edgeHigh forgery state.causalState hparameter hroot baseResult
            output (by simpa [forgedInput] using hfresh)
              (by simpa [forgedInput] using houtput) hbase
        simpa [appendVerificationEncodingObservation, forgedInput, hfresh,
          houtput] using
            (List.Sublist.refl initialTrace).append
              (List.singleton_sublist.mpr haction)
  · simp [appendVerificationEncodingObservation, forgedInput, hfresh]

theorem globalFirstLaneUniformImpl_run
    (n : Nat) (state : GlobalCausalHashState) :
    (globalFirstLaneUniformImpl n).run state = (do
      let output ← FirstLaneOracleSimulation.uniformQuery n
      pure (output, state)) := by
  rfl

theorem globalFirstLaneUniformImpl_validSignLeafIndices_eq_nil (n : Nat)
    (state : GlobalCausalHashState)
    (result : (Fin (n + 1) × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalFirstLaneUniformImpl n).run state)).run)) :
    CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions = [] := by
  rw [globalFirstLaneUniformImpl_run] at hresult
  rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hresult
  obtain ⟨head, hhead, htail⟩ := hresult
  simp [FirstLaneOracleSimulation.uniformQuery,
    FirstLaneOracleSimulation.eagerTraceImpl,
    FirstLaneOracleSimulation.eagerImpl,
    FirstLaneOracleSimulation.traceFragment,
    WriterT.run_tell] at hhead
  obtain ⟨output, _houtput, rfl⟩ := hhead
  simp only [simulateQ_pure, WriterT.run_pure', map_pure, support_pure,
    Set.mem_singleton_iff, Prod.map_apply, id_eq] at htail
  subst result
  simp [CappedEncodingMonitor.validObservedSignLeafIndices,
    FirstLaneOracleSimulation.ActionTrace.encodingActions,
    CappedEncodingMonitor.validActions,
    EncodingMonitor.observedSignLeafIndices]

theorem globalFirstLaneHashRun_validSignLeafIndices_eq_nil
    (high : GlobalChainValueIndex → HighPart) (secretKey : SecretKey)
    (input : HashInput) (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state)
        ).run)) :
    CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions = [] := by
  cases hleafIndex : encodingInputLeafIndex? secretKey.parameter secretKey.root input with
  | none =>
      rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_none high secretKey
        input state hleafIndex] at hresult
      have htrace := globalFirstLaneLiftRevealProbe_encodingActions_eq_nil table
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run state)
          result hresult
      rw [htrace]
      simp [CappedEncodingMonitor.validObservedSignLeafIndices,
        CappedEncodingMonitor.validActions,
        EncodingMonitor.observedSignLeafIndices]
  | some leafIndex =>
      rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some high secretKey
        input state leafIndex hleafIndex] at hresult
      have htrace := globalFirstLaneAttackerHashQueryAtLeafIndex_trace table
        secretKey input state leafIndex result hresult
      rw [htrace]
      split
      · exact CappedEncodingMonitor.validObservedSignLeafIndices_singleton_query
          leafIndex result.1.1
      · rfl

theorem globalExactTracedLift_eager_support_decompose
    (input : (OracleWorld + SigningSpec).Domain)
    (base : StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld)
      ((OracleWorld + SigningSpec).Range input))
    (state : GlobalHighDirectTracedState)
    (result : ((OracleWorld + SigningSpec).Range input ×
      GlobalHighDirectTracedState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalExactTracedLift keyView input base).run state)).run)) :
    ∃ baseResult : ((OracleWorld + SigningSpec).Range input ×
        GlobalCausalHashState) ×
          FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (base.run state.causalState)).run) ∧
      result = ((baseResult.1.1,
        globalExactTracedNextState keyView input state baseResult.1.1
          baseResult.1.2), baseResult.2) := by
  unfold globalExactTracedLift at hresult
  rw [StateT.run_mk, simulateQ_map, WriterT.run_map', support_map] at hresult
  obtain ⟨baseResult, hbase, heq⟩ := hresult
  exact ⟨baseResult, hbase, heq.symm⟩

theorem globalFirstLaneExactTracedMappedAdversaryImpl_hash_eq_run (input : HashInput) :
    globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh
        (.inl (.inr input)) =
      globalExactTracedLift keyView (.inl (.inr input))
        (StateT.mk (globalFirstLaneAttackerHashQueryFromHighRun
          (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey
            input)) := by
  rfl

theorem globalExactTracedHash_validSignLeafIndices_eq_nil
    (input : HashInput)
    (base : StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld)
      HashOutput)
    (state : GlobalHighDirectTracedState)
    (result : (HashOutput × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalExactTracedLift keyView (.inl (.inr input)) base).run
          state)).run))
    (hnil : ∀ baseResult,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (base.run state.causalState)).run) →
      CappedEncodingMonitor.validObservedSignLeafIndices
        baseResult.2.encodingActions = []) :
    CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions = [] := by
  obtain ⟨baseResult, hbase, hresultEq⟩ :=
    globalExactTracedLift_eager_support_decompose table keyView
      (.inl (.inr input)) base state result hresult
  have htraceEq := congrArg (fun candidate =>
    CappedEncodingMonitor.validObservedSignLeafIndices
      candidate.2.encodingActions) hresultEq
  exact htraceEq.trans (hnil baseResult hbase)

theorem globalExactTracedHash_validSignLeafIndices_step
    (input : HashInput)
    (base : StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld)
      HashOutput)
    (state : GlobalHighDirectTracedState)
    (result : (HashOutput × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalExactTracedLift keyView (.inl (.inr input)) base).run
          state)).run))
    (hnil : ∀ baseResult,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (base.run state.causalState)).run) →
      CappedEncodingMonitor.validObservedSignLeafIndices
        baseResult.2.encodingActions = []) :
    List.Sublist
      ((state.attackerTrace.toSigningLog.map
          fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices
          result.2.encodingActions)
      (result.1.2.attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex) := by
  have htrace :=
    globalExactTracedHash_validSignLeafIndices_eq_nil table keyView
      input base state result hresult hnil
  obtain ⟨_baseResult, _hbase, hresultEq⟩ :=
    globalExactTracedLift_eager_support_decompose table keyView
      (.inl (.inr input)) base state result hresult
  have hstateEq : result.1.2.attackerTrace =
      state.attackerTrace ++ [AttackerAction.hash input] := by
    have hstateEq' := congrArg (fun candidate =>
      candidate.1.2.attackerTrace) hresultEq
    simpa [globalExactTracedNextState, attackerActionFragment] using hstateEq'
  have hstate : result.1.2.attackerTrace.toSigningLog.map
      (fun entry => entry.1.leafIndex) =
      state.attackerTrace.toSigningLog.map (fun entry => entry.1.leafIndex) := by
    rw [hstateEq, AttackerActionTrace.toSigningLog_append, List.map_append]
    simp [AttackerActionTrace.toSigningLog, AttackerAction.signingEntry?]
  rw [htrace, List.append_nil, hstate]

theorem globalExactTracedLift_oracle_validSignLeafIndices_step
    (worldInput : OracleWorld.Domain)
    (base : StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld)
      (OracleWorld.Range worldInput))
    (initialState : GlobalHighDirectTracedState)
    (result : (OracleWorld.Range worldInput ×
      GlobalHighDirectTracedState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalExactTracedLift keyView (.inl worldInput) base).run
          initialState)).run))
    (hnil : ∀ baseResult,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (base.run initialState.causalState)).run) →
      CappedEncodingMonitor.validObservedSignLeafIndices
        baseResult.2.encodingActions = []) :
    List.Sublist
      ((initialState.attackerTrace.toSigningLog.map
          fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices
          result.2.encodingActions)
      (result.1.2.attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex) := by
  obtain ⟨baseResult, hbase, hresultEq⟩ :=
    globalExactTracedLift_eager_support_decompose table keyView
      (.inl worldInput) base initialState result hresult
  have houtputEq : result.1.1 = baseResult.1.1 := by
    simpa using congrArg (fun candidate => candidate.1.1) hresultEq
  have hstate : result.1.2.attackerTrace =
      initialState.attackerTrace ++
        attackerActionFragment (.inl worldInput) result.1.1 := by
    have hstateEq := congrArg (fun candidate =>
      candidate.1.2.attackerTrace) hresultEq
    simpa [globalExactTracedNextState, houtputEq] using hstateEq
  have htrace : CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions = [] := by
    have htraceEq := congrArg (fun candidate =>
      CappedEncodingMonitor.validObservedSignLeafIndices
        candidate.2.encodingActions) hresultEq
    rw [htraceEq]
    exact hnil baseResult hbase
  rw [htrace, List.append_nil, hstate,
    AttackerActionTrace.toSigningLog_append, List.map_append]
  simp [attackerActionFragment, AttackerActionTrace.toSigningLog,
    AttackerAction.signingEntry?]

theorem globalExactTracedLift_signing_validSignLeafIndices_step
    (request : SignRequest)
    (base : StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld)
      (SigningSpec.Range request))
    (initialState : GlobalHighDirectTracedState)
    (result : (SigningSpec.Range request × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalExactTracedLift keyView (.inr request) base).run
          initialState)).run))
    (hsub : ∀ baseResult,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (base.run initialState.causalState)).run) →
      List.Sublist (CappedEncodingMonitor.validObservedSignLeafIndices
        baseResult.2.encodingActions) [request.leafIndex]) :
    List.Sublist
      ((initialState.attackerTrace.toSigningLog.map
          fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices
          result.2.encodingActions)
      (result.1.2.attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex) := by
  obtain ⟨baseResult, hbase, hresultEq⟩ :=
    globalExactTracedLift_eager_support_decompose table keyView
      (.inr request) base initialState result hresult
  have houtputEq : result.1.1 = baseResult.1.1 := by
    simpa using congrArg (fun candidate => candidate.1.1) hresultEq
  have hstate : result.1.2.attackerTrace =
      initialState.attackerTrace ++
        attackerActionFragment (.inr request) result.1.1 := by
    have hstateEq := congrArg (fun candidate =>
      candidate.1.2.attackerTrace) hresultEq
    simpa [globalExactTracedNextState, houtputEq] using hstateEq
  have htraceSub : List.Sublist
      (CappedEncodingMonitor.validObservedSignLeafIndices
        result.2.encodingActions) [request.leafIndex] := by
    have htraceEq := congrArg (fun candidate =>
      CappedEncodingMonitor.validObservedSignLeafIndices
        candidate.2.encodingActions) hresultEq
    rw [htraceEq]
    exact hsub baseResult hbase
  have happended := (List.Sublist.refl
    (initialState.attackerTrace.toSigningLog.map
      fun entry => entry.1.leafIndex)).append htraceSub
  rw [hstate]
  simpa [AttackerActionTrace.toSigningLog_append,
    attackerActionFragment, AttackerActionTrace.toSigningLog,
    AttackerAction.signingEntry?] using happended

theorem globalFirstLaneExactTracedMappedAdversaryImpl_uniform_validSignLeafIndices_step
    (n : Nat)
    (initialState : GlobalHighDirectTracedState)
    (result : ((OracleWorld + SigningSpec).Range (.inl (.inl n)) ×
      GlobalHighDirectTracedState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh
          (.inl (.inl n))).run initialState)).run)) :
    List.Sublist
      ((initialState.attackerTrace.toSigningLog.map
          fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices
          result.2.encodingActions)
      (result.1.2.attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex) := by
  unfold globalFirstLaneExactTracedMappedAdversaryImpl
    globalFirstLaneExactTracedOracleImpl at hresult
  apply globalExactTracedLift_oracle_validSignLeafIndices_step table
    keyView (.inl n)
    (StateT.mk fun causalState =>
      globalFirstLaneOracleExecution keyView edgeHigh (.inl n) causalState)
    initialState result hresult
  intro baseResult hbase
  exact globalFirstLaneUniformImpl_validSignLeafIndices_eq_nil table n
    initialState.causalState baseResult hbase

theorem globalFirstLaneExactTracedMappedAdversaryImpl_signing_validSignLeafIndices_step
    (request : SignRequest)
    (initialState : GlobalHighDirectTracedState)
    (result : ((OracleWorld + SigningSpec).Range (.inr request) ×
      GlobalHighDirectTracedState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh
          (.inr request)).run initialState)).run)) :
    List.Sublist
      ((initialState.attackerTrace.toSigningLog.map
          fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices
          result.2.encodingActions)
      (result.1.2.attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex) := by
  unfold globalFirstLaneExactTracedMappedAdversaryImpl
    globalFirstLaneExactTracedSigningImpl at hresult
  apply globalExactTracedLift_signing_validSignLeafIndices_step table
    keyView request (globalFirstLaneSigningImpl keyView request)
      initialState result hresult
  intro baseResult hbase
  exact globalFirstLaneSigningQuery_validSignLeafIndices_sublist_singleton table
    keyView request initialState.causalState baseResult hbase

theorem globalFirstLaneExactTracedMappedAdversary_validSignLeafIndices_sublist_of_hashRun {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (hashRun : HashInput → GlobalCausalHashState →
      OracleComp GlobalFirstLaneWorld (HashOutput × GlobalCausalHashState))
    (hhashEq : ∀ input,
      globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh
          (.inl (.inr input)) =
        globalExactTracedLift keyView (.inl (.inr input))
          (StateT.mk (hashRun input)))
    (hhashNil : ∀ input state result,
      result ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (hashRun input state)).run) →
      CappedEncodingMonitor.validObservedSignLeafIndices
        result.2.encodingActions = [])
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : GlobalHighDirectTracedState)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ
          (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
            computation).run initialState)).run)) :
    List.Sublist
      ((initialState.attackerTrace.toSigningLog.map
          fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices
          result.2.encodingActions)
      (result.1.2.attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex) := by
  apply simulateQ_eagerTrace_support_invariant table
    (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
    (fun initial trace final => List.Sublist
      ((initial.attackerTrace.toSigningLog.map fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices trace.encodingActions)
      (final.attackerTrace.toSigningLog.map fun entry => entry.1.leafIndex))
  · intro state
    simp [CappedEncodingMonitor.validObservedSignLeafIndices,
      FirstLaneOracleSimulation.ActionTrace.encodingActions,
      CappedEncodingMonitor.validActions, EncodingMonitor.observedSignLeafIndices]
  · intro initial middle final headTrace tailTrace hhead htail
    rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
      CappedEncodingMonitor.validObservedSignLeafIndices_append]
    simpa [List.append_assoc] using
      (hhead.append (List.Sublist.refl
        (CappedEncodingMonitor.validObservedSignLeafIndices
          tailTrace.encodingActions))).trans htail
  · intro input state stepResult hstep
    cases input with
    | inl worldInput =>
        cases worldInput with
        | inl n =>
            exact
              globalFirstLaneExactTracedMappedAdversaryImpl_uniform_validSignLeafIndices_step
                table keyView edgeHigh n state stepResult hstep
        | inr hashInput =>
            rw [hhashEq] at hstep
            apply globalExactTracedHash_validSignLeafIndices_step table keyView
              hashInput (StateT.mk (hashRun hashInput)) state stepResult hstep
            intro baseResult hbase
            exact hhashNil hashInput state.causalState baseResult hbase
    | inr request =>
        exact
          globalFirstLaneExactTracedMappedAdversaryImpl_signing_validSignLeafIndices_step
            table keyView edgeHigh request state stepResult hstep
  · exact hresult

theorem globalFirstLaneExactTracedMappedAdversary_validSignLeafIndices_sublist {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (initialState : GlobalHighDirectTracedState)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ
          (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
            computation).run initialState)).run)) :
    List.Sublist
      ((initialState.attackerTrace.toSigningLog.map
          fun entry => entry.1.leafIndex) ++
        CappedEncodingMonitor.validObservedSignLeafIndices
          result.2.encodingActions)
      (result.1.2.attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex) := by
  exact
    globalFirstLaneExactTracedMappedAdversary_validSignLeafIndices_sublist_of_hashRun
      table keyView edgeHigh
        (globalFirstLaneAttackerHashQueryFromHighRun
          (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey)
        (globalFirstLaneExactTracedMappedAdversaryImpl_hash_eq_run keyView
          edgeHigh)
        (globalFirstLaneHashRun_validSignLeafIndices_eq_nil table
          (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey)
        computation initialState result hresult

theorem globalFirstLaneVerifierImpl_hash_eq_run (input : HashInput) :
    globalFirstLaneVerifierImpl keyView edgeHigh (.inr input) =
      StateT.mk (globalFirstLaneAttackerHashQueryFromHighRun
        (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey input) := by
  rfl

theorem globalFirstLaneVerifier_validSignLeafIndices_eq_nil_of_hashRun {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (hashRun : HashInput → GlobalCausalHashState →
      OracleComp GlobalFirstLaneWorld (HashOutput × GlobalCausalHashState))
    (hhashEq : ∀ input,
      globalFirstLaneVerifierImpl keyView edgeHigh (.inr input) =
        StateT.mk (hashRun input))
    (hhashNil : ∀ input state result,
      result ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (hashRun input state)).run) →
      CappedEncodingMonitor.validObservedSignLeafIndices
        result.2.encodingActions = [])
    (computation : OracleComp OracleWorld α)
    (state : GlobalCausalHashState)
    (result : (α × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
          computation).run state)).run)) :
    CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions = [] := by
  apply simulateQ_eagerTrace_support_invariant table
    (globalFirstLaneVerifierImpl keyView edgeHigh)
    (fun _initial trace _final =>
      CappedEncodingMonitor.validObservedSignLeafIndices
        trace.encodingActions = [])
  · intro _
    simp [CappedEncodingMonitor.validObservedSignLeafIndices,
      FirstLaneOracleSimulation.ActionTrace.encodingActions,
      CappedEncodingMonitor.validActions, EncodingMonitor.observedSignLeafIndices]
  · intro _ _ _ headTrace tailTrace hhead htail
    simp [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
      CappedEncodingMonitor.validObservedSignLeafIndices_append, hhead, htail]
  · intro input state stepResult hstep
    cases input with
    | inl n =>
        unfold globalFirstLaneVerifierImpl globalFirstLaneOracleImpl
          globalFirstLaneOracleExecution at hstep
        exact globalFirstLaneUniformImpl_validSignLeafIndices_eq_nil table n state
          stepResult hstep
    | inr input =>
        rw [hhashEq] at hstep
        exact hhashNil input state stepResult hstep
  · exact hresult

theorem globalFirstLaneVerifier_validSignLeafIndices_eq_nil {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp OracleWorld α)
    (state : GlobalCausalHashState)
    (result : (α × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
          computation).run state)).run)) :
    CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions = [] :=
  globalFirstLaneVerifier_validSignLeafIndices_eq_nil_of_hashRun table
    keyView edgeHigh
      (globalFirstLaneAttackerHashQueryFromHighRun
        (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey)
      (globalFirstLaneVerifierImpl_hash_eq_run keyView edgeHigh)
      (globalFirstLaneHashRun_validSignLeafIndices_eq_nil table
        (globalChainValueHighTableOfEdges edgeHigh) keyView.secretKey)
      computation state result hresult

theorem globalFirstLaneExactTracedVerifier_validSignLeafIndices_eq_nil {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp OracleWorld α)
    (state : GlobalHighDirectTracedState)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ
          (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
            computation).run state)).run)) :
    CappedEncodingMonitor.validObservedSignLeafIndices
      result.2.encodingActions = [] := by
  obtain ⟨baseResult, hbase, hresultEq⟩ :=
    globalFirstLaneExactTracedVerifier_eager_support_decompose table keyView
      edgeHigh computation state result hresult
  have htraceEq := congrArg (fun candidate =>
    CappedEncodingMonitor.validObservedSignLeafIndices
      candidate.2.encodingActions) hresultEq
  exact htraceEq.trans
    (globalFirstLaneVerifier_validSignLeafIndices_eq_nil table keyView edgeHigh
      computation state.causalState baseResult hbase)

theorem globalExactTracedLift_hazardBound
    (input : (OracleWorld + SigningSpec).Domain)
    (base : StateT GlobalCausalHashState
      (OracleComp GlobalFirstLaneWorld)
      ((OracleWorld + SigningSpec).Range input))
    (state : GlobalHighDirectTracedState)
    (fuel : Nat)
    (hbase : (base.run state.causalState).IsQueryBoundP
      FirstLaneOracleSimulation.IsHazardQuery fuel) :
    ((globalExactTracedLift keyView input base).run state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery fuel := by
  unfold globalExactTracedLift
  simp only [StateT.run_mk]
  rw [map_eq_bind_pure_comp]
  apply OracleComp.isQueryBoundP_bind (n := fuel) (m := 0) hbase
  intro result _hresult
  exact OracleComp.isQueryBoundP_pure
    (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem globalFirstLaneExactTracedOracleImpl_hazardBound
    (input : OracleWorld.Domain)
    (state : GlobalHighDirectTracedState) :
    ((globalFirstLaneExactTracedOracleImpl keyView edgeHigh input).run state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery
        (if input matches .inr _ then 1 else 0) := by
  unfold globalFirstLaneExactTracedOracleImpl
  apply globalExactTracedLift_hazardBound
  exact globalFirstLaneOracleExecution_hazardBound keyView edgeHigh input
    state.causalState

theorem globalFirstLaneExactTracedSigningImpl_hazardBound
    (request : SignRequest)
    (state : GlobalHighDirectTracedState) :
    ((globalFirstLaneExactTracedSigningImpl keyView request).run state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery 0 := by
  unfold globalFirstLaneExactTracedSigningImpl
  apply globalExactTracedLift_hazardBound
  exact globalFirstLaneSigningImpl_hazardBound keyView request
    state.causalState

theorem globalFirstLaneExactTracedMappedAdversaryImpl_hazardBound
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalHighDirectTracedState) :
    ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh input).run
      state).IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery
        (directHashActionCost input) := by
  rcases input with (worldInput | request)
  · rcases worldInput with uniformInput | hashInput
    · unfold globalFirstLaneExactTracedMappedAdversaryImpl
      simpa [directHashActionCost] using
        globalFirstLaneExactTracedOracleImpl_hazardBound keyView edgeHigh
          (.inl uniformInput) state
    · unfold globalFirstLaneExactTracedMappedAdversaryImpl
      simpa [directHashActionCost] using
        globalFirstLaneExactTracedOracleImpl_hazardBound keyView edgeHigh
          (.inr hashInput) state
  · unfold globalFirstLaneExactTracedMappedAdversaryImpl
    simpa [directHashActionCost] using
      globalFirstLaneExactTracedSigningImpl_hazardBound keyView request state

theorem globalFirstLaneExactTracedVerifierImpl_hazardBound
    (input : OracleWorld.Domain)
    (state : GlobalHighDirectTracedState) :
    ((globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery
        (if input matches .inr _ then 1 else 0) := by
  rw [globalFirstLaneExactTracedVerifierImpl_run_eq_map]
  rw [map_eq_bind_pure_comp]
  apply OracleComp.isQueryBoundP_bind
    (n := if input matches .inr _ then 1 else 0) (m := 0)
    (globalFirstLaneOracleImpl_hazardBound keyView edgeHigh input
      state.causalState)
  intro result _hresult
  exact OracleComp.isQueryBoundP_pure
    (p := FirstLaneOracleSimulation.IsHazardQuery) _ 0

theorem map_globalHighMonitored_adversary_exact_query
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredTracedState) :
    (fun result => ((result.1, GlobalHighDirectTracedState.mk
      result.2.1.causal result.2.2), result.2.1.trace)) <$>
        (globalHighMonitoredMappedAdversaryImpl
          ((keyView, base), edgeHigh) input).run state =
      (fun result : (((OracleWorld + SigningSpec).Range input ×
          GlobalHighDirectTracedState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.1.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
          ((globalHighDirectTracedMappedAdversaryImpl keyView edgeHigh
            input).run (GlobalHighDirectTracedState.mk state.1.causal state.2))).run :=
  map_globalHighMonitored_adversary_full_query keyView base edgeHigh
    input state.1 state.2

theorem map_simulate_globalHighMonitored_exact_of_query {ι : Type _} {α : Type _}
    {spec : OracleSpec ι}
    (table : GlobalChainValueIndex → Digest)
    (left : QueryImpl spec
      (StateT GlobalMonitoredTracedState ProbComp))
    (right : QueryImpl spec
      (StateT GlobalHighDirectTracedState
        (OracleComp
          (RevealProbeOracleSimulation.World GlobalChainValueIndex))))
    (hquery : ∀ (input : spec.Domain)
      (state : GlobalMonitoredTracedState),
      (fun result : spec.Range input × GlobalMonitoredTracedState =>
        ((result.1, GlobalHighDirectTracedState.mk result.2.1.causal result.2.2),
          result.2.1.trace)) <$>
          (left input).run state =
        (fun result : ((spec.Range input ×
            GlobalHighDirectTracedState) ×
            RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
          (result.1, state.1.trace ++ result.2)) <$>
          (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
            ((right input).run
              (GlobalHighDirectTracedState.mk state.1.causal state.2))).run)
    (computation : OracleComp spec α)
    (state : GlobalMonitoredTracedState) :
    (fun result : α × GlobalMonitoredTracedState =>
      ((result.1, GlobalHighDirectTracedState.mk result.2.1.causal result.2.2),
        result.2.1.trace)) <$>
        (simulateQ left computation).run state =
      (fun result : ((α × GlobalHighDirectTracedState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.1.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
          ((simulateQ right computation).run
            (GlobalHighDirectTracedState.mk state.1.causal state.2))).run := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, StateT.run_bind, WriterT.run_bind', map_bind,
        simulateQ_spec_query]
      simp_rw [ih]
      let project := fun result :
          spec.Range input × GlobalMonitoredTracedState =>
        ((result.1, GlobalHighDirectTracedState.mk result.2.1.causal result.2.2),
          result.2.1.trace)
      let tail := fun head : ((spec.Range input ×
          GlobalHighDirectTracedState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (fun result => (result.1, head.2 ++ result.2)) <$>
          (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
            ((simulateQ right (next head.1.1)).run head.1.2)).run
      change (do
        let head ← (left input).run state
        tail (project head)) = _
      rw [← bind_map_left project]
      have hhead := hquery input state
      change project <$> (left input).run state = _ at hhead
      rw [hhead, bind_map_left]
      apply bind_congr
      intro head
      simp [tail, Functor.map_map, List.append_assoc]

theorem map_simulate_globalHighMonitored_adversary_exact {α : Type _}
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (state : GlobalMonitoredTracedState) :
    (fun result : α × GlobalMonitoredTracedState =>
      ((result.1, GlobalHighDirectTracedState.mk result.2.1.causal result.2.2),
        result.2.1.trace)) <$>
        (simulateQ (globalHighMonitoredMappedAdversaryImpl
          ((keyView, base), edgeHigh)) computation).run state =
      (fun result : ((α × GlobalHighDirectTracedState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.1.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
          ((simulateQ
            (globalHighDirectTracedMappedAdversaryImpl keyView edgeHigh)
            computation).run
              (GlobalHighDirectTracedState.mk state.1.causal state.2))).run := by
  apply map_simulate_globalHighMonitored_exact_of_query
  exact map_globalHighMonitored_adversary_exact_query keyView base edgeHigh

theorem map_simulate_globalHighMonitored_verifier_exact {α : Type _}
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (computation : OracleComp OracleWorld α)
    (state : GlobalMonitoredTracedState) :
    (fun result : α × GlobalMonitoredTracedState =>
      ((result.1, GlobalHighDirectTracedState.mk result.2.1.causal result.2.2),
        result.2.1.trace)) <$>
        (simulateQ (globalHighMonitoredVerifierImpl
          ((keyView, base), edgeHigh)) computation).run state =
      (fun result : ((α × GlobalHighDirectTracedState) ×
          RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (result.1, state.1.trace ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
          ((simulateQ
            (globalHighDirectTracedVerifierImpl keyView edgeHigh)
            computation).run
              (GlobalHighDirectTracedState.mk state.1.causal state.2))).run :=
  map_simulate_globalHighMonitored_verifier_full_projection keyView
    base edgeHigh computation state.1 state.2

theorem map_globalHighMonitoredDetailedExecution_full_projection
    (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart) :
    (fun result : (Forgery × Bool) × GlobalMonitoredTracedState =>
      ((result.1, GlobalHighDirectTracedState.mk result.2.1.causal result.2.2),
        result.2.1.trace)) <$>
        globalHighMonitoredDetailedExecution adversary
          ((keyView, base), edgeHigh) =
      (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
        ((globalHighDirectTracedDetailedExecution adversary keyView
          edgeHigh).run (GlobalHighDirectTracedState.initial
            (globalFilteredCausalKeygenState keyView)))).run := by
  let initial : GlobalMonitoredTracedState :=
    (⟨globalFilteredCausalKeygenState keyView, []⟩, [])
  let project := fun result : Forgery × GlobalMonitoredTracedState =>
    ((result.1, GlobalHighDirectTracedState.mk result.2.1.causal result.2.2),
      result.2.1.trace)
  let tail := fun head : ((Forgery × GlobalHighDirectTracedState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
    (fun result : ((Bool × GlobalHighDirectTracedState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
      (((head.1.1, result.1.1), result.1.2), head.2 ++ result.2)) <$>
      (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
        ((simulateQ (globalHighDirectTracedVerifierImpl keyView edgeHigh)
          (Concrete.scheme.verify keyView.publicKey head.1.1.leafIndex
            head.1.1.message head.1.1.signature)).run head.1.2)).run
  have htail (handled : Forgery × GlobalMonitoredTracedState) :
      (do
        let verified ← (simulateQ (globalHighMonitoredVerifierImpl
          ((keyView, base), edgeHigh))
          (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
            handled.1.message handled.1.signature)).run handled.2
        pure (((handled.1, verified.1),
          GlobalHighDirectTracedState.mk verified.2.1.causal verified.2.2),
            verified.2.1.trace)) = tail (project handled) := by
    have hvertifier :=
      map_simulate_globalHighMonitored_verifier_exact keyView
        base edgeHigh
        (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
          handled.1.message handled.1.signature) handled.2
    simpa [tail, project, Functor.map_map] using
      congrArg
      (fun candidate =>
        (fun result : ((Bool × GlobalHighDirectTracedState) ×
            RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) =>
          (((handled.1, result.1.1), result.1.2), result.2)) <$>
          candidate)
        hvertifier
  unfold globalHighMonitoredDetailedExecution
    globalHighDirectTracedDetailedExecution
  simp only [map_bind, StateT.run_mk, simulateQ_bind, WriterT.run_bind',
    map_pure]
  simp_rw [htail]
  change (do
    let handled ← (simulateQ (globalHighMonitoredMappedAdversaryImpl
      ((keyView, base), edgeHigh))
        (adversary.main keyView.publicKey)).run initial
    tail (project handled)) = _
  rw [← bind_map_left project]
  have hhead :=
    map_simulate_globalHighMonitored_adversary_exact keyView
      base edgeHigh (adversary.main keyView.publicKey) initial
  change project <$>
    (simulateQ (globalHighMonitoredMappedAdversaryImpl
      ((keyView, base), edgeHigh))
        (adversary.main keyView.publicKey)).run initial = _ at hhead
  simp only [initial, List.nil_append] at hhead
  rw [hhead, bind_map_left]
  apply bind_congr
  intro head
  simp [tail]

def globalHighMonitoredFullProjection
    (result : GlobalHighMonitoredProgramResult) :
    (GlobalChainValueIndex → Digest) ×
      (GlobalExactTracedResult ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :=
  (result.1.1.2,
    (((result.1.1.1, result.1.2),
      (result.2.1, GlobalHighDirectTracedState.mk result.2.2.1.causal
        result.2.2.2)), result.2.2.1.trace))

def globalHighDirectExactTracedBaseProjection
    (result : GlobalExactTracedResult) : GlobalHighDirectResult :=
  (result.1, (result.2.1, result.2.2.causalState))

noncomputable def globalHighDirectExactForgeryPrimaryProbeTrace
    (result : GlobalExactTracedResult) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  globalHighDirectForgeryPrimaryProbeTrace
    (globalHighDirectExactTracedBaseProjection result)

noncomputable def appendGlobalHighDirectExactPublicTrace
    (result : (GlobalChainValueIndex → Digest) ×
      (GlobalExactTracedResult ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)) :
    (GlobalChainValueIndex → Digest) ×
      (GlobalExactTracedResult ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :=
  (result.1, (result.2.1, result.2.2 ++
    globalHighDirectExactForgeryPrimaryProbeTrace result.2.1))

noncomputable def globalFirstLaneExactTracedPublicProgram
    (adversary : Adversary) :
    OracleComp GlobalFirstLaneWorld GlobalExactTracedResult := do
  let result ← globalFirstLaneExactTracedProgram adversary
  let _ ← globalFirstLaneLiftRevealProbe
    (RevealProbeOracleSimulation.emitObservedTrace
      (globalHighDirectExactForgeryPrimaryProbeTrace result))
  pure result

theorem globalHighDirectExactForgeryPrimaryProbeTrace_agrees
    (result : GlobalExactTracedResult) :
    RevealProbeOracleSimulation.TraceAgrees table
      (globalHighDirectExactForgeryPrimaryProbeTrace result) := by
  unfold globalHighDirectExactForgeryPrimaryProbeTrace
  exact globalHighDirectForgeryPrimaryProbeTrace_agrees table _

theorem globalHighMonitored_fullProjection_public_eq
    (result : GlobalHighMonitoredProgramResult) :
    let projected := appendGlobalHighDirectExactPublicTrace
      (globalHighMonitoredFullProjection result)
    (projected.1, ((), projected.2.2)) =
      globalHighMonitoredPublicProjection result := by
  rw [globalHighMonitoredPublicProjection_eq_append_direct]
  rfl

theorem globalHighExactEncodingEvent_implies_combinedHit
    (encodingTrace : EncodingActionTrace)
    (attackerTrace : AttackerActionTrace)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hencodingSub : List.Sublist encodingTrace trace.encodingActions)
    (hvalidSub : List.Sublist
      (CappedEncodingMonitor.validObservedSignLeafIndices
        trace.encodingActions)
      (attackerTrace.toSigningLog.map
        fun entry => entry.1.leafIndex))
    (hvalid : SigningTranscript.Valid attackerTrace.toSigningLog)
    (hhit : CappedEncodingMonitor.runObserved EncodingMonitor.State.empty
      encodingTrace = true) :
    FirstLaneOracleSimulation.CombinedHit table trace := by
  apply Or.inl
  have hnodup :
      (CappedEncodingMonitor.validObservedSignLeafIndices
        trace.encodingActions).Nodup :=
    hvalidSub.nodup hvalid
  exact CappedEncodingMonitor.runObserved_empty_eq_true_mono_sublist
    hencodingSub hnodup hhit

abbrev GlobalFirstLaneExactPublicEagerResult :=
  (GlobalChainValueIndex → Digest) ×
    (GlobalExactTracedResult ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)

noncomputable def globalFirstLaneExactPublicEagerExperiment
    (adversary : Adversary) :
    ProbComp GlobalFirstLaneExactPublicEagerResult :=
  FirstLaneOracleSimulation.eagerExperiment
    (globalFirstLaneExactTracedPublicProgram adversary)

end XmssSecurity.CappedChain
end

@[expose] public section

/-!
## The exact first lane's pieces: the coupling and the eager bound

The source program (`sourceGlobalExactTracedProgram`) couples step by step with the first-lane
program run eagerly from a coupled table (`globalFirstLaneExactCoupledProgram`): each adversary
query keeps `SourceFirstLaneExactGoodStateRelation` and charges its `directHashActionCost` in
hazards, or produces a combined hit (`relTriple_sourceExact_firstLane_action`), and the final
verification couples the same way within its hash query bound
(`relTriple_sourceExact_firstLane_verifier_boundedHit`). A winning exact first-lane event on a
related pair, with the forgery's `forgeryProbeCount` probes appended, is then a combined hit on the
trace cut at the fuel (`sourceWinningExactFirstLane_implies_coupled_enforcedHit`). The coupled
program's public projection is distributed as the eager experiment
(`coupled_enforcedHit_probability_eq_public_eager`), whose capped hit has probability at most
`fuel / 2^digestBits` (`public_eager_enforcedHit_probability_le`). `OwnFirstLane` assembles these at
the adversary's own budget.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

theorem verifierHashQueryCost_eq_if (input : OracleWorld.Domain) :
    verifierHashQueryCost input =
      (if input matches .inr _ then 1 else 0) := by
  rcases input with n | hashInput <;> rfl

def globalFirstLaneExactFullProjection {α : Type}
    (chainPrefix : RevealProbeOracleSimulation.ActionTrace
      GlobalChainValueIndex)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) :
    (α × GlobalHighDirectTracedState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  (result.1, chainPrefix ++ result.2.chainActions)

theorem map_eagerTrace_erasure_eq {α : Type}
    (base : GlobalChainValueIndex → Digest)
    (chainPrefix : RevealProbeOracleSimulation.ActionTrace
      GlobalChainValueIndex)
    (firstLane : OracleComp GlobalFirstLaneWorld
      (α × GlobalHighDirectTracedState))
    (direct : OracleComp
      (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (α × GlobalHighDirectTracedState))
    (herase : GlobalFirstLaneErases firstLane direct) :
    (fun result => (result.1, chainPrefix ++ result.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl base)
          direct).run =
      globalFirstLaneExactFullProjection chainPrefix <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
          firstLane).run := by
  have htarget :=
    simulate_globalFirstLaneEagerTrace_chainProjection base firstLane
  rw [herase] at htarget
  have htarget' := congrArg
    (fun computation =>
      (fun result => (result.1, chainPrefix ++ result.2)) <$> computation)
    htarget
  unfold globalFirstLaneExactFullProjection
  simpa [Functor.map_map, Function.comp_def] using htarget'.symm

theorem map_globalHighMonitored_action_eq_firstLane
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (input : (OracleWorld + SigningSpec).Domain)
    (highState : GlobalMonitoredTracedState) :
    (fun result => ((result.1, GlobalHighDirectTracedState.mk
      result.2.1.causal result.2.2), result.2.1.trace)) <$>
        (globalHighMonitoredMappedAdversaryImpl
          ((keyView, base), edgeHigh) input).run highState =
      globalFirstLaneExactFullProjection highState.1.trace <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
          ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh
            input).run (GlobalHighDirectTracedState.mk highState.1.causal
              highState.2))).run := by
  have hhigh := map_globalHighMonitored_adversary_exact_query keyView base
    edgeHigh input highState
  have herase := globalFirstLaneErase_exactTracedMappedAdversaryImpl keyView
    edgeHigh input
      (GlobalHighDirectTracedState.mk highState.1.causal highState.2)
  rw [hhigh]
  exact map_eagerTrace_erasure_eq base highState.1.trace _ _ herase

theorem relTriple_globalHighMonitored_firstLane_action
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (input : (OracleWorld + SigningSpec).Domain)
    (highState : GlobalMonitoredTracedState) :
    RelTriple
      ((globalHighMonitoredMappedAdversaryImpl
        ((keyView, base), edgeHigh) input).run highState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh
          input).run (GlobalHighDirectTracedState.mk highState.1.causal
            highState.2))).run)
      (fun highResult firstLaneResult =>
        ((highResult.1, GlobalHighDirectTracedState.mk
            highResult.2.1.causal highResult.2.2),
            highResult.2.1.trace) =
          globalFirstLaneExactFullProjection highState.1.trace
            firstLaneResult ∧
        highResult ∈ support
          ((globalHighMonitoredMappedAdversaryImpl
            ((keyView, base), edgeHigh) input).run highState) ∧
        firstLaneResult ∈ support
          ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
            ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh
              input).run (GlobalHighDirectTracedState.mk highState.1.causal
                highState.2))).run)) := by
  classical
  let : DecidableEq
      (((OracleWorld + SigningSpec).Range input ×
        GlobalHighDirectTracedState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :=
    Classical.decEq _
  apply relTriple_of_evalDist_map_eq_with_support_general
  exact .of_eq
    (map_globalHighMonitored_action_eq_firstLane keyView base edgeHigh input
      highState)

def globalStateOfFirstLane
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace
      GlobalChainValueIndex) : GlobalMonitoredTracedState :=
  (⟨firstLaneState.causalState, trace.chainActions⟩,
    firstLaneState.attackerTrace)

theorem globalStateOfFirstLane_eq
    (highState : GlobalMonitoredTracedState)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : firstLaneState = GlobalHighDirectTracedState.mk
      highState.1.causal highState.2)
    (htrace : trace.chainActions = highState.1.trace) :
    globalStateOfFirstLane firstLaneState trace = highState := by
  subst firstLaneState
  rcases highState with ⟨⟨causal, chainTrace⟩, attackerTrace⟩
  change trace.chainActions = chainTrace at htrace
  subst chainTrace
  rfl

structure GlobalFirstLaneProjectionFacts {Result : Type}
    (history : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (highResult : Result × GlobalMonitoredTracedState)
    (firstLaneResult : (Result × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop where
  output : highResult.1 = firstLaneResult.1.1
  causal : highResult.2.1.causal = firstLaneResult.1.2.causalState
  attacker : highResult.2.2 = firstLaneResult.1.2.attackerTrace
  chain : highResult.2.1.trace =
    history.chainActions ++ firstLaneResult.2.chainActions
  state : globalStateOfFirstLane firstLaneResult.1.2
    (history ++ firstLaneResult.2) = highResult.2

theorem GlobalFirstLaneProjectionFacts.of_projection {Result : Type}
    (history : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (highResult : Result × GlobalMonitoredTracedState)
    (firstLaneResult : (Result × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hprojection :
      ((highResult.1, GlobalHighDirectTracedState.mk
        highResult.2.1.causal highResult.2.2), highResult.2.1.trace) =
        globalFirstLaneExactFullProjection history.chainActions
          firstLaneResult) :
    GlobalFirstLaneProjectionFacts history highResult firstLaneResult := by
  have hchain : highResult.2.1.trace =
      history.chainActions ++ firstLaneResult.2.chainActions := by
    simpa [globalFirstLaneExactFullProjection] using
      congrArg Prod.snd hprojection
  refine ⟨congrArg (fun result => result.1.1) hprojection,
    congrArg (fun result => result.1.2.causalState) hprojection,
    congrArg (fun result => result.1.2.attackerTrace) hprojection,
    hchain, ?_⟩
  apply globalStateOfFirstLane_eq
  · exact congrArg (fun result => result.1.2) hprojection |>.symm
  · rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append]
    exact hchain.symm

theorem GlobalFirstLaneProjectionFacts.combinedHit_of_bad {Result : Type}
    {history : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex}
    {highResult : Result × GlobalMonitoredTracedState}
    {firstLaneResult : (Result × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex}
    (hfacts : GlobalFirstLaneProjectionFacts history highResult firstLaneResult)
    (base : GlobalChainValueIndex → Digest)
    (hbad : highResult.2.1.bad base) :
    FirstLaneOracleSimulation.CombinedHit base
      (history ++ firstLaneResult.2) := by
  right
  rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append,
    ← hfacts.chain]
  exact highResult.2.1.bad_implies_runObserved base hbad

def SourceFirstLaneExactGoodStateRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftState : SourceExactTracedState)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace
      GlobalChainValueIndex) : Prop :=
  GlobalSigningMonitoredTracedStateRelation left right
      (sourceExactSigningProjection leftState)
      (globalStateOfFirstLane firstLaneState trace) ∧
    List.Sublist leftState.1.2 trace.encodingActions ∧
    List.Sublist
      (CappedEncodingMonitor.validObservedSignLeafIndices trace.encodingActions)
      (firstLaneState.attackerTrace.toSigningLog.map fun entry => entry.1.leafIndex)

theorem relTriple_sourceExact_firstLane_action
    (used : Nat)
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (input : (OracleWorld + SigningSpec).Domain)
    (leftState : SourceExactTracedState)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState
      firstLaneState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple
      ((cappedBothTracedMappedAdversaryImpl left.publicKey
        (Concrete.materializePrecomputation left.cache left.secretKey)
          input).run leftState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2
          input).run firstLaneState)).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount
              (trace ++ firstLaneResult.2) ≤
            used + directHashActionCost input ∧
          leftResult.2.2.hashInputs.length =
            leftState.2.hashInputs.length + directHashActionCost input) ∨
        (FirstLaneOracleSimulation.CombinedHit right.1.2
            (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount
              (trace ++ firstLaneResult.2) ≤
            used + directHashActionCost input)) := by
  let highState := globalStateOfFirstLane firstLaneState trace
  have hsourceHigh : GlobalSigningMonitoredTracedStateRelation left right.1
      (sourceExactSigningProjection leftState) highState := hstate.1
  have hencodingTrace := hstate.2.1
  have hvalidLeafIndices := hstate.2.2
  have hsource :=
    relTriple_programmed_globalHighMonitored_sourceExact_action left right hrel
      hleftSupport hrightSupport leftState highState hsourceHigh input
  have hhigh := relTriple_globalHighMonitored_firstLane_action
    right.1.1 right.1.2 right.2 input highState
  apply relTriple_post_mono (relTriple_trans_exists hsource hhigh)
  intro leftResult firstLaneResult hglued
  obtain ⟨highResult, hsourceResult, hhighResult⟩ := hglued
  obtain ⟨hprojection, hhighSupport, hfirstLaneSupport⟩ := hhighResult
  have hfragmentCount : FirstLaneOracleSimulation.hazardCount
      firstLaneResult.2 ≤ directHashActionCost input :=
    FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le
      right.1.2
      ((globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2
        input).run (GlobalHighDirectTracedState.mk highState.1.causal
          highState.2))
      (directHashActionCost input)
      (globalFirstLaneExactTracedMappedAdversaryImpl_hazardBound right.1.1
        right.2 input (GlobalHighDirectTracedState.mk highState.1.causal
          highState.2))
      firstLaneResult hfirstLaneSupport
  have htotalCount : FirstLaneOracleSimulation.hazardCount
      (trace ++ firstLaneResult.2) ≤
        used + directHashActionCost input := by
    rw [FirstLaneOracleSimulation.hazardCount_append]
    omega
  have hhighActionTrace :=
    globalHighMonitoredMappedAdversaryImpl_support_actionTrace_eq right
      input highState highResult hhighSupport
  have hfirstLaneEncodingSub :=
    globalFirstLaneExactTracedMappedAdversaryImpl_query_trace_sublist
      right.1.2 right.1.1 right.2 input
        (GlobalHighDirectTracedState.mk highState.1.causal highState.2)
          leftState.1.2 firstLaneResult hfirstLaneSupport
  have hprojectionFacts :=
    GlobalFirstLaneProjectionFacts.of_projection trace highResult
      firstLaneResult (by
        simpa [highState, globalStateOfFirstLane] using hprojection)
  have hfragmentValid :=
    globalFirstLaneExactTracedMappedAdversary_validSignLeafIndices_sublist
      right.1.2 right.1.1 right.2 (liftM (OracleSpec.query input))
        (GlobalHighDirectTracedState.mk highState.1.causal highState.2)
          firstLaneResult
          (by simpa only [simulateQ_spec_query] using hfirstLaneSupport)
  have hnextValidLeafIndices : List.Sublist
      (CappedEncodingMonitor.validObservedSignLeafIndices
        (trace ++ firstLaneResult.2).encodingActions)
      (highResult.2.2.toSigningLog.map fun entry => entry.1.leafIndex) := by
    rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
      CappedEncodingMonitor.validObservedSignLeafIndices_append,
      hprojectionFacts.attacker]
    exact (hvalidLeafIndices.append (List.Sublist.refl _)).trans hfragmentValid
  rcases hsourceResult with hgood | hbad
  · apply Or.inl
    refine ⟨hgood.1.trans ?_, ?_, htotalCount, ?_⟩
    · exact congrArg (fun result => result.1.1) hprojection
    · have hnextEncodingTrace : List.Sublist leftResult.2.1.2
          (trace ++ firstLaneResult.2).encodingActions := by
        rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
        rw [hgood.2.2, hprojectionFacts.output, hprojectionFacts.causal]
        exact hfirstLaneEncodingSub.trans
          (hencodingTrace.append (List.Sublist.refl _))
      refine ⟨?_, hnextEncodingTrace, ?_⟩
      · rw [hprojectionFacts.state]
        exact hgood.2.1
      · simpa [← hprojectionFacts.attacker] using hnextValidLeafIndices
    · have hinitialTrace : leftState.2 = highState.2 := hsourceHigh.2
      have hfinalTrace : leftResult.2.2 = highResult.2.2 := hgood.2.1.2
      rw [hfinalTrace, hhighActionTrace, ← hinitialTrace,
        AttackerActionTrace.hashInputs_append, List.length_append,
        attackerActionFragment_hashInputs_length]
  · apply Or.inr
    exact ⟨hprojectionFacts.combinedHit_of_bad right.1.2 hbad, htotalCount⟩

def sourceExactVerifierResult {input : OracleWorld.Domain}
    (initialState : SourceExactTracedState)
    (result : OracleWorld.Range input × SourceSigningTracedState) :
    OracleWorld.Range input × SourceExactTracedState :=
  (result.1, ((result.2.1, initialState.1.2), result.2.2))

noncomputable def sourceExactTracedVerifierImpl : QueryImpl OracleWorld
    (StateT SourceExactTracedState ProbComp) := fun input =>
  StateT.mk fun state => sourceExactVerifierResult state <$>
    (sourceSigningTracedVerifierImpl input).run
      (sourceExactSigningProjection state)

theorem sourceExactTracedVerifierImpl_cache_projection (input : OracleWorld.Domain)
    (state : SourceExactTracedState) :
    (fun result => (result.1, result.2.1.1.1)) <$> (sourceExactTracedVerifierImpl input).run state =
      (romImpl input).run state.1.1.1 := by
  simp only [sourceExactTracedVerifierImpl, StateT.run_mk,
    sourceSigningTracedVerifierImpl_query_run_eq, Functor.map_map,
    sourceExactVerifierResult, sourceExactSigningProjection]
  exact id_map _

theorem sourceExactTracedVerifierImpl_run_eq {α : Type _}
    (computation : OracleComp OracleWorld α)
    (initialState : SourceExactTracedState) :
    (simulateQ sourceExactTracedVerifierImpl computation).run initialState =
      (fun result : α × SourceSigningTracedState =>
        (result.1, ((result.2.1, initialState.1.2), result.2.2))) <$>
        (simulateQ sourceSigningTracedVerifierImpl computation).run
          (sourceExactSigningProjection initialState) := by
  let lens : StateLens SourceExactTracedState SourceSigningTracedState :=
    ⟨sourceExactSigningProjection,
      fun state nextSigning => ((nextSigning.1, state.1.2), nextSigning.2),
      by
        intro state
        rcases state with ⟨⟨⟨cache, signingTrace⟩, encodingTrace⟩, actionTrace⟩
        rfl,
      by simp [sourceExactSigningProjection],
      by simp⟩
  apply lens.simulateQ_run_eq
  intro input state
  rfl

theorem relTriple_programmed_globalHighMonitored_sourceExact_verifier_action
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceExactTracedState)
    (highState : GlobalMonitoredTracedState)
    (hstate : GlobalSigningMonitoredTracedStateRelation left right.1
      (sourceExactSigningProjection leftState) highState)
    (input : OracleWorld.Domain) :
    RelTriple
      ((sourceExactTracedVerifierImpl input).run leftState)
      ((globalHighMonitoredVerifierImpl right input).run highState)
      (fun leftResult highResult =>
        (leftResult.1 = highResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            (sourceExactSigningProjection leftResult.2) highResult.2 ∧
          leftResult.2.1.2 = leftState.1.2) ∨
        highResult.2.1.bad right.1.2) := by
  have hbase :=
    relTriple_programmed_globalHighMonitored_signingVerifierQuery left right
      hrel hleftSupport hrightSupport
        (sourceExactSigningProjection leftState) highState hstate input
  let enrich : OracleWorld.Range input × SourceSigningTracedState →
      OracleWorld.Range input × SourceExactTracedState :=
    sourceExactVerifierResult leftState
  have hlifted : RelTriple
      (enrich <$>
        (sourceSigningTracedVerifierImpl input).run
          (sourceExactSigningProjection leftState))
      (id <$> (globalHighMonitoredVerifierImpl right input).run highState)
      (fun leftResult highResult =>
        (leftResult.1 = highResult.1 ∧
          GlobalSigningMonitoredTracedStateRelation left right.1
            (sourceExactSigningProjection leftResult.2) highResult.2 ∧
          leftResult.2.1.2 = leftState.1.2) ∨
        highResult.2.1.bad right.1.2) := by
    apply relTriple_map
    apply relTriple_post_mono hbase
    intro leftResult highResult hresult
    rcases hresult with hgood | hbad
    · exact Or.inl ⟨hgood.1, by
        simpa [enrich, sourceExactVerifierResult,
          sourceExactSigningProjection] using hgood.2, rfl⟩
    · exact Or.inr hbad
  rw [id_map] at hlifted
  have hleft : (sourceExactTracedVerifierImpl input).run leftState =
      enrich <$>
        (sourceSigningTracedVerifierImpl input).run
          (sourceExactSigningProjection leftState) := by rfl
  rw [hleft]
  exact hlifted

theorem map_globalHighMonitored_verifier_action_eq_firstLane
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (input : OracleWorld.Domain)
    (highState : GlobalMonitoredTracedState) :
    (fun result => ((result.1, GlobalHighDirectTracedState.mk
      result.2.1.causal result.2.2), result.2.1.trace)) <$>
        (globalHighMonitoredVerifierImpl
          ((keyView, base), edgeHigh) input).run highState =
      globalFirstLaneExactFullProjection highState.1.trace <$>
        (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
          ((globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run
            (GlobalHighDirectTracedState.mk highState.1.causal
              highState.2))).run := by
  have hhigh := map_simulate_globalHighMonitored_verifier_exact keyView base
    edgeHigh (liftM (OracleWorld.query input)) highState
  simp only [simulateQ_spec_query] at hhigh
  have herase := globalFirstLaneErase_exactTracedVerifierImpl keyView edgeHigh
    input (GlobalHighDirectTracedState.mk highState.1.causal highState.2)
  rw [hhigh]
  exact map_eagerTrace_erasure_eq base highState.1.trace _ _ herase

theorem relTriple_globalHighMonitored_firstLane_verifier_action
    (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → HighPart)
    (input : OracleWorld.Domain)
    (highState : GlobalMonitoredTracedState) :
    RelTriple
      ((globalHighMonitoredVerifierImpl
        ((keyView, base), edgeHigh) input).run highState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        ((globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run
          (GlobalHighDirectTracedState.mk highState.1.causal
            highState.2))).run)
      (fun highResult firstLaneResult =>
        ((highResult.1, GlobalHighDirectTracedState.mk
            highResult.2.1.causal highResult.2.2),
            highResult.2.1.trace) =
          globalFirstLaneExactFullProjection highState.1.trace
            firstLaneResult ∧
        highResult ∈ support
          ((globalHighMonitoredVerifierImpl
            ((keyView, base), edgeHigh) input).run highState) ∧
        firstLaneResult ∈ support
          ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
            ((globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run
              (GlobalHighDirectTracedState.mk highState.1.causal
                highState.2))).run)) := by
  classical
  let : DecidableEq
      ((OracleWorld.Range input × GlobalHighDirectTracedState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :=
    Classical.decEq _
  apply relTriple_of_evalDist_map_eq_with_support_general
  exact .of_eq
    (map_globalHighMonitored_verifier_action_eq_firstLane keyView base
      edgeHigh input highState)

theorem relTriple_sourceExact_firstLane_verifier_action
    (used : Nat)
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (input : OracleWorld.Domain)
    (leftState : SourceExactTracedState)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState
      firstLaneState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple
      ((sourceExactTracedVerifierImpl input).run leftState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 input).run
          firstLaneState)).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount
              (trace ++ firstLaneResult.2) ≤
            used + verifierHashQueryCost input) ∨
        (FirstLaneOracleSimulation.CombinedHit right.1.2
            (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount
              (trace ++ firstLaneResult.2) ≤
            used + verifierHashQueryCost input)) := by
  let highState := globalStateOfFirstLane firstLaneState trace
  have hsourceHigh : GlobalSigningMonitoredTracedStateRelation left right.1
      (sourceExactSigningProjection leftState) highState := hstate.1
  have hencodingTrace := hstate.2.1
  have hvalidLeafIndices := hstate.2.2
  have hsource :=
    relTriple_programmed_globalHighMonitored_sourceExact_verifier_action
      left right
      hrel hleftSupport hrightSupport leftState highState hsourceHigh input
  have hhigh :=
    relTriple_globalHighMonitored_firstLane_verifier_action right.1.1
      right.1.2 right.2 input highState
  apply relTriple_post_mono (relTriple_trans_exists hsource hhigh)
  intro leftResult firstLaneResult hglued
  obtain ⟨highResult, hsourceResult, hhighResult⟩ := hglued
  obtain ⟨hprojection, _, hfirstLaneSupport⟩ := hhighResult
  have hfragmentCount : FirstLaneOracleSimulation.hazardCount
      firstLaneResult.2 ≤ verifierHashQueryCost input := by
    apply FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le
      right.1.2
      ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 input).run
        (GlobalHighDirectTracedState.mk highState.1.causal highState.2))
      (verifierHashQueryCost input) _ firstLaneResult hfirstLaneSupport
    change ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 input
      ).run (GlobalHighDirectTracedState.mk highState.1.causal
        highState.2)).IsQueryBoundP
        FirstLaneOracleSimulation.IsHazardQuery (verifierHashQueryCost input)
    rw [verifierHashQueryCost_eq_if]
    exact globalFirstLaneExactTracedVerifierImpl_hazardBound right.1.1
      right.2 input
        (GlobalHighDirectTracedState.mk highState.1.causal highState.2)
  have htotalCount : FirstLaneOracleSimulation.hazardCount
      (trace ++ firstLaneResult.2) ≤
        used + verifierHashQueryCost input := by
    rw [FirstLaneOracleSimulation.hazardCount_append]
    omega
  have hfragmentValid :=
    globalFirstLaneExactTracedVerifier_validSignLeafIndices_eq_nil right.1.2
      right.1.1 right.2 (liftM (OracleSpec.query input))
        (GlobalHighDirectTracedState.mk highState.1.causal highState.2)
          firstLaneResult
          (by simpa only [simulateQ_spec_query] using hfirstLaneSupport)
  have hprojectionFacts :=
    GlobalFirstLaneProjectionFacts.of_projection trace highResult
      firstLaneResult (by
        simpa [highState, globalStateOfFirstLane] using hprojection)
  have hfirstAttacker : firstLaneResult.1.2.attackerTrace =
      highState.2 := by
    obtain ⟨baseResult, _hbase, hresultEq⟩ :=
      globalFirstLaneExactTracedVerifier_eager_support_decompose right.1.2
        right.1.1 right.2 (liftM (OracleSpec.query input))
          (GlobalHighDirectTracedState.mk highState.1.causal highState.2)
            firstLaneResult
            (by simpa only [simulateQ_spec_query] using hfirstLaneSupport)
    rw [hresultEq]
    rfl
  have hnextValidLeafIndices : List.Sublist
      (CappedEncodingMonitor.validObservedSignLeafIndices
        (trace ++ firstLaneResult.2).encodingActions)
      (highResult.2.2.toSigningLog.map fun entry => entry.1.leafIndex) := by
    rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
      CappedEncodingMonitor.validObservedSignLeafIndices_append,
      hfragmentValid, List.append_nil, hprojectionFacts.attacker]
    rw [hfirstAttacker]
    exact hvalidLeafIndices
  rcases hsourceResult with hgood | hbad
  · apply Or.inl
    refine ⟨hgood.1.trans ?_, ?_, htotalCount⟩
    · exact hprojectionFacts.output
    · have hnextEncodingTrace : List.Sublist leftResult.2.1.2
          (trace ++ firstLaneResult.2).encodingActions := by
        rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
          hgood.2.2]
        exact hencodingTrace.trans (List.sublist_append_left _ _)
      refine ⟨?_, hnextEncodingTrace, ?_⟩
      · rw [hprojectionFacts.state]
        exact hgood.2.1
      · simpa [← hprojectionFacts.attacker] using hnextValidLeafIndices
  · apply Or.inr
    exact ⟨hprojectionFacts.combinedHit_of_bad right.1.2 hbad, htotalCount⟩

theorem relTriple_sourceExact_firstLane_verifier_boundedHit {α : Type _}
    (countLimit hitLimit used fuel : Nat)
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (computation : OracleComp OracleWorld α)
    (leftState : SourceExactTracedState)
    (hbound : HashQueryBound computation leftState.1.1.1 fuel)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState
      firstLaneState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (htotal : used + fuel ≤ countLimit)
    (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      ((simulateQ sourceExactTracedVerifierImpl computation).run leftState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((simulateQ
          (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
          computation).run firstLaneState)).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount
              (trace ++ firstLaneResult.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
            (trace ++ firstLaneResult.2))) := by
  let leftFinish := fun (value : α) (state : SourceExactTracedState) =>
    (pure (value, state) : ProbComp (α × SourceExactTracedState))
  let rightFinish := fun (value : α) (state : GlobalHighDirectTracedState) =>
    (pure (value, state) : OracleComp GlobalFirstLaneWorld
      (α × GlobalHighDirectTracedState))
  have hgeneric := relTriple_simulateQ_bind_bounded_firstLane right.1.2
    sourceExactTracedVerifierImpl
    (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
    leftFinish rightFinish verifierHashQueryCost
    (SourceFirstLaneExactGoodStateRelation left right.1)
    (fun _state _spent => True)
    (fun rest remaining state => HashQueryBound rest state.1.1.1 remaining)
    (by
      intro input next remaining state result hrest hresult
      have hr : (result.1, result.2.1.1.1) ∈ support ((romImpl input).run state.1.1.1) := by
        rw [← sourceExactTracedVerifierImpl_cache_projection, support_map]
        exact ⟨result, hresult, rfl⟩
      have h := hashQueryBound_query_bind input next state.1.1.1 remaining hrest _ hr
      cases input <;> simpa [verifierHashQueryCost] using h)
    (by
      intro spent input state firstState history hstates hprefix _haccounted
      apply relTriple_post_mono
        (relTriple_sourceExact_firstLane_verifier_action spent left right hrel
          hleftSupport hrightSupport input state firstState history hstates
            hprefix)
      intro leftResult firstResult hresult
      rcases hresult with hgood | hhit
      · exact Or.inl ⟨hgood.1, hgood.2.1, hgood.2.2, True.intro⟩
      · exact Or.inr hhit)
    countLimit hitLimit
    (by
      intro value spent remaining state firstState history _hremaining hstates
        hprefix _haccounted htotal
      simp only [leftFinish, rightFinish, simulateQ_pure, WriterT.run_pure']
      apply relTriple_pure_pure
      exact Or.inl ⟨rfl, by simpa using hstates, by
        simpa using hprefix.trans (by omega : spent ≤ countLimit)⟩)
    used fuel computation leftState firstLaneState hbound trace hstate hcount
      True.intro htotal hlimits
  simpa [leftFinish, rightFinish] using hgeneric

def sourceAppendVerificationState
    (secretKey : SecretKey) (forgery : Forgery)
    (initialState finalState : SourceExactTracedState) :
    SourceExactTracedState :=
  ((finalState.1.1,
    appendVerificationEncodingObservation secretKey forgery
      initialState.1.1.1 finalState.1.1.1 finalState.1.2), finalState.2)

def firstLaneAppendVerificationState
    (_secretKey : SecretKey) (_forgery : Forgery)
    (_initialState finalState : GlobalHighDirectTracedState) :
    GlobalHighDirectTracedState :=
  finalState

theorem SourceFirstLaneExactGoodStateRelation.appendVerification
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (forgery : Forgery)
    (leftInitial leftFinal : SourceExactTracedState)
    (firstLaneInitial firstLaneFinal : GlobalHighDirectTracedState)
    (initialTrace finalTrace :
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hinitial : SourceFirstLaneExactGoodStateRelation left right.1
      leftInitial firstLaneInitial initialTrace)
    (hfinal : SourceFirstLaneExactGoodStateRelation left right.1
      leftFinal firstLaneFinal finalTrace)
    (happendSub : List.Sublist
      (appendVerificationEncodingObservation right.1.1.secretKey forgery
        firstLaneInitial.causalState.cache
          firstLaneFinal.causalState.cache leftFinal.1.2)
      finalTrace.encodingActions) :
    SourceFirstLaneExactGoodStateRelation left right.1
      (sourceAppendVerificationState
        (Concrete.materializePrecomputation left.cache left.secretKey)
          forgery leftInitial leftFinal)
      (firstLaneAppendVerificationState right.1.1.secretKey forgery
        firstLaneInitial firstLaneFinal) finalTrace := by
  let highInitial := globalStateOfFirstLane firstLaneInitial initialTrace
  let highFinal := globalStateOfFirstLane firstLaneFinal finalTrace
  have hsourceInitial : GlobalSigningMonitoredTracedStateRelation left right.1
      (sourceExactSigningProjection leftInitial) highInitial := hinitial.1
  have hsourceFinal : GlobalSigningMonitoredTracedStateRelation left right.1
      (sourceExactSigningProjection leftFinal) highFinal := hfinal.1
  have hvalidFinal := hfinal.2.2
  obtain ⟨_monitorInitial, _hmonitorInitial, _hagreesInitial,
    _hrevealedInitial, hinitialCausal, _hretainedInitial⟩ :=
      hsourceInitial.1
  obtain ⟨_monitorFinal, _hmonitorFinal, _hagreesFinal,
    _hrevealedFinal, hfinalCausal, _hretainedFinal⟩ :=
      hsourceFinal.1
  let leftSecret :=
    Concrete.materializePrecomputation left.cache left.secretKey
  have hparameter := programmedGlobal_secretKey_parameter_eq left right hrel
    hleftSupport hrightSupport
  have hroot := programmedGlobal_secretKey_root_eq left right hrel hleftSupport hrightSupport
  have happend :=
    appendVerificationEncodingObservation_eq_of_globalSigningCachesAgree
      leftSecret right.1.1.secretKey
      (by simpa [leftSecret, Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey] using hparameter.symm)
      (by simpa [leftSecret, Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey] using hroot.symm)
      forgery leftInitial.1.1.1 highInitial.1.causal.cache
        leftFinal.1.1.1 highFinal.1.causal.cache
      (by simpa [leftSecret, Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey, sourceSigningTracedStateProjection,
        sourceExactSigningProjection] using hinitialCausal.1)
      (by simpa [leftSecret, Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey, sourceSigningTracedStateProjection,
        sourceExactSigningProjection] using hfinalCausal.1)
      leftFinal.1.2
  let nextEncodingTrace := appendVerificationEncodingObservation leftSecret
    forgery leftInitial.1.1.1 leftFinal.1.1.1 leftFinal.1.2
  refine ⟨?_, ?_, ?_⟩
  · simpa [sourceAppendVerificationState, sourceExactSigningProjection,
      highFinal, globalStateOfFirstLane,
      firstLaneAppendVerificationState] using hsourceFinal
  · change List.Sublist nextEncodingTrace finalTrace.encodingActions
    unfold nextEncodingTrace
    rw [happend]
    simpa [highInitial, highFinal, globalStateOfFirstLane,
      firstLaneAppendVerificationState] using happendSub
  · simpa [firstLaneAppendVerificationState] using hvalidFinal

abbrev GlobalFirstLaneExactCoupledProgramResult :=
  (KeygenViewWithBaseHigh ×
    (((Forgery × Bool) × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex))

noncomputable def globalFirstLaneExactCoupledProgram
    (adversary : Adversary) :
    ProbComp GlobalFirstLaneExactCoupledProgramResult := do
  let right ← coupledGlobalChainKeygenWithBaseHighFull
  let execution ← (simulateQ
    (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
    ((globalFirstLaneExactTracedDetailedExecution adversary right.1.1
      right.2).run (GlobalHighDirectTracedState.initial
        (globalFilteredCausalKeygenState right.1.1)))).run
  pure (right, execution)

def SourceFirstLaneExactBoundedProgramRelation
    (countLimit hitLimit : Nat)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult) : Prop :=
  ProgrammedGlobalChainKeygenBaseHighStableRelation left.1 right.1 ∧
    ((left.2.1 = right.2.1.1 ∧
      SourceFirstLaneExactGoodStateRelation left.1 right.1.1 left.2.2
        right.2.1.2 right.2.2 ∧
      FirstLaneOracleSimulation.hazardCount right.2.2 ≤ countLimit) ∨
    FirstLaneOracleSimulation.CombinedHit right.1.1.2
      (FirstLaneOracleSimulation.enforceHazardTrace hitLimit right.2.2))

def globalFirstLaneExactCoupledProjection
    (result : GlobalFirstLaneExactCoupledProgramResult) :
    GlobalFirstLaneExactPublicEagerResult :=
  (result.1.1.2,
    (((result.1.1.1, result.1.2), result.2.1), result.2.2))

noncomputable def globalFirstLaneExactCoupledContinuation
    (adversary : Adversary)
    (parameter : PublicParameter)
    (base : GlobalChainValueIndex → Digest) :
    ProbComp GlobalFirstLaneExactPublicEagerResult := do
  let keyResult ← globalHighDirectKeygenAfterParameter parameter
  let execution ← (simulateQ
    (FirstLaneOracleSimulation.eagerTraceImpl base)
    ((globalFirstLaneExactTracedDetailedExecution adversary keyResult.1
      keyResult.2).run (GlobalHighDirectTracedState.initial
        (globalFilteredCausalKeygenState keyResult.1)))).run
  pure (base, ((keyResult, execution.1), execution.2))

theorem globalFirstLaneExactCoupledProgram_projection_eq_parameterFirst
    (adversary : Adversary) :
    globalFirstLaneExactCoupledProjection <$>
      globalFirstLaneExactCoupledProgram adversary = (do
        let parameter ← Concrete.samplePublicParameter
        let base ← independentGlobalChainValueTable
        globalFirstLaneExactCoupledContinuation adversary parameter base) := by
  unfold globalFirstLaneExactCoupledProgram
  rw [coupledGlobalChainKeygenWithBaseHighFull_eq_direct]
  simp [globalFirstLaneExactCoupledProjection,
    globalFirstLaneExactCoupledContinuation, bind_assoc]

theorem firstLane_eagerTrace_liftProbComp_then_bind {κ : Type _} {α : Type _}
    (base : GlobalChainValueIndex → Digest)
    (keygen : ProbComp κ)
    (body : κ → OracleComp GlobalFirstLaneWorld α) :
    (do
      let keyResult ← keygen
      let execution ← (simulateQ
        (FirstLaneOracleSimulation.eagerTraceImpl base)
        (body keyResult)).run
      pure (base, ((keyResult, execution.1), execution.2))) = (do
      let result ← (simulateQ
        (FirstLaneOracleSimulation.eagerTraceImpl base) (do
          let keyResult ← FirstLaneOracleSimulation.liftProbComp keygen
          let execution ← body keyResult
          pure (keyResult, execution))).run
      pure (base, result)) := by
  simp only [simulateQ_bind, WriterT.run_bind', bind_assoc]
  rw [FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp]
  simp [simulateQ_pure, WriterT.run_pure]

theorem globalFirstLaneExactCoupledContinuation_eq_eagerAfterBase
    (adversary : Adversary)
    (base : GlobalChainValueIndex → Digest) :
    (do
      let parameter ← Concrete.samplePublicParameter
      globalFirstLaneExactCoupledContinuation adversary parameter base) = (do
      let result ← (simulateQ
        (FirstLaneOracleSimulation.eagerTraceImpl base)
        (globalFirstLaneExactTracedProgram adversary)).run
      pure (base, result)) := by
  unfold globalFirstLaneExactCoupledContinuation
    globalFirstLaneExactTracedProgram globalHighDirectKeygen
  simpa only [bind_assoc] using
    (firstLane_eagerTrace_liftProbComp_then_bind base
      (do
        let parameter ← Concrete.samplePublicParameter
        globalHighDirectKeygenAfterParameter parameter)
      (fun keyResult =>
        (globalFirstLaneExactTracedDetailedExecution adversary keyResult.1
          keyResult.2).run (GlobalHighDirectTracedState.initial
            (globalFilteredCausalKeygenState keyResult.1))))

theorem evalDist_globalFirstLaneExactCoupledProjection_eq_eagerExperiment
    (adversary : Adversary) :
    (globalFirstLaneExactCoupledProjection <$>
      globalFirstLaneExactCoupledProgram adversary) =ᵈ
    (FirstLaneOracleSimulation.eagerExperiment
      (globalFirstLaneExactTracedProgram adversary)) := by
  rw [globalFirstLaneExactCoupledProgram_projection_eq_parameterFirst]
  calc
    (do
        let parameter ← Concrete.samplePublicParameter
        let base ← independentGlobalChainValueTable
        globalFirstLaneExactCoupledContinuation adversary parameter base) =ᵈ
      (do
        let base ← independentGlobalChainValueTable
        let parameter ← Concrete.samplePublicParameter
        globalFirstLaneExactCoupledContinuation adversary parameter base) :=
          OracleComp.EvalDistEq.bind_bind_swap
            Concrete.samplePublicParameter independentGlobalChainValueTable _
    _ =ᵈ (do
        let base ← independentGlobalChainValueTable
        let result ← (simulateQ
          (FirstLaneOracleSimulation.eagerTraceImpl base)
          (globalFirstLaneExactTracedProgram adversary)).run
        pure (base, result) : ProbComp _) := by

          exact EvalDistEq.bind_right _ fun base => .of_eq
            (globalFirstLaneExactCoupledContinuation_eq_eagerAfterBase
              adversary base)
    _ = (FirstLaneOracleSimulation.eagerExperiment
          (globalFirstLaneExactTracedProgram adversary)) := by
      unfold FirstLaneOracleSimulation.eagerExperiment

      unfold independentGlobalChainValueTable
        RevealProbeOracleSimulation.eagerTableSample
      rfl

def liftGlobalChainTrace
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex :=
  trace.map FirstLaneOracleSimulation.ObservedAction.chain

@[simp]
theorem liftGlobalChainTrace_chainActions
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    (liftGlobalChainTrace trace).chainActions = trace := by
  simp [liftGlobalChainTrace,
    FirstLaneOracleSimulation.ActionTrace.chainActions]

@[simp]
theorem liftGlobalChainTrace_hazardCount
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    FirstLaneOracleSimulation.hazardCount (liftGlobalChainTrace trace) =
      RevealProbeOracleSimulation.observedProbeCount trace := by
  induction trace with
  | nil => simp [liftGlobalChainTrace,
      FirstLaneOracleSimulation.hazardCount,
      RevealProbeOracleSimulation.observedProbeCount]
  | cons action trace ih =>
      cases action with
      | probe index target =>
          simp only [liftGlobalChainTrace, List.map_cons,
            FirstLaneOracleSimulation.hazardCount,
            RevealProbeOracleSimulation.observedProbeCount,
            Nat.succ.injEq]
          change FirstLaneOracleSimulation.hazardCount
              (liftGlobalChainTrace trace) =
            RevealProbeOracleSimulation.observedProbeCount trace
          exact ih
      | reveal index value =>
          simp only [liftGlobalChainTrace, List.map_cons,
            FirstLaneOracleSimulation.hazardCount,
            RevealProbeOracleSimulation.observedProbeCount]
          change FirstLaneOracleSimulation.hazardCount
              (liftGlobalChainTrace trace) =
            RevealProbeOracleSimulation.observedProbeCount trace
          exact ih

theorem simulate_eagerTrace_lift_emitObservedTrace
    (table : GlobalChainValueIndex → Digest)
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hagrees : RevealProbeOracleSimulation.TraceAgrees table trace) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (globalFirstLaneLiftRevealProbe
        (RevealProbeOracleSimulation.emitObservedTrace trace))).run =
      pure ((), liftGlobalChainTrace trace) := by
  induction trace with
  | nil =>
      simp [RevealProbeOracleSimulation.emitObservedTrace,
        globalFirstLaneLiftRevealProbe, liftGlobalChainTrace]
  | cons action trace ih =>
      cases action with
      | probe index target =>
          simp only [RevealProbeOracleSimulation.TraceAgrees] at hagrees
          simp [RevealProbeOracleSimulation.emitObservedTrace,
            RevealProbeOracleSimulation.probeQuery,
            globalFirstLaneLiftRevealProbe, globalFirstLaneRevealProbeImpl,
            FirstLaneOracleSimulation.probeQuery, simulateQ_bind,
            FirstLaneOracleSimulation.eagerTraceImpl,
            FirstLaneOracleSimulation.eagerImpl,
            FirstLaneOracleSimulation.traceFragment,
            WriterT.run_tell,
            liftGlobalChainTrace]
          change (fun x => (x.1,
              FirstLaneOracleSimulation.ObservedAction.chain
                (.probe index target) :: x.2)) <$>
              (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                (globalFirstLaneLiftRevealProbe
                  (RevealProbeOracleSimulation.emitObservedTrace trace)
                )).run = _
          rw [ih hagrees]
          rfl
      | reveal index value =>
          obtain ⟨hvalue, hrest⟩ := hagrees
          simp [RevealProbeOracleSimulation.emitObservedTrace,
            RevealProbeOracleSimulation.revealQuery,
            globalFirstLaneLiftRevealProbe, globalFirstLaneRevealProbeImpl,
            FirstLaneOracleSimulation.revealQuery, simulateQ_bind,
            FirstLaneOracleSimulation.eagerTraceImpl,
            FirstLaneOracleSimulation.eagerImpl,
            FirstLaneOracleSimulation.traceFragment,
            WriterT.run_tell, hvalue,
            liftGlobalChainTrace]
          change (fun x => (x.1,
              FirstLaneOracleSimulation.ObservedAction.chain
                (.reveal index value) :: x.2)) <$>
              (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                (globalFirstLaneLiftRevealProbe
                  (RevealProbeOracleSimulation.emitObservedTrace trace)
                )).run = _
          rw [ih hrest]
          rfl

noncomputable def appendGlobalFirstLaneExactPublicTrace
    (result : GlobalFirstLaneExactPublicEagerResult) :
    GlobalFirstLaneExactPublicEagerResult :=
  (result.1, (result.2.1, result.2.2 ++ liftGlobalChainTrace
    (globalHighDirectExactForgeryPrimaryProbeTrace result.2.1)))

theorem simulate_eagerTrace_bind_lift_emitObservedTrace_keep {α : Type _}
    (table : GlobalChainValueIndex → Digest)
    (computation : OracleComp GlobalFirstLaneWorld α)
    (suffix : α →
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hagrees : ∀ result, RevealProbeOracleSimulation.TraceAgrees table
      (suffix result)) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (do
      let result ← computation
      let _ ← globalFirstLaneLiftRevealProbe
        (RevealProbeOracleSimulation.emitObservedTrace (suffix result))
      pure result)).run =
    (fun result =>
      (result.1, result.2 ++ liftGlobalChainTrace (suffix result.1))) <$>
      (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        computation).run := by
  rw [simulateQ_bind, WriterT.run_bind', map_eq_bind_pure_comp]
  apply bind_congr
  intro result
  rcases result with ⟨result, trace⟩
  simp only [Function.comp_apply]
  rw [simulateQ_bind, WriterT.run_bind']
  rw [simulate_eagerTrace_lift_emitObservedTrace table (suffix result)
    (hagrees result)]
  simp only [simulateQ_pure, WriterT.run_pure', map_pure, pure_bind,
    Prod.map_apply, id_eq]
  change (pure (result,
      trace ++ (liftGlobalChainTrace (suffix result) ++ [])) : ProbComp _) =
    pure (result, trace ++ liftGlobalChainTrace (suffix result))
  rw [List.append_nil]

theorem eagerExperiment_globalFirstLaneExactTracedPublicProgram_eq_append
    (adversary : Adversary) :
    FirstLaneOracleSimulation.eagerExperiment
      (globalFirstLaneExactTracedPublicProgram adversary) =
    appendGlobalFirstLaneExactPublicTrace <$>
      FirstLaneOracleSimulation.eagerExperiment
        (globalFirstLaneExactTracedProgram adversary) := by
  unfold globalFirstLaneExactTracedPublicProgram
    FirstLaneOracleSimulation.eagerExperiment
  simp only [map_bind]
  apply bind_congr
  intro table
  rw [simulate_eagerTrace_bind_lift_emitObservedTrace_keep table
    (globalFirstLaneExactTracedProgram adversary)
    globalHighDirectExactForgeryPrimaryProbeTrace
    (globalHighDirectExactForgeryPrimaryProbeTrace_agrees table)]
  simp [appendGlobalFirstLaneExactPublicTrace, map_eq_bind_pure_comp,
    bind_assoc]

theorem globalFirstLaneExactCoupledProgram_support_info
    (adversary : Adversary)
    (result : GlobalFirstLaneExactCoupledProgramResult)
    (hresult : result ∈ support
      (globalFirstLaneExactCoupledProgram adversary)) :
    result.1 ∈ support coupledGlobalChainKeygenWithBaseHighFull ∧
    result.2 ∈ support
      ((simulateQ
        (FirstLaneOracleSimulation.eagerTraceImpl result.1.1.2)
        ((globalFirstLaneExactTracedDetailedExecution adversary result.1.1.1
          result.1.2).run (GlobalHighDirectTracedState.initial
            (globalFilteredCausalKeygenState result.1.1.1)))).run) := by
  unfold globalFirstLaneExactCoupledProgram at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨right, hright, htail⟩ := hresult
  rw [mem_support_bind_iff] at htail
  obtain ⟨execution, hexecution, hpure⟩ := htail
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact ⟨hright, hexecution⟩

theorem exists_globalHighMonitored_of_coupled_support
    (adversary : Adversary)
    (result : GlobalFirstLaneExactCoupledProgramResult)
    (hresult : result ∈ support
      (globalFirstLaneExactCoupledProgram adversary)) :
    ∃ highResult ∈ support (globalHighMonitoredProgram adversary),
      globalHighMonitoredFullProjection highResult =
        (result.1.1.2,
          (((result.1.1.1, result.1.2), result.2.1),
            result.2.2.chainActions)) := by
  obtain ⟨hkey, hexecution⟩ :=
    globalFirstLaneExactCoupledProgram_support_info adversary result hresult
  have hmapped : (result.2.1, result.2.2.chainActions) ∈ support
      ((fun execution => (execution.1, execution.2.chainActions)) <$>
        (simulateQ
          (FirstLaneOracleSimulation.eagerTraceImpl result.1.1.2)
          ((globalFirstLaneExactTracedDetailedExecution adversary
            result.1.1.1 result.1.2).run (GlobalHighDirectTracedState.initial
              (globalFilteredCausalKeygenState result.1.1.1)))).run) := by
    rw [support_map]
    exact ⟨result.2, hexecution, rfl⟩
  rw [simulate_globalFirstLaneEagerTrace_chainProjection] at hmapped
  rw [globalFirstLaneErase_exactTracedDetailedExecution adversary
    result.1.1.1 result.1.2 (GlobalHighDirectTracedState.initial
      (globalFilteredCausalKeygenState result.1.1.1))] at hmapped
  rw [← map_globalHighMonitoredDetailedExecution_full_projection]
    at hmapped
  rw [support_map] at hmapped
  obtain ⟨highExecution, hhighExecution, hprojection⟩ := hmapped
  let highResult : GlobalHighMonitoredProgramResult :=
    (result.1, highExecution)
  have hhighResult : highResult ∈ support
      (globalHighMonitoredProgram adversary) := by
    unfold globalHighMonitoredProgram
    rw [mem_support_bind_iff]
    refine ⟨result.1, hkey, ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨highExecution, hhighExecution, by simp [highResult]⟩
  refine ⟨highResult, hhighResult, ?_⟩
  simpa [highResult, globalHighMonitoredFullProjection] using
    congrArg (fun execution =>
      (result.1.1.2,
        (((result.1.1.1, result.1.2), execution.1), execution.2)))
      hprojection

theorem sourceFirstLaneExactGood_to_globalHighRelation
    (adversary : Adversary)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult)
    (hrightSupport : right ∈ support
      (globalFirstLaneExactCoupledProgram adversary))
    (hkey : ProgrammedGlobalChainKeygenBaseHighStableRelation
      left.1 right.1)
    (hgood : left.2.1 = right.2.1.1 ∧
      SourceFirstLaneExactGoodStateRelation left.1 right.1.1 left.2.2
        right.2.1.2 right.2.2) :
    ∃ highResult ∈ support (globalHighMonitoredProgram adversary),
      SourceGlobalHighMonitoredProgramRelation
        (sourceGlobalExactErasedResult left)
        highResult ∧
      globalHighMonitoredFullProjection highResult =
        (right.1.1.2,
          (((right.1.1.1, right.1.2), right.2.1),
            right.2.2.chainActions)) ∧
      List.Sublist left.2.2.1.2 right.2.2.encodingActions ∧
      List.Sublist
        (CappedEncodingMonitor.validObservedSignLeafIndices
          right.2.2.encodingActions)
        (left.2.2.2.toSigningLog.map fun entry => entry.1.leafIndex) := by
  obtain ⟨highResult, hhighSupport, hprojection⟩ :=
    exists_globalHighMonitored_of_coupled_support adversary right
      hrightSupport
  let witness := globalStateOfFirstLane right.2.1.2 right.2.2
  have hwitnessRelation : GlobalSigningMonitoredTracedStateRelation left.1
      right.1.1 (sourceExactSigningProjection left.2.2) witness := hgood.2.1
  have hwitnessEncoding := hgood.2.2.1
  have hwitnessValidLeafIndices := hgood.2.2.2
  have hbase : highResult.1.1.2 = right.1.1.2 :=
    congrArg Prod.fst hprojection
  have hdirect :
      ((highResult.1.1.1, highResult.1.2),
        (highResult.2.1, GlobalHighDirectTracedState.mk
          highResult.2.2.1.causal highResult.2.2.2)) =
      ((right.1.1.1, right.1.2),
        (right.2.1.1, right.2.1.2)) :=
    congrArg (fun projected => projected.2.1) hprojection
  have hchain : highResult.2.2.1.trace = right.2.2.chainActions :=
    congrArg (fun projected => projected.2.2) hprojection
  have hkeyView : highResult.1.1.1 = right.1.1.1 :=
    congrArg (fun direct => direct.1.1) hdirect
  have hedgeHigh : highResult.1.2 = right.1.2 :=
    congrArg (fun direct => direct.1.2) hdirect
  have houtcome : highResult.2.1 = right.2.1.1 :=
    congrArg (fun direct => direct.2.1) hdirect
  have hstateProjection :
      GlobalHighDirectTracedState.mk highResult.2.2.1.causal highResult.2.2.2 =
        right.2.1.2 :=
    congrArg (fun direct => direct.2.2) hdirect
  have hfullKey : highResult.1 = right.1 := by
    apply Prod.ext
    · apply Prod.ext
      · exact hkeyView
      · exact hbase
    · exact hedgeHigh
  have hstate : highResult.2.2 = witness :=
    (globalStateOfFirstLane_eq highResult.2.2 right.2.1.2 right.2.2
      hstateProjection.symm hchain.symm).symm
  refine ⟨highResult, hhighSupport, ?_, hprojection, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change ProgrammedGlobalChainKeygenBaseHighStableRelation left.1
        highResult.1
      rw [hfullKey]
      exact hkey
    · apply Or.inl
      constructor
      · change left.2.1 = highResult.2.1
        exact hgood.1.trans houtcome.symm
      · simpa [sourceGlobalExactErasedResult, sourceGlobalExactErasedExecution,
          GlobalSigningMonitoredTracedStateRelation,
          sourceExactSigningProjection, sourceSigningTracedStateProjection] using
            (show GlobalSigningMonitoredTracedStateRelation left.1
              highResult.1.1
              (sourceExactSigningProjection left.2.2) highResult.2.2 by
                rw [hfullKey, hstate]
                exact hwitnessRelation)
  · exact hwitnessEncoding
  · have hattacker : left.2.2.2 = witness.2 := by
      simpa [GlobalSigningMonitoredTracedStateRelation,
        sourceExactSigningProjection, sourceSigningTracedStateProjection] using
          hwitnessRelation.2
    rw [hattacker]
    exact hwitnessValidLeafIndices

theorem sourceWinningExactFirstLane_good_implies_public_combinedHit
    (adversary : Adversary)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult)
    (hleftSupport : left ∈ support
      (sourceGlobalExactTracedProgram adversary))
    (hrightSupport : right ∈ support
      (globalFirstLaneExactCoupledProgram adversary))
    (hkey : ProgrammedGlobalChainKeygenBaseHighStableRelation
      left.1 right.1)
    (hgood : left.2.1 = right.2.1.1 ∧
      SourceFirstLaneExactGoodStateRelation left.1 right.1.1 left.2.2
        right.2.1.2 right.2.2)
    (hevent : SourceWinningExactFirstLaneEvent left) :
    FirstLaneOracleSimulation.CombinedHit
      (appendGlobalFirstLaneExactPublicTrace
        (globalFirstLaneExactCoupledProjection right)).1
      (appendGlobalFirstLaneExactPublicTrace
        (globalFirstLaneExactCoupledProjection right)).2.2 := by
  obtain ⟨highResult, hhighSupport, hhighRelation, hprojection,
    hencodingSub, hvalidSub⟩ :=
    sourceFirstLaneExactGood_to_globalHighRelation adversary left right
      hrightSupport hkey hgood
  let both := sourceGlobalExactProgramResult left
  have hbothMapped : both ∈ support
      (sourceGlobalExactProgramResult <$>
        sourceGlobalExactTracedProgram adversary) := by
    rw [support_map]
    exact ⟨left, hleftSupport, rfl⟩
  have hboth : both ∈ support
      (cappedDetailedGameWithKeygenCacheAndBothTraces adversary) :=
    (OracleComp.support_eq_of_evalDistEq
      (evalDist_sourceGlobalExact_eq_cappedBothTraces adversary)).subset
        hbothMapped
  have hencodingSupport : cappedBothEncodingProjection both ∈ support
      (cappedDetailedGameWithEncodingTrace adversary) := by
    rw [← cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq,
      support_map]
    exact ⟨both, hboth, rfl⟩
  unfold SourceWinningExactFirstLaneEvent at hevent
  unfold WinningExactFirstLaneBadEventOccurs at hevent
  rcases hevent with hencoding | hchain
  · have hhit := cappedExactEncodingBranch_implies_monitorHit adversary
      (cappedBothEncodingProjection both) hencodingSupport hencoding
    have hbothExecution :=
      cappedDetailedGameWithKeygenCacheAndBothTraces_support_execution
        adversary both hboth
    have hlogs := cappedDetailedGameAfterKeygenWithBothTraces_logs_eq
      adversary both.1.1.1 both.1.1.2 both.1.2 both.2 hbothExecution
    have hvalidBoth : SigningTranscript.Valid
        both.2.2.2.toSigningLog := by
      rw [← hlogs]
      exact hencoding.1.signingTranscript_valid
    have hvalidLeft : SigningTranscript.Valid
        left.2.2.2.toSigningLog := by
      simpa [both, sourceGlobalExactProgramResult,
        sourceGlobalExactExecutionResult] using hvalidBoth
    apply globalHighExactEncodingEvent_implies_combinedHit
      (appendGlobalFirstLaneExactPublicTrace
        (globalFirstLaneExactCoupledProjection right)).1
      left.2.2.1.2 left.2.2.2
      (appendGlobalFirstLaneExactPublicTrace
        (globalFirstLaneExactCoupledProjection right)).2.2
    · simpa [appendGlobalFirstLaneExactPublicTrace,
        globalFirstLaneExactCoupledProjection, liftGlobalChainTrace,
        FirstLaneOracleSimulation.ActionTrace.encodingActions,
        FirstLaneOracleSimulation.ActionTrace.encodingActions_append] using
          hencodingSub
    · simpa [appendGlobalFirstLaneExactPublicTrace,
        globalFirstLaneExactCoupledProjection, liftGlobalChainTrace,
        FirstLaneOracleSimulation.ActionTrace.encodingActions,
        FirstLaneOracleSimulation.ActionTrace.encodingActions_append] using
          hvalidSub
    · exact hvalidLeft
    · simpa [both, cappedBothEncodingProjection,
        sourceGlobalExactProgramResult, sourceGlobalExactExecutionResult] using
          hhit
  · obtain ⟨chain, hwinning, hrevealed⟩ := hchain
    have hkeygen := cappedBothTraceGameResult_keyResult_mem_support
      adversary both hboth
    have hafter := cappedBothTraceGameResult_cacheExecution_mem_support
      adversary both hboth
    have horiginChain := chainValueRevealed_afterKeygen_has_origin adversary
      both.1 hkeygen (both.2.1, both.2.2.1.1.1) hafter chain hrevealed
    let leftOld := sourceGlobalExactErasedResult left
    let rightOld := highResult
    have hleftOld : leftOld ∈ support
        (sourceGlobalTracedProgram adversary) :=
      sourceGlobalExactErasedResult_mem_support adversary hleftSupport
    have hrightOld : rightOld ∈ support
        (globalHighMonitoredProgram adversary) :=
      hhighSupport
    have houtcome :=
      cappedDetailedGameWithKeygenCacheAndBothTraces_outcome_eq
        adversary both hboth
    have hwinningAction : WinningOutcomeBadEventOccurs
        (cappedBothActionProjection both).1.2.2
        (cappedBothActionProjection both).1.2.1 (.chain chain) := by
      rw [← houtcome]
      exact hwinning
    have horiginAction : OutcomeChainValueHasKeygenOrigin
        both.1.2 (cappedBothActionProjection both).1.2.2
        both.1.1.2 (cappedBothActionProjection both).1.2.1 chain := by
      rw [← houtcome]
      exact horiginChain
    have horiginOld : GlobalWinningOutcomeChainValueHasKeygenOrigin
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult leftOld)).1.1.2
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult leftOld)).1.2.2
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult leftOld)).1.1.1.2
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult leftOld)).1.2.1 := by
      refine ⟨chain, ?_, ?_⟩
      · simpa [leftOld, both, sourceGlobalExactErasedResult,
          sourceGlobalExactErasedExecution, sourceGlobalProgramResult,
          sourceGlobalExecutionResult, eraseGlobalChainKeygenView,
          cappedBothActionProjection, sourceGlobalExactProgramResult,
          sourceGlobalExactExecutionResult,
          ProgrammedGlobalChainKeygenView.keyResult,
          Concrete.materializeCachedKeyResult, Prod.eta] using hwinningAction
      · simpa [leftOld, both, sourceGlobalExactErasedResult,
          sourceGlobalExactErasedExecution, sourceGlobalProgramResult,
          sourceGlobalExecutionResult, eraseGlobalChainKeygenView,
          cappedBothActionProjection, sourceGlobalExactProgramResult,
          sourceGlobalExactExecutionResult,
          ProgrammedGlobalChainKeygenView.keyResult,
          Concrete.materializeCachedKeyResult, Prod.eta] using horiginAction
    have hobserved := sourceGlobal_origin_implies_right_publicObservedHit
      adversary leftOld rightOld hleftOld hrightOld hhighRelation horiginOld
    apply Or.inr
    unfold RevealProbeOracleSimulation.ObservedHit at hobserved
    have hpublic := globalHighMonitored_fullProjection_public_eq highResult
    rw [← hpublic, hprojection] at hobserved
    simpa [appendGlobalHighDirectExactPublicTrace,
      appendGlobalFirstLaneExactPublicTrace,
      globalFirstLaneExactCoupledProjection,
      FirstLaneOracleSimulation.ActionTrace.chainActions_append] using hobserved
theorem observedProbeCount_exactForgeryPrimaryProbeTrace
    (result : GlobalExactTracedResult) :
    RevealProbeOracleSimulation.observedProbeCount
      (globalHighDirectExactForgeryPrimaryProbeTrace result) = forgeryProbeCount := by
  unfold globalHighDirectExactForgeryPrimaryProbeTrace
  exact observedProbeCount_globalHighDirectForgeryPrimaryProbeTrace _

theorem hazardCount_appendGlobalFirstLaneExactPublicTrace
    (result : GlobalFirstLaneExactPublicEagerResult) :
    FirstLaneOracleSimulation.hazardCount
      (appendGlobalFirstLaneExactPublicTrace result).2.2 =
    FirstLaneOracleSimulation.hazardCount result.2.2 + forgeryProbeCount := by
  simp [appendGlobalFirstLaneExactPublicTrace,
    FirstLaneOracleSimulation.hazardCount_append,
    observedProbeCount_exactForgeryPrimaryProbeTrace]

noncomputable def globalFirstLaneExactCoupledPublicProjection
    (result : GlobalFirstLaneExactCoupledProgramResult) :
    GlobalFirstLaneExactPublicEagerResult :=
  appendGlobalFirstLaneExactPublicTrace
    (globalFirstLaneExactCoupledProjection result)

def GlobalFirstLaneExactCoupledEnforcedHit
    (fuel : Nat) (result : GlobalFirstLaneExactCoupledProgramResult) : Prop :=
  FirstLaneOracleSimulation.CombinedHit
    (globalFirstLaneExactCoupledPublicProjection result).1
    (FirstLaneOracleSimulation.enforceHazardTrace fuel
      (globalFirstLaneExactCoupledPublicProjection result).2.2)

theorem sourceWinningExactFirstLane_good_implies_public_enforcedHit
    (countLimit fuel : Nat)
    (adversary : Adversary)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult)
    (hleftSupport : left ∈ support
      (sourceGlobalExactTracedProgram adversary))
    (hrightSupport : right ∈ support
      (globalFirstLaneExactCoupledProgram adversary))
    (hkey : ProgrammedGlobalChainKeygenBaseHighStableRelation
      left.1 right.1)
    (hgood : left.2.1 = right.2.1.1 ∧
      SourceFirstLaneExactGoodStateRelation left.1 right.1.1 left.2.2
        right.2.1.2 right.2.2 ∧
      FirstLaneOracleSimulation.hazardCount right.2.2 ≤ countLimit)
    (hfuel : countLimit + forgeryProbeCount ≤ fuel)
    (hevent : SourceWinningExactFirstLaneEvent left) :
    GlobalFirstLaneExactCoupledEnforcedHit fuel right := by
  have hraw :=
    sourceWinningExactFirstLane_good_implies_public_combinedHit adversary
      left right hleftSupport hrightSupport hkey ⟨hgood.1, hgood.2.1⟩ hevent
  have hcount : FirstLaneOracleSimulation.hazardCount
      (globalFirstLaneExactCoupledPublicProjection right).2.2 ≤ fuel := by
    rw [globalFirstLaneExactCoupledPublicProjection,
      hazardCount_appendGlobalFirstLaneExactPublicTrace]
    dsimp only [globalFirstLaneExactCoupledProjection]
    omega
  unfold GlobalFirstLaneExactCoupledEnforcedHit
  rw [FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le
    _ _ hcount]
  exact hraw

theorem sourceWinningExactFirstLane_hit_implies_public_enforcedHit
    (fuel : Nat)
    (right : GlobalFirstLaneExactCoupledProgramResult)
    (hhit : FirstLaneOracleSimulation.CombinedHit right.1.1.2
      (FirstLaneOracleSimulation.enforceHazardTrace fuel right.2.2)) :
    GlobalFirstLaneExactCoupledEnforcedHit fuel right := by
  unfold GlobalFirstLaneExactCoupledEnforcedHit
    globalFirstLaneExactCoupledPublicProjection
    appendGlobalFirstLaneExactPublicTrace
    globalFirstLaneExactCoupledProjection
  exact FirstLaneOracleSimulation.CombinedHit.enforce_append_of_prefix
    right.1.1.2 fuel right.2.2
      (liftGlobalChainTrace
        (globalHighDirectExactForgeryPrimaryProbeTrace
          ((right.1.1.1, right.1.2), right.2.1))) hhit

theorem sourceWinningExactFirstLane_implies_coupled_enforcedHit
    (countLimit fuel : Nat)
    (adversary : Adversary)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult)
    (hleftSupport : left ∈ support
      (sourceGlobalExactTracedProgram adversary))
    (hrightSupport : right ∈ support
      (globalFirstLaneExactCoupledProgram adversary))
    (hrelation : SourceFirstLaneExactBoundedProgramRelation
      countLimit fuel left right)
    (hfuel : countLimit + forgeryProbeCount ≤ fuel)
    (hevent : SourceWinningExactFirstLaneEvent left) :
    GlobalFirstLaneExactCoupledEnforcedHit fuel right := by
  rcases hrelation with ⟨hkey, hgood | hhit⟩
  · exact sourceWinningExactFirstLane_good_implies_public_enforcedHit
      countLimit fuel adversary left right hleftSupport hrightSupport hkey
        hgood hfuel hevent
  · exact sourceWinningExactFirstLane_hit_implies_public_enforcedHit
      fuel right hhit

theorem evalDist_globalFirstLaneExactCoupledPublicProjection_eq_eager
    (adversary : Adversary) :
    (globalFirstLaneExactCoupledPublicProjection <$>
      globalFirstLaneExactCoupledProgram adversary) =ᵈ
    (globalFirstLaneExactPublicEagerExperiment adversary) := by
  calc
    (globalFirstLaneExactCoupledPublicProjection <$>
        globalFirstLaneExactCoupledProgram adversary) =ᵈ
      (appendGlobalFirstLaneExactPublicTrace <$>
        (globalFirstLaneExactCoupledProjection <$>
          globalFirstLaneExactCoupledProgram adversary)) := by
            refine .of_eq ?_
            rw [Functor.map_map]
            rfl
    _ =ᵈ (appendGlobalFirstLaneExactPublicTrace <$>
        FirstLaneOracleSimulation.eagerExperiment
          (globalFirstLaneExactTracedProgram adversary)) :=
      (evalDist_globalFirstLaneExactCoupledProjection_eq_eagerExperiment
        adversary).map appendGlobalFirstLaneExactPublicTrace

    _ = _ := by
      unfold globalFirstLaneExactPublicEagerExperiment
      rw [eagerExperiment_globalFirstLaneExactTracedPublicProgram_eq_append]

def GlobalFirstLaneExactPublicEnforcedHit
    (fuel : Nat) (result : GlobalFirstLaneExactPublicEagerResult) : Prop :=
  FirstLaneOracleSimulation.CombinedHit result.1
    (FirstLaneOracleSimulation.enforceHazardTrace fuel result.2.2)

theorem coupled_enforcedHit_probability_eq_public_eager
    (fuel : Nat) (adversary : Adversary) :
    Pr{let x ← globalFirstLaneExactCoupledProgram adversary}[(GlobalFirstLaneExactCoupledEnforcedHit fuel) x] =
      Pr{let x ← globalFirstLaneExactPublicEagerExperiment adversary}[(GlobalFirstLaneExactPublicEnforcedHit fuel) x] := by
  calc
    _ = Pr{let x ← (globalFirstLaneExactCoupledPublicProjection <$>
          globalFirstLaneExactCoupledProgram adversary)}[(GlobalFirstLaneExactPublicEnforcedHit fuel) x] := by
      rw [prEvent_map]
      rfl
    _ = _ := probEvent_eq_of_evalDist_eq _
      (evalDist_globalFirstLaneExactCoupledPublicProjection_eq_eager
        adversary)

theorem public_eager_enforcedHit_probability_le
    (fuel : Nat) (adversary : Adversary) :
    Pr{let x ← globalFirstLaneExactPublicEagerExperiment adversary}[(GlobalFirstLaneExactPublicEnforcedHit fuel) x] ≤
      (fuel : ENNReal) / ((2 ^ digestBits : Nat) : ENNReal) := by
  calc
    _ = Pr{let x ← (FirstLaneOracleSimulation.enforceEagerResult fuel <$>
          FirstLaneOracleSimulation.eagerExperiment
            (globalFirstLaneExactTracedPublicProgram adversary))}[FirstLaneOracleSimulation.ExperimentHit x] := by
      unfold GlobalFirstLaneExactPublicEnforcedHit
        globalFirstLaneExactPublicEagerExperiment
      rw [prEvent_map]
      rfl
    _ = Pr{let x ← (FirstLaneOracleSimulation.eagerExperiment
          (FirstLaneOracleSimulation.enforceHazardBound fuel
            (globalFirstLaneExactTracedPublicProgram adversary)))}[FirstLaneOracleSimulation.ExperimentHit x] := by
      rw [FirstLaneOracleSimulation.eagerExperiment_enforceHazardBound_eq_map]
    _ = Pr{let hit ← (FirstLaneOracleSimulation.structuralExperiment
          (some EncodingMonitor.State.empty)
          AdaptiveRevealMonitor.State.empty fuel
          (FirstLaneOracleSimulation.enforceHazardBound fuel
            (globalFirstLaneExactTracedPublicProgram adversary)))}[hit = true] :=
      FirstLaneOracleSimulation.combinedHit_probability_eq_structuralExperiment
        fuel (FirstLaneOracleSimulation.enforceHazardBound fuel
          (globalFirstLaneExactTracedPublicProgram adversary))
          (FirstLaneOracleSimulation.enforceHazardBound_isHazardQueryBoundP
            fuel (globalFirstLaneExactTracedPublicProgram adversary))
    _ ≤ _ := FirstLaneOracleSimulation.structuralExperiment_empty_true_probability_le
      fuel (FirstLaneOracleSimulation.enforceHazardBound fuel
        (globalFirstLaneExactTracedPublicProgram adversary))

end XmssSecurity.CappedChain
end

@[expose] public section

/-!
## The first lane at the adversary's own budget

`CappedExactFirstLaneBound`'s coupling charges only the adversary's direct hash queries
(`directHashActionCost`). Its budget here is the adversary's own hash queries plus the final
verification's (`verifyHashCalls`), so the first lane's bound counts no call of the signer.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

/-- One adversary query spends its cost from the own budget. -/
theorem ownBudget_step (input : (OracleWorld + SigningSpec).Domain)
    (next : (OracleWorld + SigningSpec).Range input → OracleComp (OracleWorld + SigningSpec) Forgery)
    (remaining : Nat)
    (h : verifyHashCalls ≤ remaining ∧
      IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query input) >>= next) IsAdvHashAction
        (remaining - verifyHashCalls))
    (answer : (OracleWorld + SigningSpec).Range input) :
    directHashActionCost input ≤ remaining ∧
      (verifyHashCalls ≤ remaining - directHashActionCost input ∧
        IsQueryBoundP (next answer) IsAdvHashAction
          (remaining - directHashActionCost input - verifyHashCalls)) := by
  obtain ⟨hV, hq⟩ := h
  rw [isQueryBoundP_query_bind_iff] at hq
  obtain ⟨hcan, hnext⟩ := hq
  have hn := hnext answer
  rcases input with (n | hashInput) | request
  · simp only [directHashActionCost, IsAdvHashAction, Nat.sub_zero] at hn ⊢
    exact ⟨Nat.zero_le _, hV, by simpa using hn⟩
  · simp only [directHashActionCost, IsAdvHashAction] at hn hcan ⊢
    simp at hn hcan
    refine ⟨by omega, by omega, ?_⟩
    rwa [Nat.sub_right_comm]
  · simp only [directHashActionCost, IsAdvHashAction, Nat.sub_zero] at hn ⊢
    exact ⟨Nat.zero_le _, hV, by simpa using hn⟩

theorem relTriple_sourceExact_firstLane_detailedExecution_boundedHit
    (countLimit hitLimit : Nat)
    (adversary : Adversary)
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (hown : IsQueryBoundP (adversary.main left.publicKey) IsAdvHashAction
      (countLimit - verifyHashCalls))
    (hV : verifyHashCalls ≤ countLimit)
    (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      (sourceGlobalExactTracedDetailedExecution adversary left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedDetailedExecution adversary right.1.1
          right.2).run (GlobalHighDirectTracedState.initial
            (globalFilteredCausalKeygenState right.1.1)))).run)
      (fun leftResult firstLaneResult =>
        ((leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 firstLaneResult.2 ∧
          FirstLaneOracleSimulation.hazardCount firstLaneResult.2 ≤
            countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
            firstLaneResult.2))) := by
  let secretKey :=
    Concrete.materializePrecomputation left.cache left.secretKey
  let sourceInitial : SourceExactTracedState := ((((left.cache, []), []), []))
  let highInitial : GlobalMonitoredTracedState :=
    (⟨globalFilteredCausalKeygenState right.1.1, []⟩, [])
  let firstLaneInitial : GlobalHighDirectTracedState :=
    GlobalHighDirectTracedState.initial
      (globalFilteredCausalKeygenState right.1.1)
  have hinitial : SourceFirstLaneExactGoodStateRelation left right.1
      sourceInitial firstLaneInitial [] := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [sourceInitial, highInitial, firstLaneInitial,
        globalStateOfFirstLane, sourceExactSigningProjection,
        FirstLaneOracleSimulation.ActionTrace.chainActions] using
        globalSigningMonitoredTracedStateRelation_initial left right hrel
          hleftSupport hrightSupport
    · simp [sourceInitial,
        FirstLaneOracleSimulation.ActionTrace.encodingActions]
    · simp [CappedEncodingMonitor.validObservedSignLeafIndices,
        FirstLaneOracleSimulation.ActionTrace.encodingActions,
        CappedEncodingMonitor.validActions,
        EncodingMonitor.observedSignLeafIndices]
  let Budget := fun
    (rest : OracleComp (OracleWorld + SigningSpec) Forgery)
    (remaining : Nat) (_state : SourceExactTracedState) =>
      verifyHashCalls ≤ remaining ∧ IsQueryBoundP rest IsAdvHashAction (remaining - verifyHashCalls)
  let leftFinish := fun (forgery : Forgery)
    (initial : SourceExactTracedState) => do
      let verified ← (simulateQ sourceSigningTracedVerifierImpl
        (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
          forgery.signature)).run (sourceExactSigningProjection initial)
      pure ((forgery, verified.1),
        ((verified.2.1,
          appendVerificationEncodingObservation secretKey forgery
            initial.1.1.1 verified.2.1.1 initial.1.2), verified.2.2))
  let rightFinish := fun (forgery : Forgery)
    (initial : GlobalHighDirectTracedState) => do
      let verified ← (simulateQ
        (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
        (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
          forgery.signature)).run initial
      pure ((forgery, verified.1),
        firstLaneAppendVerificationState right.1.1.secretKey forgery initial
          verified.2)
  have hfullBound : Budget (adversary.main left.publicKey) countLimit sourceInitial := ⟨hV, hown⟩
  have hcoupling := relTriple_simulateQ_bind_bounded_firstLane right.1.2
    (cappedBothTracedMappedAdversaryImpl left.publicKey secretKey)
    (globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2)
    leftFinish rightFinish directHashActionCost
    (SourceFirstLaneExactGoodStateRelation left right.1)
    (fun state spent => state.2.hashInputs.length = spent) Budget
    (by
      intro input next remaining state result hrest _hresult
      exact ownBudget_step input next remaining hrest result.1)
    (by
      intro spent input state firstState history hstates hprefix hacct
      apply relTriple_post_mono
        (relTriple_sourceExact_firstLane_action spent left right hrel
          hleftSupport hrightSupport input state firstState history hstates
            hprefix)
      intro leftResult firstResult hresult
      rcases hresult with hgood | hhit
      · exact Or.inl ⟨hgood.1, hgood.2.1, hgood.2.2.1, by
          rw [hgood.2.2.2, hacct]⟩
      · exact Or.inr hhit)
    countLimit hitLimit
    (by
      intro forgery spent remaining state firstState history hremaining
        hstates hcount _ htotal
      have hverifyBound :
          HashQueryBound (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
            forgery.signature) state.1.1.1 remaining :=
        (verify_hashQueryBound _ _ _ _ _).mono hremaining.1
      have hverifier :=
        relTriple_sourceExact_firstLane_verifier_boundedHit countLimit hitLimit
          spent remaining left right hrel hleftSupport hrightSupport
            (Concrete.scheme.verify left.publicKey forgery.leafIndex
              forgery.message forgery.signature) state hverifyBound firstState
                history hstates hcount htotal hlimits
      let sourceFinish := fun verified : Bool × SourceExactTracedState =>
        ((forgery, verified.1),
          sourceAppendVerificationState secretKey forgery state verified.2)
      let firstFinish := fun verified :
          ((Bool × GlobalHighDirectTracedState) ×
            FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) =>
        (((forgery, verified.1.1),
          firstLaneAppendVerificationState right.1.1.secretKey forgery
            firstState verified.1.2), verified.2)
      have hlifted : RelTriple
          (sourceFinish <$>
            (simulateQ sourceExactTracedVerifierImpl
              (Concrete.scheme.verify left.publicKey forgery.leafIndex
                forgery.message forgery.signature)).run state)
          (firstFinish <$>
            (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
              ((simulateQ
                (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
                (Concrete.scheme.verify left.publicKey forgery.leafIndex
                  forgery.message forgery.signature)).run firstState)).run)
          (fun leftResult firstResult =>
            (leftResult.1 = firstResult.1.1 ∧
              SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
                firstResult.1.2 (history ++ firstResult.2) ∧
              FirstLaneOracleSimulation.hazardCount
                (history ++ firstResult.2) ≤ countLimit) ∨
            FirstLaneOracleSimulation.CombinedHit right.1.2
              (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
                (history ++ firstResult.2))) := by
        apply relTriple_map
        apply relTriple_post_mono (relTriple_with_support hverifier)
        intro leftVerified firstVerified hvertified
        obtain ⟨hverifiedRelation, hleftVerifiedSupport,
          hfirstVerifiedSupport⟩ := hvertified
        rcases hverifiedRelation with hgood | hhit
        · exact Or.inl ⟨congrArg (Prod.mk forgery) hgood.1,
            SourceFirstLaneExactGoodStateRelation.appendVerification left right
              hrel hleftSupport hrightSupport forgery state leftVerified.2
                firstState firstVerified.1.2 history
                  (history ++ firstVerified.2) hstates hgood.2.1 (by
                    rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
                    have hpublicKey : left.publicKey =
                        right.1.1.publicKey := hrel.1.toStable.1.2.1
                    rw [hpublicKey] at hfirstVerifiedSupport
                    have hlocal :=
                      globalFirstLaneExactTracedVerifier_append_trace_sublist
                        right.1.2 right.1.1 right.2 forgery firstState
                          leftVerified.2.1.2
                          (by
                            have hkeyResult :=
                              trajectoryProgrammedGlobalChainKeygen_support_keyResult
                                right.1.1 hrightSupport
                            exact keygen_parameter_eq right.1.1.keyResult
                              hkeyResult)
                          (keygen_root_eq right.1.1.keyResult
                            (trajectoryProgrammedGlobalChainKeygen_support_keyResult
                              right.1.1 hrightSupport))
                          firstVerified hfirstVerifiedSupport
                    have hleftEncoding : leftVerified.2.1.2 = state.1.2 := by
                      rw [sourceExactTracedVerifierImpl_run_eq, support_map]
                        at hleftVerifiedSupport
                      obtain ⟨baseResult, _hbase, heq⟩ := hleftVerifiedSupport
                      subst leftVerified
                      rfl
                    have hencodingInitial := hstates.2.1
                    have hencodingFinal : List.Sublist leftVerified.2.1.2
                        history.encodingActions := by
                      rw [hleftEncoding]
                      exact hencodingInitial
                    exact hlocal.trans
                      (hencodingFinal.append (List.Sublist.refl _))),
            hgood.2.2⟩
        · exact Or.inr hhit
      have hsource : leftFinish forgery state = sourceFinish <$>
          (simulateQ sourceExactTracedVerifierImpl
            (Concrete.scheme.verify left.publicKey forgery.leafIndex
              forgery.message forgery.signature)).run state := by
        unfold leftFinish
        rw [sourceExactTracedVerifierImpl_run_eq]
        simp [sourceFinish, sourceAppendVerificationState, Functor.map_map]
      have hright :
          (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
            (rightFinish forgery firstState)).run =
          firstFinish <$>
            (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
              ((simulateQ
                (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
                (Concrete.scheme.verify left.publicKey forgery.leafIndex
                  forgery.message forgery.signature)).run firstState)).run := by
        unfold rightFinish
        rw [simulateQ_bind, WriterT.run_bind']
        simp [firstFinish, firstLaneAppendVerificationState]
      rw [hsource, hright]
      exact hlifted)
    0 countLimit (adversary.main left.publicKey) sourceInitial
      firstLaneInitial hfullBound [] hinitial
      (by simp [FirstLaneOracleSimulation.hazardCount]) (by rfl) (by omega)
        hlimits
  have hpublicKey : left.publicKey = right.1.1.publicKey :=
    hrel.1.toStable.1.2.1
  unfold sourceGlobalExactTracedDetailedExecution
    globalFirstLaneExactTracedDetailedExecution
  simp only [StateT.run_mk]
  rw [← hpublicKey]
  exact hcoupling

theorem relTriple_sourceGlobalExact_firstLane_program_boundedHit
    (q hitLimit : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q)
    (hlimits : q + verifyHashCalls ≤ hitLimit) :
    RelTriple (sourceGlobalExactTracedProgram adversary)
      (globalFirstLaneExactCoupledProgram adversary)
      (SourceFirstLaneExactBoundedProgramRelation (q + verifyHashCalls) hitLimit) := by
  unfold sourceGlobalExactTracedProgram globalFirstLaneExactCoupledProgram
  apply relTriple_bind
    (relTriple_with_support
      relTriple_trajectoryProgrammedGlobalChainKeygen_withBaseHigh_stable)
  intro left right hkeygen
  obtain ⟨hrel, hleftSupport, hrightSupport⟩ := hkeygen
  have hrightViewSupport :=
    coupledGlobalChainKeygenWithBaseHighFull_support_keyView right
      hrightSupport
  apply relTriple_bind
    (relTriple_sourceExact_firstLane_detailedExecution_boundedHit
      (q + verifyHashCalls) hitLimit adversary left right hrel
        hleftSupport hrightViewSupport (by simpa using hown left.publicKey)
        (Nat.le_add_left _ _) hlimits)
  intro leftExecution rightExecution hexecution
  apply relTriple_pure_pure
  exact ⟨hrel, hexecution⟩

/-- **The first lane at the adversary's own budget**: its own hash calls, the final
verification's and the forgery's probes. -/
theorem exactFirstLane_probability_le (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningExactFirstLaneBadEventOccurs x] ≤
      ((q + verifyHashCalls + forgeryProbeCount : Nat) : ENNReal) /
        ((2 ^ digestBits : Nat) : ENNReal) := by
  rw [cappedExactFirstLane_probability_eq_sourceGlobalExact]
  let fuel := q + verifyHashCalls + forgeryProbeCount
  calc
    _ ≤ Pr{let x ← globalFirstLaneExactCoupledProgram adversary}[(GlobalFirstLaneExactCoupledEnforcedHit fuel) x] := by
      apply prEvent_le_of_relTriple
        (relTriple_with_support
          (relTriple_sourceGlobalExact_firstLane_program_boundedHit
            q fuel adversary hown (by simp [fuel])))
      intro left right hrelation hevent
      exact sourceWinningExactFirstLane_implies_coupled_enforcedHit
        (q + verifyHashCalls) fuel adversary left right
          hrelation.2.1 hrelation.2.2 hrelation.1 (by simp [fuel]) hevent
    _ = Pr{let x ← globalFirstLaneExactPublicEagerExperiment adversary}[(GlobalFirstLaneExactPublicEnforcedHit fuel) x] :=
      coupled_enforcedHit_probability_eq_public_eager fuel adversary
    _ ≤ _ := public_eager_enforcedHit_probability_le fuel adversary

end XmssSecurity.CappedChain
end

@[expose] public section

/-!
## The model at the adversary's own count

Both lanes charge the adversary's own hash calls once each, the verification's and lane 1's probes:
the model's forgery probability is at most two units per own call plus a constant, over `2^144`. No
bound on the whole game's calls is needed: the signer's calls are never charged. Lane 2 also pays for
another kind of the adversary's own queries, the guesses of the secrets in the real game.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- The model's constant: the verification's calls in each lane and lane 1's forgery probes. -/
def ownModelSlack : Nat := 2 * verifyHashCalls + CappedChain.forgeryProbeCount

theorem ownModelSlack_eq : ownModelSlack = 572 := by
  simp [ownModelSlack, verifyHashCalls, CappedChain.forgeryProbeCount, numChains, chainLength,
    winternitzBits, treeHeight]

/-- **The model at the adversary's own count**, below `2^143` own calls: `(2q + 572) / 2^144`, with
the adversary's expected `extra` queries after key generation paid at weight `w ≤ 1` inside lane 2. -/
theorem concreteScheme_security (q : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q)
    (hq : q < 2 ^ 143) (extra : OracleWorld.Domain → Prop) [DecidablePred extra]
    (hextra : OffTweakable extra) (w : ℝ≥0∞) (hw : w ≤ 1) :
    forgeAdvantage Concrete.scheme adversary +
        (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          (w * extraTerm extra adversary keyResult)) / ((2 ^ 144 : Nat) : ℝ≥0∞) ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
  refine (add_le_add (capped_forgeAdvantage_le_exactFirstLane_add_secondLane adversary) le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add (CappedChain.exactFirstLane_probability_le q adversary hown)
    (secondLane_add_extra_le q adversary hown hq hextra w hw)).trans ?_
  rw [← ENNReal.add_div, show digestBits = 144 from rfl]
  refine ENNReal.div_le_div ?_ le_rfl
  exact_mod_cast (show q + verifyHashCalls + CappedChain.forgeryProbeCount + (q + verifyHashCalls) ≤
    2 * q + ownModelSlack by simp only [ownModelSlack]; omega)

end XmssSecurity
end

@[expose] public section

/-!
## The clean game's extra-shaped queries in the model

The adversary's extra-shaped queries keep their expected number from the clean game to the model's
game: neither signer makes one, the verification at most `verifyHashCalls`, and the adversary's own
count passes through memoization (`evalDist_runSigning_memoize`) and through the table of
randomizer bases (`evalDist_tableRequests`), each an equality of distributions of the adversary's
run with its count. So the clean game's expected extra-shaped queries are at most the model
adversary's, key by key, and the verification's (`cleanExtraQueries_le`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning Common.QueryCount

set_option backward.isDefEq.respectTransparency false

/-! ## Counting through the signer, memoization and fresh requests -/

/-- A signer with no counted query: the count of a run is its adversary's. -/
theorem counted_runWorldSigning (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (sign : SignRequest → OracleComp OracleWorld (Option Signature))
    (hsign : ∀ request, IsQueryBoundP (sign request) P 0) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    counted P (runWorldSigning sign computation) =
      runWorldSigning sign (counted (OnWorld P) computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [runWorldSigning, counted_pure]
  | query_bind input next ih =>
      cases input with
      | inl world =>
          simp only [runWorldSigning, counted_query_bind, simulateQ_bind, simulateQ_spec_query,
            simulateQ_pure] at ih ⊢
          change (liftM (OracleWorld.query world) >>= fun a => _) = (liftM (OracleWorld.query world) >>= _)
          refine bind_congr fun answer => ?_
          rw [← ih answer]
          rfl
      | inr request =>
          simp only [runWorldSigning, counted_query_bind, simulateQ_bind, simulateQ_spec_query,
            simulateQ_pure] at ih ⊢
          have hreq : (QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) + sign) (Sum.inr request) =
              sign request := rfl
          rw [hreq, counted_bind, counted_of_isQueryBoundP_zero P _ (hsign request), bind_map_left]
          refine bind_congr fun answer => ?_
          rw [← ih answer]
          simp [OnWorld]

/-- Counting the world queries commutes with memoizing the requests. -/
theorem memoize_counted (P : OracleWorld.Domain → Prop) [DecidablePred P] {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (cache : QueryCache SigningSpec) :
    memoize (counted (OnWorld P) computation) cache = counted (OnWorld P) (memoize computation cache) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => rfl
  | query_bind input next ih =>
      cases input with
      | inl world =>
          rw [counted_query_bind, memoize_base, memoize_base, counted_query_bind]
          refine bind_congr fun answer => ?_
          simp only [bind_pure_comp]
          rw [memoize_map, ih]
      | inr request =>
          rw [counted_query_bind]
          simp only [bind_pure_comp]
          rw [memoize_request, memoize_request]
          cases h : cache request with
          | some answer =>
              simp only
              rw [memoize_map, ih]
              simp [OnWorld]
          | none =>
              simp only
              rw [counted_query_bind]
              refine bind_congr fun answer => ?_
              rw [memoize_map, ih]
              simp [OnWorld]

theorem _root_.DeterministicSigning.FreshRequests.counted
    (P : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred P]
    {α : Type} {used : Set SignRequest} {computation : OracleComp (OracleWorld + SigningSpec) α}
    (h : FreshRequests used computation) : FreshRequests used (counted P computation) := by
  induction h with
  | pure value => exact .pure _
  | base input next _ ih =>
      rw [counted_query_bind]
      exact .base input _ fun answer => (ih answer).bind _ fun _ _ => .pure _
  | request input hnew next _ ih =>
      rw [counted_query_bind]
      exact .request input hnew _ fun answer => (ih answer).bind _ fun _ _ => .pure _

/-- A run's expected counted queries, as the expectation of the adversary's count. -/
theorem expectedSimulatedQueryCount_runWorldSigning (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (sign : SignRequest → OracleComp OracleWorld (Option Signature))
    (hsign : ∀ request, IsQueryBoundP (sign request) P 0) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl P (runWorldSigning sign computation) cache =
      ∑' r, Pr{let x ← (simulateQ romImpl (runWorldSigning sign
        (counted (OnWorld P) computation))).run' cache}[x = r] * (r.2 : ℝ≥0∞) := by
  rw [expectedSimulatedQueryCount_eq_counted, counted_runWorldSigning P sign hsign, StateT.run'_eq,
    OracleComp.tsum_prEvent_map_mul]

/-! ## No signer makes an extra-shaped query; the verification at most `verifyHashCalls` -/

theorem not_extraShape_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (hpayload : HonestPayloadLength payload.length) :
    ¬ExtraShape (tweakableHashInput parameter domain payload) := by
  rintro (h | h)
  · rw [length_tweakableHashInput] at h
    rcases hpayload with h' | h' | h' <;> omega
  · have := congrArg List.length h
    simp only [tickInput, List.length_nil, length_tweakableHashInput] at this
    omega

/-- The extra-shaped queries are off the model's tweakable and digest inputs. -/
theorem offTweakable_extraShape : OffTweakable (hashBad ExtraShape) :=
  ⟨fun _ => id, not_extraShape_tweakableHashInput, not_extraShape_encodingHashInput⟩

theorem modelSign_extra_zero (secretKey : SecretKey) (request : SignRequest) :
    IsQueryBoundP (Concrete.scheme.sign secretKey request.leafIndex request.message)
      (hashBad ExtraShape) 0 :=
  precomputedCappedSign_zero secretKey _ _ _ (fun _ => id) fun _ =>
    not_extraShape_encodingHashInput _ _ _ _ _

theorem finishGame_extra_le (publicKey : PublicKey) (result : Forgery × QueryLog SigningSpec) :
    IsQueryBoundP (finishGame publicKey result) (hashBad ExtraShape) verifyHashCalls := by
  unfold finishGame
  rw [show verifyHashCalls = verifyHashCalls + 0 from rfl]
  refine isQueryBoundP_bind (IsQueryBoundP.of_imp (fun t ht => ?_)
    (isQueryBoundP_liftM_of_total _ _ (total_verify _ _ _ _))) fun _ _ => isQueryBoundP_pure _ _ _
  rcases t with _ | _
  · exact absurd ht id
  · exact rfl

/-! ## From the clean game to the model -/

/-- The model's signer, run on a request, is the unlogged source adversary's. -/
theorem runWorldSigning_eq_source (publicKey : PublicKey) (secretKey : SecretKey) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    runWorldSigning (fun request => Concrete.scheme.sign secretKey request.leafIndex request.message)
        computation =
      simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey) computation := by
  unfold runWorldSigning
  congr 1
  funext input
  rcases input with _ | _ <;> rfl

/-- The table game's expected extra-shaped queries are the adversary's and the verification's. -/
theorem gameRest_extra_le (randomizers : RandomizerOutputs) (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey) (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl (hashBad ExtraShape)
        (Seeded.gameRest (tableScheme randomizers) adversary publicKey secretKey) cache ≤
      expectedSimulatedQueryCount romImpl (hashBad ExtraShape)
        (runSigning (fun (request : SignRequest) => tableSign randomizers secretKey request.leafIndex
          request.message) (adversary.main publicKey)) cache + verifyHashCalls := by
  rw [← runSigning_sourceGame, sourceGame, runSigning, simulateQ_bind, expectedSimulatedQueryCount_bind_tsum]
  refine add_le_add (le_of_eq ?_) ?_
  · conv_rhs => rw [← fst_withRequestLog (adversary.main publicKey)]
    rw [runSigning, simulateQ_map, expectedSimulatedQueryCount_map]
  · calc _ ≤ ∑' r, Pr{let x ← (simulateQ romImpl (simulateQ _ (withRequestLog
            (adversary.main publicKey)))).run cache}[x = r] * (verifyHashCalls : ℝ≥0∞) := by
          refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
          rw [simulateQ_baseLift, simulateQ_ofLift_eq_self]
          exact expectedSimulatedQueryCount_le_of_isQueryBoundP _ _ _ _ _ (finishGame_extra_le _ _)
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

/-- **The table signer's expected extra-shaped queries, averaged over the table, are at most the
memoized adversary's against the model's signer and the verification's.** -/
theorem tableExtraQueries_le (adversary : Adversary) (publicKey : PublicKey) (secretKey : SecretKey)
    (cache : QueryCache HashSpec) :
    ∑' randomizers, Pr{let x ← sampleRandomizerOutputs}[x = randomizers] *
        expectedSimulatedQueryCount romImpl (hashBad ExtraShape)
          (Seeded.gameRest (tableScheme randomizers) adversary publicKey secretKey) cache ≤
      extraTerm (hashBad ExtraShape) (memoAdversary adversary) ((publicKey, secretKey), cache) +
        verifyHashCalls := by
  set X := counted (OnWorld (hashBad ExtraShape)) ((memoAdversary adversary).main publicKey)
  have hfresh : FreshRequests ∅ X := by
    have h : FreshRequests ∅ (memoize (adversary.main publicKey) ∅) := by
      simpa only [QueryCache.empty_apply, ne_eq, not_true_eq_false, Set.ofPred_false] using
        freshRequests_memoize (adversary.main publicKey) ∅
    exact h.counted _
  have htable (randomizers : RandomizerOutputs) :
      expectedSimulatedQueryCount romImpl (hashBad ExtraShape)
          (runSigning (fun (request : SignRequest) => tableSign randomizers secretKey request.leafIndex
            request.message) (adversary.main publicKey)) cache =
        ∑' r, Pr{let x ← (simulateQ romImpl (runSigning (fun (request : SignRequest) =>
          tableSign randomizers secretKey request.leafIndex request.message) X)).run' cache}[x = r] *
            (r.2 : ℝ≥0∞) := by
    rw [runSigning, ← runWorldSigning, expectedSimulatedQueryCount_runWorldSigning _ _
      (tableSign_extra_zero randomizers secretKey)]
    refine tsum_mul_eq_of_evalDistEq ?_ _
    refine (evalDist_runSigning_memoize _ _ cache).trans (.of_eq ?_)
    rw [memoize_counted]
    rfl
  have hmodel : extraTerm (hashBad ExtraShape) (memoAdversary adversary) ((publicKey, secretKey), cache) =
      ∑' r, Pr{let x ← (simulateQ romImpl (runWorldSigning (fun (request : SignRequest) =>
        Concrete.scheme.sign secretKey request.leafIndex request.message) X)).run' cache}[x = r] *
          (r.2 : ℝ≥0∞) := by
    rw [extraTerm, ← runWorldSigning_eq_source]
    exact expectedSimulatedQueryCount_runWorldSigning _ _ (modelSign_extra_zero secretKey) _ _
  have hdist := ((evalDist_tableRequests randomOracle secretKey X hfresh cache).map Prod.fst)
  rw [worldHandler_randomOracle, map_bind, ← simulateQ_runWorldSigning] at hdist
  calc _ ≤ ∑' randomizers, Pr{let x ← sampleRandomizerOutputs}[x = randomizers] *
          (∑' r, Pr{let x ← (simulateQ romImpl (runSigning (fun (request : SignRequest) =>
            tableSign randomizers secretKey request.leafIndex request.message) X)).run' cache}[x = r] *
              (r.2 : ℝ≥0∞) + verifyHashCalls) :=
        tsum_le_tsum fun randomizers => mul_le_mul' le_rfl
          ((gameRest_extra_le randomizers adversary publicKey secretKey cache).trans_eq
            (by rw [htable]))
    _ = _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
        congr 1
        rw [hmodel, ← OracleComp.tsum_prEvent_bind_mul]
        exact tsum_mul_eq_of_evalDistEq hdist _

theorem tsum_swap_le {R P : Type} (sample : ProbComp R) (run : ProbComp P) (f : R → P → ℝ≥0∞)
    (g : P → ℝ≥0∞) (V : ℝ≥0∞) (h : ∀ p, ∑' r, Pr{let x ← sample}[x = r] * f r p ≤ g p + V) :
    ∑' r, Pr{let x ← sample}[x = r] * ∑' p, Pr{let x ← run}[x = p] * f r p ≤
      ∑' p, Pr{let x ← run}[x = p] * g p + V := by
  calc _ = ∑' p, Pr{let x ← run}[x = p] * ∑' r, Pr{let x ← sample}[x = r] * f r p := by
        simp only [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun p => tsum_congr fun r => mul_left_comm _ _ _
    _ ≤ ∑' p, Pr{let x ← run}[x = p] * (g p + V) :=
        tsum_le_tsum fun p => mul_le_mul' le_rfl (h p)
    _ = _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

theorem tsum_drawDerivations (F : Derivations → ℝ≥0∞) :
    ∑' d, Pr{let x ← drawDerivations}[x = d] * F d =
      ∑' parameter, Pr{let x ← Concrete.samplePublicParameter}[x = parameter] *
        ∑' secret, Pr{let x ← Concrete.sampleSecret}[x = secret] *
          ∑' rnd, Pr{let x ← sampleRandomizerOutputs}[x = rnd] * F ⟨parameter, secret, rnd⟩ := by
  simp only [drawDerivations, OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul]

/-- For fixed `P` and chain starts, the clean game's expected extra-shaped queries are at most the
model adversary's after the honest key generation, and the verification's. -/
theorem cleanExtraAt_le (adversary : Adversary1) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    cleanExtraAt adversary parameter secret ≤
      ∑' p, Pr{let x ← (simulateQ randomOracle
          (Concrete.honestKeygen parameter secret : OracleComp HashSpec Digest).withQueryLog).run ∅}[x = p] *
        extraTerm (hashBad ExtraShape) (modelAdversary adversary)
          ((⟨p.1.1, parameter⟩, Concrete.precomputedSecretKey parameter p.1.1 secret (hashCacheOfLog p.1.2)),
            p.2) + verifyHashCalls := by
  simp only [cleanExtraAt, gameRestOf, honestRun, modelPublicKey, modelSecretKey]
  exact tsum_swap_le _ _ _ _ _ fun p => tableExtraQueries_le (toModelAdversary adversary) _ _ p.2

/-- **The clean game's expected extra-shaped queries are at most the model adversary's, key by key,
and the verification's.** -/
theorem cleanExtraQueries_le (adversary : Adversary1) :
    cleanExtraQueries adversary ≤
      ∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
        extraTerm (hashBad ExtraShape) (modelAdversary adversary) keyResult + verifyHashCalls := by
  have hkeygen := tsum_mul_eq_of_evalDistEq (evalDist_keygen fun publicKey secretKey cache =>
    (pure (extraTerm (hashBad ExtraShape) (modelAdversary adversary) ((publicKey, secretKey), cache)) :
      ProbComp ℝ≥0∞)) id
  simp only [OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul, id] at hkeygen
  rw [tsum_drawDerivations] at hkeygen
  simp only [honestRun, modelPublicKey, modelSecretKey, ENNReal.tsum_mul_right,
    OracleComp.tsum_prEvent_eq_one, one_mul] at hkeygen
  calc cleanExtraQueries adversary
      ≤ ∑' parameter, Pr{let x ← Concrete.samplePublicParameter}[x = parameter] *
          ∑' secret, Pr{let x ← Concrete.sampleSecret}[x = secret] *
            (∑' p, Pr{let x ← (simulateQ randomOracle
                (Concrete.honestKeygen parameter secret : OracleComp HashSpec Digest).withQueryLog).run ∅}[x = p] *
              extraTerm (hashBad ExtraShape) (modelAdversary adversary)
                ((⟨p.1.1, parameter⟩, Concrete.precomputedSecretKey parameter p.1.1 secret
                  (hashCacheOfLog p.1.2)), p.2) + verifyHashCalls) :=
        tsum_le_tsum fun parameter => mul_le_mul' le_rfl <| tsum_le_tsum fun secret =>
          mul_le_mul' le_rfl (cleanExtraAt_le adversary parameter secret)
    _ = _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
        rw [hkeygen]
        rfl

end XmssSecurity.Bridge
end

@[expose] public section

/-!
## The adversary's own count, from the one-hash adversary to the model

The translated, memoized adversary makes no more hash calls of its own than the one-hash
adversary: the translation forwards each hash query once, and memoization forwards every base
query once.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning

/-- Memoization forwards each base query once and adds none. -/
theorem memoize_own {ι : Type} {base : OracleSpec ι} {Request Answer : Type} [DecidableEq Request]
    (p : ι → Prop) [DecidablePred p] {α : Type}
    (computation : OracleComp (base + (Request →ₒ Answer)) α) :
    ∀ (n : ℕ) (cache : QueryCache (Request →ₒ Answer)), IsQueryBoundP computation (OnWorld p) n →
      IsQueryBoundP (memoize computation cache) (OnWorld p) n := by
  induction computation using OracleComp.inductionOn with
  | pure value => intro n _ _; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      intro n cache h
      rw [isQueryBoundP_query_bind_iff] at h
      cases input with
      | inl input =>
          rw [memoize_base, isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun answer => ih answer _ cache (h.2 answer)⟩
      | inr request =>
          rw [memoize_request]
          have hnext := fun answer => h.2 answer
          rw [ite_eq_right (not_onWorld_inr p request)] at hnext
          split
          · exact ih _ n cache (hnext _)
          · rw [isQueryBoundP_query_bind_iff, ite_eq_right (not_onWorld_inr p request)]
            exact ⟨Or.inl (not_onWorld_inr p request), fun answer => ih answer n _ (hnext answer)⟩

/-- The model adversary's own hash calls are at most the one-hash adversary's. -/
theorem modelAdversary_own (adversary : Adversary1) (q : Nat) (hadv : OwnBound1 adversary q) :
    OwnHashBound (modelAdversary adversary) q := by
  intro publicKey
  refine (isQueryBoundP_congr_pred isAdvHashAction_iff).mpr ?_
  refine memoize_own IsWorldHashQuery _ q ∅ ?_
  change IsQueryBoundP (toModelForgery <$> simulateQ adversaryImpl (adversary (toRealPk publicKey))) _ q
  rw [isQueryBoundP_map_iff]
  exact adversaryImpl_own IsWorldHashQuery _ q ((isQueryBoundP_congr_pred realOwn_iff).mp (hadv _))

/-! ## The bound -/

/-- The guesses' weight: at most three `2^-256` per extra-shaped query. -/
theorem guessWeight_le (q : Nat) (hq : q < 2 ^ 143) :
    1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * (2 + (q + verifyHashCalls : ℕ) * (1 / ((2 ^ 256 : Nat) : ℝ≥0∞))) ≤
      ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  have hsmall : ((q + verifyHashCalls : ℕ) : ℝ≥0∞) * (1 / ((2 ^ 256 : Nat) : ℝ≥0∞)) ≤ 1 := by
    rw [← div_eq_mul_one_div]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast (show q + verifyHashCalls ≤ 2 ^ 256 by
      have : verifyHashCalls = 250 := by decide
      omega)
  calc _ ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * 3 := by
        gcongr
        calc (2 : ℝ≥0∞) + _ ≤ 2 + 1 := add_le_add le_rfl hsmall
          _ = 3 := by norm_num
    _ = _ := by rw [mul_comm, ← mul_div_assoc, mul_one]; norm_num

/-- The extra term at weight `3 · 2^-256`, as lane 2's weight `3 · 2^-112` over `2^144`. -/
theorem extraWeight_eq (A : ℝ≥0∞) :
    ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) * A =
      ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 112 : Nat) : ℝ≥0∞) * A / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, show (2 ^ 256 : Nat) = 2 ^ 112 * 2 ^ 144 by norm_num,
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]
  ring

/-- The constant of the bound at the adversary's own count, in units `2^-143`: half the model's
(the verification's calls in each lane and lane 1's forgery probes), rounded up with the guesses of
the verification's queries. -/
def romAdversarySlack : Nat := 287

theorem final_arithmetic (q : Nat) (A : ℝ≥0∞) (F : ℝ≥0∞)
    (hlanes : F + ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 112 : Nat) : ℝ≥0∞) * A / ((2 ^ 144 : Nat) : ℝ≥0∞) ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞)) :
    F + ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) * (A + verifyHashCalls) ≤
      ((q : ℝ≥0∞) + romAdversarySlack) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
  have hV : ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) * (verifyHashCalls : ℝ≥0∞) ≤
      1 / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
    have h1 : ((2 ^ 112 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) = 1 / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
      rw [show (2 ^ 256 : Nat) = 2 ^ 112 * 2 ^ 144 by norm_num, Nat.cast_mul,
        ← ENNReal.mul_div_mul_left (1 : ℝ≥0∞) ((2 ^ 144 : Nat) : ℝ≥0∞)
          (show ((2 ^ 112 : Nat) : ℝ≥0∞) ≠ 0 by simp) (by simp), mul_one]
    rw [← h1, mul_comm, ← mul_div_assoc, ← Nat.cast_mul]
    exact ENNReal.div_le_div_right (by exact_mod_cast (show verifyHashCalls * 3 ≤ 2 ^ 112 by decide)) _
  have hhalf : ((2 * q + ownModelSlack + 1 + 1 : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) =
      ((q + romAdversarySlack : Nat) : ℝ≥0∞) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
    rw [show 2 * q + ownModelSlack + 1 + 1 = 2 * (q + romAdversarySlack) by
        rw [ownModelSlack_eq]; simp only [romAdversarySlack]; omega,
      show (2 ^ 144 : Nat) = 2 * 2 ^ 143 by norm_num, Nat.cast_mul, Nat.cast_mul]
    exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
  calc _ = (F + ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 112 : Nat) : ℝ≥0∞) * A / ((2 ^ 144 : Nat) : ℝ≥0∞)) +
        ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) * (verifyHashCalls : ℝ≥0∞) := by
        rw [mul_add, ← extraWeight_eq, add_assoc]
    _ ≤ ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) +
        1 / ((2 ^ 144 : Nat) : ℝ≥0∞) := add_le_add hlanes hV
    _ ≤ ((2 * q + ownModelSlack + 1 + 1 : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
        rw [← ENNReal.add_div]
        exact ENNReal.div_le_div (by exact_mod_cast (show 2 * q + ownModelSlack + 1 ≤ 2 * q + ownModelSlack + 1 + 1 by omega)) le_rfl
    _ = _ := by rw [hhalf]; push_cast; rfl

/-- The adversary of the ROM game with both hashes. -/
abbrev Adversary2 := LeanXmss.PublicKeyFields → OracleComp (Common.TwoHash.World HashSig.HashOutput
  LeanXmss.ShakeOutput + LeanXmss.SigningOracleSpecFields) LeanXmss.ForgeryFields

theorem leanXmss_security_lt (q : Nat) (hq : q < 2 ^ 143) (main : Adversary2)
    (hadv : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q) :
    Pr{let r ← Common.TwoHash.romExperiment LeanXmss.cut
        LeanXmss.RandomPermutationModel.schemeWithHash main}[r.1 = true] ≤
      ((q : ℝ≥0∞) + romAdversarySlack) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
  have hown := adv1_own main q hadv
  set A := ∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
    extraTerm (hashBad ExtraShape) (modelAdversary (ShakeBridge.adv1 main)) keyResult
  have hw : ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 112 : Nat) : ℝ≥0∞) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast (show 3 ≤ 2 ^ 112 by norm_num))
  have hlanes := concreteScheme_security q (modelAdversary (ShakeBridge.adv1 main))
    (modelAdversary_own (ShakeBridge.adv1 main) q hown) hq (hashBad ExtraShape) offTweakable_extraShape _ hw
  simp only [mul_left_comm _ (((3 : ℕ) : ℝ≥0∞) / ((2 ^ 112 : Nat) : ℝ≥0∞))] at hlanes
  rw [ENNReal.tsum_mul_left] at hlanes
  calc _ ≤ _ := real_le_game1 main
    _ ≤ _ := game1_le_clean (ShakeBridge.adv1 main) q hown
    _ ≤ Pr{let x ← refGame (ShakeBridge.adv1 main)}[x = true] +
        ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) * (A + verifyHashCalls) :=
      add_le_add (cleanGame_le_ref _) (mul_le_mul' (guessWeight_le q hq) (cleanExtraQueries_le _))
    _ ≤ _ := by
        rw [refGame_eq]
        exact final_arithmetic q A _ hlanes

/-- **leanXMSS at the adversary's own hash calls**, of either hash, for every own count `q`. -/
theorem leanXmss_security (q : Nat) (main : Adversary2)
    (hadv : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q) :
    Pr{let r ← Common.TwoHash.romExperiment LeanXmss.cut
        LeanXmss.RandomPermutationModel.schemeWithHash main}[r.1 = true] ≤
      ((q : ℝ≥0∞) + romAdversarySlack) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
  by_cases hq : q < 2 ^ 143
  · exact leanXmss_security_lt q hq main hadv
  · calc
      _ ≤ 1 := prEvent_le_one _
      _ = ((2 ^ 143 : Nat) : ℝ≥0∞) / ((2 ^ 143 : Nat) : ℝ≥0∞) :=
        (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm
      _ ≤ _ := ENNReal.div_le_div ((Nat.cast_le.2 (Nat.le_of_not_gt hq)).trans le_self_add) le_rfl

end XmssSecurity.Bridge
end

@[expose] public section

/-!
## leanXMSS in the random-permutation model

The ROM theorem at the adversary's own count (`Bridge.leanXmss_security`) is
`Common.TwoHash.RomBoundAdv` for the scheme with both hashes (`romBoundAdv`), passes to the secret
key `S` kept (`romBoundAdvFromSeed`), and moves to the random-permutation model by
`Common.TwoHash.stronglyUnforgeable_of_romBoundAdv`, whose indifferentiability term the worst-case
costs of key generation, the signer and the verifier (`LeanXmss.Cost`) keep below one unit
`2^-143`. The scheme in VCVio's game, on bytes, is the two-hash scheme over `π` through the codecs
(`LeanXmss.RandomPermutationModel.leanXmssStronglyUnforgeable_of_overPermutation`).
-/
open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace LeanXmss

/-- A byte forgery as the proofs' game's: its signature's fields. -/
def Forgery.fields (forgery : Forgery) : ForgeryFields :=
  ⟨forgery.message, forgery.signature.fields⟩

namespace RandomPermutationModel

/-- **The same winning condition**, the log's answers written as bytes. -/
theorem win_eq (log : QueryLog SigningOracleSpecFields) (forgery : Forgery) :
    sufCmaSchemeVcv.winningCondition
        (Transport.mapLog (Option.map SignatureFields.toSignature) log) forgery =
      schemeOverPermutation.winningCondition log forgery.fields := by
  simp only [sufCmaSchemeVcv, schemeOverPermutation, Common.TwoHash.SchemeWithTwoHashes.overPermutation,
    schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme, schemeWithHash, Forgery.fields,
    Transport.signerReturnedForgery_mapLog (φ := SignatureFields.toSignature)
      SignatureFields.toSignature_fields Signature.fields_toSignature]
  simp only [SigningTranscript.NoLeafIndexReusedVcv, SigningTranscript.NoLeafIndexReusedFields,
    Transport.mapLog, List.map_map, Function.comp_def]

/-- **leanXMSS in the random-permutation model, from the two-hash scheme over `π`**: the
statement's game is the two-hash scheme's against the adversary read through the codecs, which
makes the same queries. -/
theorem leanXmssStronglyUnforgeable_of_overPermutation
    (h : StronglyUnforgeable schemeOverPermutation lifetime securitySlack 143) :
    LeanXmssStronglyUnforgeableVcv := by
  intro q main hq hn
  have hgame := Transport.forgeryGame_eq_of_scheme schemeOverPermutation sufCmaSchemeVcv id
    LeanXmss.PublicKeyFields.toPublicKey id (Option.map SignatureFields.toSignature)
    Forgery.fields (id_map _).symm
    (fun secretKey ↦ by
      rw [overPermutation_generateKeys]
      simp only [sufCmaSchemeVcv, KeyGenerationAndSigning.keygen, Functor.map_map, id])
    (fun secretKey request ↦ by
      simp only [sufCmaSchemeVcv, id]
      exact congrArg (Option.map SignatureFields.toSignature <$> ·)
        (overPermutation_sign secretKey request).symm)
    (fun publicKey forgery ↦ (Verification.verify_toPublicKey queryPermutation publicKey
      forgery.message forgery.signature).trans
      (overPermutation_verify publicKey forgery.fields).symm)
    win_eq main
  have key := h q
    (Transport.mapAdversary LeanXmss.PublicKeyFields.toPublicKey
      (Option.map SignatureFields.toSignature) Forgery.fields main)
    (fun pk ↦ Transport.mapAdversary_cost _ _ Forgery.fields main _ pk (hq _))
    (fun pk ↦ Transport.mapAdversary_cost _ _ Forgery.fields main _ pk (hn _))
  rw [← hgame] at key
  exact key

end RandomPermutationModel

end LeanXmss

namespace XmssSecurity

/- A weight bound of a concrete game must not be unfolded: it recurses through the whole game. -/
attribute [local irreducible] QueryCostAtMost

open Common.TwoHash

/-- **The ROM theorem at the adversary's own count, in the form of
`Common.TwoHash.RomBoundAdv`.** -/
theorem romBoundAdv : RomBoundAdv LeanXmss.cut LeanXmss.RandomPermutationModel.schemeWithHash 143
    Bridge.romAdversarySlack LeanXmss.lifetime := by
  intro q main hq _
  exact Bridge.leanXmss_security q main
    (fun pk ↦ isQueryBoundP_of_costAtMost _ Common.TwoHash.advHashCalls
      (by rintro ((_ | _ | _) | _) <;> rfl) (hq pk))

/-- A computation of the two hashes, answered by the random oracles, flips no coin. -/
theorem noCoins_hashW {α : Type} (X : OracleComp LeanXmss.TwoHash α) :
    Common.NoCoins (simulateQ (hashW LeanXmss.cut) X :
      OracleComp (World HashSig.HashOutput LeanXmss.ShakeOutput) α) := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using Common.noCoins_pure (hs := RoSpec HashSig.HashOutput LeanXmss.ShakeOutput) a
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    rcases t with m | ⟨m, read⟩
    · exact (Common.noCoins_hq_bind (hs := RoSpec HashSig.HashOutput LeanXmss.ShakeOutput)
        (.inl m) _).mpr ih
    · change Common.NoCoins ((LeanXmss.cut read <$> (liftM ((World HashSig.HashOutput
          LeanXmss.ShakeOutput).query (.inr (.inr m))) : OracleComp _ LeanXmss.ShakeOutput)) >>=
            fun u ↦ simulateQ (hashW LeanXmss.cut) (k u))
      rw [bind_map_left]
      exact (Common.noCoins_hq_bind (hs := RoSpec HashSig.HashOutput LeanXmss.ShakeOutput)
        (.inr m) _).mpr fun u ↦ ih _

/-- leanXMSS's signer derives `P`, `SK.prf` and the root again from the secret key `S`: in the
random-oracle model, after key generation's derivation, cache hits that return them. -/
theorem keptKey_reruns : LeanXmss.RandomPermutationModel.keptKey.Reruns LeanXmss.cut :=
  fun _ c _ hz c' hc' ↦ Common.run_rerun _ (noCoins_hashW _) c hz c' hc'

/-- The ROM theorem at the adversary's own count for the statement's secret key `S`, whose signer
derives `P`, `SK.prf` and the root again at each signature. -/
theorem romBoundAdvFromSeed : RomBoundAdv LeanXmss.cut
    LeanXmss.RandomPermutationModel.schemeWithHashFromSeed 143 Bridge.romAdversarySlack
      LeanXmss.lifetime :=
  LeanXmss.RandomPermutationModel.keptKey.romBoundAdv LeanXmss.cut keptKey_reruns romBoundAdv

/-- How leanXMSS's SHAKE256 calls read its long answer: the first `len k` bytes of the
`18 * 72`-byte answer, within ten blocks of `136` bytes. -/
def xofReading : XofReading LeanXmss.ShakeOutput LeanXmss.ShakeRead 136 10 (18 * LeanXmss.chainCount) where
  e₂ := Equiv.refl _
  len := LeanXmss.ShakeRead.bytes
  cut := LeanXmss.cut
  rd := LeanXmss.shakeOutputOf
  len_le k := by cases k <;> simp [LeanXmss.ShakeRead.bytes, LeanXmss.chainCount]
  le_blocks := by simp [LeanXmss.chainCount]
  rate_pos := by norm_num
  long_pos := by simp [LeanXmss.chainCount]
  cut_eq _ _ := rfl

/-- **leanXMSS in the random-permutation model, in VCVio**: an adversary that itself makes at most
`q` calls of `π` and `π⁻¹` and at most `lifetime` signing requests forges with probability at most
`(q + 288) / 2^143`. The scheme is the two-hash scheme over `π` through the codecs, whose key
generation, signer and verifier make at most `LeanXmss.Cost.keygenCost`, `signCost` and
`verifyCost` permutation calls. -/
theorem leanXmss_rpm_security_vcv :
    LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeableVcv := by
  apply LeanXmss.RandomPermutationModel.leanXmssStronglyUnforgeable_of_overPermutation
  exact stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec xofReading
    LeanXmss.RandomPermutationModel.schemeWithHashFromSeed (by norm_num) romBoundAdvFromSeed
    (fun seed ↦ by
      change QueryCostAtMost (LeanXmss.RandomPermutationModel.schemeOverPermutation.generateKeys seed) _ _
      rw [LeanXmss.RandomPermutationModel.overPermutation_generateKeys]
      exact isWeightBound_map _ (LeanXmss.Cost.KeyGenerationAndSigning.keygenFields_cost seed))
    (fun sk r ↦ by
      change QueryCostAtMost (LeanXmss.RandomPermutationModel.schemeOverPermutation.sign sk r) _ _
      rw [LeanXmss.RandomPermutationModel.overPermutation_sign]
      exact LeanXmss.Cost.KeyGenerationAndSigning.signFields_cost sk r.leafIndex r.message)
    (fun pk f ↦ by
      change QueryCostAtMost (LeanXmss.RandomPermutationModel.schemeOverPermutation.verify pk f) _ _
      rw [LeanXmss.RandomPermutationModel.overPermutation_verify]
      exact LeanXmss.Cost.Verification.verifyFields_cost pk f.message f.signature)
    LeanXmss.Cost.total_le

end XmssSecurity
