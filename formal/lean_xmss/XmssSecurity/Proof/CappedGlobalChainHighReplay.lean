module

public import XmssSecurity.Proof.Bridge.Naturality
public import XmssSecurity.Proof.CappedEncodingGameTrace
public import XmssSecurity.Proof.MarginalCoupling
public import XmssSecurity.Proof.Deterministic.Inputs
public import VCVio.ProgramLogic.Relational.FromUnary
public import XmssSecurity.Proof.ForgeryCases

-- XmssSecurity/Proof/CappedGlobalChainHighSetup.lean
section

@[expose] public section

/-!
# Coupling key generation and the signer with the causal simulation

`coupledGlobalChainKeygenWithBaseHighFull` draws, beside the coupled key generation, an independent
base table and a table of high halves. Key generation with presampled trajectories couples with it
so that its table is the base and its cached chain outputs have the drawn high halves
(`relTriple_trajectoryProgrammedGlobalChainKeygen_withBaseHigh_stable`). The causal side starts from
key generation's cache restricted to the inputs `MerkleHashInput` keeps
(`globalFilteredCausalKeygenState`) and signs with `globalFilteredCausalSigningQuery`, which reveals
the table values a returned signature sends. It couples with the real signer: equal answers and
related states (`relTriple_programmed_globalFilteredCausalSigningQuery`).
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

noncomputable def programmedGlobalChainTrajectoryMaterialWithBaseHigh
    (parameter : PublicParameter) :
    ProbComp ((GlobalChainTrajectoryMaterial ×
      (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest)) := do
  let materialBase ←
    programmedGlobalChainTrajectoryMaterialWithBase parameter
  let high ← independentGlobalChainHigh
  pure (materialBase, high)

def programmedGlobalChainMaterialBaseHighView
    (result : (GlobalChainTrajectoryMaterial ×
      (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest)) :
    (GlobalChainValueIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest) :=
  (result.1.2, result.2)

theorem evalDist_programmedGlobalChainMaterialBaseHighView_eq_independent
    (parameter : PublicParameter) :
    (programmedGlobalChainMaterialBaseHighView <$>
      programmedGlobalChainTrajectoryMaterialWithBaseHigh parameter) =ᵈ
    independentGlobalChainTableHigh := by
  unfold programmedGlobalChainTrajectoryMaterialWithBaseHigh
    programmedGlobalChainMaterialBaseHighView
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  calc
    _ =ᵈ ((globalChainTrajectoryMaterialBase <$>
          programmedGlobalChainTrajectoryMaterialWithBase parameter) >>=
        fun table => independentGlobalChainHigh >>= fun high =>
          pure (table, high)) := by
      simp [globalChainTrajectoryMaterialBase, map_eq_bind_pure_comp,
        bind_assoc]
    _ =ᵈ ((globalChainTrajectoryMaterialTable <$>
          programmedGlobalChainTrajectoryMaterial parameter) >>=
        fun table => independentGlobalChainHigh >>= fun high =>
          pure (table, high)) :=
      (evalDist_programmedGlobalChainTrajectoryMaterial_table_eq_base
        parameter).symm.bind_left _
    _ =ᵈ (independentGlobalChainValueTable >>= fun table =>
        independentGlobalChainHigh >>= fun high => pure (table, high)) := by
      rw [independentGlobalChainValueTable_eq_uniform]
      exact (evalDist_programmedGlobalChainTrajectoryMaterial_table_eq_uniform
        parameter).bind_left _
    _ = _ := by rfl

def ProgrammedGlobalChainMaterialBaseHighRelation
    (parameter : PublicParameter)
    (left : GlobalChainTrajectoryMaterial)
    (right : (GlobalChainTrajectoryMaterial ×
      (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest)) : Prop :=
  globalChainTrajectoryMaterialTable left = right.1.2 ∧
    globalChainEdgeHighTableOfCache left.2.2 parameter
      (globalChainTrajectoryMaterialTable left) = right.2

theorem relTriple_programmedGlobalChainTrajectoryMaterial_withBaseHigh
    (parameter : PublicParameter) :
    RelTriple
      (programmedGlobalChainTrajectoryMaterial parameter)
      (programmedGlobalChainTrajectoryMaterialWithBaseHigh parameter)
      (ProgrammedGlobalChainMaterialBaseHighRelation parameter) := by
  classical
  let : DecidableEq ((GlobalChainValueIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) := Classical.decEq _
  have hprojection :
      ((fun material : GlobalChainTrajectoryMaterial =>
        (globalChainTrajectoryMaterialTable material,
          globalChainEdgeHighTableOfCache material.2.2 parameter
            (globalChainTrajectoryMaterialTable material))) <$>
        programmedGlobalChainTrajectoryMaterial parameter) =ᵈ
      (programmedGlobalChainMaterialBaseHighView <$>
        programmedGlobalChainTrajectoryMaterialWithBaseHigh parameter) := by
    calc
      _ =ᵈ (globalChainTableHighViewOfMaterial parameter <$>
          outputGlobalChainTrajectoryMaterial parameter) := by
        have hfunction : (fun material : GlobalChainTrajectoryMaterial =>
            (globalChainTrajectoryMaterialTable material,
              globalChainEdgeHighTableOfCache material.2.2 parameter
                (globalChainTrajectoryMaterialTable material))) =
            globalChainTableHighViewOfMaterial parameter := by
          funext material
          rfl
        rw [hfunction]
        exact (evalDist_programmedGlobalChainTrajectoryMaterial_eq_output parameter).map _
      _ =ᵈ (globalChainKeygenRandomnessView <$>
          (globalChainRandomnessOfMaterial parameter <$>
            outputGlobalChainTrajectoryMaterial parameter)) := by
        simp only [Functor.map_map]
        have hview : (fun material => globalChainKeygenRandomnessView
            (globalChainRandomnessOfMaterial parameter material)) =
            globalChainTableHighViewOfMaterial parameter := by
          funext material
          exact globalChainKeygenRandomnessView_ofView
            (globalChainTableHighViewOfMaterial parameter material)
        rw [hview]
      _ =ᵈ (globalChainKeygenRandomnessView <$>
          uniformGlobalChainKeygenRandomness) :=
        (evalDist_outputGlobalChainRandomness_eq_uniform parameter).map _
      _ =ᵈ independentGlobalChainTableHigh :=
        evalDist_globalChainKeygenRandomnessView_eq_independent
      _ =ᵈ _ :=
        (evalDist_programmedGlobalChainMaterialBaseHighView_eq_independent
          parameter).symm
  apply relTriple_post_mono
    (relTriple_of_evalDist_map_eq_general
      (programmedGlobalChainTrajectoryMaterial parameter)
      (programmedGlobalChainTrajectoryMaterialWithBaseHigh parameter)
      (fun material =>
        (globalChainTrajectoryMaterialTable material,
          globalChainEdgeHighTableOfCache material.2.2 parameter
            (globalChainTrajectoryMaterialTable material)))
      programmedGlobalChainMaterialBaseHighView hprojection)
  intro left right hrelation
  exact ⟨congrArg Prod.fst hrelation, congrArg Prod.snd hrelation⟩

noncomputable def coupledGlobalChainKeygenWithBaseHigh
    (parameter : PublicParameter) :
    ProbComp ((CoupledGlobalChainKeygenView ×
      (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest)) := do
  let materialBaseHigh ←
    programmedGlobalChainTrajectoryMaterialWithBaseHigh parameter
  let material := materialBaseHigh.1.1
  let topBase ← Concrete.sampleTopBase
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1 topBase)).run
    material.2.2
  pure ((({
    start := material.1
    table := globalChainTrajectoryMaterialTable material
    run := run
  } : CoupledGlobalChainKeygenView), materialBaseHigh.1.2),
    materialBaseHigh.2)

/-- Two coupled key generations: equal outputs, the left table is the base, and the caches extend
warm chain caches with corresponding trees. -/
def CoupledGlobalChainKeygenRunRelation
    (parameter : PublicParameter)
    (left : CoupledGlobalChainKeygenView)
    (right : CoupledGlobalChainKeygenView ×
      (GlobalChainValueIndex → Digest)) : Prop :=
  left.table = right.2 ∧ left.run.1 = right.1.run.1 ∧
    ∃ leftWarm rightWarm, ChainsWarm parameter left.start leftWarm ∧
      ChainsWarm parameter right.1.start rightWarm ∧
      KeygenRunRelation parameter left.start right.1.start leftWarm rightWarm
        left.run.2 right.1.run.2

def CoupledGlobalChainKeygenBaseHighRelation
    (parameter : PublicParameter)
    (left : CoupledGlobalChainKeygenView)
    (right : (CoupledGlobalChainKeygenView ×
      (GlobalChainValueIndex → Digest)) ×
      (GlobalChainEdgeIndex → Digest)) : Prop :=
  CoupledGlobalChainKeygenRunRelation parameter left right.1 ∧
    globalChainEdgeHighTableOfCache left.run.2 parameter left.table = right.2 ∧
    GlobalChainTableEdgesMatch left.run.2 parameter left.table

theorem relTriple_coupledGlobalChainKeygen_withBaseHigh
    (parameter : PublicParameter) :
    RelTriple
      (coupledGlobalChainKeygenExperiment parameter)
      (coupledGlobalChainKeygenWithBaseHigh parameter)
      (CoupledGlobalChainKeygenBaseHighRelation parameter) := by
  unfold coupledGlobalChainKeygenExperiment
    coupledGlobalChainKeygenWithBaseHigh
  apply relTriple_bind (relTriple_with_support
    (relTriple_programmedGlobalChainTrajectoryMaterial_withBaseHigh parameter))
  intro leftMaterial rightMaterialBaseHigh hmaterial
  rcases hmaterial with ⟨⟨htable, hhigh⟩, hleftSupport,
    hrightSupport⟩
  have hrightMaterialSupport : rightMaterialBaseHigh.1.1 ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter) := by
    unfold programmedGlobalChainTrajectoryMaterialWithBaseHigh at hrightSupport
    rw [mem_support_bind_iff] at hrightSupport
    obtain ⟨materialBase, hmaterialBase, hhighBind⟩ := hrightSupport
    rw [mem_support_bind_iff] at hhighBind
    obtain ⟨sampledHigh, _hsampledHigh, hpure⟩ := hhighBind
    simp only [support_pure, Set.mem_singleton_iff] at hpure
    rw [hpure]
    unfold programmedGlobalChainTrajectoryMaterialWithBase at hmaterialBase
    rw [mem_support_bind_iff] at hmaterialBase
    obtain ⟨base, _hbase, hmaterialBind⟩ := hmaterialBase
    rw [mem_support_bind_iff] at hmaterialBind
    obtain ⟨material, hmaterial, hpureMaterial⟩ := hmaterialBind
    simp only [support_pure, Set.mem_singleton_iff] at hpureMaterial
    rw [hpureMaterial]
    exact hmaterial
  apply relTriple_bind (relTriple_refl Concrete.sampleTopBase)
  intro leftTopBase rightTopBase htopBase
  have htopBase' : leftTopBase = rightTopBase := htopBase
  subst htopBase'
  apply relTriple_bind
    (relTriple_with_support
      (relTriple_programmedMaterial_honestKeygenFrom_run parameter leftMaterial
        rightMaterialBaseHigh.1.1 hleftSupport hrightMaterialSupport leftTopBase))
  intro leftRun rightRun hrun
  obtain ⟨⟨hrunEq, hrunRel⟩, hleftRunSupport, _⟩ := hrun
  have hmatches := programmedGlobalChainTrajectoryMaterial_edgesMatch
    parameter leftMaterial hleftSupport
  have hcacheLe := Concrete.CacheReplay.randomOracle_cache_le _ _ _ hleftRunSupport
  have hhighFinal :=
    (globalChainEdgeHighTableOfCache_mono leftMaterial.2.2 leftRun.2
      parameter (globalChainTrajectoryMaterialTable leftMaterial)
      hmatches hcacheLe).symm.trans hhigh
  apply relTriple_pure_pure
  refine ⟨⟨htable, hrunEq, leftMaterial.2.2, rightMaterialBaseHigh.1.1.2.2,
    programmedGlobalChainTrajectoryMaterial_chainsWarm parameter leftMaterial hleftSupport,
    programmedGlobalChainTrajectoryMaterial_chainsWarm parameter rightMaterialBaseHigh.1.1
      hrightMaterialSupport, hrunRel⟩, hhighFinal, hmatches.mono hcacheLe⟩

noncomputable def coupledGlobalChainKeygenWithBaseHighFull :
    ProbComp KeygenViewWithBaseHigh := do
  let parameter ← Concrete.samplePublicParameter
  let result ← coupledGlobalChainKeygenWithBaseHigh parameter
  pure ((result.1.1.toProgrammedView parameter, result.1.2), result.2)

def ProgrammedGlobalChainKeygenBaseHighFullRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh) : Prop :=
  ProgrammedGlobalChainKeygenFullCacheRelation left right.1 ∧
    globalChainEdgeHighTableOfCache left.cache left.secretKey.parameter
      left.table = right.2 ∧
    GlobalChainTableEdgesMatch left.cache left.secretKey.parameter left.table

theorem relTriple_coupledGlobalChainKeygenWithBaseHighFull :
    RelTriple coupledGlobalChainKeygen
      coupledGlobalChainKeygenWithBaseHighFull
      ProgrammedGlobalChainKeygenBaseHighFullRelation := by
  unfold coupledGlobalChainKeygen coupledGlobalChainKeygenWithBaseHighFull
  apply relTriple_bind (relTriple_refl Concrete.samplePublicParameter)
  intro leftParameter rightParameter hparameter
  subst rightParameter
  apply relTriple_bind
    (relTriple_coupledGlobalChainKeygen_withBaseHigh leftParameter)
  intro leftView rightView hview
  apply relTriple_pure_pure
  obtain ⟨⟨htable, hrunEq, leftWarm, rightWarm, hleftWarm, hrightWarm, hrunRel⟩,
    hhigh, hedges⟩ := hview
  have hleftStart : (leftView.toProgrammedView leftParameter).secretKey.keyChainStart =
      leftView.start := startSecretKey_keyChainStart _ _ _
  have hrightStart : (rightView.1.1.toProgrammedView leftParameter).secretKey.keyChainStart =
      rightView.1.1.start := startSecretKey_keyChainStart _ _ _
  refine ⟨⟨⟨htable, ?_, ?_, ?_, ?_⟩, _, _, hrunRel.2.2,
      ?_, ?_⟩, hhigh, hedges⟩
  · change PublicKey.mk leftView.run.1.1 leftParameter =
      PublicKey.mk rightView.1.1.run.1.1 leftParameter
    rw [hrunEq]
  · change leftView.run.1.2 = rightView.1.1.run.1.2
    rw [hrunEq]
  · intro leafIndex
    change Concrete.CacheReplay.authenticationPath leftView.run.2
        (startSecretKey leftParameter leftView.start leftView.run.1.2) leafIndex =
      Concrete.CacheReplay.authenticationPath rightView.1.1.run.2
        (startSecretKey leftParameter rightView.1.1.start rightView.1.1.run.1.2) leafIndex
    exact KeygenRunRelation.authenticationPath_eq hleftWarm hrightWarm hrunRel _ _ leafIndex
  · intro key level
    change Concrete.honestTopPath leftView.run.2
        (startSecretKey leftParameter leftView.start leftView.run.1.2) key level =
      Concrete.honestTopPath rightView.1.1.run.2
        (startSecretKey leftParameter rightView.1.1.start rightView.1.1.run.1.2) key level
    exact KeygenRunRelation.honestTopPath_eq hleftWarm hrightWarm hrunRel _ _ key level
  · rw [hleftStart]
    exact KeygenRunRelation.leftReplayEndpoints hleftWarm hrunRel
  · rw [hrightStart]
    exact KeygenRunRelation.rightReplayEndpoints hrightWarm hrunRel

theorem coupledGlobalChainKeygenWithBaseHighFull_support_keyView
    (result : KeygenViewWithBaseHigh)
    (hresult : result ∈ support
      coupledGlobalChainKeygenWithBaseHighFull) :
    result.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen := by
  unfold coupledGlobalChainKeygenWithBaseHighFull at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨parameter, hparameter, hparameterBind⟩ := hresult
  rw [mem_support_bind_iff] at hparameterBind
  obtain ⟨viewBaseHigh, hviewBaseHigh, hpureView⟩ := hparameterBind
  simp only [support_pure, Set.mem_singleton_iff] at hpureView
  unfold coupledGlobalChainKeygenWithBaseHigh at hviewBaseHigh
  rw [mem_support_bind_iff] at hviewBaseHigh
  obtain ⟨materialBaseHigh, hmaterialBaseHigh, htopBaseBind⟩ := hviewBaseHigh
  rw [mem_support_bind_iff] at htopBaseBind
  obtain ⟨topBase, htopBase, hrunBind⟩ := htopBaseBind
  rw [mem_support_bind_iff] at hrunBind
  obtain ⟨run, hrun, hpureRun⟩ := hrunBind
  simp only [support_pure, Set.mem_singleton_iff] at hpureRun
  unfold programmedGlobalChainTrajectoryMaterialWithBaseHigh at hmaterialBaseHigh
  rw [mem_support_bind_iff] at hmaterialBaseHigh
  obtain ⟨materialBase, hmaterialBase, hhighBind⟩ := hmaterialBaseHigh
  rw [mem_support_bind_iff] at hhighBind
  obtain ⟨high, _hhigh, hpureHigh⟩ := hhighBind
  simp only [support_pure, Set.mem_singleton_iff] at hpureHigh
  unfold programmedGlobalChainTrajectoryMaterialWithBase at hmaterialBase
  rw [mem_support_bind_iff] at hmaterialBase
  obtain ⟨base, _hbase, hmaterialBind⟩ := hmaterialBase
  rw [mem_support_bind_iff] at hmaterialBind
  obtain ⟨material, hmaterial, hpureMaterial⟩ := hmaterialBind
  simp only [support_pure, Set.mem_singleton_iff] at hpureMaterial
  subst hpureMaterial
  subst hpureHigh
  let expectedCoupled : CoupledGlobalChainKeygenView := {
    start := material.1
    table := globalChainTrajectoryMaterialTable material
    run := run
  }
  have hparameterView : expectedCoupled ∈ support
      (coupledGlobalChainKeygenExperiment parameter) := by
    unfold coupledGlobalChainKeygenExperiment
    rw [mem_support_bind_iff]
    refine ⟨material, hmaterial, ?_⟩
    rw [mem_support_bind_iff]
    refine ⟨topBase, htopBase, ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨run, hrun, by simp [expectedCoupled]⟩
  have hcoupled : expectedCoupled.toProgrammedView parameter ∈
      support coupledGlobalChainKeygen := by
    unfold coupledGlobalChainKeygen
    rw [mem_support_bind_iff]
    refine ⟨parameter, hparameter, ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨expectedCoupled, hparameterView, by simp⟩
  have hexpected : expectedCoupled.toProgrammedView parameter ∈ support
      trajectoryProgrammedGlobalChainKeygen :=
    (OracleComp.support_eq_of_evalDistEq
      evalDist_coupledGlobalChainKeygen_eq_trajectoryProgrammed).subset hcoupled
  rw [hpureView, hpureRun]
  exact hexpected

def ProgrammedGlobalChainKeygenBaseHighStableRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh) : Prop :=
  ProgrammedGlobalChainKeygenFullCacheStableRelation left right.1 ∧
    globalChainEdgeHighTableOfCache left.cache left.secretKey.parameter
      left.table = right.2 ∧
    GlobalChainTableEdgesMatch left.cache left.secretKey.parameter left.table

theorem relTriple_coupledGlobalChainKeygen_withBaseHigh_fullCacheStable :
    RelTriple coupledGlobalChainKeygen
      coupledGlobalChainKeygenWithBaseHighFull
      ProgrammedGlobalChainKeygenBaseHighStableRelation := by
  apply relTriple_post_mono
    (relTriple_with_support
      relTriple_coupledGlobalChainKeygenWithBaseHighFull)
  intro left right hrel
  obtain ⟨hbaseHigh, hleftCoupledSupport, hrightSupport⟩ := hrel
  have hleftSupport : left ∈ support
      trajectoryProgrammedGlobalChainKeygen :=
    (OracleComp.support_eq_of_evalDistEq
      evalDist_coupledGlobalChainKeygen_eq_trajectoryProgrammed).subset
        hleftCoupledSupport

  have hrightViewSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen :=
    coupledGlobalChainKeygenWithBaseHighFull_support_keyView right
      hrightSupport
  have hparameter : left.secretKey.parameter =
      right.1.1.secretKey.parameter := by
    have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
      left hleftSupport
    have hrightKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
      right.1.1 hrightViewSupport
    calc
      left.secretKey.parameter = left.publicKey.parameter :=
        (keygen_parameter_eq left.keyResult hleftKey).symm
      _ = right.1.1.publicKey.parameter :=
        congrArg PublicKey.parameter hbaseHigh.1.1.2.1
      _ = right.1.1.secretKey.parameter :=
        keygen_parameter_eq right.1.1.keyResult hrightKey
  obtain ⟨leftEndpoints, rightEndpoints, hcache, hleftReplay,
    hrightReplay⟩ := hbaseHigh.1.2
  refine ⟨?_, hbaseHigh.2.1, hbaseHigh.2.2⟩
  refine ⟨hbaseHigh.1,
    trajectoryProgrammedGlobalChainKeygen_support_treeCacheStable left
      hleftSupport,
    trajectoryProgrammedGlobalChainKeygen_support_treeCacheStable right.1.1
      hrightViewSupport,
    trajectoryProgrammedGlobalChainKeygen_support_topCacheStable left hleftSupport,
    trajectoryProgrammedGlobalChainKeygen_support_topCacheStable right.1.1 hrightViewSupport,
    leftEndpoints, rightEndpoints, hcache, hleftReplay, ?_⟩
  rw [hparameter]
  exact hrightReplay

theorem relTriple_trajectoryProgrammedGlobalChainKeygen_withBaseHigh_stable :
    RelTriple trajectoryProgrammedGlobalChainKeygen
      coupledGlobalChainKeygenWithBaseHighFull
      ProgrammedGlobalChainKeygenBaseHighStableRelation :=
  relTriple_of_evalDistEq_left
    evalDist_coupledGlobalChainKeygen_eq_trajectoryProgrammed.symm
    relTriple_coupledGlobalChainKeygen_withBaseHigh_fullCacheStable

noncomputable def globalFilteredCausalKeygenState
    (view : ProgrammedGlobalChainKeygenView) : GlobalCausalHashState := by
  classical
  exact {
    cache := QueryCache.ofFn fun input =>
      if MerkleHashInput view.secretKey.parameter input then view.cache input
      else none
    keygenCache := view.cache
    revealed := fun _ => none
    probes := []
  }

@[simp]
theorem globalChainInputProbe?_encodingInput
    (parameter : PublicParameter) (leafIndex : LeafIndex)
    (input : Message × Randomness) :
    globalChainInputProbe? parameter
      (Concrete.CacheView.encodingInput parameter leafIndex input) = none := by
  apply globalChainInputProbe?_eq_none_of_tweakableHashInput
  intro key chain step
  cases key <;> simp [ChainKey.chainDomain]

@[simp]
theorem globalChainInputProbe?_keyLeafInput
    (parameter : PublicParameter) (key : ChainKey)
    (endpoints : ChainIndex → Digest) :
    globalChainInputProbe? parameter
      (Concrete.CacheView.keyLeafInput parameter key endpoints) = none := by
  apply globalChainInputProbe?_eq_none_of_tweakableHashInput
  intro chainKey chain step
  cases chainKey <;> cases key <;> simp [ChainKey.chainDomain, ChainKey.leafDomain]

def FilteredCacheExtensionRelation
    (leftBase left right : QueryCache HashSpec) : Prop :=
  ∀ input,
    left input = right input ∨
      (left input = leftBase input ∧ right input = none)

theorem FilteredCacheExtensionRelation.right_le_left
    {leftBase left right : QueryCache HashSpec}
    (hrel : FilteredCacheExtensionRelation leftBase left right) :
    right ≤ left := by
  intro input output hright
  rcases hrel input with hagrees | ⟨_hbase, hnone⟩
  · rw [hagrees]
    exact hright
  · rw [hnone] at hright
    simp at hright

theorem FilteredCacheExtensionRelation.cacheQuery
    {leftBase left right : QueryCache HashSpec}
    (hrel : FilteredCacheExtensionRelation leftBase left right)
    (input : HashInput) (output : HashOutput) :
    FilteredCacheExtensionRelation leftBase
      (left.cacheQuery input output) (right.cacheQuery input output) := by
  intro candidate
  by_cases heq : candidate = input
  · subst candidate
    simp
  · rw [QueryCache.cacheQuery_of_ne left output heq,
      QueryCache.cacheQuery_of_ne right output heq]
    exact hrel candidate

theorem relTriple_randomOracle_run_of_current_eq_filtered
    (inputs : HashInput → Prop)
    (leftBase left right : QueryCache HashSpec)
    (input : HashInput) (hcurrent : left input = right input)
    (hagrees : HashCachesAgreeOn inputs left right)
    (hfiltered : FilteredCacheExtensionRelation leftBase left right) :
    RelTriple
      ((randomOracle input).run left)
      ((randomOracle input).run right)
      (fun leftResult rightResult =>
        leftResult.1 = rightResult.1 ∧
          HashCachesAgreeOn inputs leftResult.2 rightResult.2 ∧
          left ≤ leftResult.2 ∧ right ≤ rightResult.2 ∧
          FilteredCacheExtensionRelation leftBase
            leftResult.2 rightResult.2) := by
  cases hleft : left input with
  | none =>
      have hright : right input = none := by
        rw [← hcurrent]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_none _ hleft,
        QueryImpl.withCaching_run_none _ hright,
        map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      apply relTriple_bind (relTriple_refl ($ᵗ HashOutput))
      intro leftOutput rightOutput houtput
      subst rightOutput
      exact relTriple_pure_pure ⟨rfl,
        HashCachesAgreeOn.cacheQuery inputs left right hagrees
          input leftOutput,
        QueryCache.le_cacheQuery left hleft,
        QueryCache.le_cacheQuery right hright,
        hfiltered.cacheQuery input leftOutput⟩
  | some output =>
      have hright : right input = some output := by
        rw [← hcurrent]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
        QueryImpl.withCaching_run_some _ hright]
      exact relTriple_pure_pure ⟨rfl, hagrees, le_rfl, le_rfl, hfiltered⟩

theorem simulate_eagerTrace_globalCausalHashQuery
    (table : GlobalChainValueIndex → Digest) (input : HashInput)
    (state : GlobalCausalHashState) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
      ((globalCausalHashQuery input).run state)).run =
      (fun result : HashOutput × QueryCache HashSpec =>
        ((result.1, state.setCache result.2),
          ([] : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))) <$>
        ((randomOracle input).run state.cache) := by
  rw [globalCausalHashQuery_run, simulateQ_map, WriterT.run_map',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp]
  simp [Functor.map_map]

def GlobalFilteredCausalStateRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftCache : QueryCache HashSpec)
    (rightState : GlobalCausalHashState) : Prop :=
  HashCachesAgreeOn
      (GlobalSigningComparableHashInput left.secretKey.parameter)
      leftCache rightState.cache ∧
    FilteredCacheExtensionRelation left.cache leftCache rightState.cache ∧
    left.cache ≤ leftCache ∧
    rightState.keygenCache = right.1.cache ∧
    GlobalSigningRevealsAgree right.2 rightState

theorem GlobalSigningRevealsAgree.globalCausalRecordedState
    {table : GlobalChainValueIndex → Digest}
    {state : GlobalCausalHashState}
    (hagrees : GlobalSigningRevealsAgree table state)
    (secretKey : SecretKey) (input : HashInput) :
    GlobalSigningRevealsAgree table
      (globalCausalRecordedState secretKey input state) := by
  intro index value hvalue
  rw [globalCausalRecordedState_revealed] at hvalue
  exact hagrees index value hvalue

theorem GlobalFilteredCausalStateRelation.recordedStateSetCache
    {left : ProgrammedGlobalChainKeygenView}
    {right : KeygenViewWithBase}
    {leftCache : QueryCache HashSpec}
    {rightState : GlobalCausalHashState}
    (hstate : GlobalFilteredCausalStateRelation left right leftCache rightState)
    (secretKey : SecretKey) (input : HashInput)
    (newLeft newRight : QueryCache HashSpec)
    (hagrees : HashCachesAgreeOn
      (GlobalSigningComparableHashInput left.secretKey.parameter)
      newLeft newRight)
    (hfiltered : FilteredCacheExtensionRelation left.cache newLeft newRight)
    (hle : leftCache ≤ newLeft) :
    GlobalFilteredCausalStateRelation left right newLeft
      { (globalCausalRecordedState secretKey input rightState) with
        cache := newRight } := by
  refine ⟨hagrees, hfiltered, hstate.2.2.1.trans hle, ?_, ?_⟩
  · simpa using hstate.2.2.2.1
  · exact ((hstate.2.2.2.2.globalCausalRecordedState secretKey input).setCache
      newRight)

theorem GlobalFilteredCausalStateRelation.recordedState
    {left : ProgrammedGlobalChainKeygenView}
    {right : KeygenViewWithBase}
    {leftCache : QueryCache HashSpec}
    {rightState : GlobalCausalHashState}
    (hstate : GlobalFilteredCausalStateRelation left right leftCache rightState)
    (secretKey : SecretKey) (input : HashInput) :
    GlobalFilteredCausalStateRelation left right leftCache
      (globalCausalRecordedState secretKey input rightState) := by
  refine ⟨?_, ?_, hstate.2.2.1, ?_, ?_⟩
  · simpa using hstate.1
  · simpa using hstate.2.1
  · simpa using hstate.2.2.2.1
  · exact hstate.2.2.2.2.globalCausalRecordedState secretKey input

noncomputable def globalFilteredCausalRevealResultState
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (value : Digest) (output : HashOutput) : GlobalCausalHashState :=
  {
    cache := state.cache.cacheQuery input output
    keygenCache := state.keygenCache
    revealed := Function.update state.revealed index (some value)
    probes := (globalCausalRecordedState secretKey input state).probes
  }

theorem hashCachesAgreeOn_globalFilteredCausalRevealResultState
    {parameter : PublicParameter}
    {leftCache : QueryCache HashSpec} {rightState : GlobalCausalHashState}
    (hagrees : HashCachesAgreeOn
      (GlobalSigningComparableHashInput parameter) leftCache rightState.cache)
    (secretKey : SecretKey) (input : HashInput)
    (index : GlobalChainValueIndex) (value : Digest) (output : HashOutput)
    (hinput : ¬ GlobalSigningComparableHashInput parameter input) :
    HashCachesAgreeOn (GlobalSigningComparableHashInput parameter) leftCache
      (globalFilteredCausalRevealResultState secretKey input rightState index value
        output).cache := by
  intro candidate hcandidate
  have hne : candidate ≠ input := by
    intro heq
    subst candidate
    exact hinput hcandidate
  unfold globalFilteredCausalRevealResultState
  change leftCache candidate =
    rightState.cache.cacheQuery input output candidate
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  exact hagrees candidate hcandidate

theorem filteredCacheExtension_globalFilteredCausalRevealResultState
    {leftBase leftCache : QueryCache HashSpec}
    {rightState : GlobalCausalHashState}
    (hfiltered : FilteredCacheExtensionRelation leftBase leftCache
      rightState.cache)
    (secretKey : SecretKey) (input : HashInput)
    (index : GlobalChainValueIndex) (value : Digest) (output : HashOutput)
    (hleft : leftCache input = some output) :
    FilteredCacheExtensionRelation leftBase leftCache
      (globalFilteredCausalRevealResultState secretKey input rightState index value
      output).cache := by
  intro candidate
  change leftCache candidate =
      rightState.cache.cacheQuery input output candidate ∨
    (leftCache candidate = leftBase candidate ∧
      rightState.cache.cacheQuery input output candidate = none)
  by_cases heq : candidate = input
  · subst candidate
    left
    simp [hleft]
  · rw [QueryCache.cacheQuery_of_ne _ _ heq]
    exact hfiltered candidate

theorem globalFilteredCausalRevealResultState_keygenCache_eq
    {rightState : GlobalCausalHashState} {keygenCache : QueryCache HashSpec}
    (hkeygen : rightState.keygenCache = keygenCache)
    (secretKey : SecretKey) (input : HashInput)
    (index : GlobalChainValueIndex) (value : Digest) (output : HashOutput) :
    (globalFilteredCausalRevealResultState secretKey input rightState index value
      output).keygenCache = keygenCache := by
  unfold globalFilteredCausalRevealResultState
  exact hkeygen

theorem GlobalSigningRevealsAgree.globalFilteredCausalRevealResultState
    {table : GlobalChainValueIndex → Digest}
    {rightState : GlobalCausalHashState}
    (hagrees : GlobalSigningRevealsAgree table rightState)
    (secretKey : SecretKey) (input : HashInput)
    (index : GlobalChainValueIndex) (value : Digest) (output : HashOutput)
    (hvalue : table index = value) :
    GlobalSigningRevealsAgree table
      (globalFilteredCausalRevealResultState secretKey input rightState index value
        output) := by
  intro candidate candidateValue hcand
  by_cases heq : candidate = index
  · subst candidate
    simp only [XmssSecurity.CappedChain.globalFilteredCausalRevealResultState,
      Function.update_self, Option.some.injEq] at hcand
    exact hvalue.trans hcand
  · have hright : rightState.revealed candidate = some candidateValue := by
      simpa only [XmssSecurity.CappedChain.globalFilteredCausalRevealResultState,
        Function.update_of_ne heq] using hcand
    exact hagrees candidate candidateValue hright

theorem GlobalFilteredCausalStateRelation.revealResultState
    {left : ProgrammedGlobalChainKeygenView}
    {right : KeygenViewWithBase}
    {leftCache : QueryCache HashSpec}
    {rightState : GlobalCausalHashState}
    (hstate : GlobalFilteredCausalStateRelation left right leftCache rightState)
    (secretKey : SecretKey) (input : HashInput)
    (index : GlobalChainValueIndex) (value : Digest) (output : HashOutput)
    (hinput : ¬ GlobalSigningComparableHashInput
      left.secretKey.parameter input)
    (hleft : leftCache input = some output)
    (hvalue : right.2 index = value) :
    GlobalFilteredCausalStateRelation left right leftCache
      (globalFilteredCausalRevealResultState secretKey input rightState index value
        output) :=
  ⟨
    hashCachesAgreeOn_globalFilteredCausalRevealResultState hstate.1 secretKey input
      index value output hinput,
    filteredCacheExtension_globalFilteredCausalRevealResultState hstate.2.1 secretKey
      input index value output hleft,
    hstate.2.2.1,
    globalFilteredCausalRevealResultState_keygenCache_eq hstate.2.2.2.1 secretKey input
      index value output,
    hstate.2.2.2.2.globalFilteredCausalRevealResultState secretKey input index value
      output hvalue⟩

def GlobalFilteredHashResultRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftResult : HashOutput × QueryCache HashSpec)
    (rightResult : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  leftResult.1 = rightResult.1.1 ∧
    GlobalFilteredCausalStateRelation left right leftResult.2 rightResult.1.2

structure GlobalFilteredResultRelation (Output : Type)
    (parameter : PublicParameter)
    (leftBase initialLeft initialRight : QueryCache HashSpec)
    (leftResult rightResult : Output × QueryCache HashSpec) : Prop where
  output_eq : leftResult.1 = rightResult.1
  caches_agree : HashCachesAgreeOn
    (GlobalSigningComparableHashInput parameter) leftResult.2 rightResult.2
  left_le : initialLeft ≤ leftResult.2
  right_le : initialRight ≤ rightResult.2
  filtered : FilteredCacheExtensionRelation leftBase leftResult.2 rightResult.2

theorem relTriple_globalRawHash_run_filtered
    (parameter : PublicParameter)
    (leftBase left right : QueryCache HashSpec)
    (hagrees : HashCachesAgreeOn
      (GlobalSigningComparableHashInput parameter) left right)
    (hfiltered : FilteredCacheExtensionRelation leftBase left right)
    (input : HashInput)
    (hinput : GlobalSigningComparableHashInput parameter input) :
    RelTriple ((randomOracle input).run left) ((randomOracle input).run right)
      (GlobalFilteredResultRelation HashOutput parameter leftBase left right) := by
  cases hleft : left input with
  | none =>
      have hright : right input = none := by
        rw [← hagrees input hinput]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_none _ hleft,
        QueryImpl.withCaching_run_none _ hright,
        map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      apply relTriple_bind (relTriple_refl ($ᵗ HashOutput))
      intro leftOutput rightOutput houtput
      subst rightOutput
      exact relTriple_pure_pure ⟨rfl,
        hagrees.cacheQuery (GlobalSigningComparableHashInput parameter)
          left right input leftOutput,
        QueryCache.le_cacheQuery left hleft,
        QueryCache.le_cacheQuery right hright,
        hfiltered.cacheQuery input leftOutput⟩
  | some output =>
      have hright : right input = some output := by
        rw [← hagrees input hinput]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
        QueryImpl.withCaching_run_some _ hright]
      exact relTriple_pure_pure ⟨rfl, hagrees, le_rfl, le_rfl, hfiltered⟩

theorem relTriple_globalEncodingHash_run_filtered
    (parameter : PublicParameter)
    (leftBase left right : QueryCache HashSpec)
    (hagrees : HashCachesAgreeOn
      (GlobalSigningComparableHashInput parameter) left right)
    (hfiltered : FilteredCacheExtensionRelation leftBase left right)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness) :
    RelTriple
      ((simulateQ randomOracle
        (Concrete.encodingHash parameter leafIndex message randomness)).run left)
      ((simulateQ randomOracle
        (Concrete.encodingHash parameter leafIndex message randomness)).run right)
      (GlobalFilteredResultRelation Digest parameter leftBase left right) := by
  let input := Concrete.CacheView.encodingInput parameter leafIndex
    (message, randomness)
  rw [Concrete.simulateQ_encodingHash_run, Concrete.simulateQ_encodingHash_run]
  change RelTriple
    ((fun result : HashOutput × QueryCache HashSpec =>
      (truncateHash result.1, result.2)) <$> (randomOracle input).run left)
    ((fun result : HashOutput × QueryCache HashSpec =>
      (truncateHash result.1, result.2)) <$> (randomOracle input).run right)
    (GlobalFilteredResultRelation Digest parameter leftBase left right)
  apply relTriple_map
  apply relTriple_post_mono
    (relTriple_globalRawHash_run_filtered parameter leftBase left right hagrees
      hfiltered input ⟨leafIndex, message, randomness, rfl⟩)
  intro leftResult rightResult hresult
  exact ⟨congrArg truncateHash hresult.output_eq, hresult.caches_agree,
    hresult.left_le, hresult.right_le, hresult.filtered⟩

theorem programmedGlobal_filteredKeygen_stateRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen) :
    GlobalFilteredCausalStateRelation left right.1 left.cache
      (globalFilteredCausalKeygenState right.1.1) := by
  classical
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have hrightKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    right.1.1 hrightSupport
  have hparameter : left.secretKey.parameter =
      right.1.1.secretKey.parameter := by
    calc
      left.secretKey.parameter = left.publicKey.parameter :=
        (keygen_parameter_eq left.keyResult hleftKey).symm
      _ = right.1.1.publicKey.parameter :=
        congrArg PublicKey.parameter hrel.1.toStable.1.2.1
      _ = right.1.1.secretKey.parameter :=
        keygen_parameter_eq right.1.1.keyResult hrightKey
  obtain ⟨leftEndpoints, rightEndpoints, htree, _hleftReplay,
    _hrightReplay⟩ := hrel.1.1.2
  refine ⟨?_, ?_, le_rfl, rfl, ?_⟩
  · intro input hinput
    obtain ⟨leafIndex, message, randomness, rfl⟩ := hinput
    have hleftNone := Concrete.keygen_cache_none_encodingInput
      left.keyResult hleftKey leafIndex (message, randomness)
    change left.cache (Concrete.CacheView.encodingInput
      left.secretKey.parameter leafIndex (message, randomness)) = none at hleftNone
    have hnotMerkle : ¬ MerkleHashInput right.1.1.secretKey.parameter
        (Concrete.CacheView.encodingInput left.secretKey.parameter leafIndex
          (message, randomness)) := by
      rw [← hparameter]
      exact not_merkleHashInput_of_atHashAddress _ (.encoding leafIndex) _
        ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl) id
    simpa [globalFilteredCausalKeygenState, hnotMerkle] using hleftNone
  · intro input
    by_cases hmerkle : MerkleHashInput right.1.1.secretKey.parameter input
    · left
      have hmerkleLeft : MerkleHashInput left.secretKey.parameter input := by
        rw [hparameter]
        exact hmerkle
      simpa [globalFilteredCausalKeygenState, hmerkle] using
        htree.merkle input hmerkleLeft
    · right
      exact ⟨rfl, by simp [globalFilteredCausalKeygenState, hmerkle]⟩
  · intro index value hvalue
    simp [globalFilteredCausalKeygenState] at hvalue

noncomputable def globalChainValueHighTableOfEdges
    (high : GlobalChainEdgeIndex → Digest) :
    GlobalChainValueIndex → Digest := fun index =>
  if hzero : index.2.2.val = 0 then
    0
  else
    high (index.1, index.2.1, ⟨index.2.2.val - 1, by omega⟩)

@[simp]
theorem globalChainValueHighTableOfEdges_next
    (high : GlobalChainEdgeIndex → Digest)
    (edge : GlobalChainEdgeIndex) :
    globalChainValueHighTableOfEdges high
        (edge.1, edge.2.1, chainStepNextDigit edge.2.2) =
      high edge := by
  unfold globalChainValueHighTableOfEdges
  split
  · rename_i hzero
    simp [chainStepNextDigit] at hzero
  · simp only [chainStepNextDigit]
    congr 3

noncomputable def globalCausalRevealHashQueryFromHigh
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (HashOutput × GlobalCausalHashState) := do
  let value ← RevealProbeOracleSimulation.revealQuery index
  let output := Rom.hashOutputEquivDigestPair.symm (high index, value)
  pure (output, globalFilteredCausalRevealResultState secretKey input state
    index value output)

theorem simulate_eagerTrace_globalCausalRevealHashQueryFromHigh
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
      (globalCausalRevealHashQueryFromHigh high secretKey input state
        index)).run =
      pure ((Rom.hashOutputEquivDigestPair.symm
          (high index, table index),
        globalFilteredCausalRevealResultState secretKey input state index
          (table index) (Rom.hashOutputEquivDigestPair.symm
            (high index, table index))),
        [RevealProbeOracleSimulation.ObservedAction.reveal
          index (table index)]) := by
  unfold globalCausalRevealHashQueryFromHigh
  rw [simulateQ_bind, WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_revealQuery]
  simp

theorem globalChainEdgeOutputFromHigh_eq_revealOutput
    (high : GlobalChainEdgeIndex → Digest)
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) :
    Rom.hashOutputEquivDigestPair.symm
        (globalChainValueHighTableOfEdges high
          (edge.1, edge.2.1, chainStepNextDigit edge.2.2),
          table (edge.1, edge.2.1, chainStepNextDigit edge.2.2)) =
      globalChainEdgeOutputFromHigh high table edge := by
  unfold globalChainEdgeOutputFromHigh globalChainTableEdgeTarget
  rw [globalChainValueHighTableOfEdges_next]

theorem Concrete.keygen_signWithEncoding_eq_base
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (hstable : TreeCacheStable keyResult.1.2.parameter
      keyResult.1.2.chainStart keyResult.2)
    (htopStable : TopCacheStable keyResult.1.2 keyResult.2)
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (randomness : Randomness) (encoding : Encoding) :
    Concrete.CacheReplay.signWithEncoding largerCache keyResult.1.2
        leafIndex randomness encoding =
      Concrete.CacheReplay.signWithEncoding keyResult.2 keyResult.1.2
        leafIndex randomness encoding := by
  unfold Concrete.CacheReplay.signWithEncoding
  congr 1
  · funext chain
    calc
      Concrete.CacheReplay.signedChainValues largerCache keyResult.1.2
          leafIndex encoding chain =
        keygenChainValueTable keyResult.2 keyResult.1.2 chain
          (.inl leafIndex, encoding chain) :=
        Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable
          keyResult hkeyResult largerCache hle leafIndex randomness encoding chain
      _ = Concrete.CacheReplay.signedChainValues keyResult.2 keyResult.1.2
          leafIndex encoding chain :=
        (Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable
          keyResult hkeyResult keyResult.2 le_rfl leafIndex randomness encoding
            chain).symm
  · exact (TreeCacheStable.authenticationPath_eq keyResult.1.2 keyResult.2
      hstable largerCache hle leafIndex).symm
  · exact (htopStable largerCache hle (topKeyOf leafIndex)).symm

noncomputable def globalFilteredCausalSigningAttempt
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (Option Signature × GlobalCausalHashState) := do
  let encoded ← RevealProbeOracleSimulation.liftProbComp
    ((simulateQ randomOracle
      (Concrete.encodingHash keyView.secretKey.parameter request.leafIndex
        request.message randomness)).run state.cache)
  let encodedState := { state with cache := encoded.2 }
  match TargetSum.decodeDigest encoded.1 with
  | none => pure (none, encodedState)
  | some encoding => do
      let result ← (revealGlobalSignature keyView.secretKey.topSigned request encoding
        (Concrete.CacheReplay.signWithEncoding keyView.cache keyView.secretKey
          request.leafIndex randomness encoding)).run encodedState
      pure (some result.1, result.2)

noncomputable def globalFilteredCausalSignBoundedAttempts
    (keyView : ProgrammedGlobalChainKeygenView) (request : SignRequest) (base : Randomness) :
    Nat → Nat → GlobalCausalHashState →
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (Option Signature × GlobalCausalHashState)
  | 0, _trial, state => pure (none, state)
  | attempts + 1, trial, state => do
      let result ← globalFilteredCausalSigningAttempt keyView request
        (base + BitVec.ofNat randomnessBits trial) state
      match result.1 with
      | some signature => pure (some signature, result.2)
      | none =>
          globalFilteredCausalSignBoundedAttempts keyView request base attempts (trial + 1)
            result.2

/-- The signer's answer: no signature when the request's bottom tree has no top signature. -/
def topSignedResult (keyView : ProgrammedGlobalChainKeygenView) (request : SignRequest)
    (result : Option Signature × GlobalCausalHashState) :
    Option Signature × GlobalCausalHashState :=
  (if Concrete.topSignedAt keyView.secretKey request.leafIndex then result.1 else none, result.2)

noncomputable def globalFilteredCausalSigningQuery
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState) :
    OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex)
      (Option Signature × GlobalCausalHashState) := do
  let base ← RevealProbeOracleSimulation.liftProbComp Concrete.signingRandomness
  let result ← globalFilteredCausalSignBoundedAttempts keyView request base signingAttemptLimit 0
    state
  pure (topSignedResult keyView request result)

noncomputable def globalFilteredCausalSignTraceContinuation
    (attempts trial : Nat) (base : Randomness) (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView) (request : SignRequest)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    ProbComp ((Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :=
  match result.1.1 with
  | some _signature => pure result
  | none =>
      (fun rest => (rest.1, result.2 ++ rest.2)) <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
          (globalFilteredCausalSignBoundedAttempts keyView request base attempts trial
            result.1.2)).run

theorem simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_succ
    (attempts trial : Nat) (base : Randomness) (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView) (request : SignRequest)
    (state : GlobalCausalHashState) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
      (globalFilteredCausalSignBoundedAttempts keyView request base (attempts + 1) trial
        state)).run =
      (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningAttempt keyView request
          (base + BitVec.ofNat randomnessBits trial) state)).run >>=
          globalFilteredCausalSignTraceContinuation attempts (trial + 1) base table keyView
            request := by
  rw [globalFilteredCausalSignBoundedAttempts, simulateQ_bind,
    WriterT.run_bind']
  apply bind_congr
  intro result
  rcases result with ⟨⟨signatureOption, resultState⟩, trace⟩
  cases signatureOption with
  | none =>
      simp only [globalFilteredCausalSignTraceContinuation]
      congr 1
  | some signature =>
      simp [globalFilteredCausalSignTraceContinuation]

theorem mem_support_globalFilteredCausalSigningQuery
    {table : GlobalChainValueIndex → Digest} {keyView : ProgrammedGlobalChainKeygenView}
    {request : SignRequest} {state : GlobalCausalHashState}
    {result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex}
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningQuery keyView request state)).run)) :
    ∃ base attemptResult, attemptResult ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSignBoundedAttempts keyView request base signingAttemptLimit 0
          state)).run) ∧
      result = (topSignedResult keyView request attemptResult.1, attemptResult.2) := by
  unfold globalFilteredCausalSigningQuery at hresult
  rw [simulateQ_bind, WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp,
    mem_support_bind_iff] at hresult
  obtain ⟨baseTrace, hbaseTrace, hresult⟩ := hresult
  rw [support_map] at hbaseTrace
  obtain ⟨base, _hbase, rfl⟩ := hbaseTrace
  simp only [List.nil_append] at hresult
  rw [support_map] at hresult
  obtain ⟨attemptTrace, hattempt, rfl⟩ := hresult
  rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hattempt
  obtain ⟨attempt, hattemptMem, hpure⟩ := hattempt
  simp only [simulateQ_pure, WriterT.run_pure, support_map, support_pure,
    Set.image_singleton, Set.mem_singleton_iff] at hpure
  subst hpure
  exact ⟨base, attempt, hattemptMem, by simp⟩

def GlobalFilteredSigningResultRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftResult : Option Signature × QueryCache HashSpec)
    (rightResult : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  leftResult.1 = rightResult.1.1 ∧
    GlobalFilteredCausalStateRelation left right leftResult.2 rightResult.1.2

/-- Signing attempts agree on whether they succeed, and on the signature itself when the request's
bottom tree has a top signature: otherwise the signer discards it. -/
def GlobalFilteredSigningLoopRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase) (request : SignRequest)
    (leftResult : Option Signature × QueryCache HashSpec)
    (rightResult : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  leftResult.1.isSome = rightResult.1.1.isSome ∧
    (Concrete.topSignedAt left.secretKey request.leafIndex = true →
      leftResult.1 = rightResult.1.1) ∧
    GlobalFilteredCausalStateRelation left right leftResult.2 rightResult.1.2

def GlobalFilteredSigningAttemptResultRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase) (request : SignRequest)
    (leftResult : Option Signature × QueryCache HashSpec)
    (rightResult : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  GlobalFilteredSigningLoopRelation left right request leftResult rightResult ∧
    (leftResult.1 = none → rightResult.2 = [])

theorem relTriple_programmed_globalFilteredCausalSigningAttempt
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (request : SignRequest) (leftRandomness : Randomness) :
    RelTriple
      ((simulateQ randomOracle
        (Concrete.signAttempt left.secretKey request.leafIndex request.message leftRandomness :
          OracleComp HashSpec (Option Signature))).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        (globalFilteredCausalSigningAttempt right.1.1 request leftRandomness
          rightState)).run)
      (GlobalFilteredSigningAttemptResultRelation left right.1 request) := by
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have hrightKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    right.1.1 hrightSupport
  have hparameter : left.secretKey.parameter =
      right.1.1.secretKey.parameter := by
    calc
      left.secretKey.parameter = left.publicKey.parameter :=
        (keygen_parameter_eq left.keyResult hleftKey).symm
      _ = right.1.1.publicKey.parameter :=
        congrArg PublicKey.parameter hrel.1.toStable.1.2.1
      _ = right.1.1.secretKey.parameter :=
        keygen_parameter_eq right.1.1.keyResult hrightKey
  unfold globalFilteredCausalSigningAttempt
  unfold Concrete.signAttempt
  simp only [simulateQ_bind, StateT.run_bind]
  rw [WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, List.nil_append]
  rw [← hparameter]
  apply relTriple_bind
    (relTriple_globalEncodingHash_run_filtered
      left.secretKey.parameter left.cache leftCache rightState.cache
        hstate.1 hstate.2.1 request.leafIndex request.message leftRandomness)
  intro leftEncoded rightEncoded hencoded
  have hdigestEq : leftEncoded.1 = rightEncoded.1 := hencoded.output_eq
  rw [← hdigestEq]
  cases hdecode : TargetSum.decodeDigest leftEncoded.1 with
  | none =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure]
      apply relTriple_pure_pure
      unfold GlobalFilteredSigningAttemptResultRelation
        GlobalFilteredSigningLoopRelation
        GlobalFilteredCausalStateRelation
      refine ⟨⟨rfl, fun _ => rfl, hencoded.caches_agree, hencoded.filtered,
        hstate.2.2.1.trans hencoded.left_le, hstate.2.2.2.1, ?_⟩,
        fun _ => rfl⟩
      exact hstate.2.2.2.2.setCache rightEncoded.2
  | some encoding =>
      have hleftRun :
          (simulateQ randomOracle
            (Concrete.signWithEncoding left.secretKey request.leafIndex
              leftRandomness encoding)).run leftEncoded.2 =
            pure (Concrete.CacheReplay.signWithEncoding leftEncoded.2
              left.secretKey request.leafIndex leftRandomness encoding,
                leftEncoded.2) := by
        simpa [ProgrammedGlobalChainKeygenView.keyResult] using
          (Concrete.keygen_signWithEncoding_run_eq_pure left.keyResult hleftKey
            hrel.1.toStable.2.1 leftEncoded.2
            (hstate.2.2.1.trans hencoded.left_le) request.leafIndex
              leftRandomness encoding)
      rw [simulateQ_bind, StateT.run_bind, hleftRun]
      simp only [pure_bind, Function.comp_apply, simulateQ_pure,
        StateT.run_pure]
      rw [simulateQ_bind, WriterT.run_bind',
        simulate_eagerTrace_revealGlobalSignature]
      simp [Prod.map]
      unfold GlobalFilteredSigningAttemptResultRelation
        GlobalFilteredSigningLoopRelation
        GlobalFilteredCausalStateRelation
      let encodedState : GlobalCausalHashState :=
        { rightState with cache := rightEncoded.2 }
      let rightSignature := Concrete.CacheReplay.signWithEncoding
        right.1.1.cache right.1.1.secretKey request.leafIndex leftRandomness
          encoding
      have hleftStable := Concrete.keygen_signWithEncoding_eq_base
        left.keyResult hleftKey hrel.1.toStable.2.1 hrel.1.toStable.2.2.2.1 leftEncoded.2
          (hstate.2.2.1.trans hencoded.left_le) request.leafIndex
            leftRandomness encoding
      have hcachesFinal : HashCachesAgreeOn
          (GlobalSigningComparableHashInput left.secretKey.parameter)
          leftEncoded.2
          (globalSignatureFullRevealResult right.1.2 right.1.1.secretKey.topSigned request
            encoding rightSignature encodedState).2.cache := by
        rw [globalSignatureFullRevealResult_cache]
        exact hencoded.caches_agree
      have hfilteredFinal : FilteredCacheExtensionRelation left.cache
          leftEncoded.2
          (globalSignatureFullRevealResult right.1.2 right.1.1.secretKey.topSigned request
            encoding rightSignature encodedState).2.cache := by
        rw [globalSignatureFullRevealResult_cache]
        exact hencoded.filtered
      refine ⟨⟨rfl, ?_, hcachesFinal, hfilteredFinal,
        hstate.2.2.1.trans hencoded.left_le, ?_, ?_⟩, ?_⟩
      · intro htopSigned
        unfold Concrete.topSignedAt at htopSigned
        obtain ⟨⟨topRandomness, topEncoding⟩, htop⟩ := Option.isSome_iff_exists.mp htopSigned
        have hbase := keygenViews_signWithEncoding_eq_globalReveal
          left right.1 hrel.1.toStable hleftSupport hrightSupport left.cache
            right.1.1.cache le_rfl le_rfl request leftRandomness encoding
              encodedState topRandomness topEncoding htop
        exact congrArg some (hleftStable.trans hbase)
      · rw [globalSignatureFullRevealResult_keygenCache]
        exact hstate.2.2.2.1
      · have hagrees := hstate.2.2.2.2.setCache rightEncoded.2
        exact hagrees.globalSignatureFullRevealResult right.1.1.secretKey.topSigned request
          encoding rightSignature
      · intro hnone
        simp at hnone

theorem relTriple_programmed_globalFilteredCausalSignBoundedAttempts
    (attempts trial : Nat) (base : Randomness)
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (request : SignRequest) :
    RelTriple
      ((simulateQ romImpl
        (Concrete.signBoundedAttempts left.secretKey
          request.leafIndex request.message base attempts trial)).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        (globalFilteredCausalSignBoundedAttempts right.1.1 request base attempts trial
          rightState)).run)
      (GlobalFilteredSigningLoopRelation left right.1 request) := by
  induction attempts generalizing trial leftCache rightState with
  | zero =>
      simp only [Concrete.signBoundedAttempts,
        globalFilteredCausalSignBoundedAttempts, simulateQ_pure,
        StateT.run_pure, WriterT.run_pure]
      apply relTriple_pure_pure
      exact ⟨rfl, fun _ => rfl, hstate⟩
  | succ attempts ih =>
      rw [Concrete.signBoundedAttempts_run_succ_eq attempts trial left.secretKey
        request.leafIndex request.message base leftCache]
      rw [simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_succ]
      apply relTriple_bind
        (relTriple_programmed_globalFilteredCausalSigningAttempt left right
          hrel hleftSupport hrightSupport leftCache rightState hstate request
          (base + BitVec.ofNat randomnessBits trial))
      intro leftAttempt rightAttempt hattempt
      rcases hattempt with ⟨⟨hsome, hequal, hstate'⟩, hnil⟩
      cases hleft : leftAttempt.1 with
      | none =>
          have hright : rightAttempt.1.1 = none := by
            rw [hleft] at hsome
            exact Option.not_isSome_iff_eq_none.mp (by simpa using hsome.symm)
          have htrace : rightAttempt.2 = [] := hnil hleft
          unfold Concrete.signBoundedAttemptsContinuation
          unfold globalFilteredCausalSignTraceContinuation
          rw [hleft, hright, htrace]
          simpa using ih (trial + 1) leftAttempt.2 rightAttempt.1.2 hstate'
      | some signature =>
          obtain ⟨rightSignature, hright⟩ : ∃ rightSignature,
              rightAttempt.1.1 = some rightSignature := by
            rw [hleft] at hsome
            exact Option.isSome_iff_exists.mp (by simpa using hsome.symm)
          unfold Concrete.signBoundedAttemptsContinuation
          unfold globalFilteredCausalSignTraceContinuation
          rw [hleft, hright]
          apply relTriple_pure_pure
          refine ⟨by simp [hright], fun htop => ?_, hstate'⟩
          have := hequal htop
          rw [hleft, hright] at this
          simpa [hright] using this

theorem relTriple_programmed_globalFilteredCausalSigningQuery
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (request : SignRequest) :
    RelTriple
      ((simulateQ romImpl
        (Concrete.scheme.sign
          (Concrete.materializePrecomputation left.cache left.secretKey)
          request.leafIndex request.message)).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        (globalFilteredCausalSigningQuery right.1.1 request
          rightState)).run)
      (GlobalFilteredSigningResultRelation left right.1) := by
  simp only [Concrete.scheme, globalFilteredCausalSigningQuery]
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have htopSigned : left.secretKey.topSigned = right.1.1.secretKey.topSigned :=
    hrel.1.toStable.1.2.2.1
  apply relTriple_of_evalDistEq_left
    (Concrete.evalDist_precomputedCappedSign_materialized_eq_cappedSign
      left.keyResult hleftKey hrel.1.2.1 leftCache hstate.2.2.1
        request.leafIndex request.message)
  rw [Concrete.cappedSign_eq, simulateQ_bind, StateT.run_bind]
  have hsample :
      (simulateQ romImpl (liftM Concrete.signingRandomness)).run leftCache =
        (fun base => (base, leftCache)) <$> Concrete.signingRandomness := by
    change (simulateQ (unifFwdImpl HashSpec +
        (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM Concrete.signingRandomness)).run leftCache = _
    exact roSim.run_liftM (hashSpec := HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      Concrete.signingRandomness leftCache
  rw [hsample, simulateQ_bind, WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, List.nil_append]
  apply relTriple_bind (relTriple_refl Concrete.signingRandomness)
  intro leftBase rightBase hbase
  subst rightBase
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, WriterT.run_bind', bind_assoc]
  apply relTriple_bind (relTriple_programmed_globalFilteredCausalSignBoundedAttempts
    signingAttemptLimit 0 leftBase left right hrel hleftSupport hrightSupport leftCache
      rightState hstate request)
  rintro leftResult ⟨⟨rightSignature, rightResultState⟩, rightTrace⟩ hresult
  obtain ⟨hsome, hequal, hstate'⟩ := hresult
  simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure, Prod.map, map_pure, pure_bind,
    Function.comp_apply, id_eq]
  apply relTriple_pure_pure
  refine ⟨?_, hstate'⟩
  change (if Concrete.topSignedAt left.secretKey request.leafIndex = true then leftResult.1
      else none) =
    (if Concrete.topSignedAt right.1.1.secretKey request.leafIndex = true then rightSignature
      else none)
  have htopAt : Concrete.topSignedAt right.1.1.secretKey request.leafIndex =
      Concrete.topSignedAt left.secretKey request.leafIndex := by
    unfold Concrete.topSignedAt
    rw [htopSigned]
  rw [htopAt]
  split
  · exact hequal (by assumption)
  · rfl

theorem globalChainTableEdgeInput_not_signingComparable
    (parameter : PublicParameter)
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) :
    ¬ GlobalSigningComparableHashInput parameter
      (globalChainTableEdgeInput parameter table edge) := by
  rintro ⟨leafIndex, message, randomness, hencoding⟩
  have hprobe : globalChainInputProbe? parameter
      (Concrete.CacheView.keyChainInput parameter edge.2.1 edge.1 edge.2.2
        (table (edge.1, edge.2.1, chainStepDigit edge.2.2))) =
        some ((edge.1, edge.2.1, chainStepDigit edge.2.2),
          table (edge.1, edge.2.1, chainStepDigit edge.2.2)) :=
    globalChainInputProbe?_keyChainInput parameter edge.2.1 edge.1 edge.2.2
      (table (edge.1, edge.2.1, chainStepDigit edge.2.2))
  unfold globalChainTableEdgeInput at hencoding
  rw [hencoding, globalChainInputProbe?_encodingInput] at hprobe
  simp at hprobe

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalChainHighLocalCoupling.lean
section

@[expose] public section

/-!
# The causal simulation's answer to one hash query

`globalFilteredCausalAttackerHashPlan` sorts an adversary hash query
(`GlobalFilteredCausalHashPlan`): cached; a chain step from a revealed value, answered by revealing
the next one (`reveal`); a chain step or a leaf input over a hidden value, which probes that value
first (`probeThenFresh`); a leaf input over revealed endpoints, redirected to key generation's
answer (`redirect`); or fresh. `globalCausalAttackerHashQueryFromHigh` answers by that plan, the
high halves read from a table. The `relTriple_programmed_globalFilteredHashQuery_*` theorems couple
each case with the real random oracle, the probing ones until the monitor hits
(`relTriple_programmed_globalFilteredChainHashQuery_until_hit` for chain inputs), and
`programmedGlobal_leaf_cache_pair_of_reveals_match` gives the redirect's answer on both sides.
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

inductive GlobalFilteredCausalHashPlan where
  | cached (output : HashOutput)
  | reveal (index : GlobalChainValueIndex)
  | probeThenFresh (index : GlobalChainValueIndex) (target : Digest)
  | redirect (output : HashOutput)
  | fresh

structure GlobalLeafInputData where
  leafIndex : ChainKey
  endpoints : ChainIndex → Digest

noncomputable def globalLeafInputData?
    (parameter : PublicParameter) (input : HashInput) :
    Option GlobalLeafInputData := by
  classical
  exact
  if h : ∃ data : GlobalLeafInputData,
      input = Concrete.CacheView.keyLeafInput parameter data.leafIndex data.endpoints then
    some h.choose
  else none

theorem globalLeafInputData?_eq_some_iff
    (parameter : PublicParameter) (input : HashInput)
    (data : GlobalLeafInputData) :
    globalLeafInputData? parameter input = some data ↔
      input = Concrete.CacheView.keyLeafInput parameter data.leafIndex data.endpoints := by
  constructor
  · intro hdata
    unfold globalLeafInputData? at hdata
    split at hdata
    · rename_i hexists
      have heq : hexists.choose = data := by simpa using hdata
      rw [← heq]
      exact hexists.choose_spec
    · simp at hdata
  · intro hinput
    unfold globalLeafInputData?
    split
    · rename_i hexists
      have hchosen := hexists.choose_spec
      have heq := (Concrete.CacheView.keyLeafInput_eq_iff parameter
        hexists.choose.leafIndex data.leafIndex hexists.choose.endpoints
          data.endpoints).mp (hchosen.symm.trans hinput)
      apply congrArg some
      cases hchosenData : hexists.choose with
      | mk chosenLeafIndex chosenEndpoints =>
          cases hdata : data with
          | mk leafIndex endpoints =>
              simp only [hchosenData, hdata] at heq ⊢
              obtain ⟨rfl, rfl⟩ := heq
              rfl
    · rename_i hnone
      exact (hnone ⟨data, hinput⟩).elim

@[simp]
theorem globalLeafInputData?_leafInput
    (parameter : PublicParameter) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest) :
    globalLeafInputData? parameter
        (Concrete.CacheView.keyLeafInput parameter leafIndex endpoints) =
      some ⟨leafIndex, endpoints⟩ := by
  rw [globalLeafInputData?_eq_some_iff]

noncomputable def globalHiddenLeafProbe?
    (state : GlobalCausalHashState) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest) :
    Option (GlobalChainValueIndex × Digest) :=
  if h : ∃ chain : ChainIndex,
      state.revealed (chain, leafIndex, chainEndpointDigit) = none then
    let chain := h.choose
    some ((chain, leafIndex, chainEndpointDigit), endpoints chain)
  else none

theorem globalHiddenLeafProbe?_eq_some
    (state : GlobalCausalHashState) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (index : GlobalChainValueIndex) (target : Digest) :
    globalHiddenLeafProbe? state leafIndex endpoints = some (index, target) →
      ∃ chain : ChainIndex,
        index = (chain, leafIndex, chainEndpointDigit) ∧
        target = endpoints chain ∧
        state.revealed index = none := by
  intro hprobe
  unfold globalHiddenLeafProbe? at hprobe
  split at hprobe
  · rename_i hexists
    simp only [Option.some.injEq, Prod.mk.injEq] at hprobe
    refine ⟨hexists.choose, hprobe.1.symm, hprobe.2.symm, ?_⟩
    simpa [hprobe.1] using hexists.choose_spec
  · simp at hprobe

theorem globalHiddenLeafProbe?_eq_none_iff
    (state : GlobalCausalHashState) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest) :
    globalHiddenLeafProbe? state leafIndex endpoints = none ↔
      ∀ chain : ChainIndex,
        state.revealed (chain, leafIndex, chainEndpointDigit) ≠ none := by
  unfold globalHiddenLeafProbe?
  split
  · rename_i hexists
    constructor
    · intro himpossible
      simp at himpossible
    · intro hall
      exact (hall hexists.choose hexists.choose_spec).elim
  · rename_i hnone
    constructor
    · intro _ chain hhidden
      exact hnone ⟨chain, hhidden⟩
    · intro _
      rfl

def GlobalLeafRevealsMatch
    (state : GlobalCausalHashState) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest) : Prop :=
  ∀ chain : ChainIndex,
    state.revealed (chain, leafIndex, chainEndpointDigit) = some (endpoints chain)

noncomputable def globalFilteredCausalLeafHashPlan
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) : GlobalFilteredCausalHashPlan := by
  classical
  exact
  match globalLeafInputData? secretKey.parameter input with
  | none => .fresh
  | some data =>
      match globalHiddenLeafProbe? state data.leafIndex data.endpoints with
      | some (index, target) => .probeThenFresh index target
      | none =>
          if GlobalLeafRevealsMatch state data.leafIndex data.endpoints then
            match state.keygenCache
                (keygenKeyLeafTargetInput secretKey state.keygenCache input) with
            | some output => .redirect output
            | none => .fresh
          else .fresh

noncomputable def globalFilteredCausalUncachedAttackerHashPlan
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    Option (GlobalChainValueIndex × Digest) → GlobalFilteredCausalHashPlan
  | some (index, target) =>
      match state.revealed index with
      | some value =>
          if value = target then
            if hnext : index.2.2.val + 1 < chainLength then
              .reveal (index.1, index.2.1,
                ⟨index.2.2.val + 1, hnext⟩)
            else .fresh
          else .fresh
      | none =>
          if _hnext : index.2.2.val + 1 < chainLength then
            .probeThenFresh index target
          else .fresh
  | none => globalFilteredCausalLeafHashPlan secretKey input state

noncomputable def globalFilteredCausalAttackerHashPlan
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) : GlobalFilteredCausalHashPlan :=
  match state.cache input with
  | some output => .cached output
  | none => globalFilteredCausalUncachedAttackerHashPlan secretKey input state
      (globalChainInputProbe? secretKey.parameter input)

theorem globalFilteredCausalUncachedAttackerHashPlan_eq_reveal
    (secretKey : SecretKey) (_input : HashInput)
    (state : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (target : Digest)
    (hvalue : state.revealed index = some target)
    (hnext : index.2.2.val + 1 < chainLength) :
    globalFilteredCausalUncachedAttackerHashPlan secretKey _input state
        (some (index, target)) =
      .reveal (index.1, index.2.1, ⟨index.2.2.val + 1, hnext⟩) := by
  simp [globalFilteredCausalUncachedAttackerHashPlan, hvalue, hnext]

theorem globalFilteredCausalUncachedAttackerHashPlan_eq_probeThenFresh
    (secretKey : SecretKey) (_input : HashInput)
    (state : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (target : Digest)
    (hhidden : state.revealed index = none)
    (hnext : index.2.2.val + 1 < chainLength) :
    globalFilteredCausalUncachedAttackerHashPlan secretKey _input state
        (some (index, target)) =
      .probeThenFresh index target := by
  simp [globalFilteredCausalUncachedAttackerHashPlan, hhidden, hnext]

theorem globalFilteredCausalAttackerHashPlan_eq_probeThenFresh
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (target : Digest)
    (hcache : state.cache input = none)
    (hprobe : globalChainInputProbe? secretKey.parameter input =
      some (index, target))
    (hhidden : state.revealed index = none)
    (hnext : index.2.2.val + 1 < chainLength) :
    globalFilteredCausalAttackerHashPlan secretKey input state =
      .probeThenFresh index target := by
  rw [globalFilteredCausalAttackerHashPlan, hcache, hprobe]
  exact globalFilteredCausalUncachedAttackerHashPlan_eq_probeThenFresh
    secretKey input state index target hhidden hnext

@[simp]
theorem globalChainInputProbe?_globalChainTableEdgeInput
    (parameter : PublicParameter)
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) :
    globalChainInputProbe? parameter
        (globalChainTableEdgeInput parameter table edge) =
      some ((edge.1, edge.2.1, chainStepDigit edge.2.2),
        table (edge.1, edge.2.1, chainStepDigit edge.2.2)) :=
  globalChainInputProbe?_keyChainInput parameter edge.2.1 edge.1 edge.2.2
    (table (edge.1, edge.2.1, chainStepDigit edge.2.2))

theorem globalFilteredCausalAttackerHashPlan_eq_reveal_globalEdge
    (secretKey : SecretKey)
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) (state : GlobalCausalHashState)
    (hcache : state.cache
      (globalChainTableEdgeInput secretKey.parameter table edge) = none)
    (hrevealed : state.revealed
      (edge.1, edge.2.1, chainStepDigit edge.2.2) =
        some (table (edge.1, edge.2.1, chainStepDigit edge.2.2))) :
    globalFilteredCausalAttackerHashPlan secretKey
        (globalChainTableEdgeInput secretKey.parameter table edge) state =
      .reveal (edge.1, edge.2.1, chainStepNextDigit edge.2.2) := by
  rw [globalFilteredCausalAttackerHashPlan, hcache]
  rw [globalChainInputProbe?_globalChainTableEdgeInput]
  have hnext :
      (⟨(chainStepDigit edge.2.2).val + 1,
        (chainStepNextDigit edge.2.2).isLt⟩ : Digit) =
        chainStepNextDigit edge.2.2 := by
    apply Fin.ext
    rfl
  rw [← hnext]
  exact globalFilteredCausalUncachedAttackerHashPlan_eq_reveal
    secretKey
    (globalChainTableEdgeInput secretKey.parameter table edge) state
    (edge.1, edge.2.1, chainStepDigit edge.2.2)
    (table (edge.1, edge.2.1, chainStepDigit edge.2.2)) hrevealed
    (chainStepNextDigit edge.2.2).isLt

noncomputable def globalFilteredCausalRedirectResultState
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (output : HashOutput) :
    GlobalCausalHashState :=
  let recorded := globalCausalRecordedState secretKey input state
  { recorded with cache := recorded.cache.cacheQuery input output }

@[simp]
theorem globalFilteredCausalRedirectResultState_revealed
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (output : HashOutput) :
    (globalFilteredCausalRedirectResultState secretKey input state
      output).revealed = state.revealed := by
  simp [globalFilteredCausalRedirectResultState,
    globalCausalRecordedState_revealed]

noncomputable def globalCausalAttackerHashQueryFromHigh
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput) :
    StateT GlobalCausalHashState
      (OracleComp (RevealProbeOracleSimulation.World GlobalChainValueIndex))
      HashOutput := fun state =>
  let recorded := globalCausalRecordedState secretKey input state
  match globalFilteredCausalAttackerHashPlan secretKey input state with
  | .cached output => pure (output, recorded)
  | .redirect output =>
      pure (output,
        globalFilteredCausalRedirectResultState secretKey input state output)
  | .probeThenFresh index target => do
      let _ ← RevealProbeOracleSimulation.probeQuery index target
      (globalCausalHashQuery input).run recorded
  | .fresh => (globalCausalHashQuery input).run recorded
  | .reveal index =>
      globalCausalRevealHashQueryFromHigh high secretKey input state index

theorem globalCausalAttackerHashQueryFromHigh_run
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    (globalCausalAttackerHashQueryFromHigh high secretKey input).run state =
      (let recorded := globalCausalRecordedState secretKey input state
       match globalFilteredCausalAttackerHashPlan secretKey input state with
       | .cached output => pure (output, recorded)
       | .redirect output =>
           pure (output,
             globalFilteredCausalRedirectResultState secretKey input state
               output)
       | .probeThenFresh index target => do
           let _ ← RevealProbeOracleSimulation.probeQuery index target
           (globalCausalHashQuery input).run recorded
       | .fresh => (globalCausalHashQuery input).run recorded
       | .reveal index =>
           globalCausalRevealHashQueryFromHigh high secretKey input state
             index) := rfl

theorem globalCausalRevealHashQueryFromHigh_isProbeQueryBoundP
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex) :
    (globalCausalRevealHashQueryFromHigh high secretKey input state index)
      |>.IsQueryBoundP RevealProbeOracleSimulation.IsProbeQuery 0 := by
  unfold globalCausalRevealHashQueryFromHigh
  apply OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
    (RevealProbeOracleSimulation.revealQuery_isProbeQueryBoundP index 0)
  intro value _hvalue
  exact OracleComp.isQueryBoundP_pure
    (p := RevealProbeOracleSimulation.IsProbeQuery) _ 0

theorem globalCausalAttackerHashQueryFromHigh_isProbeQueryBoundP
    (high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) :
    (globalCausalAttackerHashQueryFromHigh high secretKey input).run state
      |>.IsQueryBoundP RevealProbeOracleSimulation.IsProbeQuery 1 := by
  rw [globalCausalAttackerHashQueryFromHigh_run]
  generalize hplan :
    globalFilteredCausalAttackerHashPlan secretKey input state = plan
  cases plan with
  | cached output => simp
  | redirect output => simp
  | fresh =>
      exact (globalCausalHashQuery_run_isProbeQueryBoundP input
        (globalCausalRecordedState secretKey input state)).mono (by omega)
  | reveal index =>
      exact (globalCausalRevealHashQueryFromHigh_isProbeQueryBoundP high
        secretKey input state index).mono (by omega)
  | probeThenFresh index target =>
      apply OracleComp.isQueryBoundP_bind (n := 1) (m := 0)
        (RevealProbeOracleSimulation.probeQuery_isProbeQueryBoundP index target)
      intro _ _
      exact globalCausalHashQuery_run_isProbeQueryBoundP input
        (globalCausalRecordedState secretKey input state)

theorem relTriple_programmed_globalFilteredHashQuery_cached
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (input : HashInput) (output : HashOutput)
    (hright : rightState.cache input = some output) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashResultRelation left right.1) := by
  have hleft : leftCache input = some output :=
    hstate.2.1.right_le_left hright
  have hplan : globalFilteredCausalAttackerHashPlan right.1.1.secretKey input
      rightState = .cached output := by
    simp [globalFilteredCausalAttackerHashPlan, hright]
  rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
    globalCausalAttackerHashQueryFromHigh_run, hplan, simulateQ_pure,
    WriterT.run_pure]
  apply relTriple_pure_pure
  exact ⟨rfl, hstate.recordedState right.1.1.secretKey input⟩

theorem relTriple_programmed_globalFilteredHashQuery_fresh
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (input : HashInput)
    (hbaseNone : left.cache input = none)
    (hplan : globalFilteredCausalAttackerHashPlan right.1.1.secretKey input
      rightState = .fresh) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashResultRelation left right.1) := by
  have hcurrent : leftCache input = rightState.cache input := by
    rcases hstate.2.1 input with hagree | ⟨hleft, hright⟩
    · exact hagree
    · rw [hleft, hbaseNone, hright]
  have hcouple := relTriple_randomOracle_run_of_current_eq_filtered
    (GlobalSigningComparableHashInput left.secretKey.parameter) left.cache
      leftCache rightState.cache input hcurrent hstate.1 hstate.2.1
  let recorded :=
    globalCausalRecordedState right.1.1.secretKey input rightState
  let wrap := fun result : HashOutput × QueryCache HashSpec =>
    ((result.1, recorded.setCache result.2),
      ([] : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))
  have hprepared : RelTriple ((randomOracle input).run leftCache)
      ((randomOracle input).run rightState.cache)
      (fun leftResult rightResult =>
        GlobalFilteredHashResultRelation left right.1 leftResult
          (wrap rightResult)) := by
    apply relTriple_post_mono hcouple
    intro leftResult rightResult hresult
    refine ⟨hresult.1, ?_⟩
    exact hstate.recordedStateSetCache right.1.1.secretKey input
      leftResult.2 rightResult.2 hresult.2.1 hresult.2.2.2.2
        hresult.2.2.1
  have hmapped := relTriple_map
    (R := GlobalFilteredHashResultRelation left right.1)
    (f := id) (g := wrap) hprepared
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
    simulate_eagerTrace_globalCausalHashQuery]
  simpa [wrap, recorded, GlobalCausalHashState.setCache] using hmapped

theorem relTriple_programmed_globalFilteredHashQuery_redirect
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (input : HashInput) (output : HashOutput)
    (hbase : left.cache input = some output)
    (hinput : ¬ GlobalSigningComparableHashInput left.secretKey.parameter input)
    (hplan : globalFilteredCausalAttackerHashPlan right.1.1.secretKey input
      rightState = .redirect output) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashResultRelation left right.1) := by
  have hleft : leftCache input = some output := hstate.2.2.1 hbase
  have hagrees : HashCachesAgreeOn
      (GlobalSigningComparableHashInput left.secretKey.parameter) leftCache
      ((globalCausalRecordedState right.1.1.secretKey input rightState).cache
        |>.cacheQuery input output) := by
    intro candidate hcandidate
    have hne : candidate ≠ input := by
      intro heq
      subst candidate
      exact hinput hcandidate
    rw [QueryCache.cacheQuery_of_ne _ _ hne,
      globalCausalRecordedState_cache]
    exact hstate.1 candidate hcandidate
  have hfiltered : FilteredCacheExtensionRelation left.cache leftCache
      ((globalCausalRecordedState right.1.1.secretKey input rightState).cache
        |>.cacheQuery input output) := by
    intro candidate
    by_cases heq : candidate = input
    · subst candidate
      left
      simp [hleft]
    · rw [QueryCache.cacheQuery_of_ne _ _ heq,
        globalCausalRecordedState_cache]
      exact hstate.2.1 candidate
  have hnext := hstate.recordedStateSetCache right.1.1.secretKey input
    leftCache
    ((globalCausalRecordedState right.1.1.secretKey input rightState).cache
      |>.cacheQuery input output)
    hagrees hfiltered le_rfl
  rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
    globalCausalAttackerHashQueryFromHigh_run, hplan, simulateQ_pure,
    WriterT.run_pure]
  exact relTriple_pure_pure ⟨rfl, hnext⟩

theorem relTriple_programmed_globalFilteredHashQuery_revealEdge
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (edge : GlobalChainEdgeIndex)
    (hrightCache : rightState.cache
      (globalChainTableEdgeInput left.secretKey.parameter left.table edge) =
        none)
    (hrevealed : rightState.revealed
      (edge.1, edge.2.1, chainStepDigit edge.2.2) =
        some (right.1.2
          (edge.1, edge.2.1, chainStepDigit edge.2.2))) :
    RelTriple
      ((randomOracle
        (globalChainTableEdgeInput left.secretKey.parameter left.table edge)).run
          leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            (globalChainTableEdgeInput left.secretKey.parameter left.table
              edge)).run rightState)).run)
      (GlobalFilteredHashResultRelation left right.1) := by
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have hrightKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    right.1.1 hrightSupport
  have hparameter : left.secretKey.parameter =
      right.1.1.secretKey.parameter := by
    calc
      left.secretKey.parameter = left.publicKey.parameter :=
        (keygen_parameter_eq left.keyResult hleftKey).symm
      _ = right.1.1.publicKey.parameter :=
        congrArg PublicKey.parameter hrel.1.toStable.1.2.1
      _ = right.1.1.secretKey.parameter :=
        keygen_parameter_eq right.1.1.keyResult hrightKey
  have htable : left.table = right.1.2 := hrel.1.toStable.1.1
  have hedgeInput :
      globalChainTableEdgeInput left.secretKey.parameter left.table edge =
        globalChainTableEdgeInput right.1.1.secretKey.parameter right.1.2
          edge := by
    rw [hparameter, htable]
  have hrightCanonical : rightState.cache
      (globalChainTableEdgeInput right.1.1.secretKey.parameter right.1.2
        edge) = none := by
    rw [← hedgeInput]
    exact hrightCache
  have hplanCanonical := globalFilteredCausalAttackerHashPlan_eq_reveal_globalEdge
    right.1.1.secretKey right.1.2 edge rightState hrightCanonical hrevealed
  have hplan : globalFilteredCausalAttackerHashPlan right.1.1.secretKey
      (globalChainTableEdgeInput left.secretKey.parameter left.table edge)
        rightState =
      .reveal (edge.1, edge.2.1, chainStepNextDigit edge.2.2) := by
    rw [hedgeInput]
    exact hplanCanonical
  obtain ⟨output, hbase, htruncate⟩ := hrel.2.2 edge
  have hleft : leftCache
      (globalChainTableEdgeInput left.secretKey.parameter left.table edge) =
        some output := hstate.2.2.1 hbase
  rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
    globalCausalAttackerHashQueryFromHigh_run, hplan,
    simulate_eagerTrace_globalCausalRevealHashQueryFromHigh]
  apply relTriple_pure_pure
  have hconstructed :
      Rom.hashOutputEquivDigestPair.symm
          (globalChainValueHighTableOfEdges right.2
            (edge.1, edge.2.1, chainStepNextDigit edge.2.2),
            right.1.2
              (edge.1, edge.2.1, chainStepNextDigit edge.2.2)) =
        output := by
    calc
      _ = globalChainEdgeOutputFromHigh right.2 right.1.2 edge :=
        globalChainEdgeOutputFromHigh_eq_revealOutput right.2 right.1.2 edge
      _ = globalChainEdgeOutputFromHigh
          (globalChainEdgeHighTableOfCache left.cache
            left.secretKey.parameter left.table) left.table edge := by
        rw [hrel.2.1, htable]
      _ = output := globalChainEdgeOutputFromHigh_eq_cached left.cache
        left.secretKey.parameter left.table edge output hbase htruncate
  refine ⟨hconstructed.symm, ?_⟩
  rw [hconstructed]
  apply hstate.revealResultState right.1.1.secretKey
    (globalChainTableEdgeInput left.secretKey.parameter left.table edge)
    (edge.1, edge.2.1, chainStepNextDigit edge.2.2)
    (right.1.2 (edge.1, edge.2.1, chainStepNextDigit edge.2.2)) output
  · exact globalChainTableEdgeInput_not_signingComparable
      left.secretKey.parameter left.table edge
  · exact hleft
  · rfl

def GlobalFilteredHashUntilHitRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (leftResult : HashOutput × QueryCache HashSpec)
    (rightResult : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  GlobalFilteredHashResultRelation left right leftResult rightResult ∨
    RevealProbeOracleSimulation.runObserved right.2 monitor rightResult.2 = true

theorem simulate_eagerTrace_globalProbeQuery
    (table : GlobalChainValueIndex → Digest)
    (index : GlobalChainValueIndex) (target : Digest) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
      (RevealProbeOracleSimulation.probeQuery index target)).run =
        pure ((), [RevealProbeOracleSimulation.ObservedAction.probe
          index target]) := by
  simp [RevealProbeOracleSimulation.probeQuery,
    RevealProbeOracleSimulation.eagerTraceImpl,
    RevealProbeOracleSimulation.eagerImpl,
    RevealProbeOracleSimulation.traceFragment,
    WriterT.run_tell]

theorem globalRunObserved_probe_hit_hidden
    (table : GlobalChainValueIndex → Digest)
    (state : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (index : GlobalChainValueIndex) (target : Digest)
    (suffix : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hhidden : state.revealed index = none)
    (hhit : table index = target) :
    RevealProbeOracleSimulation.runObserved table state
      (RevealProbeOracleSimulation.ObservedAction.probe index target :: suffix) =
        true := by
  rw [RevealProbeOracleSimulation.runObserved, hhidden]
  apply RevealProbeOracleSimulation.runObserved_eq_true_of_initial_tableHit
  rw [RevealProbeOracleSimulation.tableHits, decide_eq_true_eq]
  refine ⟨index, ?_⟩
  simp [AdaptiveRevealMonitor.State.addPending, hhit]

theorem simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (target : Digest)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .probeThenFresh index target) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
      ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
        state)).run =
      (fun result : HashOutput × QueryCache HashSpec =>
        ((result.1,
          (globalCausalRecordedState secretKey input state).setCache result.2),
          [RevealProbeOracleSimulation.ObservedAction.probe index target])) <$>
        ((randomOracle input).run state.cache) := by
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan, simulateQ_bind,
    WriterT.run_bind', simulate_eagerTrace_globalProbeQuery]
  simp only [map_eq_bind_pure_comp]
  rw [simulate_eagerTrace_globalCausalHashQuery]
  rw [map_eq_bind_pure_comp]
  simp [Function.comp_def]

theorem relTriple_programmed_globalFilteredHashQuery_probeThenFresh_of_baseNone
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (input : HashInput) (index : GlobalChainValueIndex) (target : Digest)
    (hbaseNone : left.cache input = none)
    (hplan : globalFilteredCausalAttackerHashPlan right.1.1.secretKey input
      rightState = .probeThenFresh index target) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashResultRelation left right.1) := by
  have hcurrent : leftCache input = rightState.cache input := by
    rcases hstate.2.1 input with hagree | ⟨hleft, hright⟩
    · exact hagree
    · rw [hleft, hbaseNone, hright]
  have hcouple := relTriple_randomOracle_run_of_current_eq_filtered
    (GlobalSigningComparableHashInput left.secretKey.parameter) left.cache
      leftCache rightState.cache input hcurrent hstate.1 hstate.2.1
  let recorded :=
    globalCausalRecordedState right.1.1.secretKey input rightState
  let trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
    [RevealProbeOracleSimulation.ObservedAction.probe index target]
  let wrap := fun result : HashOutput × QueryCache HashSpec =>
    ((result.1, recorded.setCache result.2), trace)
  have hprepared : RelTriple ((randomOracle input).run leftCache)
      ((randomOracle input).run rightState.cache)
      (fun leftResult rightResult =>
        GlobalFilteredHashResultRelation left right.1 leftResult
          (wrap rightResult)) := by
    apply relTriple_post_mono hcouple
    intro leftResult rightResult hresult
    refine ⟨hresult.1, ?_⟩
    exact hstate.recordedStateSetCache right.1.1.secretKey input
      leftResult.2 rightResult.2 hresult.2.1 hresult.2.2.2.2
        hresult.2.2.1
  have hmapped := relTriple_map
    (R := GlobalFilteredHashResultRelation left right.1)
    (f := id) (g := wrap) hprepared
  rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
    right.1.2 (globalChainValueHighTableOfEdges right.2)
      right.1.1.secretKey input rightState index target hplan]
  simpa [wrap, trace, recorded, GlobalCausalHashState.setCache] using hmapped

theorem relTriple_programmed_globalFilteredHashQuery_probeThenFresh_until_hit
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (hmonitor : monitor.revealed = rightState.revealed)
    (input : HashInput) (index : GlobalChainValueIndex) (target : Digest)
    (hhidden : rightState.revealed index = none)
    (hplan : globalFilteredCausalAttackerHashPlan right.1.1.secretKey input
      rightState = .probeThenFresh index target)
    (hbaseNone : right.1.2 index ≠ target → left.cache input = none) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashUntilHitRelation left right.1 monitor) := by
  by_cases hhit : right.1.2 index = target
  · have hmonitorHidden : monitor.revealed index = none := by
      rw [hmonitor, hhidden]
    have hright : ∀ result ∈ support
        ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          ((globalCausalAttackerHashQueryFromHigh
            (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
              input).run rightState)).run),
        RevealProbeOracleSimulation.runObserved right.1.2 monitor result.2 =
          true := by
      intro result hresult
      rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
        right.1.2 (globalChainValueHighTableOfEdges right.2)
          right.1.1.secretKey input rightState index target hplan,
        support_map] at hresult
      obtain ⟨raw, _hraw, rfl⟩ := hresult
      exact globalRunObserved_probe_hit_hidden
        right.1.2 monitor index target [] hmonitorHidden hhit
    have hproduct := relTriple_prod
      (oa := (randomOracle input).run leftCache)
      (ob := (simulateQ
        (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (P := fun _ => True)
      (Q := fun result => RevealProbeOracleSimulation.runObserved
        right.1.2 monitor result.2 = true)
      (fun _ _ => True.intro) hright
    apply relTriple_post_mono hproduct
    intro _leftResult _rightResult hresult
    exact Or.inr hresult.2
  · apply relTriple_post_mono
      (relTriple_programmed_globalFilteredHashQuery_probeThenFresh_of_baseNone
        left right leftCache rightState hstate input index target
          (hbaseNone hhit) hplan)
    intro _leftResult _rightResult hresult
    exact Or.inl hresult

theorem globalChainInputProbe?_eq_some_iff
    (parameter : PublicParameter) (input : HashInput)
    (index : GlobalChainValueIndex) (target : Digest) :
    globalChainInputProbe? parameter input = some (index, target) ↔
      ∃ step : ChainStep,
        input = Concrete.CacheView.keyChainInput parameter index.2.1 index.1
          step target ∧ index.2.2 = chainStepDigit step := by
  constructor
  · intro hprobe
    unfold globalChainInputProbe? at hprobe
    split at hprobe
    · rename_i hexists
      let data := hexists.choose
      have hdata := hexists.choose_spec
      simp only [Option.some.injEq, Prod.mk.injEq] at hprobe
      obtain ⟨hindex, htarget⟩ := hprobe
      refine ⟨data.2.2.1, ?_, ?_⟩
      · rw [hdata]
        rw [← congrArg (fun value : GlobalChainValueIndex => value.2.1) hindex,
          ← congrArg (fun value : GlobalChainValueIndex => value.1) hindex,
          ← htarget]
      · exact (congrArg (fun value : GlobalChainValueIndex => value.2.2)
          hindex).symm
    · simp at hprobe
  · rintro ⟨step, rfl, hindex⟩
    rw [globalChainInputProbe?_keyChainInput]
    rw [← hindex]

theorem programmedGlobal_left_chainValue_eq_table
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (index : GlobalChainValueIndex) :
    Wots.walk
        (Concrete.CacheView.keyChainStep left.cache left.secretKey.parameter
          index.2.1 index.1)
        0 index.2.2.val (left.secretKey.keyChainStart index.2.1 index.1) =
      right.1.2 index := by
  change globalKeygenChainValueTable left.cache left.secretKey index =
    right.1.2 index
  rw [trajectoryProgrammedGlobalChainKeygen_support_table left hleftSupport]
  exact congrFun hrel.1.toStable.1.1 index

theorem programmedGlobal_left_cache_chainInput_eq_none_of_probe_miss
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (input : HashInput) (index : GlobalChainValueIndex) (target : Digest)
    (hprobe : globalChainInputProbe? left.secretKey.parameter input =
      some (index, target))
    (hmiss : right.1.2 index ≠ target) :
    left.cache input = none := by
  obtain ⟨step, hinput, hindex⟩ :=
    (globalChainInputProbe?_eq_some_iff left.secretKey.parameter input index
      target).mp hprobe
  rw [hinput]
  apply Concrete.keygen_cache_chainInput_eq_none_of_ne left.keyResult
    (trajectoryProgrammedGlobalChainKeygen_support_keyResult left hleftSupport)
  intro heq
  apply hmiss
  rw [← programmedGlobal_left_chainValue_eq_table left right hrel
    hleftSupport index]
  rw [hindex]
  simpa [ProgrammedGlobalChainKeygenView.keyResult, chainStepDigit] using
    heq.symm

theorem relTriple_programmed_globalFilteredChainHashQuery_until_hit
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (hmonitor : monitor.revealed = rightState.revealed)
    (input : HashInput) (index : GlobalChainValueIndex) (target : Digest)
    (hprobe : globalChainInputProbe? left.secretKey.parameter input =
      some (index, target)) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashUntilHitRelation left right.1 monitor) := by
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have hrightKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    right.1.1 hrightSupport
  have hparameter : left.secretKey.parameter =
      right.1.1.secretKey.parameter := by
    calc
      left.secretKey.parameter = left.publicKey.parameter :=
        (keygen_parameter_eq left.keyResult hleftKey).symm
      _ = right.1.1.publicKey.parameter :=
        congrArg PublicKey.parameter hrel.1.toStable.1.2.1
      _ = right.1.1.secretKey.parameter :=
        keygen_parameter_eq right.1.1.keyResult hrightKey
  have hprobeRight : globalChainInputProbe?
      right.1.1.secretKey.parameter input = some (index, target) := by
    rw [← hparameter]
    exact hprobe
  cases hcache : rightState.cache input with
  | some output =>
      apply relTriple_post_mono
        (relTriple_programmed_globalFilteredHashQuery_cached left right
          leftCache rightState hstate input output hcache)
      intro _leftResult _rightResult hresult
      exact Or.inl hresult
  | none =>
      obtain ⟨step, hinput, hindex⟩ :=
        (globalChainInputProbe?_eq_some_iff left.secretKey.parameter input
          index target).mp hprobe
      have hnext : index.2.2.val + 1 < chainLength := by
        rw [hindex]
        exact (chainStepNextDigit step).isLt
      cases hhidden : rightState.revealed index with
      | none =>
          have hplan := globalFilteredCausalAttackerHashPlan_eq_probeThenFresh
            right.1.1.secretKey input rightState index target hcache hprobeRight
              hhidden hnext
          exact
            relTriple_programmed_globalFilteredHashQuery_probeThenFresh_until_hit
              left right leftCache rightState hstate monitor hmonitor input index
                target hhidden hplan
                  (programmedGlobal_left_cache_chainInput_eq_none_of_probe_miss
                    left right hrel hleftSupport input index target hprobe)
      | some value =>
          by_cases hvalue : value = target
          · subst value
            have hhit : right.1.2 index = target :=
              hstate.2.2.2.2 index target hhidden
            have htable : left.table = right.1.2 := hrel.1.toStable.1.1
            have htarget : left.table index = target :=
              (congrFun htable index).trans hhit
            have hedgeInput : input = globalChainTableEdgeInput
                left.secretKey.parameter left.table
                  (index.1, index.2.1, step) := by
              unfold globalChainTableEdgeInput
              rw [hinput]
              rw [← hindex, htarget]
            rw [hedgeInput] at hcache ⊢
            apply relTriple_post_mono
              (relTriple_programmed_globalFilteredHashQuery_revealEdge left
                right hrel hleftSupport hrightSupport leftCache rightState
                  hstate (index.1, index.2.1, step) hcache ?_)
            · intro _leftResult _rightResult hresult
              exact Or.inl hresult
            · rw [← hindex, hhit]
              exact hhidden
          · have hmiss : right.1.2 index ≠ target := by
              intro hhit
              exact hvalue ((hstate.2.2.2.2 index value hhidden).symm.trans
                hhit)
            have hbaseNone :=
              programmedGlobal_left_cache_chainInput_eq_none_of_probe_miss
                left right hrel hleftSupport input index target hprobe hmiss
            have hplan : globalFilteredCausalAttackerHashPlan
                right.1.1.secretKey input rightState = .fresh := by
              rw [globalFilteredCausalAttackerHashPlan, hcache, hprobeRight]
              simp [globalFilteredCausalUncachedAttackerHashPlan, hhidden,
                hvalue]
            apply relTriple_post_mono
              (relTriple_programmed_globalFilteredHashQuery_fresh left right
                leftCache rightState hstate input hbaseNone hplan)
            intro _leftResult _rightResult hresult
            exact Or.inl hresult

theorem globalLeafInput_not_signingComparable
    (parameter : PublicParameter) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest) :
    ¬ GlobalSigningComparableHashInput parameter
      (Concrete.CacheView.keyLeafInput parameter leafIndex endpoints) := by
  rintro ⟨encodingLeafIndex, message, randomness, hencoding⟩
  have hdomain := domain_eq_of_tweakableHashInput_eq parameter hencoding
  cases leafIndex <;> simp [ChainKey.leafDomain] at hdomain

theorem programmedGlobal_left_endpoint_eq_table
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (leafIndex : ChainKey) (chain : ChainIndex) :
    Concrete.CacheReplay.keyOneTimePublicKey left.cache
        left.secretKey.parameter left.secretKey.keyChainStart leafIndex chain =
      right.1.2 (chain, leafIndex, chainEndpointDigit) :=
  programmedGlobal_left_chainValue_eq_table left right hrel hleftSupport
    (chain, leafIndex, chainEndpointDigit)

theorem programmedGlobal_left_leaf_cache_none_of_endpoint_miss
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (leafIndex : ChainKey) (endpoints : ChainIndex → Digest)
    (chain : ChainIndex)
    (hmiss : right.1.2 (chain, leafIndex, chainEndpointDigit) ≠ endpoints chain) :
    left.cache (Concrete.CacheView.keyLeafInput left.secretKey.parameter leafIndex
      endpoints) = none := by
  apply Concrete.keygen_cache_keyLeafInput_eq_none_of_ne left.keyResult
    (trajectoryProgrammedGlobalChainKeygen_support_keyResult left hleftSupport)
      leafIndex endpoints
  intro heq
  apply hmiss
  rw [← programmedGlobal_left_endpoint_eq_table left right hrel hleftSupport
    leafIndex chain]
  exact congrFun heq.symm chain

theorem globalLeafRevealsMatch_endpoints_eq_leftReplay
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (state : GlobalCausalHashState) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (hreveals : GlobalSigningRevealsAgree right.1.2 state)
    (hmatch : GlobalLeafRevealsMatch state leafIndex endpoints) :
    endpoints = Concrete.CacheReplay.keyOneTimePublicKey left.cache
      left.secretKey.parameter left.secretKey.keyChainStart leafIndex := by
  funext chain
  have htable : right.1.2 (chain, leafIndex, chainEndpointDigit) =
      endpoints chain :=
    hreveals (chain, leafIndex, chainEndpointDigit) (endpoints chain)
      (hmatch chain)
  rw [← htable]
  exact (programmedGlobal_left_endpoint_eq_table left right hrel hleftSupport
    leafIndex chain).symm

theorem programmedGlobal_secretKey_parameter_eq
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen) :
    right.1.1.secretKey.parameter = left.secretKey.parameter := by
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have hrightKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    right.1.1 hrightSupport
  calc
    right.1.1.secretKey.parameter = right.1.1.publicKey.parameter :=
      (keygen_parameter_eq right.1.1.keyResult hrightKey).symm
    _ = left.publicKey.parameter :=
      congrArg PublicKey.parameter hrel.1.toStable.1.2.1.symm
    _ = left.secretKey.parameter := keygen_parameter_eq left.keyResult hleftKey

theorem leafBaseCachePair_of_treeCorrespondence
    (parameter : PublicParameter)
    (leftSecret : ChainKey → ChainIndex → Digest)
    (rightSecret : SecretKey)
    (leftCache rightCache : QueryCache HashSpec)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (htree : GlobalTreeCacheCorrespondence parameter leftEndpoints
      rightEndpoints leftCache rightCache)
    (hleftReplay : ReplayEndpointsMatch parameter leftSecret leftEndpoints
      leftCache)
    (hrightReplay : ReplayEndpointsMatch parameter rightSecret.keyChainStart
      rightEndpoints rightCache)
    (hparameter : rightSecret.parameter = parameter)
    (input : HashInput) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (hinput : input = Concrete.CacheView.keyLeafInput rightSecret.parameter leafIndex
      endpoints)
    (hendpoints : endpoints = Concrete.CacheReplay.keyOneTimePublicKey leftCache
      parameter leftSecret leafIndex)
    (hcached : ∃ output : HashOutput, leftCache
      (Concrete.CacheView.keyLeafInput parameter leafIndex
        (Concrete.CacheReplay.keyOneTimePublicKey leftCache parameter leftSecret
          leafIndex)) = some output) :
    ∃ output : HashOutput,
      leftCache input = some output ∧
      rightCache (keygenKeyLeafTargetInput rightSecret rightCache input) =
        some output := by
  have hreplay := GlobalTreeCacheCorrespondence.replayLeaves parameter leftSecret
    rightSecret.keyChainStart leftCache rightCache leftEndpoints rightEndpoints
      htree hleftReplay hrightReplay
  obtain ⟨output, hleftHonest⟩ := hcached
  have hleftInput : input = Concrete.CacheView.keyLeafInput parameter leafIndex
      (Concrete.CacheReplay.keyOneTimePublicKey leftCache parameter leftSecret
        leafIndex) := by
    calc
      input = Concrete.CacheView.keyLeafInput rightSecret.parameter leafIndex
          endpoints := hinput
      _ = Concrete.CacheView.keyLeafInput parameter leafIndex endpoints :=
        congrArg (fun p => Concrete.CacheView.keyLeafInput p leafIndex endpoints)
          hparameter
      _ = Concrete.CacheView.keyLeafInput parameter leafIndex
          (Concrete.CacheReplay.keyOneTimePublicKey leftCache parameter leftSecret
            leafIndex) :=
        congrArg (Concrete.CacheView.keyLeafInput parameter leafIndex) hendpoints
  have htarget : keygenKeyLeafTargetInput rightSecret rightCache input =
      Concrete.CacheView.keyLeafInput parameter leafIndex
        (Concrete.CacheReplay.keyOneTimePublicKey rightCache parameter
          rightSecret.keyChainStart leafIndex) := by
    calc
      keygenKeyLeafTargetInput rightSecret rightCache input =
          keygenKeyLeafTargetInput rightSecret rightCache
            (Concrete.CacheView.keyLeafInput rightSecret.parameter leafIndex
              endpoints) :=
        congrArg (keygenKeyLeafTargetInput rightSecret rightCache) hinput
      _ = Concrete.CacheView.keyLeafInput rightSecret.parameter leafIndex
          (Concrete.CacheReplay.keyOneTimePublicKey rightCache
            rightSecret.parameter rightSecret.keyChainStart leafIndex) :=
        keygenKeyLeafTargetInput_keyLeafInput rightSecret rightCache leafIndex endpoints
      _ = Concrete.CacheView.keyLeafInput parameter leafIndex
          (Concrete.CacheReplay.keyOneTimePublicKey rightCache parameter
            rightSecret.keyChainStart leafIndex) :=
        congrArg (fun p => Concrete.CacheView.keyLeafInput p leafIndex
          (Concrete.CacheReplay.keyOneTimePublicKey rightCache p
            rightSecret.keyChainStart leafIndex)) hparameter
  have hcorrespond : hashCacheLookup leftCache
      (Concrete.CacheView.keyLeafInput parameter leafIndex
        (Concrete.CacheReplay.keyOneTimePublicKey leftCache parameter leftSecret
          leafIndex)) = hashCacheLookup rightCache
      (Concrete.CacheView.keyLeafInput parameter leafIndex
        (Concrete.CacheReplay.keyOneTimePublicKey rightCache parameter
          rightSecret.keyChainStart leafIndex)) :=
    hreplay leafIndex
  refine ⟨output, ?_, ?_⟩
  · show hashCacheLookup leftCache input = some output
    rw [hleftInput]
    exact hleftHonest
  · show hashCacheLookup rightCache
      (keygenKeyLeafTargetInput rightSecret rightCache input) = some output
    rw [htarget]
    exact hcorrespond.symm.trans hleftHonest

theorem programmedGlobal_leaf_base_cache_pair
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (input : HashInput) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (hinput : input = Concrete.CacheView.keyLeafInput
      right.1.1.secretKey.parameter leafIndex endpoints)
    (hendpoints : endpoints = Concrete.CacheReplay.keyOneTimePublicKey left.cache
      left.secretKey.parameter left.secretKey.keyChainStart leafIndex) :
    ∃ output : HashOutput,
      left.cache input = some output ∧
      right.1.1.cache
        (keygenKeyLeafTargetInput right.1.1.secretKey right.1.1.cache input) =
          some output := by
  have hleftKey := trajectoryProgrammedGlobalChainKeygen_support_keyResult
    left hleftSupport
  have hparameter : right.1.1.secretKey.parameter =
      left.secretKey.parameter :=
    programmedGlobal_secretKey_parameter_eq left right hrel hleftSupport
      hrightSupport
  obtain ⟨leftEndpoints, rightEndpoints, htree, hleftReplay, hrightReplay⟩ :=
    hrel.1.2.2.2.2.2
  apply leafBaseCachePair_of_treeCorrespondence left.secretKey.parameter
    left.secretKey.keyChainStart right.1.1.secretKey left.cache right.1.1.cache
      leftEndpoints rightEndpoints htree hleftReplay hrightReplay hparameter
        input leafIndex endpoints hinput hendpoints
  exact Concrete.keygen_cache_has_keyLeafInput left.keyResult hleftKey leafIndex

theorem programmedGlobal_leaf_cache_pair_of_reveals_match
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (state : GlobalCausalHashState)
    (hkeygenCache : state.keygenCache = right.1.1.cache)
    (hreveals : GlobalSigningRevealsAgree right.1.2 state)
    (input : HashInput) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (hinput : input = Concrete.CacheView.keyLeafInput
      right.1.1.secretKey.parameter leafIndex endpoints)
    (hmatch : GlobalLeafRevealsMatch state leafIndex endpoints) :
    ∃ output : HashOutput,
      left.cache input = some output ∧
      state.keygenCache
        (keygenKeyLeafTargetInput right.1.1.secretKey state.keygenCache input) =
          some output := by
  have hendpoints := globalLeafRevealsMatch_endpoints_eq_leftReplay left right
    hrel hleftSupport state leafIndex endpoints hreveals hmatch
  obtain ⟨output, hleft, hright⟩ := programmedGlobal_leaf_base_cache_pair
    left right hrel hleftSupport hrightSupport input leafIndex endpoints hinput
      hendpoints
  refine ⟨output, hleft, ?_⟩
  rw [hkeygenCache]
  exact hright

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalChainHighReplay.lean
section

@[expose] public section

/-!
# Coupling the whole query stream with the monitored causal simulation

Every adversary hash query couples with the causal one until the monitor hits
(`relTriple_programmed_globalFilteredAttackerHashQuery_until_hit`, from its leaf, chain and ordinary
cases), while key generation's Merkle entries stay in the causal cache
(`GlobalMerkleKeygenCacheRetained`). `GlobalMonitoredCausalState` carries the causal state with its
action trace, which is bad when the trace's monitor hits, and `monitorGlobalCausalTrace` runs a step
on it. `relTriple_programmed_monitoredGlobalAttackerHashQuery_until_hit` and
`relTriple_programmed_monitoredGlobalSigningQuery` couple the real hash and signing queries with the
monitored causal ones: equal answers and related states, or a bad state. The `*_replays` theorems
show each causal step's trace replays its reveals (`ReplaysCausalReveals`).
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

variable (table : GlobalChainValueIndex → Digest) (keyView : ProgrammedGlobalChainKeygenView)
  (edgeHigh : GlobalChainEdgeIndex → Digest)

theorem globalFilteredCausalAttackerHashPlan_eq_leafProbeThenFresh
    (secretKey : SecretKey) (state : GlobalCausalHashState)
    (input : HashInput) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (index : GlobalChainValueIndex) (target : Digest)
    (hinput : input = Concrete.CacheView.keyLeafInput secretKey.parameter leafIndex
      endpoints)
    (hcache : state.cache input = none)
    (hprobe : globalHiddenLeafProbe? state leafIndex endpoints =
      some (index, target)) :
    globalFilteredCausalAttackerHashPlan secretKey input state =
      .probeThenFresh index target := by
  subst input
  rw [globalFilteredCausalAttackerHashPlan, hcache,
    globalChainInputProbe?_keyLeafInput]
  simp only [globalFilteredCausalUncachedAttackerHashPlan]
  rw [globalFilteredCausalLeafHashPlan, globalLeafInputData?_leafInput]
  simp only
  rw [hprobe]

theorem globalFilteredCausalAttackerHashPlan_eq_leafRedirect
    (secretKey : SecretKey) (state : GlobalCausalHashState)
    (input : HashInput) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest) (output : HashOutput)
    (hinput : input = Concrete.CacheView.keyLeafInput secretKey.parameter leafIndex
      endpoints)
    (hcache : state.cache input = none)
    (hhidden : globalHiddenLeafProbe? state leafIndex endpoints = none)
    (hmatch : GlobalLeafRevealsMatch state leafIndex endpoints)
    (hkeygen : state.keygenCache
      (keygenKeyLeafTargetInput secretKey state.keygenCache input) = some output) :
    globalFilteredCausalAttackerHashPlan secretKey input state =
      .redirect output := by
  subst input
  rw [globalFilteredCausalAttackerHashPlan, hcache,
    globalChainInputProbe?_keyLeafInput]
  simp only [globalFilteredCausalUncachedAttackerHashPlan]
  rw [globalFilteredCausalLeafHashPlan, globalLeafInputData?_leafInput]
  simp only
  rw [hhidden, ite_eq_left hmatch, hkeygen]

theorem globalFilteredCausalAttackerHashPlan_eq_leafFresh_of_mismatch
    (secretKey : SecretKey) (state : GlobalCausalHashState)
    (input : HashInput) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (hinput : input = Concrete.CacheView.keyLeafInput secretKey.parameter leafIndex
      endpoints)
    (hcache : state.cache input = none)
    (hhidden : globalHiddenLeafProbe? state leafIndex endpoints = none)
    (hmatch : ¬ GlobalLeafRevealsMatch state leafIndex endpoints) :
    globalFilteredCausalAttackerHashPlan secretKey input state = .fresh := by
  subst input
  rw [globalFilteredCausalAttackerHashPlan, hcache,
    globalChainInputProbe?_keyLeafInput]
  simp only [globalFilteredCausalUncachedAttackerHashPlan]
  rw [globalFilteredCausalLeafHashPlan, globalLeafInputData?_leafInput]
  simp only
  rw [hhidden, ite_eq_right hmatch]

theorem globalLeaf_not_match_endpoint_miss
    (state : GlobalCausalHashState) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (hreveals : GlobalSigningRevealsAgree table state)
    (hhidden : globalHiddenLeafProbe? state leafIndex endpoints = none)
    (hmatch : ¬ GlobalLeafRevealsMatch state leafIndex endpoints) :
    ∃ chain : ChainIndex,
      table (chain, leafIndex, chainEndpointDigit) ≠ endpoints chain := by
  classical
  have hall :=
    (globalHiddenLeafProbe?_eq_none_iff state leafIndex endpoints).mp hhidden
  unfold GlobalLeafRevealsMatch at hmatch
  push Not at hmatch
  obtain ⟨chain, hmismatch⟩ := hmatch
  cases hvalue : state.revealed (chain, leafIndex, chainEndpointDigit) with
  | none => exact (hall chain hvalue).elim
  | some value =>
      refine ⟨chain, ?_⟩
      have htable : table (chain, leafIndex, chainEndpointDigit) = value :=
        hreveals (chain, leafIndex, chainEndpointDigit) value hvalue
      intro heq
      apply hmismatch
      rw [hvalue, ← htable, heq]

theorem programmedGlobal_left_leaf_cache_none_of_hidden_probe_miss
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (state : GlobalCausalHashState) (input : HashInput)
    (leafIndex : ChainKey) (endpoints : ChainIndex → Digest)
    (index : GlobalChainValueIndex) (target : Digest)
    (hinput : input = Concrete.CacheView.keyLeafInput
      right.1.1.secretKey.parameter leafIndex endpoints)
    (hprobe : globalHiddenLeafProbe? state leafIndex endpoints =
      some (index, target))
    (hmiss : right.1.2 index ≠ target) :
    left.cache input = none := by
  obtain ⟨chain, hindex, htarget, _hhidden⟩ :=
    globalHiddenLeafProbe?_eq_some state leafIndex endpoints index target hprobe
  have hparameter := programmedGlobal_secretKey_parameter_eq left right hrel
    hleftSupport hrightSupport
  rw [hinput, hparameter]
  apply programmedGlobal_left_leaf_cache_none_of_endpoint_miss left right hrel
    hleftSupport leafIndex endpoints chain
  simpa [hindex, htarget] using hmiss

theorem relTriple_programmed_globalFilteredLeafHashQuery_until_hit
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (hmonitor : monitor.revealed = rightState.revealed)
    (input : HashInput) (leafIndex : ChainKey)
    (endpoints : ChainIndex → Digest)
    (hinput : input = Concrete.CacheView.keyLeafInput
      right.1.1.secretKey.parameter leafIndex endpoints) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashUntilHitRelation left right.1 monitor) := by
  cases hcache : rightState.cache input with
  | some output =>
      apply relTriple_post_mono
        (relTriple_programmed_globalFilteredHashQuery_cached left right
          leftCache rightState hstate input output hcache)
      intro _leftResult _rightResult hresult
      exact Or.inl hresult
  | none =>
      cases hprobe : globalHiddenLeafProbe? rightState leafIndex endpoints with
      | some probe =>
          obtain ⟨index, target⟩ := probe
          have hplan :=
            globalFilteredCausalAttackerHashPlan_eq_leafProbeThenFresh
              right.1.1.secretKey rightState input leafIndex endpoints index target
                hinput hcache hprobe
          obtain ⟨_chain, _hindex, _htarget, hhidden⟩ :=
            globalHiddenLeafProbe?_eq_some rightState leafIndex endpoints index
              target hprobe
          exact
            relTriple_programmed_globalFilteredHashQuery_probeThenFresh_until_hit
              left right leftCache rightState hstate monitor hmonitor input index
                target hhidden hplan
                  (programmedGlobal_left_leaf_cache_none_of_hidden_probe_miss
                    left right hrel hleftSupport hrightSupport rightState input
                      leafIndex endpoints index target hinput hprobe)
      | none =>
          by_cases hmatch : GlobalLeafRevealsMatch rightState leafIndex endpoints
          · obtain ⟨output, hleftBase, hrightBase⟩ :=
              programmedGlobal_leaf_cache_pair_of_reveals_match left right hrel
                hleftSupport hrightSupport rightState hstate.2.2.2.1
                  hstate.2.2.2.2 input leafIndex endpoints hinput hmatch
            have hplan :=
              globalFilteredCausalAttackerHashPlan_eq_leafRedirect
                right.1.1.secretKey rightState input leafIndex endpoints output
                  hinput hcache hprobe hmatch hrightBase
            have hparameter := programmedGlobal_secretKey_parameter_eq left
              right hrel hleftSupport hrightSupport
            have hnotSigning : ¬ GlobalSigningComparableHashInput
                left.secretKey.parameter input := by
              rw [hinput, hparameter]
              exact globalLeafInput_not_signingComparable left.secretKey.parameter
                leafIndex endpoints
            apply relTriple_post_mono
              (relTriple_programmed_globalFilteredHashQuery_redirect left right
                leftCache rightState hstate input output hleftBase hnotSigning
                  hplan)
            intro _leftResult _rightResult hresult
            exact Or.inl hresult
          · obtain ⟨chain, hmiss⟩ := globalLeaf_not_match_endpoint_miss
              right.1.2 rightState leafIndex endpoints hstate.2.2.2.2 hprobe hmatch
            have hparameter := programmedGlobal_secretKey_parameter_eq left
              right hrel hleftSupport hrightSupport
            have hbaseNone : left.cache input = none := by
              rw [hinput, hparameter]
              exact programmedGlobal_left_leaf_cache_none_of_endpoint_miss left
                right hrel hleftSupport leafIndex endpoints chain hmiss
            have hplan :=
              globalFilteredCausalAttackerHashPlan_eq_leafFresh_of_mismatch
                right.1.1.secretKey rightState input leafIndex endpoints hinput
                  hcache hprobe hmatch
            apply relTriple_post_mono
              (relTriple_programmed_globalFilteredHashQuery_fresh left right
                leftCache rightState hstate input hbaseNone hplan)
            intro _leftResult _rightResult hresult
            exact Or.inl hresult

theorem Concrete.keygen_cache_none_at_global_chainAddress_of_probe_none
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (input : HashInput) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep)
    (haddress : AtHashAddress keyResult.1.2.parameter
      (key.chainDomain chain step) input)
    (hprobe : globalChainInputProbe? keyResult.1.2.parameter input = none) :
    keyResult.2 input = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.keygen_cache_has_chainInput keyResult hmem key chain step
  cases hcached : keyResult.2 input with
  | none => rfl
  | some output =>
      have heq := Concrete.keygen_cache_unique_keyChainAddress keyResult hmem key chain
          step input _ output honestOutput haddress
          (Concrete.CacheView.keyChainInput_atHashAddress _ _ _ _ _) hcached hhonest
      rw [heq, globalChainInputProbe?_keyChainInput] at hprobe
      contradiction

theorem Concrete.keygen_cache_none_at_global_leafAddress_of_probe_none
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (input : HashInput) (key : ChainKey)
    (haddress : AtHashAddress keyResult.1.2.parameter key.leafDomain input)
    (hprobe : globalLeafInputData? keyResult.1.2.parameter input = none) :
    keyResult.2 input = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.keygen_cache_has_keyLeafInput keyResult hmem key
  cases hcached : keyResult.2 input with
  | none => rfl
  | some output =>
      have heq := Concrete.keygen_cache_unique_keyLeafAddress keyResult hmem key input _
          output honestOutput haddress
          ((atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl) hcached hhonest
      rw [heq] at hprobe
      have hdata := globalLeafInputData?_leafInput keyResult.1.2.parameter key
        (Concrete.CacheReplay.keyOneTimePublicKey keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.keyChainStart key)
      exact absurd (hprobe.symm.trans hdata) (by simp)

theorem Concrete.keygen_cache_none_of_global_probes_none_not_merkle
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (input : HashInput)
    (hchain : globalChainInputProbe? keyResult.1.2.parameter input = none)
    (hleaf : globalLeafInputData? keyResult.1.2.parameter input = none)
    (hmerkle : ¬ MerkleHashInput keyResult.1.2.parameter input) :
    keyResult.2 input = none := by
  by_cases haddressed : KeygenAddressedHashInput
      keyResult.1.2.parameter input
  · obtain ⟨domain, hdomain⟩ := haddressed
    cases domain with
    | chain leafIndex chain step =>
        exact Concrete.keygen_cache_none_at_global_chainAddress_of_probe_none
          keyResult hmem input (.inl leafIndex) chain step hdomain hchain
    | topChain key chain step =>
        exact Concrete.keygen_cache_none_at_global_chainAddress_of_probe_none
          keyResult hmem input (.inr key) chain step hdomain hchain
    | leaf leafIndex =>
        exact Concrete.keygen_cache_none_at_global_leafAddress_of_probe_none
          keyResult hmem input (.inl leafIndex) hdomain hleaf
    | topLeaf key =>
        exact Concrete.keygen_cache_none_at_global_leafAddress_of_probe_none
          keyResult hmem input (.inr key) hdomain hleaf
    | merkle level node => exact (hmerkle ⟨.merkle level node, trivial, hdomain⟩).elim
    | topMerkle level node => exact (hmerkle ⟨.topMerkle level node, trivial, hdomain⟩).elim
    | topEncoding key => exact (hmerkle ⟨.topEncoding key, trivial, hdomain⟩).elim
    | encoding leafIndex =>
        exact Concrete.keygen_cache_none_at_encodingAddress keyResult hmem
          leafIndex input hdomain
  · exact Concrete.keygen_cache_none_unaddressed keyResult hmem input
      haddressed

theorem globalFilteredCausalAttackerHashPlan_eq_ordinaryFresh
    (secretKey : SecretKey) (state : GlobalCausalHashState)
    (input : HashInput)
    (hcache : state.cache input = none)
    (hchain : globalChainInputProbe? secretKey.parameter input = none)
    (hleaf : globalLeafInputData? secretKey.parameter input = none) :
    globalFilteredCausalAttackerHashPlan secretKey input state = .fresh := by
  rw [globalFilteredCausalAttackerHashPlan, hcache, hchain]
  simp only [globalFilteredCausalUncachedAttackerHashPlan]
  rw [globalFilteredCausalLeafHashPlan, hleaf]

theorem relTriple_programmed_globalFilteredOrdinaryHashQuery
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (input : HashInput)
    (hcache : rightState.cache input = none)
    (hchain : globalChainInputProbe? right.1.1.secretKey.parameter input = none)
    (hleaf : globalLeafInputData? right.1.1.secretKey.parameter input = none)
    (hbaseNone : left.cache input = none) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashResultRelation left right.1) := by
  apply relTriple_programmed_globalFilteredHashQuery_fresh left right leftCache
    rightState hstate input hbaseNone
  exact globalFilteredCausalAttackerHashPlan_eq_ordinaryFresh
    right.1.1.secretKey rightState input hcache hchain hleaf

def GlobalMerkleKeygenCacheRetained
    (secretKey : SecretKey) (state : GlobalCausalHashState) : Prop :=
  ∀ input, MerkleHashInput secretKey.parameter input →
    ∀ output, state.keygenCache input = some output →
      state.cache input = some output

theorem globalFilteredCausalKeygenState_merkleRetained
    (view : ProgrammedGlobalChainKeygenView) :
    GlobalMerkleKeygenCacheRetained view.secretKey
      (globalFilteredCausalKeygenState view) := by
  intro input hmerkle output hkeygen
  simpa [globalFilteredCausalKeygenState, hmerkle] using hkeygen

theorem programmedGlobal_left_cache_none_of_retained_merkle_miss
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (state : GlobalCausalHashState)
    (hkeygen : state.keygenCache = right.1.1.cache)
    (hretained : GlobalMerkleKeygenCacheRetained right.1.1.secretKey state)
    (input : HashInput)
    (hmerkle : MerkleHashInput right.1.1.secretKey.parameter input)
    (hcache : state.cache input = none) :
    left.cache input = none := by
  have hrightBase : right.1.1.cache input = none := by
    cases hbase : right.1.1.cache input with
    | none => rfl
    | some output =>
        have hcurrent := hretained input hmerkle output (by
          rw [hkeygen]
          exact hbase)
        rw [hcache] at hcurrent
        contradiction
  have hparameter := programmedGlobal_secretKey_parameter_eq left right hrel
    hleftSupport hrightSupport
  have hmerkleLeft : MerkleHashInput left.secretKey.parameter input := by
    rw [← hparameter]
    exact hmerkle
  obtain ⟨leftEndpoints, rightEndpoints, htree, _hleftReplay,
    _hrightReplay⟩ := hrel.1.2.2.2.2.2
  rw [htree.merkle input hmerkleLeft, hrightBase]

theorem relTriple_programmed_globalFilteredAttackerHashQuery_until_hit
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right.1 leftCache
      rightState)
    (hretained : GlobalMerkleKeygenCacheRetained right.1.1.secretKey
      rightState)
    (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (hmonitor : monitor.revealed = rightState.revealed)
    (input : HashInput) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
        ((globalCausalAttackerHashQueryFromHigh
          (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey
            input).run rightState)).run)
      (GlobalFilteredHashUntilHitRelation left right.1 monitor) := by
  cases hcache : rightState.cache input with
  | some output =>
      apply relTriple_post_mono
        (relTriple_programmed_globalFilteredHashQuery_cached left right
          leftCache rightState hstate input output hcache)
      intro _leftResult _rightResult hresult
      exact Or.inl hresult
  | none =>
      have hparameter := programmedGlobal_secretKey_parameter_eq left right
        hrel hleftSupport hrightSupport
      cases hchain : globalChainInputProbe? right.1.1.secretKey.parameter input with
      | some probe =>
          obtain ⟨index, target⟩ := probe
          have hchainLeft : globalChainInputProbe? left.secretKey.parameter
              input = some (index, target) := by
            rw [← hparameter]
            exact hchain
          exact relTriple_programmed_globalFilteredChainHashQuery_until_hit
            left right hrel hleftSupport hrightSupport leftCache rightState
              hstate monitor hmonitor input index target hchainLeft
      | none =>
          cases hleaf : globalLeafInputData?
              right.1.1.secretKey.parameter input with
          | some data =>
              have hinput :=
                (globalLeafInputData?_eq_some_iff
                  right.1.1.secretKey.parameter input data).mp hleaf
              exact relTriple_programmed_globalFilteredLeafHashQuery_until_hit
                left right hrel hleftSupport hrightSupport leftCache rightState
                  hstate monitor hmonitor input data.leafIndex data.endpoints hinput
          | none =>
              have hbaseNone : left.cache input = none := by
                by_cases hmerkle : MerkleHashInput
                    right.1.1.secretKey.parameter input
                · exact programmedGlobal_left_cache_none_of_retained_merkle_miss
                    left right hrel hleftSupport hrightSupport rightState
                      hstate.2.2.2.1 hretained input hmerkle hcache
                · apply Concrete.keygen_cache_none_of_global_probes_none_not_merkle
                    left.keyResult
                    (trajectoryProgrammedGlobalChainKeygen_support_keyResult
                      left hleftSupport) input
                  · change globalChainInputProbe? left.secretKey.parameter
                      input = none
                    rw [← hparameter]
                    exact hchain
                  · change globalLeafInputData? left.secretKey.parameter
                      input = none
                    rw [← hparameter]
                    exact hleaf
                  · change ¬ MerkleHashInput left.secretKey.parameter input
                    rw [← hparameter]
                    exact hmerkle
              apply relTriple_post_mono
                (relTriple_programmed_globalFilteredOrdinaryHashQuery left right
                  leftCache rightState hstate input hcache hchain hleaf
                    hbaseNone)
              intro _leftResult _rightResult hresult
              exact Or.inl hresult

theorem GlobalMerkleKeygenCacheRetained.recordedState
    {secretKey : SecretKey} {state : GlobalCausalHashState}
    (hretained : GlobalMerkleKeygenCacheRetained secretKey state)
    (input : HashInput) :
    GlobalMerkleKeygenCacheRetained secretKey
      (globalCausalRecordedState secretKey input state) := by
  intro candidate hmerkle output hkeygen
  rw [globalCausalRecordedState_keygenCache] at hkeygen
  rw [globalCausalRecordedState_cache]
  exact hretained candidate hmerkle output hkeygen

theorem GlobalMerkleKeygenCacheRetained.cacheQuery_of_none
    {secretKey : SecretKey} {state : GlobalCausalHashState}
    (hretained : GlobalMerkleKeygenCacheRetained secretKey state)
    (input : HashInput) (output : HashOutput)
    (hcache : state.cache input = none) :
    GlobalMerkleKeygenCacheRetained secretKey
      { state with cache := state.cache.cacheQuery input output } := by
  intro candidate hmerkle candidateOutput hkeygen
  change state.keygenCache candidate = some candidateOutput at hkeygen
  change state.cache.cacheQuery input output candidate = some candidateOutput
  by_cases heq : candidate = input
  · subst candidate
    have hcurrent := hretained input hmerkle candidateOutput hkeygen
    rw [hcache] at hcurrent
    contradiction
  · rw [QueryCache.cacheQuery_of_ne _ _ heq]
    exact hretained candidate hmerkle candidateOutput hkeygen

theorem simulate_eagerTrace_globalCausalHashQuery_merkleRetained_of_cache_none
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hretained : GlobalMerkleKeygenCacheRetained secretKey state)
    (hcache : state.cache input = none)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalHashQuery input).run state)).run)) :
    GlobalMerkleKeygenCacheRetained secretKey result.1.2 := by
  rw [simulate_eagerTrace_globalCausalHashQuery, support_map] at hresult
  obtain ⟨raw, hraw, rfl⟩ := hresult
  rw [randomOracle, QueryImpl.withCaching_run_none _ hcache, support_map] at hraw
  obtain ⟨output, _houtput, rfl⟩ := hraw
  exact hretained.cacheQuery_of_none input output hcache

theorem globalFilteredCausalUncachedAttackerHashPlan_ne_cached
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (probe : Option (GlobalChainValueIndex × Digest))
    (output : HashOutput) :
    globalFilteredCausalUncachedAttackerHashPlan secretKey input state probe ≠
      .cached output := by
  intro hplan
  unfold globalFilteredCausalUncachedAttackerHashPlan at hplan
  split at hplan
  · split at hplan
    · split at hplan
      · split at hplan <;> contradiction
      · contradiction
    · split at hplan <;> contradiction
  · unfold globalFilteredCausalLeafHashPlan at hplan
    split at hplan
    · contradiction
    · split at hplan
      · contradiction
      · split at hplan
        · split at hplan <;> contradiction
        · contradiction

theorem simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_merkleRetained
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hretained : GlobalMerkleKeygenCacheRetained secretKey state)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    GlobalMerkleKeygenCacheRetained secretKey result.1.2 := by
  cases hcache : state.cache input with
  | some cachedOutput =>
      have hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
          .cached cachedOutput := by
        simp [globalFilteredCausalAttackerHashPlan, hcache]
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan, simulateQ_pure,
        WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact hretained.recordedState input
  | none =>
      generalize hplan : globalFilteredCausalAttackerHashPlan secretKey input
        state = plan
      cases plan with
      | cached output =>
          have huncached : globalFilteredCausalUncachedAttackerHashPlan
              secretKey input state
                (globalChainInputProbe? secretKey.parameter input) =
              .cached output := by
            rw [globalFilteredCausalAttackerHashPlan, hcache] at hplan
            exact hplan
          exact (globalFilteredCausalUncachedAttackerHashPlan_ne_cached
            secretKey input state
              (globalChainInputProbe? secretKey.parameter input) output
                huncached).elim
      | redirect output =>
          rw [globalCausalAttackerHashQueryFromHigh_run, hplan, simulateQ_pure,
            WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
          subst result
          simpa [globalFilteredCausalRedirectResultState] using
            (hretained.recordedState input).cacheQuery_of_none input output
              (by simpa using hcache)
      | probeThenFresh index target =>
          rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
            table high secretKey input state index target hplan, support_map]
              at hresult
          obtain ⟨raw, hraw, rfl⟩ := hresult
          rw [randomOracle, QueryImpl.withCaching_run_none _ hcache,
            support_map] at hraw
          obtain ⟨output, _houtput, rfl⟩ := hraw
          simpa [GlobalCausalHashState.setCache] using
            (hretained.recordedState input).cacheQuery_of_none input output
              (by simpa using hcache)
      | fresh =>
          rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
          exact simulate_eagerTrace_globalCausalHashQuery_merkleRetained_of_cache_none
            table secretKey input (globalCausalRecordedState secretKey input state)
              (hretained.recordedState input) (by simpa using hcache) result
                hresult
      | reveal index =>
          rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
            simulate_eagerTrace_globalCausalRevealHashQueryFromHigh,
            support_pure, Set.mem_singleton_iff] at hresult
          subst result
          simpa [GlobalMerkleKeygenCacheRetained,
            globalFilteredCausalRevealResultState] using
            hretained.cacheQuery_of_none input
              (Rom.hashOutputEquivDigestPair.symm (high index, table index))
                hcache

def GlobalCausalSigningStateExtends
    (initial final : GlobalCausalHashState) : Prop :=
  initial.cache ≤ final.cache ∧ final.keygenCache = initial.keygenCache

theorem GlobalCausalSigningStateExtends.trans
    {first second third : GlobalCausalHashState}
    (hfirst : GlobalCausalSigningStateExtends first second)
    (hsecond : GlobalCausalSigningStateExtends second third) :
    GlobalCausalSigningStateExtends first third :=
  ⟨hfirst.1.trans hsecond.1, hsecond.2.trans hfirst.2⟩

theorem simulate_eagerTrace_globalFilteredCausalSigningAttempt_stateExtends
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningAttempt keyView request randomness state)).run)) :
    GlobalCausalSigningStateExtends state result.1.2 := by
  unfold globalFilteredCausalSigningAttempt at hresult
  rw [simulateQ_bind, WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp,
    mem_support_bind_iff] at hresult
  obtain ⟨encodedTrace, hencodedTrace, hresult⟩ := hresult
  rw [support_map] at hencodedTrace
  obtain ⟨encoded, hencoded, rfl⟩ := hencodedTrace
  simp only [List.nil_append] at hresult
  have hcacheLe : state.cache ≤ encoded.2 :=
    Concrete.CacheReplay.randomOracle_cache_le
      (Concrete.encodingHash keyView.secretKey.parameter request.leafIndex
        request.message randomness) state.cache encoded hencoded
  cases hdecode : TargetSum.decodeDigest encoded.1 with
  | none =>
      simp only [hdecode, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      exact ⟨hcacheLe, rfl⟩
  | some encoding =>
      rw [hdecode, simulateQ_bind, WriterT.run_bind',
        simulate_eagerTrace_revealGlobalSignature] at hresult
      simp only [pure_bind, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      simp only [Prod.map, id_eq]
      constructor
      · rw [globalSignatureFullRevealResult_cache]
        exact hcacheLe
      · rw [globalSignatureFullRevealResult_keygenCache]

theorem simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_stateExtends
    (attempts trial : Nat) (base : Randomness) (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSignBoundedAttempts keyView request base attempts trial
          state)).run)) :
    GlobalCausalSigningStateExtends state result.1.2 := by
  induction attempts generalizing trial state result with
  | zero =>
      simp only [globalFilteredCausalSignBoundedAttempts, simulateQ_pure,
        WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨le_rfl, rfl⟩
  | succ attempts ih =>
      rw [simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_succ,
        mem_support_bind_iff] at hresult
      obtain ⟨attemptResult, hattempt, hresult⟩ := hresult
      have hattemptExtends :=
        simulate_eagerTrace_globalFilteredCausalSigningAttempt_stateExtends
          table keyView request _ state attemptResult hattempt
      cases hoption : attemptResult.1.1 with
      | some signature =>
          simp only [globalFilteredCausalSignTraceContinuation, hoption,
            support_pure, Set.mem_singleton_iff] at hresult
          subst result
          exact hattemptExtends
      | none =>
          simp only [globalFilteredCausalSignTraceContinuation, hoption,
            support_map] at hresult
          obtain ⟨rest, hrest, rfl⟩ := hresult
          exact hattemptExtends.trans
            (ih (trial + 1) attemptResult.1.2 rest hrest)

theorem simulate_eagerTrace_globalFilteredCausalSigningQuery_stateExtends
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningQuery keyView request state)).run)) :
    GlobalCausalSigningStateExtends state result.1.2 := by
  obtain ⟨base, attemptResult, hattempt, rfl⟩ :=
    mem_support_globalFilteredCausalSigningQuery hresult
  exact simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_stateExtends
    signingAttemptLimit 0 base table keyView request state attemptResult hattempt

theorem simulate_eagerTrace_globalFilteredCausalSigningQuery_merkleRetained
    (request : SignRequest) (state : GlobalCausalHashState)
    (hretained : GlobalMerkleKeygenCacheRetained keyView.secretKey state)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningQuery keyView request state)).run)) :
    GlobalMerkleKeygenCacheRetained keyView.secretKey result.1.2 := by
  have hextends :=
    simulate_eagerTrace_globalFilteredCausalSigningQuery_stateExtends
      table keyView request state result hresult
  intro input hmerkle output hkeygen
  rw [hextends.2] at hkeygen
  exact hextends.1 (hretained input hmerkle output hkeygen)

structure GlobalMonitoredCausalState where
  causal : GlobalCausalHashState
  trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex

def GlobalMonitoredCausalState.observed
    (state : GlobalMonitoredCausalState) :
    Option (AdaptiveRevealMonitor.State GlobalChainValueIndex) :=
  RevealProbeOracleSimulation.advanceObserved table
    AdaptiveRevealMonitor.State.empty state.trace

def GlobalMonitoredCausalState.bad
    (state : GlobalMonitoredCausalState) : Prop :=
  state.observed table = none

def globalMonitoredCausalResult {α : Type _}
    (initial : GlobalMonitoredCausalState)
    (result : (α × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    α × GlobalMonitoredCausalState :=
  (result.1.1, {
    causal := result.1.2
    trace := initial.trace ++ result.2
  })

theorem GlobalMonitoredCausalState.bad_implies_runObserved
    (state : GlobalMonitoredCausalState)
    (hbad : state.bad table) :
    RevealProbeOracleSimulation.runObserved table
      AdaptiveRevealMonitor.State.empty state.trace = true := by
  apply (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true
    table AdaptiveRevealMonitor.State.empty state.trace).1
  exact hbad

noncomputable def monitorGlobalCausalTrace {α : Type _}
    (computation : GlobalCausalHashState → ProbComp
      ((α × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)) :
    StateT GlobalMonitoredCausalState ProbComp α := fun state =>
  globalMonitoredCausalResult state <$> computation state.causal

theorem monitorGlobalCausalTrace_run {α : Type _}
    (computation : GlobalCausalHashState → ProbComp
      ((α × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))
    (state : GlobalMonitoredCausalState) :
    (monitorGlobalCausalTrace computation).run state =
      globalMonitoredCausalResult state <$> computation state.causal :=
  rfl

def GlobalMonitoredFilteredStateRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftCache : QueryCache HashSpec)
    (rightState : GlobalMonitoredCausalState) : Prop :=
  ∃ monitor, rightState.observed right.2 = some monitor ∧
    RevealProbeOracleSimulation.StateAgrees right.2 monitor ∧
    monitor.revealed = rightState.causal.revealed ∧
    GlobalFilteredCausalStateRelation left right leftCache
      rightState.causal ∧
    GlobalMerkleKeygenCacheRetained right.1.secretKey rightState.causal

theorem globalMonitoredFilteredStateRelation_initial
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftCache : QueryCache HashSpec)
    (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right leftCache
      rightState)
    (hretained : GlobalMerkleKeygenCacheRetained right.1.secretKey
      rightState)
    (hhidden : ∀ index, rightState.revealed index = none) :
    GlobalMonitoredFilteredStateRelation left right leftCache
      ⟨rightState, []⟩ := by
  have hnoHit : ¬ ∃ index, right.2 index ∈
      (AdaptiveRevealMonitor.State.empty :
        AdaptiveRevealMonitor.State GlobalChainValueIndex).pending index := by
    simp [AdaptiveRevealMonitor.State.empty]
  refine ⟨AdaptiveRevealMonitor.State.empty, ?_,
    RevealProbeOracleSimulation.stateAgrees_empty right.2, ?_, hstate,
      hretained⟩
  · simp only [GlobalMonitoredCausalState.observed, RevealProbeOracleSimulation.advanceObserved]
    rw [RevealProbeOracleSimulation.tableHits, decide_eq_false hnoHit]
    rfl
  funext index
  simp [AdaptiveRevealMonitor.State.empty, hhidden index]

theorem globalFilteredCausalRevealResultState_transition
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (value : Digest) (output : HashOutput) :
    CausalRevealTransition state.revealed index value
      (globalFilteredCausalRevealResultState secretKey input state index value
        output).revealed := by
  constructor
  · simp [globalFilteredCausalRevealResultState]
  · intro candidate hne
    simp [globalFilteredCausalRevealResultState,
      Function.update_of_ne hne]

theorem relTriple_monitorGlobalCausalTrace_of_filtered_until_hit {α : Type _}
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase)
    (leftComputation : ProbComp (α × QueryCache HashSpec))
    (rightComputation : GlobalCausalHashState → ProbComp
      ((α × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))
    (rightState : GlobalMonitoredCausalState)
    (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (hmonitor : rightState.observed right.2 = some monitor)
    (hmonitorAgrees : RevealProbeOracleSimulation.StateAgrees right.2 monitor)
    (hrevealed : monitor.revealed = rightState.causal.revealed)
    (hcouple : RelTriple leftComputation
      (rightComputation rightState.causal)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1.1 ∧
          GlobalFilteredCausalStateRelation left right leftResult.2
            rightResult.1.2) ∨
          RevealProbeOracleSimulation.runObserved right.2 monitor
            rightResult.2 = true))
    (htrace : ∀ result ∈ support (rightComputation rightState.causal),
      RevealProbeOracleSimulation.TraceAgrees right.2 result.2 ∧
        ReplaysCausalReveals rightState.causal.revealed result.2
          result.1.2.revealed)
    (hretainedStep : ∀ result ∈ support
      (rightComputation rightState.causal),
      GlobalMerkleKeygenCacheRetained right.1.secretKey result.1.2) :
    RelTriple leftComputation
      ((monitorGlobalCausalTrace rightComputation).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredFilteredStateRelation left right leftResult.2
            rightResult.2) ∨
          rightResult.2.bad right.2) := by
  rw [monitorGlobalCausalTrace_run]
  change RevealProbeOracleSimulation.advanceObserved right.2
    AdaptiveRevealMonitor.State.empty rightState.trace = some monitor
      at hmonitor
  have hmapped : RelTriple (id <$> leftComputation)
      (globalMonitoredCausalResult rightState <$>
        rightComputation rightState.causal)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredFilteredStateRelation left right leftResult.2
            rightResult.2) ∨
          rightResult.2.bad right.2) :=
    relTriple_map (f := id)
      (g := globalMonitoredCausalResult rightState)
      (relTriple_post_mono (relTriple_with_support hcouple)
      (fun leftResult rightResult hresult => by
        have htraceResult := htrace rightResult hresult.2.2
        have hretainedResult := hretainedStep rightResult hresult.2.2
        rcases hresult.1 with hexact | hhit
        · cases hadvance : RevealProbeOracleSimulation.advanceObserved right.2
              monitor rightResult.2 with
          | none =>
              right
              change RevealProbeOracleSimulation.advanceObserved right.2
                AdaptiveRevealMonitor.State.empty
                  (rightState.trace ++ rightResult.2) = none
              rw [RevealProbeOracleSimulation.advanceObserved_append,
                hmonitor]
              exact hadvance
          | some finalMonitor =>
              left
              refine ⟨hexact.1, finalMonitor, ?_, ?_, ?_, hexact.2,
                hretainedResult⟩
              · change RevealProbeOracleSimulation.advanceObserved right.2
                    AdaptiveRevealMonitor.State.empty
                      (rightState.trace ++ rightResult.2) = some finalMonitor
                rw [RevealProbeOracleSimulation.advanceObserved_append,
                  hmonitor]
                exact hadvance
              · exact RevealProbeOracleSimulation.advanceObserved_preserves_stateAgrees
                  right.2 monitor finalMonitor rightResult.2 hadvance
                    hmonitorAgrees
              · exact RevealProbeOracleSimulation.advanceObserved_preserves_replayed_reveals
                  right.2 monitor finalMonitor rightState.causal.revealed
                    rightResult.1.2.revealed rightResult.2 hadvance
                      hmonitorAgrees hrevealed htraceResult.1 htraceResult.2
        · right
          change RevealProbeOracleSimulation.advanceObserved right.2
            AdaptiveRevealMonitor.State.empty
              (rightState.trace ++ rightResult.2) = none
          rw [RevealProbeOracleSimulation.advanceObserved_append, hmonitor]
          exact (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true
            right.2 monitor rightResult.2).2 hhit))
  simpa only [id_map] using hmapped

theorem globalCausalAttackerHashQueryFromHigh_cached_replays
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (output : HashOutput)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .cached output)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
  simp only [simulateQ_pure, WriterT.run_pure', support_pure,
    Set.mem_singleton_iff] at hresult
  subst result
  simpa [globalCausalRecordedState_revealed] using
    ReplaysCausalReveals.nil state.revealed

theorem globalCausalAttackerHashQueryFromHigh_redirect_replays
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (output : HashOutput)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .redirect output)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
  simp only [simulateQ_pure, WriterT.run_pure', support_pure,
    Set.mem_singleton_iff] at hresult
  subst result
  simpa using ReplaysCausalReveals.nil state.revealed

theorem globalCausalAttackerHashQueryFromHigh_fresh_replays
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .fresh)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
    simulate_eagerTrace_globalCausalHashQuery, support_map] at hresult
  obtain ⟨sample, _hsample, rfl⟩ := hresult
  rw [GlobalCausalHashState.setCache_revealed,
    globalCausalRecordedState_revealed]
  exact ReplaysCausalReveals.nil state.revealed

theorem globalCausalAttackerHashQueryFromHigh_reveal_replays
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .reveal index)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
    simulate_eagerTrace_globalCausalRevealHashQueryFromHigh] at hresult
  simp only [support_pure, Set.mem_singleton_iff] at hresult
  subst result
  apply ReplaysCausalReveals.reveal state.revealed _ index (table index) []
    (globalFilteredCausalRevealResultState secretKey input state index
      (table index) (Rom.hashOutputEquivDigestPair.symm
        (high index, table index))).revealed
  · exact globalFilteredCausalRevealResultState_transition secretKey input state
      index (table index) _
  · exact ReplaysCausalReveals.nil _

theorem globalCausalAttackerHashQueryFromHigh_probeThenFresh_replays
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (target : Digest)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .probeThenFresh index target)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
    table high secretKey input state index target hplan, support_map] at hresult
  obtain ⟨sample, _hsample, rfl⟩ := hresult
  apply ReplaysCausalReveals.probe state.revealed _ index target []
  rw [GlobalCausalHashState.setCache_revealed,
    globalCausalRecordedState_revealed]
  exact ReplaysCausalReveals.nil state.revealed

theorem simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_replays
    (table high : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  generalize hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
    plan
  cases plan with
  | cached output =>
      exact globalCausalAttackerHashQueryFromHigh_cached_replays table high
        secretKey input state output hplan result hresult
  | redirect output =>
      exact globalCausalAttackerHashQueryFromHigh_redirect_replays table high
        secretKey input state output hplan result hresult
  | fresh =>
      exact globalCausalAttackerHashQueryFromHigh_fresh_replays table high
        secretKey input state hplan result hresult
  | reveal index =>
      exact globalCausalAttackerHashQueryFromHigh_reveal_replays table high
        secretKey input state index hplan result hresult
  | probeThenFresh index target =>
      exact globalCausalAttackerHashQueryFromHigh_probeThenFresh_replays table
        high secretKey input state index target hplan result hresult

theorem relTriple_programmed_monitoredGlobalAttackerHashQuery_until_hit
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec)
    (rightState : GlobalMonitoredCausalState)
    (hstate : GlobalMonitoredFilteredStateRelation left right.1 leftCache
      rightState)
    (input : HashInput) :
    RelTriple
      ((randomOracle input).run leftCache)
      ((monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          ((globalCausalAttackerHashQueryFromHigh
            (globalChainValueHighTableOfEdges right.2)
              right.1.1.secretKey input).run causalState)).run).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredFilteredStateRelation left right.1 leftResult.2
            rightResult.2) ∨ rightResult.2.bad right.1.2) := by
  rcases hstate with
    ⟨monitor, hmonitor, hmonitorAgrees, hrevealed, hcausal, hretained⟩
  apply relTriple_monitorGlobalCausalTrace_of_filtered_until_hit left right.1
    _ _ rightState monitor hmonitor hmonitorAgrees hrevealed
  · exact relTriple_programmed_globalFilteredAttackerHashQuery_until_hit left
      right hrel hleftSupport hrightSupport leftCache rightState.causal
        hcausal hretained monitor hrevealed input
  · intro result hresult
    constructor
    · exact RevealProbeOracleSimulation.simulate_eagerTrace_support_traceAgrees
        right.1.2 _ result hresult
    · exact
        simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_replays
          right.1.2 (globalChainValueHighTableOfEdges right.2)
            right.1.1.secretKey input rightState.causal result hresult
  · intro result hresult
    exact simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_merkleRetained
      right.1.2 (globalChainValueHighTableOfEdges right.2)
        right.1.1.secretKey input rightState.causal hretained result hresult

theorem GlobalCausalHashState.recordReveal_transition
    (state : GlobalCausalHashState) (index : GlobalChainValueIndex)
    (value : Digest) :
    CausalRevealTransition state.revealed index value
      (state.recordReveal index value).revealed := by
  constructor
  · simp [GlobalCausalHashState.recordReveal]
  · intro candidate hne
    simp [GlobalCausalHashState.recordReveal, Function.update_of_ne hne]

theorem globalSignatureRevealResult_replays
    (key : ChainKey) (encoding : ChainIndex → Digit)
    (chains : List ChainIndex) (signature : Signature)
    (state : GlobalCausalHashState) :
    ReplaysCausalReveals state.revealed
      (globalSignatureRevealTrace table key encoding chains)
      (globalSignatureRevealResult table key encoding chains signature state).2.revealed := by
  induction chains generalizing signature state with
  | nil => exact ReplaysCausalReveals.nil state.revealed
  | cons chain chains ih =>
      let index : GlobalChainValueIndex := (chain, key, encoding chain)
      rw [globalSignatureRevealTrace, globalSignatureRevealResult]
      apply ReplaysCausalReveals.reveal state.revealed _ index (table index) _
        (state.recordReveal index (table index)).revealed
      · exact state.recordReveal_transition index (table index)
      · exact ih _ _

theorem globalSignatureFullRevealResult_replays
    (topSigned : TopIndex → Option (Randomness × Encoding))
    (request : SignRequest) (encoding : ChainIndex → Digit) (signature : Signature)
    (state : GlobalCausalHashState) :
    ReplaysCausalReveals state.revealed
      (globalSignatureFullRevealTrace table topSigned request encoding)
      (globalSignatureFullRevealResult table topSigned request encoding signature
        state).2.revealed := by
  unfold globalSignatureFullRevealTrace globalSignatureFullRevealResult
  cases topSigned (topKeyOf request.leafIndex) with
  | none => exact ReplaysCausalReveals.nil state.revealed
  | some signed =>
      exact (globalSignatureRevealResult_replays table (.inl request.leafIndex) encoding allChains
        signature state).append (globalSignatureRevealResult_replays table
          (.inr (topKeyOf request.leafIndex)) signed.2 allChains _ _)

theorem simulate_eagerTrace_globalFilteredCausalSigningAttempt_support_replays
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningAttempt keyView request randomness state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  unfold globalFilteredCausalSigningAttempt at hresult
  rw [simulateQ_bind, WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp,
    mem_support_bind_iff] at hresult
  obtain ⟨encodedTrace, hencodedTrace, hresult⟩ := hresult
  rw [support_map] at hencodedTrace
  obtain ⟨encoded, _hencoded, rfl⟩ := hencodedTrace
  simp only [List.nil_append] at hresult
  cases hdecode : TargetSum.decodeDigest encoded.1 with
  | none =>
      simp only [hdecode, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      exact ReplaysCausalReveals.nil state.revealed
  | some encoding =>
      rw [hdecode, simulateQ_bind, WriterT.run_bind',
        simulate_eagerTrace_revealGlobalSignature] at hresult
      simp only [pure_bind, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      simpa using globalSignatureFullRevealResult_replays table keyView.secretKey.topSigned
        request encoding
        (Concrete.CacheReplay.signWithEncoding keyView.cache keyView.secretKey
          request.leafIndex randomness encoding)
        ({ state with cache := encoded.2 } : GlobalCausalHashState)

theorem simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_support_replays
    (attempts trial : Nat) (base : Randomness) (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSignBoundedAttempts keyView request base attempts trial
          state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  induction attempts generalizing trial state result with
  | zero =>
      simp only [globalFilteredCausalSignBoundedAttempts, simulateQ_pure,
        WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact ReplaysCausalReveals.nil state.revealed
  | succ attempts ih =>
      rw [simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_succ,
        mem_support_bind_iff] at hresult
      obtain ⟨attemptResult, hattempt, hresult⟩ := hresult
      have hattemptReplay :=
        simulate_eagerTrace_globalFilteredCausalSigningAttempt_support_replays
          table keyView request _ state attemptResult hattempt
      cases hoption : attemptResult.1.1 with
      | some signature =>
          simp only [globalFilteredCausalSignTraceContinuation, hoption,
            support_pure, Set.mem_singleton_iff] at hresult
          subst result
          exact hattemptReplay
      | none =>
          simp only [globalFilteredCausalSignTraceContinuation, hoption,
            support_map] at hresult
          obtain ⟨rest, hrest, rfl⟩ := hresult
          exact hattemptReplay.append (ih (trial + 1) attemptResult.1.2 rest hrest)

theorem simulate_eagerTrace_globalFilteredCausalSigningQuery_support_replays
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningQuery keyView request state)).run)) :
    ReplaysCausalReveals state.revealed result.2 result.1.2.revealed := by
  obtain ⟨base, attemptResult, hattempt, rfl⟩ :=
    mem_support_globalFilteredCausalSigningQuery hresult
  exact
    simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_support_replays
      signingAttemptLimit 0 base table keyView request state attemptResult hattempt

theorem relTriple_programmed_monitoredGlobalSigningQuery
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support
      trajectoryProgrammedGlobalChainKeygen)
    (leftCache : QueryCache HashSpec)
    (rightState : GlobalMonitoredCausalState)
    (hstate : GlobalMonitoredFilteredStateRelation left right.1 leftCache
      rightState)
    (request : SignRequest) :
    RelTriple
      ((simulateQ romImpl
        (Concrete.scheme.sign
          (Concrete.materializePrecomputation left.cache left.secretKey)
          request.leafIndex request.message)).run leftCache)
      ((monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          (globalFilteredCausalSigningQuery right.1.1 request
            causalState)).run).run rightState)
      (fun leftResult rightResult =>
        (leftResult.1 = rightResult.1 ∧
          GlobalMonitoredFilteredStateRelation left right.1 leftResult.2
            rightResult.2) ∨ rightResult.2.bad right.1.2) := by
  rcases hstate with
    ⟨monitor, hmonitor, hmonitorAgrees, hrevealed, hcausal, hretained⟩
  apply relTriple_monitorGlobalCausalTrace_of_filtered_until_hit left right.1
    _ _ rightState monitor hmonitor hmonitorAgrees hrevealed
  · apply relTriple_post_mono
      (relTriple_programmed_globalFilteredCausalSigningQuery left right hrel
        hleftSupport hrightSupport leftCache rightState.causal hcausal request)
    intro leftResult rightResult hresult
    exact Or.inl hresult
  · intro result hresult
    constructor
    · exact RevealProbeOracleSimulation.simulate_eagerTrace_support_traceAgrees
        right.1.2 _ result hresult
    · exact
        simulate_eagerTrace_globalFilteredCausalSigningQuery_support_replays
          right.1.2 right.1.1 request rightState.causal result hresult
  · intro result hresult
    exact simulate_eagerTrace_globalFilteredCausalSigningQuery_merkleRetained
      right.1.2 right.1.1 request rightState.causal hretained result hresult

end XmssSecurity.CappedChain
end

end
