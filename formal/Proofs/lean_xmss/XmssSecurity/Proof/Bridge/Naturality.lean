module

public import XmssSecurity.Proof.ChainTableTrajectories
import all Init.Data.Array.Basic
public import XmssSecurity.Proof.BoundedFirstLaneCoupling
public import XmssSecurity.Proof.ForgeryCases

-- XmssSecurity/Proof/CappedGlobalKeygen.lean
section

@[expose] public section

/-!
# Key generation with every chain presampled

`GlobalChainValueIndex` names every chain value of key generation at both layers (a chain, a chain
key and a digit), and `globalKeygenChainValueTable` reads that table from key generation's cache.
Key generation (`actualGlobalChainKeygen`) equals in distribution the run that first walks every
chain, sampling and programming each fresh step, and then runs key generation from the warm cache
(`evalDist_actualGlobalChainKeygen_eq_programmedAllChainTrajectories`). The table this presampling
yields is uniform (`evalDist_programmedGlobalChainTrajectoryMaterial_table_eq_uniform`), and uniform
chain starts and chain outputs give the table and the outputs' high halves (`hashOutputHigh`) as an
independent uniform pair (`evalDist_globalChainKeygenRandomnessView_eq_independent`).
`coupledGlobalChainKeygen` and `ProgrammedGlobalChainKeygenRelation` set up the coupling of two key
generations over different tables that `CappedGlobalTreeCacheCorrespondence` and
`CappedGlobalCausalSetup` use.
-/

namespace XmssSecurity

def hashOutputHigh (output : HashOutput) : Digest :=
  (Rom.hashOutputEquivDigestPair output).1

end XmssSecurity

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

/-- A uniform pair is the applicative pair of independent uniform coordinates. -/
private theorem uniformSample_prod_evalDistEq_seq {A B : Type} [SampleableType A]
    [SampleableType B] :
    ($ᵗ (A × B)) =ᵈ (Prod.mk <$> ($ᵗ A) <*> ($ᵗ B)) :=
  .of_eq (by
    rw [SampleableType.uniformSample_prod_eq_bind, seq_eq_bind_map, bind_map_left]
    simp only [map_eq_bind_pure_comp, Function.comp_def])

/-- An applicative pair is congruent in its first coordinate. -/
private theorem prod_seq_evalDistEq_left {A B : Type} {a a' : ProbComp A} (h : a =ᵈ a')
    (b : ProbComp B) : (Prod.mk <$> a <*> b) =ᵈ (Prod.mk <$> a' <*> b) := by
  have hseq : ∀ x : ProbComp A, (Prod.mk <$> x <*> b) = (x >>= fun u => Prod.mk u <$> b) := by
    intro x
    rw [seq_eq_bind_map, bind_map_left]
  rw [hseq, hseq]
  exact h.bind_left _

/-- Every uniform sampler of a type is equal in distribution to every other. -/
private theorem uniformSample_evalDistEq_inst {A : Type} (i₁ i₂ : SampleableType A) :
    (@uniformSample A i₁) =ᵈ (@uniformSample A i₂) :=
  EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel i₁ i₂ p

abbrev GlobalChainValueIndex := ChainIndex × ChainValueIndex

noncomputable def globalKeygenChainValueTable
    (keygenCache : QueryCache HashSpec) (secretKey : SecretKey) :
    GlobalChainValueIndex → Digest := fun index =>
  keygenChainValueTable keygenCache secretKey index.1 index.2

noncomputable def globalChainInputProbe?
    (parameter : PublicParameter) (input : HashInput) :
    Option (GlobalChainValueIndex × Digest) :=
  if h : ∃ data : ChainKey × ChainIndex × ChainStep × Digest,
      input = Concrete.CacheView.keyChainInput parameter data.1 data.2.1
        data.2.2.1 data.2.2.2 then
    let data := h.choose
    some ((data.2.1, data.1, chainStepDigit data.2.2.1), data.2.2.2)
  else
    none

@[simp]
theorem globalChainInputProbe?_keyChainInput
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    globalChainInputProbe? parameter
      (Concrete.CacheView.keyChainInput parameter key chain step value) =
      some ((chain, key, chainStepDigit step), value) := by
  unfold globalChainInputProbe?
  split
  · rename_i h
    let chosen := h.choose
    have hchosen := h.choose_spec
    have heq := (Concrete.CacheView.keyChainInput_eq_iff parameter
      chosen.1 key chosen.2.1 chain chosen.2.2.1 step
        chosen.2.2.2 value).mp hchosen.symm
    obtain ⟨hkey, hchain, hstep, hvalue⟩ := heq
    simp only
    rw [hkey, hchain, hstep, hvalue]
  · rename_i h
    exact (h ⟨(key, chain, step, value), rfl⟩).elim

@[simp]
theorem globalChainInputProbe?_chainInput
    (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    globalChainInputProbe? parameter
      (Concrete.CacheView.chainInput parameter leafIndex chain step value) =
      some ((chain, .inl leafIndex, chainStepDigit step), value) :=
  globalChainInputProbe?_keyChainInput parameter (.inl leafIndex) chain step value

@[simp]
theorem globalChainInputProbe?_topChainInput
    (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    globalChainInputProbe? parameter
      (Concrete.CacheView.topChainInput parameter key chain step value) =
      some ((chain, .inr key, chainStepDigit step), value) :=
  globalChainInputProbe?_keyChainInput parameter (.inr key) chain step value

theorem globalChainInputProbe?_eq_none_of_atHashAddress
    (parameter : PublicParameter) (domain : HashDomain) (input : HashInput)
    (haddress : AtHashAddress parameter domain input)
    (hdomain : ∀ (key : ChainKey) chain step, key.chainDomain chain step ≠ domain) :
    globalChainInputProbe? parameter input = none := by
  unfold globalChainInputProbe?
  split
  · rename_i hexists
    obtain ⟨data, hdata⟩ := hexists
    exfalso
    apply hdomain data.1 data.2.1 data.2.2.1
    apply atHashAddress_unique parameter _ _ input _ haddress
    rw [hdata]
    exact Concrete.CacheView.keyChainInput_atHashAddress _ _ _ _ _
  · rfl

theorem globalChainInputProbe?_eq_none_of_tweakableHashInput
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hdomain : ∀ (key : ChainKey) chain step, key.chainDomain chain step ≠ domain) :
    globalChainInputProbe? parameter (tweakableHashInput parameter domain payload) = none :=
  globalChainInputProbe?_eq_none_of_atHashAddress parameter domain _
    ((atHashAddress_tweakableHashInput_iff parameter _ _ _).2 rfl) hdomain

abbrev GlobalChainEdgeIndex := ChainIndex × ChainEdgeIndex

noncomputable local instance globalPresamplingSampleableTable :
    SampleableType (GlobalChainValueIndex → Digest) :=
  SampleableType.ofFintype (GlobalChainValueIndex → Digest)

noncomputable local instance globalPresamplingSampleableSeeds :
    SampleableType (ChainKey → ChainIndex → Digest) :=
  SampleableType.ofFintype (ChainKey → ChainIndex → Digest)

noncomputable local instance globalPresamplingSampleableEdges :
    SampleableType (GlobalChainEdgeIndex → Digest) :=
  SampleableType.ofFintype (GlobalChainEdgeIndex → Digest)

structure ProgrammedGlobalChainKeygenView where
  publicKey : PublicKey
  secretKey : SecretKey
  cache : QueryCache HashSpec
  table : GlobalChainValueIndex → Digest

/-- A key generation view with a table of chain values: the right side of the keygen coupling. -/
abbrev KeygenViewWithBase := ProgrammedGlobalChainKeygenView × (GlobalChainValueIndex → Digest)

/-- A `KeygenViewWithBase` with a table of chain step outputs. -/
abbrev KeygenViewWithBaseHigh := KeygenViewWithBase × (GlobalChainEdgeIndex → Digest)

def globalChainTableEdgeInput
    (parameter : PublicParameter) (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) : HashInput :=
  Concrete.CacheView.keyChainInput parameter edge.2.1 edge.1 edge.2.2
    (table (edge.1, edge.2.1, chainStepDigit edge.2.2))

def globalChainTableEdgeTarget
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) : Digest :=
  table (edge.1, edge.2.1, chainStepNextDigit edge.2.2)

def GlobalChainTableSeedsMatch
    (secretKey : SecretKey) (table : GlobalChainValueIndex → Digest) : Prop :=
  ∀ key chain,
    secretKey.keyChainStart key chain =
      table (chain, key, ⟨0, by simp [chainLength]⟩)

def GlobalChainTableEdgesMatch
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (table : GlobalChainValueIndex → Digest) : Prop :=
  ∀ edge, ∃ output,
    cache (globalChainTableEdgeInput parameter table edge) = some output ∧
      truncateHash output = globalChainTableEdgeTarget table edge

theorem GlobalChainTableEdgesMatch.mono
    {cache larger : QueryCache HashSpec} {parameter : PublicParameter}
    {table : GlobalChainValueIndex → Digest}
    (hmatch : GlobalChainTableEdgesMatch cache parameter table)
    (hle : cache ≤ larger) :
    GlobalChainTableEdgesMatch larger parameter table := by
  intro edge
  obtain ⟨output, hcached, htarget⟩ := hmatch edge
  exact ⟨output, hle hcached, htarget⟩

def globalChainTableSeedTargets
    (table : GlobalChainValueIndex → Digest) : ChainKey → ChainIndex → Digest :=
  fun key chain => table (chain, key, ⟨0, by simp [chainLength]⟩)

/-- A global chain table is equivalently all chain seeds and all positive edge coordinates. -/
def globalChainTableMaterialEquiv :
    (GlobalChainValueIndex → Digest) ≃
      ((ChainKey → ChainIndex → Digest) × (GlobalChainEdgeIndex → Digest)) where
  toFun table := (globalChainTableSeedTargets table, globalChainTableEdgeTarget table)
  invFun material index :=
    if hzero : index.2.2.val = 0 then
      material.1 index.2.1 index.1
    else
      material.2
        (index.1, index.2.1, ⟨index.2.2.val - 1, by
          have hdigit := index.2.2.isLt
          omega⟩)
  left_inv table := by
    funext index
    by_cases hzero : index.2.2.val = 0
    · simp only [hzero, ↓reduceDIte, globalChainTableSeedTargets]
      apply congrArg table
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      exact Fin.ext hzero.symm
    · simp only [hzero, ↓reduceDIte, globalChainTableEdgeTarget]
      apply congrArg table
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      apply Fin.ext
      simp [chainStepNextDigit]
      omega
  right_inv material := by
    apply Prod.ext
    · funext key chain
      simp [globalChainTableSeedTargets]
    · funext edge
      simp only [globalChainTableEdgeTarget]
      have hpositive : (chainStepNextDigit edge.2.2).val ≠ 0 := by
        simp [chainStepNextDigit]
      simp only [hpositive, ↓reduceDIte]
      apply congrArg material.2
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      apply Fin.ext
      simp [chainStepNextDigit]

noncomputable def independentGlobalChainTableMaterial :
    ProbComp ((ChainKey → ChainIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) :=
  Prod.mk <$> ($ᵗ (ChainKey → ChainIndex → Digest)) <*>
    ($ᵗ (GlobalChainEdgeIndex → Digest))

theorem evalDist_split_uniformGlobalChainTable_eq_independent :
    (globalChainTableMaterialEquiv <$>
        ($ᵗ (GlobalChainValueIndex → Digest))) =ᵈ independentGlobalChainTableMaterial := by
  calc
    (globalChainTableMaterialEquiv <$> ($ᵗ (GlobalChainValueIndex → Digest))) =ᵈ
        ($ᵗ ((ChainKey → ChainIndex → Digest) × (GlobalChainEdgeIndex → Digest))) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective
        globalChainTableMaterialEquiv.bijective
    _ =ᵈ independentGlobalChainTableMaterial := uniformSample_prod_evalDistEq_seq

noncomputable def allChains : List ChainIndex :=
  Finset.univ.toList

theorem allChains_nodup : allChains.Nodup :=
  Finset.nodup_toList _

theorem mem_allChains (chain : ChainIndex) : chain ∈ allChains := by
  simp [allChains]

noncomputable local instance : SampleableType (TopIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (TopIndex → ChainIndex → Digest)

/-- Both layers' chain starts, as one table. -/
noncomputable def Concrete.sampleChainStarts : ProbComp (ChainKey → ChainIndex → Digest) := do
  let secret ← Concrete.sampleSecret
  let topSecret ← Concrete.sampleTopSecret
  pure (Sum.elim secret topSecret)

attribute [local semireducible] Concrete.sampleTopSecret in
theorem Concrete.sampleTopSecret_eq :
    Concrete.sampleTopSecret = $ᵗ (TopIndex → ChainIndex → Digest) := rfl

theorem Concrete.evalDist_sampleChainStarts_eq_uniform :
    Concrete.sampleChainStarts =ᵈ ($ᵗ (ChainKey → ChainIndex → Digest)) := by
  have hmap : Concrete.sampleChainStarts =
      (fun pair : (LeafIndex → ChainIndex → Digest) × (TopIndex → ChainIndex → Digest) =>
        Sum.elim pair.1 pair.2) <$>
        (Prod.mk <$> Concrete.sampleSecret <*> ($ᵗ (TopIndex → ChainIndex → Digest))) := by
    rw [← Concrete.sampleTopSecret_eq]
    simp [Concrete.sampleChainStarts, seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc]
  have hsecret : Concrete.sampleSecret =ᵈ ($ᵗ (LeafIndex → ChainIndex → Digest)) :=
    (EvalDistEq.of_eq Concrete.sampleSecret_eq).trans (uniformSample_evalDistEq_inst _ _)
  rw [hmap]
  exact ((((prod_seq_evalDistEq_left hsecret _).trans uniformSample_prod_evalDistEq_seq.symm).map
    _).trans (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (Equiv.sumArrowEquivProdArrow LeafIndex TopIndex (ChainIndex → Digest)).symm.bijective)).trans
    (uniformSample_evalDistEq_inst _ _)

/-- The secret key of key generation with chain starts `start` and top signatures `topSigned`. -/
def startSecretKey (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) : SecretKey :=
  SecretKey.withoutPrecomputation parameter (fun leafIndex => start (.inl leafIndex))
    (fun key => start (.inr key)) topSigned

@[simp] theorem startSecretKey_keyChainStart (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) :
    (startSecretKey parameter start topSigned).keyChainStart = start := by
  funext key
  cases key <;> rfl

@[simp] theorem startSecretKey_keyChainStart_apply (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) (key : ChainKey) (chain : ChainIndex) :
    (startSecretKey parameter start topSigned).keyChainStart key chain = start key chain := by
  cases key <;> rfl

@[simp] theorem startSecretKey_parameter (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) :
    (startSecretKey parameter start topSigned).parameter = parameter := rfl

noncomputable def actualGlobalChainKeygen :
    ProbComp ProgrammedGlobalChainKeygenView := do
  let keyResult ← (simulateQ romImpl Concrete.keygen).run ∅
  return {
    publicKey := keyResult.1.1
    secretKey := keyResult.1.2
    cache := keyResult.2
    table := globalKeygenChainValueTable keyResult.2 keyResult.1.2
  }

theorem actualGlobalChainKeygen_support_table
    (result : ProgrammedGlobalChainKeygenView)
    (hresult : result ∈ support actualGlobalChainKeygen) :
    globalKeygenChainValueTable result.cache result.secretKey = result.table := by
  unfold actualGlobalChainKeygen at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨keyResult, _hkeyResult, hpure⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  rfl

/-- The key generation view of a run of key generation's honest computation. -/
noncomputable def keygenViewOfRun (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest)
    (run : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) :
    ProgrammedGlobalChainKeygenView where
  publicKey := ⟨run.1.1, parameter⟩
  secretKey := startSecretKey parameter start run.1.2
  cache := run.2
  table := globalKeygenChainValueTable run.2 (startSecretKey parameter start run.1.2)

noncomputable def explicitGlobalChainKeygen :
    ProbComp ProgrammedGlobalChainKeygenView := do
  let parameter ← Concrete.samplePublicParameter
  let start ← Concrete.sampleChainStarts
  let topBase ← Concrete.sampleTopBase
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter start topBase)).run ∅
  pure (keygenViewOfRun parameter start run)

theorem evalDist_actualGlobalChainKeygen_eq_explicit :
    actualGlobalChainKeygen =ᵈ explicitGlobalChainKeygen := by
  have hlift : ∀ {α : Type} (computation : ProbComp α),
      (simulateQ romImpl (liftM computation)).run ∅ =
        (fun value => (value, ∅)) <$> computation := fun computation => by
    simpa only [romImpl] using
      (roSim.run_liftM (randomOracle : QueryImpl HashSpec
        (StateT (QueryCache HashSpec) ProbComp)) computation ∅)
  unfold actualGlobalChainKeygen explicitGlobalChainKeygen Concrete.keygen
    Concrete.sampleChainStarts
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc,
    pure_bind, hlift, map_eq_bind_pure_comp, Function.comp_apply]
  apply EvalDistEq.bind_right
  intro parameter
  apply EvalDistEq.bind_right
  intro secret
  apply EvalDistEq.bind_right
  intro topSecret
  apply EvalDistEq.bind_right
  intro topBase
  have hhonest :
      simulateQ romImpl
          (liftM (Concrete.honestKeygen parameter secret topSecret
            (fun key _ => pure (topBase key)) : OracleComp HashSpec _)) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.honestKeygen parameter secret topSecret
            (fun key _ => pure (topBase key)) : OracleComp HashSpec _) := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) _
  rw [hhonest]
  rfl

noncomputable def globalChainEdgeHighTableOfCache
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (table : GlobalChainValueIndex → Digest) :
    GlobalChainEdgeIndex → Digest := fun edge =>
  match cache (globalChainTableEdgeInput parameter table edge) with
  | none => 0
  | some output => XmssSecurity.hashOutputHigh output

def globalChainEdgeOutputFromHigh
    (high : GlobalChainEdgeIndex → Digest)
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) : HashOutput :=
  Rom.hashOutputEquivDigestPair.symm
    (high edge, globalChainTableEdgeTarget table edge)

theorem globalChainEdgeOutputFromHigh_eq_cached
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (table : GlobalChainValueIndex → Digest)
    (edge : GlobalChainEdgeIndex) (output : HashOutput)
    (hcache : cache (globalChainTableEdgeInput parameter table edge) =
      some output)
    (htarget : truncateHash output = globalChainTableEdgeTarget table edge) :
    globalChainEdgeOutputFromHigh
        (globalChainEdgeHighTableOfCache cache parameter table) table edge =
      output := by
  simp [globalChainEdgeOutputFromHigh, globalChainEdgeHighTableOfCache,
    hcache, XmssSecurity.hashOutputHigh, ← htarget]
  exact Rom.hashOutputEquivDigestPair.symm_apply_apply output

theorem globalChainEdgeHighTableOfCache_mono
    (cache larger : QueryCache HashSpec) (parameter : PublicParameter)
    (table : GlobalChainValueIndex → Digest)
    (hmatches : GlobalChainTableEdgesMatch cache parameter table)
    (hle : cache ≤ larger) :
    globalChainEdgeHighTableOfCache cache parameter table =
      globalChainEdgeHighTableOfCache larger parameter table := by
  funext edge
  obtain ⟨output, hcache, _htarget⟩ := hmatches edge
  have hlarger := hle hcache
  simp [globalChainEdgeHighTableOfCache, hcache, hlarger]

abbrev GlobalChainEdgeOutputTable := GlobalChainEdgeIndex → HashOutput

def outputChainSteps : List ChainStep :=
  List.ofFn (id : ChainStep → ChainStep)

theorem outputChainSteps_nodup : outputChainSteps.Nodup :=
  List.nodup_ofFn.mpr Function.injective_id

theorem mem_outputChainSteps (step : ChainStep) :
    step ∈ outputChainSteps := by
  simp [outputChainSteps]

theorem outputChainSteps_length :
    outputChainSteps.length = chainLength - 1 := by
  simp [outputChainSteps, ChainStep]

noncomputable def globalOutputEdgeOrder : List GlobalChainEdgeIndex :=
  allChains ×ˢ (allChainKeys ×ˢ outputChainSteps)

theorem globalOutputEdgeOrder_nodup : globalOutputEdgeOrder.Nodup :=
  allChains_nodup.product (allChainKeys_nodup.product outputChainSteps_nodup)

theorem mem_globalOutputEdgeOrder (edge : GlobalChainEdgeIndex) :
    edge ∈ globalOutputEdgeOrder := by
  rcases edge with ⟨chain, key, step⟩
  exact List.mem_product.mpr ⟨mem_allChains chain,
    List.mem_product.mpr ⟨mem_allChainKeys key,
      mem_outputChainSteps step⟩⟩

theorem globalOutputEdgeOrder_length :
    globalOutputEdgeOrder.length =
      allChains.length * (allChainKeys.length * (chainLength - 1)) := by
  rw [globalOutputEdgeOrder, List.length_product,
    List.length_product, outputChainSteps_length]

noncomputable def globalChainEdgeOutputTableOfOutputTape
    (outputs : List HashOutput) : GlobalChainEdgeOutputTable :=
  finiteTableOfTape globalOutputEdgeOrder globalOutputEdgeOrder_nodup
    mem_globalOutputEdgeOrder outputs

@[simp]
theorem globalChainEdgeOutputTableOfOutputTape_map
    (table : GlobalChainEdgeOutputTable) :
    globalChainEdgeOutputTableOfOutputTape
      (globalOutputEdgeOrder.map table) = table :=
  finiteTableOfTape_map globalOutputEdgeOrder globalOutputEdgeOrder_nodup
    mem_globalOutputEdgeOrder table

theorem evalDist_globalChainEdgeOutputTableOfOutputTape_uniformSnoc_eq_uniform :
    (globalChainEdgeOutputTableOfOutputTape <$>
      uniformSnocList HashOutput globalOutputEdgeOrder.length) =ᵈ
    ($ᵗ GlobalChainEdgeOutputTable) :=
  (evalDist_finiteTableOfTape_uniformSnoc_eq_uniform globalOutputEdgeOrder
    globalOutputEdgeOrder_nodup mem_globalOutputEdgeOrder).trans
    (uniformSample_evalDistEq_inst _ _)

def trajectoryChainSteps : List ChainStep :=
  (List.ofFn (id : ChainStep → ChainStep)).reverse

theorem trajectoryChainSteps_nodup : trajectoryChainSteps.Nodup := by
  unfold trajectoryChainSteps
  rw [List.nodup_reverse]
  exact List.nodup_ofFn.mpr Function.injective_id

theorem mem_trajectoryChainSteps (step : ChainStep) :
    step ∈ trajectoryChainSteps := by
  simp [trajectoryChainSteps]

theorem trajectoryChainSteps_length :
    trajectoryChainSteps.length = chainLength - 1 := by
  simp [trajectoryChainSteps, ChainStep]

noncomputable def globalTrajectoryEdgeOrder : List GlobalChainEdgeIndex :=
  allChains ×ˢ (allChainKeys ×ˢ trajectoryChainSteps)

theorem globalTrajectoryEdgeOrder_nodup :
    globalTrajectoryEdgeOrder.Nodup :=
  allChains_nodup.product
    (allChainKeys_nodup.product trajectoryChainSteps_nodup)

theorem mem_globalTrajectoryEdgeOrder (edge : GlobalChainEdgeIndex) :
    edge ∈ globalTrajectoryEdgeOrder := by
  rcases edge with ⟨chain, key, step⟩
  exact List.mem_product.mpr ⟨mem_allChains chain,
    List.mem_product.mpr ⟨mem_allChainKeys key,
      mem_trajectoryChainSteps step⟩⟩

theorem globalTrajectoryEdgeOrder_length :
    globalTrajectoryEdgeOrder.length =
      allChains.length * (allChainKeys.length * (chainLength - 1)) := by
  rw [globalTrajectoryEdgeOrder, List.length_product,
    List.length_product, trajectoryChainSteps_length]

noncomputable def globalChainEdgeOutputTableOfTape
    (outputs : List HashOutput) : GlobalChainEdgeOutputTable :=
  finiteTableOfTape globalTrajectoryEdgeOrder
    globalTrajectoryEdgeOrder_nodup mem_globalTrajectoryEdgeOrder outputs

@[simp]
theorem globalChainEdgeOutputTableOfTape_map
    (table : GlobalChainEdgeOutputTable) :
    globalChainEdgeOutputTableOfTape
      (globalTrajectoryEdgeOrder.map table) = table :=
  finiteTableOfTape_map globalTrajectoryEdgeOrder
    globalTrajectoryEdgeOrder_nodup mem_globalTrajectoryEdgeOrder table

noncomputable local instance outputTableSampleable :
    SampleableType GlobalChainEdgeOutputTable :=
  SampleableType.ofFintype GlobalChainEdgeOutputTable

noncomputable local instance secretTableSampleable :
    SampleableType (ChainKey → ChainIndex → Digest) :=
  SampleableType.ofFintype (ChainKey → ChainIndex → Digest)

noncomputable local instance highTableSampleable :
    SampleableType (GlobalChainEdgeIndex → Digest) :=
  SampleableType.ofFintype (GlobalChainEdgeIndex → Digest)

noncomputable def globalChainValueTableOfRandomness
    (randomness : (ChainKey → ChainIndex → Digest) ×
      GlobalChainEdgeOutputTable) :
    GlobalChainValueIndex → Digest :=
  globalChainTableMaterialEquiv.symm
    (randomness.1, fun edge => truncateHash (randomness.2 edge))

def globalChainHighTableOfRandomness
    (randomness : (ChainKey → ChainIndex → Digest) ×
      GlobalChainEdgeOutputTable) :
    GlobalChainEdgeIndex → Digest :=
  fun edge => hashOutputHigh (randomness.2 edge)

noncomputable def globalChainKeygenRandomnessView
    (randomness : (ChainKey → ChainIndex → Digest) ×
      GlobalChainEdgeOutputTable) :
    (GlobalChainValueIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest) :=
  (globalChainValueTableOfRandomness randomness,
    globalChainHighTableOfRandomness randomness)

noncomputable def globalChainKeygenRandomnessOfView
    (view : (GlobalChainValueIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) :
    (ChainKey → ChainIndex → Digest) × GlobalChainEdgeOutputTable :=
  let material := globalChainTableMaterialEquiv view.1
  (material.1, fun edge =>
    Rom.hashOutputEquivDigestPair.symm (view.2 edge, material.2 edge))

theorem globalChainKeygenRandomnessOfView_view
    (randomness : (ChainKey → ChainIndex → Digest) ×
      GlobalChainEdgeOutputTable) :
    globalChainKeygenRandomnessOfView
      (globalChainKeygenRandomnessView randomness) = randomness := by
  apply Prod.ext
  · change (globalChainTableMaterialEquiv
        (globalChainTableMaterialEquiv.symm
          (randomness.1, fun edge => truncateHash (randomness.2 edge)))).1 =
      randomness.1
    exact congrArg Prod.fst (globalChainTableMaterialEquiv.apply_symm_apply
      (randomness.1, fun edge => truncateHash (randomness.2 edge)))
  · funext edge
    have hmaterial := globalChainTableMaterialEquiv.apply_symm_apply
      (randomness.1, fun edge => truncateHash (randomness.2 edge))
    have hlow := congrFun (congrArg Prod.snd hmaterial) edge
    change Rom.hashOutputEquivDigestPair.symm
        (hashOutputHigh (randomness.2 edge),
          (globalChainTableMaterialEquiv
            (globalChainTableMaterialEquiv.symm
              (randomness.1, fun edge => truncateHash (randomness.2 edge)))).2
                edge) = randomness.2 edge
    rw [hlow]
    exact Rom.hashOutputEquivDigestPair.symm_apply_apply (randomness.2 edge)

theorem globalChainKeygenRandomnessView_ofView
    (view : (GlobalChainValueIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) :
    globalChainKeygenRandomnessView
      (globalChainKeygenRandomnessOfView view) = view := by
  apply Prod.ext
  · change globalChainTableMaterialEquiv.symm
        ((globalChainTableMaterialEquiv view.1).1, fun edge =>
          truncateHash (Rom.hashOutputEquivDigestPair.symm
            (view.2 edge, (globalChainTableMaterialEquiv view.1).2 edge))) = view.1
    have hlow : (fun edge =>
        truncateHash (Rom.hashOutputEquivDigestPair.symm
          (view.2 edge, (globalChainTableMaterialEquiv view.1).2 edge))) =
        (globalChainTableMaterialEquiv view.1).2 := by
      funext edge
      exact congrArg Prod.snd
        (Rom.hashOutputEquivDigestPair.apply_symm_apply
          (view.2 edge, (globalChainTableMaterialEquiv view.1).2 edge))
    rw [hlow, globalChainTableMaterialEquiv.symm_apply_apply]
  · funext edge
    exact congrArg Prod.fst
      (Rom.hashOutputEquivDigestPair.apply_symm_apply
        (view.2 edge, (globalChainTableMaterialEquiv view.1).2 edge))

theorem globalChainKeygenRandomnessView_bijective :
    Function.Bijective globalChainKeygenRandomnessView := by
  constructor
  · intro left right heq
    rw [← globalChainKeygenRandomnessOfView_view left,
      ← globalChainKeygenRandomnessOfView_view right, heq]
  · intro view
    exact ⟨globalChainKeygenRandomnessOfView view,
      globalChainKeygenRandomnessView_ofView view⟩

noncomputable def independentGlobalChainValueTable :
    ProbComp (GlobalChainValueIndex → Digest) :=
  $ᵗ (GlobalChainValueIndex → Digest)

noncomputable def independentGlobalChainHigh :
    ProbComp (GlobalChainEdgeIndex → Digest) :=
  $ᵗ (GlobalChainEdgeIndex → Digest)

theorem independentGlobalChainValueTable_eq_uniform :
    independentGlobalChainValueTable =
      ($ᵗ (GlobalChainValueIndex → Digest)) := rfl

noncomputable def independentGlobalChainTableHigh :
    ProbComp ((GlobalChainValueIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) := do
  let table ← independentGlobalChainValueTable
  let high ← independentGlobalChainHigh
  pure (table, high)

noncomputable def uniformGlobalChainKeygenRandomness :
    ProbComp ((ChainKey → ChainIndex → Digest) ×
      GlobalChainEdgeOutputTable) :=
  Prod.mk <$> Concrete.sampleChainStarts <*>
    ($ᵗ GlobalChainEdgeOutputTable)

theorem evalDist_uniformGlobalChainKeygenRandomness_eq_uniform :
    uniformGlobalChainKeygenRandomness =ᵈ
      ($ᵗ ((ChainKey → ChainIndex → Digest) × GlobalChainEdgeOutputTable)) := by
  rw [uniformGlobalChainKeygenRandomness]
  exact (prod_seq_evalDistEq_left Concrete.evalDist_sampleChainStarts_eq_uniform _).trans
    uniformSample_prod_evalDistEq_seq.symm

theorem evalDist_uniformGlobalChainKeygenRandomness_eq_independent :
    (globalChainKeygenRandomnessView <$>
      ($ᵗ ((ChainKey → ChainIndex → Digest) ×
        GlobalChainEdgeOutputTable))) =ᵈ
    independentGlobalChainTableHigh := by
  calc
    (globalChainKeygenRandomnessView <$>
        ($ᵗ ((ChainKey → ChainIndex → Digest) × GlobalChainEdgeOutputTable))) =ᵈ
        ($ᵗ ((GlobalChainValueIndex → Digest) × (GlobalChainEdgeIndex → Digest))) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective
        globalChainKeygenRandomnessView_bijective
    _ =ᵈ independentGlobalChainTableHigh := by
      unfold independentGlobalChainTableHigh independentGlobalChainValueTable
        independentGlobalChainHigh
      rw [SampleableType.uniformSample_prod_eq_bind]

theorem evalDist_globalChainKeygenRandomnessView_eq_independent :
    (globalChainKeygenRandomnessView <$>
      uniformGlobalChainKeygenRandomness) =ᵈ
    independentGlobalChainTableHigh := by
  calc
    _ =ᵈ (globalChainKeygenRandomnessView <$>
          ($ᵗ ((ChainKey → ChainIndex → Digest) ×
            GlobalChainEdgeOutputTable))) :=
      evalDist_uniformGlobalChainKeygenRandomness_eq_uniform.map _
    _ =ᵈ _ := evalDist_uniformGlobalChainKeygenRandomness_eq_independent

abbrev AllChainTrajectories := ChainIndex → List FullChainTrajectory

noncomputable def globalChainValueTableOfTrajectories
    (trajectories : AllChainTrajectories) :
    GlobalChainValueIndex → Digest := fun index =>
  chainValueTableOfList (trajectories index.1) index.2

noncomputable def Concrete.allChainTrajectoriesFromCache
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    QueryCache HashSpec → List ChainIndex →
      ProbComp (AllChainTrajectories × QueryCache HashSpec)
  | cache, [] => pure (fun _ => [], cache)
  | cache, chain :: chains => do
      let first ← Concrete.fixedSeedChainTrajectoriesFromCache parameter start
        chain (chainLength - 1) cache allChainKeys
      let rest ← Concrete.allChainTrajectoriesFromCache parameter start
        first.2 chains
      pure (Function.update rest.1 chain first.1, rest.2)

@[simp]
theorem Concrete.allChainTrajectoriesFromCache_nil
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) :
    Concrete.allChainTrajectoriesFromCache parameter start cache [] =
      pure (fun _ => [], cache) := rfl

theorem Concrete.allChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) (chain : ChainIndex)
    (chains : List ChainIndex) :
    Concrete.allChainTrajectoriesFromCache parameter start cache
      (chain :: chains) = (do
        let first ← Concrete.fixedSeedChainTrajectoriesFromCache parameter start
          chain (chainLength - 1) cache allChainKeys
        let rest ← Concrete.allChainTrajectoriesFromCache parameter start
          first.2 chains
        pure (Function.update rest.1 chain first.1, rest.2)) := rfl

theorem Concrete.allChainTrajectoriesFromCache_support_info
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (result : AllChainTrajectories × QueryCache HashSpec),
      chains.Nodup →
      result ∈ support
        (Concrete.allChainTrajectoriesFromCache parameter start cache chains) →
      cache ≤ result.2 ∧
        ∀ chain ∈ chains,
          (result.1 chain).length = Fintype.card ChainKey ∧
            ∀ largerCache : QueryCache HashSpec, result.2 ≤ largerCache →
            List.Forall₂
              (fun key trajectory =>
                evalWithAnswerFn (Concrete.CacheReplay.answerFn largerCache)
                  (Concrete.chainTrajectory parameter key chain 0
                    (chainLength - 1) (start key chain)) = trajectory)
              allChainKeys (result.1 chain) := by
  intro chains
  induction chains with
  | nil =>
      intro cache result _hnodup hresult
      simp only [Concrete.allChainTrajectoriesFromCache_nil, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨le_rfl, by simp⟩
  | cons chain chains ih =>
      intro cache result hnodup hresult
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [Concrete.allChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      have hfirstInfo :=
        Concrete.fixedSeedChainTrajectoriesFromCache_support_info parameter
          start chain (chainLength - 1) allChainKeys cache first hfirst
      have hrestInfo := ih first.2 rest htailNodup hrest
      constructor
      · exact hfirstInfo.1.trans hrestInfo.1
      · intro selected hselected
        by_cases heq : selected = chain
        · subst selected
          simp only [Function.update_self]
          constructor
          · simpa [allChainKeys_length] using hfirstInfo.2.1
          · intro largerCache hlarger
            exact
              Concrete.fixedSeedChainTrajectoriesFromCache_replay_in_largerCache
                parameter start chain (chainLength - 1) allChainKeys cache first
                  largerCache hfirst (hrestInfo.1.trans hlarger)
        · have htail : selected ∈ chains := by
            simpa [heq] using hselected
          simp only [Function.update_of_ne heq]
          exact hrestInfo.2 selected htail

theorem chainValueTableOfList_eq_keygenChainValueTable_of_replay
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (cache : QueryCache HashSpec)
    (trajectories : List FullChainTrajectory)
    (hlength : trajectories.length = Fintype.card ChainKey)
    (hreplay : List.Forall₂
      (fun key trajectory =>
        evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
          (Concrete.chainTrajectory parameter key chain 0
            (chainLength - 1) (start key chain)) = trajectory)
      allChainKeys trajectories)
    (secretKey : SecretKey) (hparameter : secretKey.parameter = parameter)
    (hstart : secretKey.keyChainStart = start) :
    chainValueTableOfList trajectories = keygenChainValueTable cache secretKey chain := by
  funext index
  unfold chainValueTableOfList
  split
  · rename_i htableLength
    let position := chainKeyPosition index.1
    have htrajectoryPosition : position.val < trajectories.length := by
      rw [← htableLength]
      exact position.isLt
    have hpair := hreplay.get position.isLt htrajectoryPosition
    have hkey : allChainKeys.get position = index.1 :=
      allChainKeys_get_chainKeyPosition index.1
    rw [hkey] at hpair
    have hvalue := congrArg
      (fun trajectory : FullChainTrajectory =>
        trajectory[index.2.val]'(by
          have hdigit := index.2.isLt
          omega)) hpair
    rw [Concrete.chainTrajectory_getElem] at hvalue
    rw [keygenChainValueTable, hparameter, hstart]
    exact hvalue.symm
  · rename_i htableLength
    exact (htableLength (allChainKeys_length.trans hlength.symm)).elim

theorem Concrete.allChainTrajectoriesFromCache_globalTable_eq
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (result : AllChainTrajectories × QueryCache HashSpec)
    (largerCache : QueryCache HashSpec)
    (hresult : result ∈ support
      (Concrete.allChainTrajectoriesFromCache parameter start ∅ allChains))
    (hle : result.2 ≤ largerCache)
    (secretKey : SecretKey) (hparameter : secretKey.parameter = parameter)
    (hstart : secretKey.keyChainStart = start) :
    globalChainValueTableOfTrajectories result.1 =
      globalKeygenChainValueTable largerCache secretKey := by
  have hinfo := Concrete.allChainTrajectoriesFromCache_support_info parameter
    start allChains ∅ result allChains_nodup hresult
  funext index
  have hchainInfo := hinfo.2 index.1 (mem_allChains index.1)
  have hlocal := chainValueTableOfList_eq_keygenChainValueTable_of_replay
    parameter start index.1 largerCache (result.1 index.1) hchainInfo.1
      (hchainInfo.2 largerCache hle) secretKey hparameter hstart
  exact congrFun hlocal index.2

def AllChainAddressesAbsent
    (parameter : PublicParameter) (chains : List ChainIndex)
    (cache : QueryCache HashSpec) : Prop :=
  ∀ chain ∈ chains, ∀ (key : ChainKey) step input,
    AtHashAddress parameter (key.chainDomain chain step) input →
      cache input = none

theorem Concrete.fixedSeedChainTrajectories_preserves_otherChain_none
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (selected other : ChainIndex) (hne : selected ≠ other)
    (steps : Nat) (keys : List ChainKey) (cache : QueryCache HashSpec)
    (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec)
    (hresult : result ∈ support
      (Concrete.fixedSeedChainTrajectoriesFromCache parameter start selected
        steps cache keys))
    (key : ChainKey) (step : ChainStep) (input : HashInput)
    (haddress : AtHashAddress parameter (key.chainDomain other step) input)
    (habsent : cache input = none) :
    result.2 input = none := by
  induction keys generalizing cache result with
  | nil =>
      simp only [Concrete.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact habsent
  | cons firstKey keys ih =>
      rw [Concrete.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      apply ih first.2 rest hrest
      apply Concrete.CacheReplay.cache_none_of_zero_query_bound
        (Concrete.chainTrajectory parameter firstKey selected 0 steps
          (start firstKey selected)) input cache first.2 first.1
      · apply OracleComp.IsQueryBoundP.of_imp
          (p' := AtHashAddress parameter (key.chainDomain other step))
        · intro candidate heq
          subst candidate
          exact haddress
        · apply Concrete.chainTrajectory_queryBound_zero_of_avoids
          intro offset hoffset hvalid heq
          exact hne (ChainKey.chainDomain_injective heq).2.1
      · exact habsent
      · exact hfirst

noncomputable def programmedAllChainTrajectoriesFromCache
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    QueryCache HashSpec → List ChainIndex →
      ProbComp (AllChainTrajectories × QueryCache HashSpec)
  | cache, [] => pure (fun _ => [], cache)
  | cache, chain :: chains => do
      let first ← programmedFixedSeedChainTrajectoriesFromCache parameter start
        chain (chainLength - 1) cache allChainKeys
      let rest ← programmedAllChainTrajectoriesFromCache parameter start
        first.2 chains
      pure (Function.update rest.1 chain first.1, rest.2)

@[simp]
theorem programmedAllChainTrajectoriesFromCache_nil
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) :
    programmedAllChainTrajectoriesFromCache parameter start cache [] =
      pure (fun _ => [], cache) := rfl

theorem programmedAllChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) (chain : ChainIndex)
    (chains : List ChainIndex) :
    programmedAllChainTrajectoriesFromCache parameter start cache
      (chain :: chains) = (do
        let first ← programmedFixedSeedChainTrajectoriesFromCache parameter
          start chain (chainLength - 1) cache allChainKeys
        let rest ← programmedAllChainTrajectoriesFromCache parameter start
          first.2 chains
        pure (Function.update rest.1 chain first.1, rest.2)) := rfl

theorem evalDist_allChainTrajectories_eq_programmed
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec),
      chains.Nodup → AllChainAddressesAbsent parameter chains cache →
      (Concrete.allChainTrajectoriesFromCache parameter start cache
        chains) =ᵈ
      (programmedAllChainTrajectoriesFromCache parameter start cache
        chains) := by
  intro chains
  induction chains with
  | nil =>
      intro cache _hnodup _habsent
      simp
  | cons chain chains ih =>
      intro cache hnodup habsent
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [Concrete.allChainTrajectoriesFromCache_cons,
        programmedAllChainTrajectoriesFromCache_cons]
      let actualFirst := Concrete.fixedSeedChainTrajectoriesFromCache parameter
        start chain (chainLength - 1) cache allChainKeys
      let programmedFirst := programmedFixedSeedChainTrajectoriesFromCache
        parameter start chain (chainLength - 1) cache allChainKeys
      have hfirst : actualFirst =ᵈ programmedFirst := by
        apply evalDist_fixedSeedChainTrajectories_eq_programmed parameter start
          chain (chainLength - 1) le_rfl allChainKeys cache allChainKeys_nodup
        intro key _hleafIndex step input haddress
        exact habsent chain (by simp) key step input haddress
      calc
        _ =ᵈ (programmedFirst >>= fun first =>
              Concrete.allChainTrajectoriesFromCache parameter start first.2
                chains >>= fun rest =>
              pure (Function.update rest.1 chain first.1, rest.2)) :=
          hfirst.bind_left _
        _ =ᵈ (programmedFirst >>= fun first =>
              programmedAllChainTrajectoriesFromCache parameter start first.2
                chains >>= fun rest =>
              pure (Function.update rest.1 chain first.1, rest.2)) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro first hfirstProgrammed
          have hfirstActual : first ∈ support actualFirst := by
            rw [OracleComp.support_eq_of_evalDistEq hfirst]
            exact hfirstProgrammed
          have htailAbsent : AllChainAddressesAbsent parameter chains first.2 := by
            intro later hlater key step input haddress
            apply Concrete.fixedSeedChainTrajectories_preserves_otherChain_none
              parameter start chain later
            · intro heq
              subst later
              exact hnotMem hlater
            · exact hfirstActual
            · exact haddress
            · exact habsent later (by simp [hlater]) key step input haddress
          have hrest := ih first.2 htailNodup htailAbsent
          exact hrest.bind_left _

noncomputable def uniformTrajectoryFromSeed :
    (steps : Nat) → Digest → ProbComp (Vector Digest (steps + 1))
  | 0, seed => pure (Vector.ofFn fun _ => seed)
  | steps + 1, seed => do
      let prior ← uniformTrajectoryFromSeed steps seed
      let next ← $ᵗ Digest
      pure (prior.push next)

@[simp]
theorem uniformTrajectoryFromSeed_zero (seed : Digest) :
    uniformTrajectoryFromSeed 0 seed =
      pure (Vector.ofFn fun _ => seed) := rfl

theorem uniformTrajectoryFromSeed_succ (steps : Nat) (seed : Digest) :
    uniformTrajectoryFromSeed (steps + 1) seed = (do
      let prior ← uniformTrajectoryFromSeed steps seed
      let next ← $ᵗ Digest
      pure (prior.push next)) := rfl

def trajectoryTailTape {steps : Nat}
    (trajectory : Vector Digest (steps + 1)) : List Digest :=
  trajectory.toList.drop 1

@[simp]
theorem trajectoryTailTape_ofFn_seed (seed : Digest) :
    trajectoryTailTape (Vector.ofFn fun _ : Fin 1 => seed) = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp [trajectoryTailTape]

theorem trajectoryTailTape_push {steps : Nat}
    (trajectory : Vector Digest (steps + 1)) (next : Digest) :
    trajectoryTailTape (trajectory.push next) =
      trajectoryTailTape trajectory ++ [next] := by
  unfold trajectoryTailTape
  rw [Vector.toList_push, List.drop_append_of_le_length]
  simp

theorem evalDist_uniformTrajectoryFromSeed_tailTape
    (steps : Nat) (seed : Digest) :
    (trajectoryTailTape <$>
      uniformTrajectoryFromSeed steps seed) =ᵈ
      (uniformSnocList Digest steps) := by
  induction steps with
  | zero => simp [uniformSnocList]
  | succ steps ih =>
      rw [uniformTrajectoryFromSeed_succ, uniformSnocList]
      simp only [map_bind, bind_pure_comp]
      calc
        _ =ᵈ (uniformTrajectoryFromSeed steps seed >>= fun prior =>
              ($ᵗ Digest) >>= fun next =>
              pure (trajectoryTailTape prior ++ [next])) := by
          apply EvalDistEq.bind_right
          intro prior
          simp [trajectoryTailTape_push]
        _ =ᵈ (uniformSnocList Digest steps >>= fun prior =>
              ($ᵗ Digest) >>= fun next =>
              pure (prior ++ [next])) := by
          calc
            _ =ᵈ ((trajectoryTailTape <$>
                  uniformTrajectoryFromSeed steps seed) >>= fun prior =>
                ($ᵗ Digest) >>= fun next =>
                pure (prior ++ [next])) := by
              simp [map_eq_bind_pure_comp, bind_assoc]
            _ =ᵈ _ :=
              ih.bind_left _

def trajectoryDrawTape {steps : Nat}
    (trajectory : Vector Digest (steps + 1)) : List Digest :=
  (trajectoryTailTape trajectory).reverse

theorem trajectoryDrawTape_ofDigitTable (values : Digit → Digest) :
    trajectoryDrawTape (FullChainTrajectory.ofDigitTable values) =
      trajectoryChainSteps.map
        (fun step => values (chainStepNextDigit step)) := by
  unfold trajectoryDrawTape trajectoryTailTape trajectoryChainSteps
    FullChainTrajectory.ofDigitTable
  rw [Vector.toList_ofFn, List.ofFn_succ]
  simp only [List.drop]
  rw [List.map_reverse]
  congr 1

theorem evalDist_uniformTrajectoryFromSeed_drawTape
    (steps : Nat) (seed : Digest) :
    (trajectoryDrawTape <$>
      uniformTrajectoryFromSeed steps seed) =ᵈ
      (OracleComp.drawList ($ᵗ Digest) steps) := by
  calc
    _ =ᵈ (List.reverse <$>
          (trajectoryTailTape <$>
            uniformTrajectoryFromSeed steps seed)) := by
      rw [Functor.map_map]
      rfl
    _ =ᵈ (List.reverse <$>
          uniformSnocList Digest steps) :=
      (evalDist_uniformTrajectoryFromSeed_tailTape steps seed).map _
    _ =ᵈ (List.reverse <$>
          (List.reverse <$>
            OracleComp.drawList ($ᵗ Digest) steps)) :=
      (evalDist_uniformSnocList_eq_reverse_drawList Digest steps).map _
    _ =ᵈ (OracleComp.drawList ($ᵗ Digest) steps) := by
      simp [Functor.map_map]

theorem drawList_append (firstLength secondLength : Nat) :
    (do
      let first ← OracleComp.drawList ($ᵗ Digest) firstLength
      let second ← OracleComp.drawList ($ᵗ Digest) secondLength
      pure (first ++ second)) =
      OracleComp.drawList ($ᵗ Digest) (firstLength + secondLength) := by
  induction firstLength with
  | zero => simp [OracleComp.drawList]
  | succ firstLength ih =>
      calc
        (do
            let first ← OracleComp.drawList ($ᵗ Digest) (firstLength + 1)
            let second ← OracleComp.drawList ($ᵗ Digest) secondLength
            pure (first ++ second)) =
            (do
              let head ← $ᵗ Digest
              let tail ← (do
                let first ← OracleComp.drawList ($ᵗ Digest) firstLength
                let second ← OracleComp.drawList ($ᵗ Digest) secondLength
                pure (first ++ second))
              pure (head :: tail)) := by
          simp [OracleComp.drawList, bind_assoc]
        _ = (do
              let head ← $ᵗ Digest
              let tail ← OracleComp.drawList ($ᵗ Digest)
                (firstLength + secondLength)
              pure (head :: tail)) := by
          rw [ih]
        _ = OracleComp.drawList ($ᵗ Digest)
              ((firstLength + secondLength) + 1) := rfl
        _ = OracleComp.drawList ($ᵗ Digest)
              ((firstLength + 1) + secondLength) := by
          congr 1
          omega

theorem evalDist_sampledHashOutputWithDigest_fst_eq_uniform :
    (Prod.fst <$> Rom.sampledHashOutputWithDigest) =ᵈ
      ($ᵗ Digest) := by
  calc
    _ =ᵈ (truncateHash <$> ($ᵗ HashOutput)) := by
      refine (Rom.evalDist_sampledHashOutputWithDigest_eq_uniform.map _).trans (.of_eq ?_)
      simp [Functor.map_map]
    _ =ᵈ ($ᵗ Digest) := Rom.evalDist_truncate_uniformHashOutput

theorem evalDist_programmedChainExtension_fst {n : ℕ}
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec) :
    (Prod.fst <$>
      programmedChainExtension parameter key chain step values cache) =ᵈ
      ((fun next : Digest => values.push next) <$> ($ᵗ Digest)) := by
  unfold programmedChainExtension
  simp only [bind_pure_comp]
  calc
    _ =ᵈ ((fun next : Digest => values.push next) <$>
          (Prod.fst <$> Rom.sampledHashOutputWithDigest)) := by
      simp [Functor.map_map]
    _ =ᵈ ((fun next : Digest => values.push next) <$>
          ($ᵗ Digest)) :=
      evalDist_sampledHashOutputWithDigest_fst_eq_uniform.map _

theorem evalDist_programmedChainTrajectory_fst_eq_uniform
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (seed : Digest)
      (cache : QueryCache HashSpec),
      position + steps ≤ chainLength - 1 →
      (Prod.fst <$>
        programmedChainTrajectory parameter key chain position steps seed
          cache) =ᵈ
      (uniformTrajectoryFromSeed steps seed) := by
  intro steps
  induction steps with
  | zero =>
      intro seed cache _hsteps
      simp [programmedChainTrajectory]
  | succ steps ih =>
      intro seed cache hsteps
      have hvalid : position + steps < chainLength - 1 := by omega
      simp only [programmedChainTrajectory, hvalid, ↓reduceDIte, map_bind]
      let prior := programmedChainTrajectory parameter key chain position
        steps seed cache
      calc
        _ =ᵈ (prior >>= fun priorResult =>
              (fun next : Digest => priorResult.1.push next) <$>
                ($ᵗ Digest)) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro priorResult _hpriorResult
          exact evalDist_programmedChainExtension_fst parameter key chain
            ⟨position + steps, hvalid⟩ priorResult.1 priorResult.2
        _ =ᵈ ((Prod.fst <$> prior) >>= fun priorValues =>
              (fun next : Digest => priorValues.push next) <$>
                ($ᵗ Digest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (uniformTrajectoryFromSeed steps seed >>=
              fun priorValues =>
              (fun next : Digest => priorValues.push next) <$>
                ($ᵗ Digest)) :=
          (ih seed cache (by omega)).bind_left _
        _ =ᵈ (uniformTrajectoryFromSeed (steps + 1) seed) := by
          simp [uniformTrajectoryFromSeed_succ, map_eq_bind_pure_comp]

noncomputable def uniformFixedChainTrajectories
    (start : ChainKey → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) : List ChainKey →
      ProbComp (List (Vector Digest (steps + 1)))
  | [] => pure []
  | key :: keys => do
      let first ← uniformTrajectoryFromSeed steps (start key chain)
      let rest ← uniformFixedChainTrajectories start chain steps keys
      pure (first :: rest)

@[simp]
theorem uniformFixedChainTrajectories_nil
    (start : ChainKey → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) :
    uniformFixedChainTrajectories start chain steps [] = pure [] := rfl

theorem uniformFixedChainTrajectories_cons
    (start : ChainKey → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) (key : ChainKey) (keys : List ChainKey) :
    uniformFixedChainTrajectories start chain steps (key :: keys) = (do
      let first ← uniformTrajectoryFromSeed steps (start key chain)
      let rest ← uniformFixedChainTrajectories start chain steps keys
      pure (first :: rest)) := rfl

def fixedChainTrajectoryDrawTape {steps : Nat}
    (trajectories : List (Vector Digest (steps + 1))) : List Digest :=
  trajectories.flatMap trajectoryDrawTape

theorem evalDist_uniformFixedChainTrajectories_drawTape
    (start : ChainKey → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) : ∀ keys : List ChainKey,
    (fixedChainTrajectoryDrawTape <$>
      uniformFixedChainTrajectories start chain steps keys) =ᵈ
      (OracleComp.drawList ($ᵗ Digest)
        (keys.length * steps)) := by
  intro keys
  induction keys with
  | nil => simp [fixedChainTrajectoryDrawTape, OracleComp.drawList]
  | cons key keys ih =>
      rw [uniformFixedChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      calc
        _ =ᵈ (uniformTrajectoryFromSeed steps
              (start key chain) >>= fun first =>
            uniformFixedChainTrajectories start chain steps keys >>=
              fun rest =>
            pure (trajectoryDrawTape first ++
              fixedChainTrajectoryDrawTape rest)) := by
          simp [fixedChainTrajectoryDrawTape]
        _ =ᵈ ((trajectoryDrawTape <$>
              uniformTrajectoryFromSeed steps (start key chain)) >>=
            fun first =>
            (fixedChainTrajectoryDrawTape <$>
              uniformFixedChainTrajectories start chain steps keys) >>=
            fun rest => pure (first ++ rest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest) steps >>= fun first =>
            OracleComp.drawList ($ᵗ Digest) (keys.length * steps) >>=
              fun rest => pure (first ++ rest)) :=
          ((evalDist_uniformTrajectoryFromSeed_drawTape steps
              (start key chain)).bind_left _).trans
            (EvalDistEq.bind_right _ fun _ => ih.bind_left _)
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest)
              (steps + keys.length * steps)) := by
          rw [drawList_append]
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest)
              ((key :: keys).length * steps)) := by
          refine .of_eq ?_
          congr 2
          simp only [List.length_cons]
          simp [Nat.add_mul, Nat.add_comm]

theorem evalDist_programmedFixedChainTrajectories_fst_eq_uniform
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    ∀ (keys : List ChainKey) (cache : QueryCache HashSpec),
      (Prod.fst <$>
        programmedFixedSeedChainTrajectoriesFromCache parameter start chain
          steps cache keys) =ᵈ
      (uniformFixedChainTrajectories start chain steps keys) := by
  intro keys
  induction keys with
  | nil =>
      intro cache
      rfl
  | cons key keys ih =>
      intro cache
      rw [programmedFixedSeedChainTrajectoriesFromCache_cons,
        uniformFixedChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      let firstProgram := programmedChainTrajectory parameter key chain 0
        steps (start key chain) cache
      calc
        _ =ᵈ (firstProgram >>= fun first =>
              uniformFixedChainTrajectories start chain steps keys >>=
                fun rest =>
              pure (first.1 :: rest)) := by
          apply EvalDistEq.bind_right
          intro first
          calc
            _ =ᵈ ((fun rest => first.1 :: rest) <$>
                  (Prod.fst <$>
                    programmedFixedSeedChainTrajectoriesFromCache parameter
                      start chain steps first.2 keys)) := by
              simp [map_eq_bind_pure_comp, bind_assoc]
            _ =ᵈ ((fun rest => first.1 :: rest) <$>
                  uniformFixedChainTrajectories start chain steps keys) :=
              (ih first.2).map _
            _ = _ := by
              simp [map_eq_bind_pure_comp]
        _ =ᵈ ((Prod.fst <$> firstProgram) >>= fun first =>
              uniformFixedChainTrajectories start chain steps keys >>=
                fun rest =>
              pure (first :: rest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (uniformTrajectoryFromSeed steps (start key chain) >>=
              fun first =>
              uniformFixedChainTrajectories start chain steps keys >>=
                fun rest =>
              pure (first :: rest)) :=
          (evalDist_programmedChainTrajectory_fst_eq_uniform parameter key
              chain 0 steps (start key chain) cache (by simpa using hsteps)).bind_left _
        _ = _ := by
          simp only [bind_pure_comp]

noncomputable def uniformAllChainTrajectories
    (start : ChainKey → ChainIndex → Digest) :
    List ChainIndex → ProbComp AllChainTrajectories
  | [] => pure (fun _ => [])
  | chain :: chains => do
      let first ← uniformFixedChainTrajectories start chain
        (chainLength - 1) allChainKeys
      let rest ← uniformAllChainTrajectories start chains
      pure (Function.update rest chain first)

@[simp]
theorem uniformAllChainTrajectories_nil
    (start : ChainKey → ChainIndex → Digest) :
    uniformAllChainTrajectories start [] = pure (fun _ => []) := rfl

theorem uniformAllChainTrajectories_cons
    (start : ChainKey → ChainIndex → Digest) (chain : ChainIndex)
    (chains : List ChainIndex) :
    uniformAllChainTrajectories start (chain :: chains) = (do
      let first ← uniformFixedChainTrajectories start chain
        (chainLength - 1) allChainKeys
      let rest ← uniformAllChainTrajectories start chains
      pure (Function.update rest chain first)) := rfl

theorem uniformTrajectoryFromSeed_support_first :
    ∀ (steps : Nat) (seed : Digest)
      (trajectory : Vector Digest (steps + 1)),
      trajectory ∈ support (uniformTrajectoryFromSeed steps seed) →
      trajectory[0]'(by omega) = seed := by
  intro steps
  induction steps with
  | zero =>
      intro seed trajectory htrajectory
      simp only [uniformTrajectoryFromSeed_zero, support_pure,
        Set.mem_singleton_iff] at htrajectory
      subst trajectory
      rw [Vector.getElem_ofFn]
  | succ steps ih =>
      intro seed trajectory htrajectory
      rw [uniformTrajectoryFromSeed_succ, mem_support_bind_iff] at htrajectory
      obtain ⟨prior, hprior, hnext⟩ := htrajectory
      rw [mem_support_bind_iff] at hnext
      obtain ⟨next, _hnext, hpure⟩ := hnext
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst trajectory
      rw [Vector.getElem_push_lt (by omega)]
      exact ih seed prior hprior

theorem uniformFixedChainTrajectories_support_info
    (start : ChainKey → ChainIndex → Digest) (chain : ChainIndex)
    (steps : Nat) : ∀ (keys : List ChainKey)
      (trajectories : List (Vector Digest (steps + 1))),
      trajectories ∈ support
        (uniformFixedChainTrajectories start chain steps keys) →
      trajectories.length = keys.length ∧
        List.Forall₂
          (fun key trajectory =>
            trajectory[0]'(by omega) = start key chain)
          keys trajectories := by
  intro keys
  induction keys with
  | nil =>
      intro trajectories htrajectories
      simp only [uniformFixedChainTrajectories_nil, support_pure,
        Set.mem_singleton_iff] at htrajectories
      subst trajectories
      exact ⟨rfl, List.Forall₂.nil⟩
  | cons key keys ih =>
      intro trajectories htrajectories
      rw [uniformFixedChainTrajectories_cons,
        mem_support_bind_iff] at htrajectories
      obtain ⟨first, hfirst, hrest⟩ := htrajectories
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst trajectories
      have hrestInfo := ih rest hrest
      constructor
      · simp [hrestInfo.1]
      · exact List.Forall₂.cons
          (uniformTrajectoryFromSeed_support_first steps
            (start key chain) first hfirst)
          hrestInfo.2

theorem uniformAllChainTrajectories_support_info
    (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (trajectories : AllChainTrajectories),
      chains.Nodup →
      trajectories ∈ support (uniformAllChainTrajectories start chains) →
      ∀ chain ∈ chains,
        (trajectories chain).length = Fintype.card ChainKey ∧
          List.Forall₂
            (fun key trajectory =>
              trajectory[0]'(by omega) = start key chain)
            allChainKeys (trajectories chain) := by
  intro chains
  induction chains with
  | nil => simp
  | cons chain chains ih =>
      intro trajectories hnodup htrajectories
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [uniformAllChainTrajectories_cons,
        mem_support_bind_iff] at htrajectories
      obtain ⟨first, hfirst, hrest⟩ := htrajectories
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst trajectories
      have hfirstInfo := uniformFixedChainTrajectories_support_info start
        chain (chainLength - 1) allChainKeys first hfirst
      have hrestInfo := ih rest htailNodup hrest
      intro selected hselected
      by_cases heq : selected = chain
      · subst selected
        simp only [Function.update_self]
        exact ⟨by simpa [allChainKeys_length] using hfirstInfo.1,
          hfirstInfo.2⟩
      · have htail : selected ∈ chains := by
          simpa [heq] using hselected
        simp only [Function.update_of_ne heq]
        exact hrestInfo selected htail

theorem chainValueTableOfList_zero_eq_of_forall₂
    (start : ChainKey → ChainIndex → Digest) (chain : ChainIndex)
    (trajectories : List FullChainTrajectory)
    (hlength : trajectories.length = Fintype.card ChainKey)
    (hseeds : List.Forall₂
      (fun key trajectory =>
        trajectory[0]'(by simp [chainLength]) = start key chain)
      allChainKeys trajectories) (key : ChainKey) :
    chainValueTableOfList trajectories
        (key, ⟨0, by simp [chainLength]⟩) =
      start key chain := by
  unfold chainValueTableOfList
  split
  · rename_i htableLength
    let position := chainKeyPosition key
    have htrajectoryPosition : position.val < trajectories.length := by
      rw [← htableLength]
      exact position.isLt
    have hpair := hseeds.get position.isLt htrajectoryPosition
    have hkey : allChainKeys.get position = key :=
      allChainKeys_get_chainKeyPosition key
    rw [hkey] at hpair
    simpa [FullChainTrajectory.toDigitTable] using hpair
  · rename_i htableLength
    exact (htableLength (allChainKeys_length.trans hlength.symm)).elim

theorem uniformAllChainTrajectories_support_seeds
    (start : ChainKey → ChainIndex → Digest)
    (trajectories : AllChainTrajectories)
    (htrajectories : trajectories ∈ support
      (uniformAllChainTrajectories start allChains)) :
    globalChainTableSeedTargets
        (globalChainValueTableOfTrajectories trajectories) = start := by
  have hinfo := uniformAllChainTrajectories_support_info start allChains
    trajectories allChains_nodup htrajectories
  funext key chain
  have hchain := hinfo chain (mem_allChains chain)
  exact chainValueTableOfList_zero_eq_of_forall₂ start chain
    (trajectories chain) hchain.1 hchain.2 key

def allChainTrajectoryDrawTape
    (trajectories : AllChainTrajectories) :
    List ChainIndex → List Digest
  | [] => []
  | chain :: chains =>
      fixedChainTrajectoryDrawTape (trajectories chain) ++
        allChainTrajectoryDrawTape trajectories chains

@[simp]
theorem allChainTrajectoryDrawTape_nil
    (trajectories : AllChainTrajectories) :
    allChainTrajectoryDrawTape trajectories [] = [] := rfl

theorem allChainTrajectoryDrawTape_update_of_not_mem
    (trajectories : AllChainTrajectories) (chain : ChainIndex)
    (values : List FullChainTrajectory) : ∀ chains : List ChainIndex,
    chain ∉ chains →
    allChainTrajectoryDrawTape (Function.update trajectories chain values)
        chains =
      allChainTrajectoryDrawTape trajectories chains := by
  intro chains
  induction chains with
  | nil => simp
  | cons current chains ih =>
      intro hnotMem
      have hne : current ≠ chain := by
        intro heq
        subst current
        exact hnotMem (by simp)
      have htail : chain ∉ chains := by
        intro hmem
        exact hnotMem (by simp [hmem])
      simp [allChainTrajectoryDrawTape, Function.update_of_ne hne, ih htail]

theorem allChainTrajectoryDrawTape_update_cons
    (trajectories : AllChainTrajectories) (chain : ChainIndex)
    (values : List FullChainTrajectory) (chains : List ChainIndex)
    (hnotMem : chain ∉ chains) :
    allChainTrajectoryDrawTape
        (Function.update trajectories chain values) (chain :: chains) =
      fixedChainTrajectoryDrawTape values ++
        allChainTrajectoryDrawTape trajectories chains := by
  simp [allChainTrajectoryDrawTape,
    allChainTrajectoryDrawTape_update_of_not_mem trajectories chain values
      chains hnotMem]

theorem evalDist_uniformAllChainTrajectories_drawTape
    (start : ChainKey → ChainIndex → Digest) :
    ∀ chains : List ChainIndex, chains.Nodup →
    ((fun trajectories =>
      allChainTrajectoryDrawTape trajectories chains) <$>
        uniformAllChainTrajectories start chains) =ᵈ
      (OracleComp.drawList ($ᵗ Digest)
        (chains.length * (allChainKeys.length * (chainLength - 1)))) := by
  intro chains
  induction chains with
  | nil =>
      intro _hnodup
      simp [OracleComp.drawList]
  | cons chain chains ih =>
      intro hnodup
      obtain ⟨hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [uniformAllChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      let blockSize := allChainKeys.length * (chainLength - 1)
      calc
        _ =ᵈ (uniformFixedChainTrajectories start chain
              (chainLength - 1) allChainKeys >>= fun first =>
            uniformAllChainTrajectories start chains >>= fun rest =>
            pure (fixedChainTrajectoryDrawTape first ++
              allChainTrajectoryDrawTape rest chains)) := by
          apply EvalDistEq.bind_right
          intro first
          calc
            _ =ᵈ ((fun rest => allChainTrajectoryDrawTape
                  (Function.update rest chain first) (chain :: chains)) <$>
                uniformAllChainTrajectories start chains) := by
              rw [Functor.map_map]
            _ =ᵈ ((fun rest => fixedChainTrajectoryDrawTape first ++
                  allChainTrajectoryDrawTape rest chains) <$>
                uniformAllChainTrajectories start chains) := by
              refine .of_eq ?_
              congr 1
              funext rest
              exact allChainTrajectoryDrawTape_update_cons rest chain first
                chains hnotMem
            _ = _ := by
              simp [map_eq_bind_pure_comp]
        _ =ᵈ ((fixedChainTrajectoryDrawTape <$>
              uniformFixedChainTrajectories start chain
                (chainLength - 1) allChainKeys) >>= fun first =>
            ((fun rest => allChainTrajectoryDrawTape rest chains) <$>
              uniformAllChainTrajectories start chains) >>= fun rest =>
            pure (first ++ rest)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest) blockSize >>=
            fun first =>
            OracleComp.drawList ($ᵗ Digest)
              (chains.length * blockSize) >>= fun rest =>
            pure (first ++ rest)) :=
          ((evalDist_uniformFixedChainTrajectories_drawTape start chain
              (chainLength - 1) allChainKeys).bind_left _).trans
            (EvalDistEq.bind_right _ fun _ => (ih htailNodup).bind_left _)
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest)
              (blockSize + chains.length * blockSize)) := by
          rw [drawList_append]
        _ =ᵈ (OracleComp.drawList ($ᵗ Digest)
              ((chain :: chains).length *
                (allChainKeys.length * (chainLength - 1)))) := by
          refine .of_eq ?_
          congr 2
          dsimp only [blockSize]
          simp [Nat.add_mul, Nat.add_comm]

noncomputable def globalTrajectoryEdgeTableTapeEquiv :
    (GlobalChainEdgeIndex → Digest) ≃
      (Fin globalTrajectoryEdgeOrder.length → Digest) :=
  (Equiv.piCongrLeft (fun _ : GlobalChainEdgeIndex => Digest)
    (globalTrajectoryEdgeOrder_nodup.getEquivOfForallMemList
      globalTrajectoryEdgeOrder mem_globalTrajectoryEdgeOrder)).symm

theorem listOfFn_globalTrajectoryEdgeTableTapeEquiv
    (table : GlobalChainEdgeIndex → Digest) :
    List.ofFn (globalTrajectoryEdgeTableTapeEquiv table) =
      globalTrajectoryEdgeOrder.map table := by
  rw [← List.ofFn_get (globalTrajectoryEdgeOrder.map table)]
  apply List.ext_get
  · simp
  · intro index hleft hright
    simp [globalTrajectoryEdgeTableTapeEquiv]

noncomputable def globalTrajectoryEdgeTableOfTape
    (targets : List Digest) : GlobalChainEdgeIndex → Digest :=
  if hlength : targets.length = globalTrajectoryEdgeOrder.length then
    globalTrajectoryEdgeTableTapeEquiv.symm fun index =>
      targets.get (Fin.cast hlength.symm index)
  else
    fun _ => 0

@[simp]
theorem globalTrajectoryEdgeTableOfTape_map
    (table : GlobalChainEdgeIndex → Digest) :
    globalTrajectoryEdgeTableOfTape
      (globalTrajectoryEdgeOrder.map table) = table := by
  unfold globalTrajectoryEdgeTableOfTape
  split
  · rename_i hlength
    apply globalTrajectoryEdgeTableTapeEquiv.injective
    rw [globalTrajectoryEdgeTableTapeEquiv.apply_symm_apply]
    funext index
    simp [globalTrajectoryEdgeTableTapeEquiv]
  · rename_i hlength
    exact (hlength (by simp)).elim

theorem evalDist_uniformGlobalTrajectoryEdgeTableTape_eq_drawList :
    ((fun table : GlobalChainEdgeIndex → Digest =>
      globalTrajectoryEdgeOrder.map table) <$>
        ($ᵗ (GlobalChainEdgeIndex → Digest))) =ᵈ
      (OracleComp.drawList ($ᵗ Digest)
        globalTrajectoryEdgeOrder.length) := by
  calc
    _ =ᵈ (List.ofFn <$>
        (globalTrajectoryEdgeTableTapeEquiv <$>
          ($ᵗ (GlobalChainEdgeIndex → Digest)))) := by
      simp only [Functor.map_map]
      refine .of_eq ?_
      congr 1
      funext table
      exact (listOfFn_globalTrajectoryEdgeTableTapeEquiv table).symm
    _ =ᵈ (List.ofFn <$>
        ($ᵗ (Fin globalTrajectoryEdgeOrder.length → Digest))) :=
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        globalTrajectoryEdgeTableTapeEquiv.bijective).map _
    _ =ᵈ (OracleComp.drawList ($ᵗ Digest)
        globalTrajectoryEdgeOrder.length) :=
      evalDist_listOfFn_uniform_eq_drawList
        globalTrajectoryEdgeOrder.length

theorem evalDist_globalTrajectoryEdgeTableOfTape_drawList_eq_uniform :
    (globalTrajectoryEdgeTableOfTape <$>
      OracleComp.drawList ($ᵗ Digest)
        globalTrajectoryEdgeOrder.length) =ᵈ
      ($ᵗ (GlobalChainEdgeIndex → Digest)) := by
  calc
    _ =ᵈ (globalTrajectoryEdgeTableOfTape <$>
        ((fun table : GlobalChainEdgeIndex → Digest =>
          globalTrajectoryEdgeOrder.map table) <$>
            ($ᵗ (GlobalChainEdgeIndex → Digest)))) :=
      evalDist_uniformGlobalTrajectoryEdgeTableTape_eq_drawList.symm.map _
    _ =ᵈ ($ᵗ (GlobalChainEdgeIndex → Digest)) := by
      simp [Functor.map_map]

noncomputable def globalChainEdgeTableOfTrajectories
    (trajectories : AllChainTrajectories) :
    GlobalChainEdgeIndex → Digest := fun edge =>
  chainValueTableOfList (trajectories edge.1)
    (edge.2.1, chainStepNextDigit edge.2.2)

theorem fixedChainTrajectoryDrawTape_eq_edgeMap
    (trajectories : List FullChainTrajectory)
    (hlength : trajectories.length = Fintype.card ChainKey) :
    fixedChainTrajectoryDrawTape trajectories =
      (allChainKeys ×ˢ trajectoryChainSteps).map fun edge =>
        chainValueTableOfList trajectories
          (edge.1, chainStepNextDigit edge.2) := by
  let table := chainValueTableOfList trajectories
  have hinverse : listOfChainValueTable table = trajectories :=
    listOfChainValueTable_chainValueTableOfList trajectories hlength
  conv_lhs => rw [← hinverse]
  change List.flatMap trajectoryDrawTape (allChainKeys.map fun key =>
      FullChainTrajectory.ofDigitTable fun digit => table (key, digit)) =
    (allChainKeys ×ˢ trajectoryChainSteps).map fun edge =>
      table (edge.1, chainStepNextDigit edge.2)
  have hgeneral : ∀ keys : List ChainKey,
      List.flatMap trajectoryDrawTape (keys.map fun key =>
        FullChainTrajectory.ofDigitTable fun digit => table (key, digit)) =
      (keys ×ˢ trajectoryChainSteps).map fun edge =>
        table (edge.1, chainStepNextDigit edge.2) := by
    intro keys
    induction keys with
    | nil => simp
    | cons key keys ih =>
        rw [List.map_cons, List.flatMap_cons, List.product_cons,
          List.map_append, ih]
        rw [trajectoryDrawTape_ofDigitTable]
        simp
  exact hgeneral allChainKeys

theorem allChainTrajectoryDrawTape_eq_edgeMap
    (trajectories : AllChainTrajectories) :
    ∀ chains : List ChainIndex,
      (∀ chain ∈ chains, (trajectories chain).length = Fintype.card ChainKey) →
      allChainTrajectoryDrawTape trajectories chains =
        (chains ×ˢ (allChainKeys ×ˢ trajectoryChainSteps)).map
          (globalChainEdgeTableOfTrajectories trajectories) := by
  intro chains
  induction chains with
  | nil => simp
  | cons chain chains ih =>
      intro hlength
      have hhead := hlength chain (by simp)
      have htail : ∀ selected ∈ chains,
          (trajectories selected).length = Fintype.card ChainKey := by
        intro selected hselected
        exact hlength selected (by simp [hselected])
      rw [allChainTrajectoryDrawTape, List.product_cons, List.map_append, ih htail]
      rw [fixedChainTrajectoryDrawTape_eq_edgeMap (trajectories chain) hhead]
      simp [globalChainEdgeTableOfTrajectories]

theorem globalTrajectoryEdgeTableOfTape_drawTape
    (trajectories : AllChainTrajectories)
    (hlength : ∀ chain, (trajectories chain).length = Fintype.card ChainKey) :
    globalTrajectoryEdgeTableOfTape
        (allChainTrajectoryDrawTape trajectories allChains) =
      globalChainEdgeTableOfTrajectories trajectories := by
  rw [allChainTrajectoryDrawTape_eq_edgeMap trajectories allChains
    (fun chain _hchain => hlength chain)]
  exact globalTrajectoryEdgeTableOfTape_map
    (globalChainEdgeTableOfTrajectories trajectories)

theorem evalDist_uniformAllChainTrajectories_edgeTable_eq_uniform
    (start : ChainKey → ChainIndex → Digest) :
    (globalChainEdgeTableOfTrajectories <$>
      uniformAllChainTrajectories start allChains) =ᵈ
      ($ᵗ (GlobalChainEdgeIndex → Digest)) := by
  calc
    _ =ᵈ (globalTrajectoryEdgeTableOfTape <$>
          ((fun trajectories =>
            allChainTrajectoryDrawTape trajectories allChains) <$>
              uniformAllChainTrajectories start allChains)) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro trajectories htrajectories
      have hinfo := uniformAllChainTrajectories_support_info start allChains
        trajectories allChains_nodup htrajectories
      rw [globalTrajectoryEdgeTableOfTape_drawTape trajectories
        (fun chain => (hinfo chain (mem_allChains chain)).1)]
      simp
    _ =ᵈ (globalTrajectoryEdgeTableOfTape <$>
          OracleComp.drawList ($ᵗ Digest)
            (allChains.length *
              (allChainKeys.length * (chainLength - 1)))) :=
      (evalDist_uniformAllChainTrajectories_drawTape start allChains
          allChains_nodup).map _
    _ =ᵈ (globalTrajectoryEdgeTableOfTape <$>
          OracleComp.drawList ($ᵗ Digest)
            globalTrajectoryEdgeOrder.length) := by
      rw [globalTrajectoryEdgeOrder_length]
    _ =ᵈ ($ᵗ (GlobalChainEdgeIndex → Digest)) :=
      evalDist_globalTrajectoryEdgeTableOfTape_drawList_eq_uniform

theorem globalChainTableMaterialEquiv_trajectories
    (start : ChainKey → ChainIndex → Digest)
    (trajectories : AllChainTrajectories)
    (htrajectories : trajectories ∈ support
      (uniformAllChainTrajectories start allChains)) :
    globalChainTableMaterialEquiv
        (globalChainValueTableOfTrajectories trajectories) =
      (start, globalChainEdgeTableOfTrajectories trajectories) := by
  apply Prod.ext
  · exact uniformAllChainTrajectories_support_seeds start trajectories
      htrajectories
  · rfl

noncomputable def uniformGlobalChainTableFromTrajectories :
    ProbComp (GlobalChainValueIndex → Digest) := do
  let start ← Concrete.sampleChainStarts
  let trajectories ← uniformAllChainTrajectories start allChains
  pure (globalChainValueTableOfTrajectories trajectories)

noncomputable def sampleSecretGlobalChainMaterial :
    ProbComp ((ChainKey → ChainIndex → Digest) ×
      (GlobalChainEdgeIndex → Digest)) :=
  Prod.mk <$> Concrete.sampleChainStarts <*>
    ($ᵗ (GlobalChainEdgeIndex → Digest))

theorem evalDist_sampleSecretGlobalChainMaterial_eq_independent :
    sampleSecretGlobalChainMaterial =ᵈ independentGlobalChainTableMaterial := by
  rw [sampleSecretGlobalChainMaterial, independentGlobalChainTableMaterial]
  exact prod_seq_evalDistEq_left Concrete.evalDist_sampleChainStarts_eq_uniform _

theorem evalDist_uniformGlobalChainTableFromTrajectories_eq_uniform :
    uniformGlobalChainTableFromTrajectories =ᵈ ($ᵗ (GlobalChainValueIndex → Digest)) := by
  unfold uniformGlobalChainTableFromTrajectories
  calc
    _ =ᵈ (Concrete.sampleChainStarts >>= fun start =>
          uniformAllChainTrajectories start allChains >>= fun trajectories =>
          pure (globalChainTableMaterialEquiv.symm
            (start, globalChainEdgeTableOfTrajectories trajectories))) := by
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro start _hsecret
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro trajectories htrajectories
      rw [← globalChainTableMaterialEquiv_trajectories start trajectories
        htrajectories, globalChainTableMaterialEquiv.symm_apply_apply]
    _ =ᵈ (Concrete.sampleChainStarts >>= fun start =>
          (globalChainEdgeTableOfTrajectories <$>
            uniformAllChainTrajectories start allChains) >>= fun edges =>
          pure (globalChainTableMaterialEquiv.symm (start, edges))) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ (Concrete.sampleChainStarts >>= fun start =>
          ($ᵗ (GlobalChainEdgeIndex → Digest)) >>= fun edges =>
          pure (globalChainTableMaterialEquiv.symm (start, edges))) := by
      apply EvalDistEq.bind_right
      intro start
      exact (evalDist_uniformAllChainTrajectories_edgeTable_eq_uniform start).bind_left _
    _ =ᵈ (globalChainTableMaterialEquiv.symm <$>
          sampleSecretGlobalChainMaterial) := by
      simp [sampleSecretGlobalChainMaterial, monad_norm]
    _ =ᵈ (globalChainTableMaterialEquiv.symm <$>
          independentGlobalChainTableMaterial) :=
      EvalDistEq.map
        evalDist_sampleSecretGlobalChainMaterial_eq_independent
        globalChainTableMaterialEquiv.symm
    _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest)) := by
      have h := EvalDistEq.map
        evalDist_split_uniformGlobalChainTable_eq_independent
        globalChainTableMaterialEquiv.symm
      simpa [Functor.map_map] using h.symm

theorem evalDist_programmedAllChainTrajectories_fst_eq_uniform
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec),
      (Prod.fst <$>
        programmedAllChainTrajectoriesFromCache parameter start cache chains) =ᵈ
      (uniformAllChainTrajectories start chains) := by
  intro chains
  induction chains with
  | nil =>
      intro cache
      simp
  | cons chain chains ih =>
      intro cache
      rw [programmedAllChainTrajectoriesFromCache_cons,
        uniformAllChainTrajectories_cons]
      simp only [map_bind, bind_pure_comp]
      let firstProgram := programmedFixedSeedChainTrajectoriesFromCache
        parameter start chain (chainLength - 1) cache allChainKeys
      calc
        _ =ᵈ (firstProgram >>= fun first =>
              uniformAllChainTrajectories start chains >>= fun rest =>
              pure (Function.update rest chain first.1)) := by
          apply EvalDistEq.bind_right
          intro first
          calc
            _ =ᵈ ((fun rest => Function.update rest chain first.1) <$>
                  (Prod.fst <$>
                    programmedAllChainTrajectoriesFromCache parameter start
                      first.2 chains)) := by
              simp [map_eq_bind_pure_comp, bind_assoc]
            _ =ᵈ ((fun rest => Function.update rest chain first.1) <$>
                  uniformAllChainTrajectories start chains) :=
              (ih first.2).map _
            _ = _ := by
              simp [map_eq_bind_pure_comp]
        _ =ᵈ ((Prod.fst <$> firstProgram) >>= fun first =>
              uniformAllChainTrajectories start chains >>= fun rest =>
              pure (Function.update rest chain first)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (uniformFixedChainTrajectories start chain
              (chainLength - 1) allChainKeys >>= fun first =>
              uniformAllChainTrajectories start chains >>= fun rest =>
              pure (Function.update rest chain first)) :=
          (evalDist_programmedFixedChainTrajectories_fst_eq_uniform parameter
              start chain (chainLength - 1) le_rfl allChainKeys cache).bind_left _
        _ = _ := by
          simp only [bind_pure_comp]

theorem evalDist_run_eq_allChainTrajectories_then {α : Type} (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (computation : OracleComp HashSpec α)
    (hcovers : CoversKeyChains parameter start computation)
    (chains : List ChainIndex) (initialCache : QueryCache HashSpec) :
    ((simulateQ randomOracle computation).run initialCache) =ᵈ
      (Concrete.allChainTrajectoriesFromCache parameter start initialCache chains >>=
        fun trajectoryResult => (simulateQ randomOracle computation).run trajectoryResult.2) := by
  induction chains generalizing initialCache with
  | nil => simp
  | cons chain chains ih =>
      calc
        _ =ᵈ (Concrete.fixedSeedChainTrajectoriesFromCache parameter start
              chain (chainLength - 1) initialCache allChainKeys >>= fun first =>
            (simulateQ randomOracle computation).run first.2) :=
          evalDist_run_eq_fixedSeedTrajectories_then parameter start computation hcovers
            chain (chainLength - 1) le_rfl allChainKeys initialCache
        _ =ᵈ (Concrete.fixedSeedChainTrajectoriesFromCache parameter
              start chain (chainLength - 1) initialCache allChainKeys >>= fun first =>
            Concrete.allChainTrajectoriesFromCache parameter start first.2
              chains >>= fun rest =>
            (simulateQ randomOracle computation).run rest.2) := by
          apply EvalDistEq.bind_right
          intro first
          exact ih first.2
        _ =ᵈ _ := by
          rw [Concrete.allChainTrajectoriesFromCache_cons]
          simp only [bind_assoc, pure_bind, EvalDistEq.refl]

noncomputable def allChainTrajectoryKeygen :
    ProbComp (ProgrammedGlobalChainKeygenView × AllChainTrajectories) := do
  let parameter ← Concrete.samplePublicParameter
  let start ← Concrete.sampleChainStarts
  let topBase ← Concrete.sampleTopBase
  let trajectoryResult ← Concrete.allChainTrajectoriesFromCache parameter start ∅ allChains
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter start topBase)).run
    trajectoryResult.2
  pure (keygenViewOfRun parameter start run, trajectoryResult.1)

noncomputable def programmedAllChainTrajectoryKeygen :
    ProbComp (ProgrammedGlobalChainKeygenView × AllChainTrajectories) := do
  let parameter ← Concrete.samplePublicParameter
  let start ← Concrete.sampleChainStarts
  let trajectoryResult ← programmedAllChainTrajectoriesFromCache parameter start ∅ allChains
  let topBase ← Concrete.sampleTopBase
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter start topBase)).run
    trajectoryResult.2
  pure (keygenViewOfRun parameter start run, trajectoryResult.1)

theorem evalDist_allChainTrajectoryKeygen_eq_programmed :
    allChainTrajectoryKeygen =ᵈ programmedAllChainTrajectoryKeygen := by
  unfold allChainTrajectoryKeygen programmedAllChainTrajectoryKeygen
  apply EvalDistEq.bind_right
  intro parameter
  apply EvalDistEq.bind_right
  intro start
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact (evalDist_allChainTrajectories_eq_programmed parameter start allChains ∅
    allChains_nodup (by simp [AllChainAddressesAbsent])).bind_left _

def eraseAllChainTrajectories
    (result : ProgrammedGlobalChainKeygenView × AllChainTrajectories) :
    ProgrammedGlobalChainKeygenView := result.1

theorem evalDist_explicitGlobalChainKeygen_eq_allChainTrajectoryKeygen :
    explicitGlobalChainKeygen =ᵈ (eraseAllChainTrajectories <$> allChainTrajectoryKeygen) := by
  unfold explicitGlobalChainKeygen allChainTrajectoryKeygen
    eraseAllChainTrajectories
  simp only [map_bind, map_pure]
  apply EvalDistEq.bind_right
  intro parameter
  apply EvalDistEq.bind_right
  intro start
  apply EvalDistEq.bind_right
  intro topBase
  refine ((evalDist_run_eq_allChainTrajectories_then parameter start _
    (honestKeygenFrom_coversKeyChains parameter start topBase) allChains ∅).bind_left _).trans
      (.of_eq ?_)
  simp only [bind_assoc]

theorem evalDist_actualGlobalChainKeygen_eq_allChainTrajectoryKeygen :
    actualGlobalChainKeygen =ᵈ (eraseAllChainTrajectories <$> allChainTrajectoryKeygen) :=
  evalDist_actualGlobalChainKeygen_eq_explicit.trans
    evalDist_explicitGlobalChainKeygen_eq_allChainTrajectoryKeygen

theorem evalDist_actualGlobalChainKeygen_eq_programmedAllChainTrajectories :
    actualGlobalChainKeygen =ᵈ (eraseAllChainTrajectories <$>
        programmedAllChainTrajectoryKeygen) := by
  calc
    _ =ᵈ (eraseAllChainTrajectories <$>
        allChainTrajectoryKeygen) :=
      evalDist_actualGlobalChainKeygen_eq_allChainTrajectoryKeygen
    _ =ᵈ (eraseAllChainTrajectories <$>
        programmedAllChainTrajectoryKeygen) :=
      evalDist_allChainTrajectoryKeygen_eq_programmed.map _

theorem Concrete.fixedSeedChainTrajectoriesFromCache_component_support
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    ∀ (keys : List ChainKey) (cache : QueryCache HashSpec)
      (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec)
      (target : ChainKey),
      target ∈ keys →
      result ∈ support
        (Concrete.fixedSeedChainTrajectoriesFromCache parameter start chain
          steps cache keys) →
      ∃ before after trajectory,
        (trajectory, after) ∈ support
          ((simulateQ randomOracle
            (Concrete.chainTrajectory parameter target chain 0 steps
              (start target chain))).run before) ∧
        after ≤ result.2 := by
  intro keys
  induction keys with
  | nil =>
      intro _cache _result target htarget _hresult
      simp at htarget
  | cons key keys ih =>
      intro cache result target htarget hresult
      rw [Concrete.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      rw [List.mem_cons] at htarget
      rcases htarget with rfl | htarget
      · have hrestInfo :=
          Concrete.fixedSeedChainTrajectoriesFromCache_support_info parameter
            start chain steps keys first.2 rest hrest
        exact ⟨cache, first.2, first.1, hfirst, hrestInfo.1⟩
      · exact ih first.2 rest target htarget hrest

theorem Concrete.allChainTrajectoriesFromCache_chain_component_support
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (result : AllChainTrajectories × QueryCache HashSpec)
      (selected : ChainIndex),
      chains.Nodup →
      selected ∈ chains →
      result ∈ support
        (Concrete.allChainTrajectoriesFromCache parameter start cache chains) →
      ∃ before after trajectories,
        (trajectories, after) ∈ support
          (Concrete.fixedSeedChainTrajectoriesFromCache parameter start
            selected (chainLength - 1) before allChainKeys) ∧
        after ≤ result.2 := by
  intro chains
  induction chains with
  | nil =>
      intro _cache _result selected _hnodup hselected _hresult
      simp at hselected
  | cons chain chains ih =>
      intro cache result selected hnodup hselected hresult
      obtain ⟨_hnotMem, htailNodup⟩ := List.nodup_cons.mp hnodup
      rw [Concrete.allChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      rw [List.mem_cons] at hselected
      rcases hselected with rfl | hselected
      · have hrestInfo :=
          Concrete.allChainTrajectoriesFromCache_support_info parameter start
            chains first.2 rest htailNodup hrest
        exact ⟨cache, first.2, first.1, hfirst, hrestInfo.1⟩
      · exact ih first.2 rest selected htailNodup hselected hrest

/-- The chain trajectories warm every chain of both layers. -/
theorem Concrete.allChainTrajectoriesFromCache_chainsWarm
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (initialCache : QueryCache HashSpec)
    (result : AllChainTrajectories × QueryCache HashSpec)
    (hresult : result ∈ support
      (Concrete.allChainTrajectoriesFromCache parameter start initialCache allChains)) :
    ChainsWarm parameter start result.2 := by
  intro key chain steps hsteps
  obtain ⟨before, after, trajectories, htrajectories, hafter⟩ :=
    Concrete.allChainTrajectoriesFromCache_chain_component_support
      parameter start allChains initialCache result chain allChains_nodup
        (mem_allChains chain) hresult
  obtain ⟨walkBefore, walkAfter, trajectory, htrajectory, hwalkAfter⟩ :=
    Concrete.fixedSeedChainTrajectoriesFromCache_component_support
      parameter start chain (chainLength - 1) allChainKeys before
        (trajectories, after) key (mem_allChainKeys key) htrajectories
  have hmapped : (trajectory.back, walkAfter) ∈ support
      ((fun value : FullChainTrajectory × QueryCache HashSpec =>
        (value.1.back, value.2)) <$>
          (simulateQ randomOracle
            (Concrete.chainTrajectory parameter key chain 0
              (chainLength - 1) (start key chain))).run walkBefore) := by
    rw [support_map]
    exact ⟨(trajectory, walkAfter), htrajectory, rfl⟩
  have hwalk : (trajectory.back, walkAfter) ∈ support
      ((simulateQ randomOracle
        (Concrete.keyChainWalk parameter key chain 0 (chainLength - 1)
          (start key chain) : OracleComp HashSpec Digest)).run walkBefore) :=
    (OracleComp.support_eq_of_evalDistEq
      (evalDist_chainTrajectory_run_cache_eq_keyChainWalk_run_cache
        parameter key chain 0 (chainLength - 1) (start key chain)
          walkBefore)).subset hmapped
  exact Concrete.CacheReplay.RunsBelow.keyChainWalk_prefix steps hsteps
    ⟨walkBefore, walkAfter, trajectory.back, hwalk, hwalkAfter.trans hafter⟩

/-- The chain trajectories query nothing outside the chain addresses. -/
theorem Concrete.allChainTrajectoriesFromCache_none_of_notChain
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (domain : HashDomain)
    (hdomain : ∀ (key : ChainKey) chain step, key.chainDomain chain step ≠ domain)
    (input : HashInput) (haddress : AtHashAddress parameter domain input) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (result : AllChainTrajectories × QueryCache HashSpec),
      cache input = none →
      result ∈ support
        (Concrete.allChainTrajectoriesFromCache parameter start cache chains) →
      result.2 input = none := by
  have hfixed : ∀ (chain : ChainIndex) (keys : List ChainKey) (cache : QueryCache HashSpec)
      (result : List FullChainTrajectory × QueryCache HashSpec),
      cache input = none →
      result ∈ support (Concrete.fixedSeedChainTrajectoriesFromCache parameter start
        chain (chainLength - 1) cache keys) →
      result.2 input = none := by
    intro chain keys
    induction keys with
    | nil =>
        intro cache result habsent hresult
        simp only [Concrete.fixedSeedChainTrajectoriesFromCache_nil,
          support_pure, Set.mem_singleton_iff] at hresult
        subst result
        exact habsent
    | cons key keys ih =>
        intro cache result habsent hresult
        rw [Concrete.fixedSeedChainTrajectoriesFromCache_cons,
          mem_support_bind_iff] at hresult
        obtain ⟨first, hfirst, hrest⟩ := hresult
        rw [mem_support_bind_iff] at hrest
        obtain ⟨rest, hrest, hpure⟩ := hrest
        simp only [support_pure, Set.mem_singleton_iff] at hpure
        subst result
        apply ih first.2 rest _ hrest
        apply Concrete.CacheReplay.cache_none_of_zero_query_bound
          (Concrete.chainTrajectory parameter key chain 0 (chainLength - 1)
            (start key chain)) input cache first.2 first.1
        · apply OracleComp.IsQueryBoundP.of_imp
            (p' := AtHashAddress parameter domain)
          · intro candidate heq
            subst candidate
            exact haddress
          · apply Concrete.chainTrajectory_queryBound_zero_of_avoids
            intro offset _ hvalid
            exact hdomain key chain _
        · exact habsent
        · exact hfirst
  intro chains
  induction chains with
  | nil =>
      intro cache result habsent hresult
      simp only [Concrete.allChainTrajectoriesFromCache_nil, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact habsent
  | cons chain chains ih =>
      intro cache result habsent hresult
      rw [Concrete.allChainTrajectoriesFromCache_cons, mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      exact ih first.2 rest (hfixed chain allChainKeys cache first habsent hfirst) hrest

abbrev GlobalChainTrajectoryMaterial :=
  (ChainKey → ChainIndex → Digest) ×
    (AllChainTrajectories × QueryCache HashSpec)

noncomputable def globalChainTrajectoryMaterialTable
    (material : GlobalChainTrajectoryMaterial) :
    GlobalChainValueIndex → Digest :=
  globalChainValueTableOfTrajectories material.2.1

noncomputable def programmedGlobalChainTrajectoryMaterial
    (parameter : PublicParameter) : ProbComp GlobalChainTrajectoryMaterial := do
  let start ← Concrete.sampleChainStarts
  let trajectories ← programmedAllChainTrajectoriesFromCache parameter
    start ∅ allChains
  pure (start, trajectories)

noncomputable def programmedGlobalChainTrajectoryMaterialWithBase
    (parameter : PublicParameter) :
    ProbComp (GlobalChainTrajectoryMaterial ×
      (GlobalChainValueIndex → Digest)) := do
  let base ← $ᵗ (GlobalChainValueIndex → Digest)
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  pure (material, base)

theorem programmedGlobalChainTrajectoryMaterial_support_trajectories
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter)) :
    material.2 ∈ support
      (programmedAllChainTrajectoriesFromCache parameter material.1 ∅
        allChains) := by
  unfold programmedGlobalChainTrajectoryMaterial at hmaterial
  rw [mem_support_bind_iff] at hmaterial
  obtain ⟨start, _hsecret, htrajectories⟩ := hmaterial
  rw [mem_support_bind_iff] at htrajectories
  obtain ⟨trajectories, htrajectories, hpure⟩ := htrajectories
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst material
  exact htrajectories

theorem evalDist_programmedGlobalChainTrajectoryMaterial_table_eq_uniform
    (parameter : PublicParameter) :
    (globalChainTrajectoryMaterialTable <$>
      programmedGlobalChainTrajectoryMaterial parameter) =ᵈ
      ($ᵗ (GlobalChainValueIndex → Digest)) := by
  unfold programmedGlobalChainTrajectoryMaterial
    globalChainTrajectoryMaterialTable
  simp only [map_eq_bind_pure_comp, bind_assoc]
  calc
    _ =ᵈ (Concrete.sampleChainStarts >>= fun start =>
          globalChainValueTableOfTrajectories <$>
            (Prod.fst <$> programmedAllChainTrajectoriesFromCache parameter
              start ∅ allChains)) := by
      apply EvalDistEq.bind_right
      intro start
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ (Concrete.sampleChainStarts >>= fun start =>
          globalChainValueTableOfTrajectories <$>
            uniformAllChainTrajectories start allChains) := by
      apply EvalDistEq.bind_right
      intro start
      exact (evalDist_programmedAllChainTrajectories_fst_eq_uniform parameter
          start allChains ∅).map _
    _ = uniformGlobalChainTableFromTrajectories := by
      simp only [uniformGlobalChainTableFromTrajectories, bind_pure_comp]
    _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest)) :=
      evalDist_uniformGlobalChainTableFromTrajectories_eq_uniform

def globalChainTrajectoryMaterialBase
    (result : GlobalChainTrajectoryMaterial ×
      (GlobalChainValueIndex → Digest)) :
    GlobalChainValueIndex → Digest := result.2

theorem evalDist_programmedGlobalChainTrajectoryMaterial_table_eq_base
    (parameter : PublicParameter) :
    (globalChainTrajectoryMaterialTable <$>
        programmedGlobalChainTrajectoryMaterial parameter) =ᵈ
      (globalChainTrajectoryMaterialBase <$>
        programmedGlobalChainTrajectoryMaterialWithBase parameter) := by
  calc
    _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest)) :=
      evalDist_programmedGlobalChainTrajectoryMaterial_table_eq_uniform
        parameter
    _ =ᵈ (globalChainTrajectoryMaterialBase <$>
        programmedGlobalChainTrajectoryMaterialWithBase parameter) := by
      unfold programmedGlobalChainTrajectoryMaterialWithBase
        globalChainTrajectoryMaterialBase
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
      symm
      calc
        _ =ᵈ ($ᵗ (GlobalChainValueIndex → Digest) >>= fun base =>
              pure base) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro base _hbase
          exact OracleComp.EvalDistEq.bind_const
            (programmedGlobalChainTrajectoryMaterial parameter) (pure base)
        _ = _ := by simp

theorem programmedGlobalChainTrajectoryMaterial_support_as_actual
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter)) :
    material.2 ∈ support
      (Concrete.allChainTrajectoriesFromCache parameter material.1 ∅ allChains) := by
  apply (OracleComp.support_eq_of_evalDistEq
    (evalDist_allChainTrajectories_eq_programmed parameter material.1
      allChains ∅ allChains_nodup (by
        simp [AllChainAddressesAbsent]))).symm.subset
  exact programmedGlobalChainTrajectoryMaterial_support_trajectories
    parameter material hmaterial

theorem programmedGlobalChainTrajectoryMaterial_chainsWarm
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter)) :
    ChainsWarm parameter material.1 material.2.2 :=
  Concrete.allChainTrajectoriesFromCache_chainsWarm parameter material.1 ∅ material.2
    (programmedGlobalChainTrajectoryMaterial_support_as_actual parameter material hmaterial)

theorem programmedGlobalChainTrajectoryMaterial_none_of_notChain
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter))
    (domain : HashDomain)
    (hdomain : ∀ (key : ChainKey) chain step, key.chainDomain chain step ≠ domain)
    (input : HashInput) (haddress : AtHashAddress parameter domain input) :
    material.2.2 input = none :=
  Concrete.allChainTrajectoriesFromCache_none_of_notChain parameter material.1 domain hdomain
    input haddress allChains ∅ material.2 rfl
    (programmedGlobalChainTrajectoryMaterial_support_as_actual parameter material hmaterial)

/-- Key generation runs from the warm caches of two trajectory materials start related. -/
theorem programmedGlobalChainTrajectoryMaterial_initialRelation
    (parameter : PublicParameter) (left right : GlobalChainTrajectoryMaterial)
    (hleft : left ∈ support (programmedGlobalChainTrajectoryMaterial parameter))
    (hright : right ∈ support (programmedGlobalChainTrajectoryMaterial parameter)) :
    KeygenRunRelation parameter left.1 right.1 left.2.2 right.2.2 left.2.2 right.2.2 := by
  refine ⟨le_rfl, le_rfl, ?_, ?_⟩
  · intro input hinput
    obtain ⟨domain, hretained, haddress⟩ := hinput
    have hdomain : ∀ (key : ChainKey) chain step, key.chainDomain chain step ≠ domain := by
      intro key chain step heq
      subst domain
      cases key <;> exact hretained
    rw [programmedGlobalChainTrajectoryMaterial_none_of_notChain parameter left hleft domain
        hdomain input haddress,
      programmedGlobalChainTrajectoryMaterial_none_of_notChain parameter right hright domain
        hdomain input haddress]
  · intro key
    have hdomain : ∀ (chainKey : ChainKey) chain step,
        chainKey.chainDomain chain step ≠ key.leafDomain := by
      intro chainKey chain step heq
      cases chainKey <;> cases key <;> simp [ChainKey.chainDomain, ChainKey.leafDomain] at heq
    -- Both sides at `Option HashOutput`: `none` at the two inputs' `Range`s would make the kernel
    -- compare the inputs by evaluating them.
    have hnone (material : GlobalChainTrajectoryMaterial)
        (hmaterial : material ∈ support (programmedGlobalChainTrajectoryMaterial parameter)) :
        hashCacheLookup material.2.2 (Concrete.CacheView.keyLeafInput parameter key
          (Concrete.CacheReplay.keyOneTimePublicKey material.2.2 parameter material.1 key)) = none :=
      programmedGlobalChainTrajectoryMaterial_none_of_notChain parameter material hmaterial
        key.leafDomain hdomain _ ((atHashAddress_tweakableHashInput_iff parameter _ _ _).2 rfl)
    rw [hnone left hleft, hnone right hright]

structure CoupledGlobalChainKeygenView where
  start : ChainKey → ChainIndex → Digest
  table : GlobalChainValueIndex → Digest
  run : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec

def CoupledGlobalChainKeygenView.toProgrammedView
    (parameter : PublicParameter) (view : CoupledGlobalChainKeygenView) :
    ProgrammedGlobalChainKeygenView where
  publicKey := ⟨view.run.1.1, parameter⟩
  secretKey := startSecretKey parameter view.start view.run.1.2
  cache := view.run.2
  table := view.table

noncomputable def coupledGlobalChainKeygenExperiment
    (parameter : PublicParameter) : ProbComp CoupledGlobalChainKeygenView := do
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  let topBase ← Concrete.sampleTopBase
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1 topBase)).run
    material.2.2
  pure { start := material.1, table := globalChainTrajectoryMaterialTable material, run }

theorem programmedGlobalChainTrajectoryMaterial_table_eq_keygenTable
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter))
    (cache : QueryCache HashSpec) (hle : material.2.2 ≤ cache)
    (topSigned : TopIndex → Option (Randomness × Encoding)) :
    globalChainTrajectoryMaterialTable material =
      globalKeygenChainValueTable cache (startSecretKey parameter material.1 topSigned) :=
  Concrete.allChainTrajectoriesFromCache_globalTable_eq parameter material.1 material.2 cache
    (programmedGlobalChainTrajectoryMaterial_support_as_actual parameter material hmaterial)
    hle _ rfl (startSecretKey_keyChainStart parameter material.1 topSigned)

noncomputable def coupledGlobalChainKeygen :
    ProbComp ProgrammedGlobalChainKeygenView := do
  let parameter ← Concrete.samplePublicParameter
  let view ← coupledGlobalChainKeygenExperiment parameter
  pure (view.toProgrammedView parameter)

theorem evalDist_coupledGlobalChainKeygen_eq_programmedTrajectories :
    coupledGlobalChainKeygen =ᵈ (eraseAllChainTrajectories <$>
        programmedAllChainTrajectoryKeygen) := by
  unfold coupledGlobalChainKeygen programmedAllChainTrajectoryKeygen
    eraseAllChainTrajectories coupledGlobalChainKeygenExperiment
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro parameter
  have hmaterial : ∀ material ∈ support (programmedGlobalChainTrajectoryMaterial parameter),
      ∀ topBase, ∀ run ∈ support ((simulateQ randomOracle
        (Concrete.honestKeygenFrom parameter material.1 topBase)).run material.2.2),
      ({ start := material.1, table := globalChainTrajectoryMaterialTable material, run } :
        CoupledGlobalChainKeygenView).toProgrammedView parameter =
        keygenViewOfRun parameter material.1 run := by
    intro material hmaterial topBase run hrun
    unfold CoupledGlobalChainKeygenView.toProgrammedView keygenViewOfRun
    rw [programmedGlobalChainTrajectoryMaterial_table_eq_keygenTable parameter material
      hmaterial run.2 (Concrete.CacheReplay.randomOracle_cache_le _ _ _ hrun) run.1.2]
  calc
    _ =ᵈ (programmedGlobalChainTrajectoryMaterial parameter >>= fun material =>
          Concrete.sampleTopBase >>= fun topBase =>
          (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1
            topBase)).run material.2.2 >>= fun run =>
          pure (keygenViewOfRun parameter material.1 run)) := by
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro material hmaterialSupport
      apply EvalDistEq.bind_right
      intro topBase
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro run hrun
      rw [hmaterial material hmaterialSupport topBase run hrun]
    _ = _ := by
      unfold programmedGlobalChainTrajectoryMaterial
      simp only [bind_assoc, pure_bind]

def ProgrammedGlobalChainKeygenRelation
    (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase) : Prop :=
  left.table = right.2 ∧
    left.publicKey = right.1.publicKey ∧
    left.secretKey.topSigned = right.1.secretKey.topSigned ∧
    (∀ leafIndex,
      Concrete.CacheReplay.authenticationPath left.cache left.secretKey leafIndex =
        Concrete.CacheReplay.authenticationPath right.1.cache
          right.1.secretKey leafIndex) ∧
    (∀ key level,
      Concrete.honestTopPath left.cache left.secretKey key level =
        Concrete.honestTopPath right.1.cache right.1.secretKey key level)

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalTreeCacheCorrespondence.lean
section

@[expose] public section

/-!
# Key generation over two chain tables

Two key generations whose chains were presampled into different tables run with equal outputs, and
their final caches replay the same trees of both layers.
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity.CappedChain

open Concrete.CacheReplay

attribute [local irreducible] Concrete.topTreeNode

theorem GlobalTreeCacheCorrespondence.replayLeaves
    (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftCache rightCache : QueryCache HashSpec)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (htree : GlobalTreeCacheCorrespondence parameter leftEndpoints
      rightEndpoints leftCache rightCache)
    (hleftReplay : ReplayEndpointsMatch parameter leftStart leftEndpoints leftCache)
    (hrightReplay : ReplayEndpointsMatch parameter rightStart rightEndpoints rightCache) :
    LeafReplayOutputsCorrespond parameter leftStart rightStart leftCache rightCache := by
  intro key
  rw [← hleftReplay key, ← hrightReplay key]
  exact htree.leaves key

section Replay

variable {parameter : PublicParameter} {leftStart rightStart : ChainKey → ChainIndex → Digest}
  {leftWarm rightWarm leftCache rightCache : QueryCache HashSpec}

theorem KeygenRunRelation.leftReplayEndpoints
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    ReplayEndpointsMatch parameter leftStart (keyOneTimePublicKey leftWarm parameter leftStart)
      leftCache :=
  fun key => (hleftWarm.keyOneTimePublicKey_eq hrel.1 key).symm

theorem KeygenRunRelation.rightReplayEndpoints
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    ReplayEndpointsMatch parameter rightStart (keyOneTimePublicKey rightWarm parameter rightStart)
      rightCache :=
  fun key => (hrightWarm.keyOneTimePublicKey_eq hrel.2.1 key).symm

/-- Over free inputs: at two concrete inputs the kernel would compare their `Range`s by evaluating
them. -/
theorem digestAt_eq_of_hashCacheLookup_eq {leftCache rightCache : QueryCache HashSpec}
    {left right : HashInput} (h : hashCacheLookup leftCache left = hashCacheLookup rightCache right) :
    Concrete.CacheView.digestAt leftCache left = Concrete.CacheView.digestAt rightCache right := by
  unfold hashCacheLookup at h
  unfold Concrete.CacheView.digestAt
  split <;> split <;> simp_all

theorem KeygenRunRelation.keyLeafHash_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) (key : ChainKey) :
    Concrete.CacheView.digestAt leftCache (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey leftCache parameter leftStart key)) =
      Concrete.CacheView.digestAt rightCache (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey rightCache parameter rightStart key)) :=
  digestAt_eq_of_hashCacheLookup_eq (GlobalTreeCacheCorrespondence.replayLeaves parameter leftStart
    rightStart leftCache rightCache _ _ hrel.2.2 (KeygenRunRelation.leftReplayEndpoints hleftWarm hrel)
    (KeygenRunRelation.rightReplayEndpoints hrightWarm hrel) key)

theorem KeygenRunRelation.treeNode_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    ∀ (levels : Nat) (node : MerkleNode),
      treeNode leftCache parameter (fun leafIndex => leftStart (.inl leafIndex)) levels node =
        treeNode rightCache parameter (fun leafIndex => rightStart (.inl leafIndex)) levels node := by
  intro levels
  induction levels with
  | zero =>
      intro node
      rw [treeNode_zero_eq, treeNode_zero_eq]
      exact KeygenRunRelation.keyLeafHash_eq hleftWarm hrightWarm hrel (.inl node)
  | succ levels ih =>
      intro node
      rw [treeNode_succ_eq, treeNode_succ_eq, ih, ih]
      split
      · unfold Concrete.CacheView.merkleHash Concrete.CacheView.digestAt
        rw [hrel.2.2.merkle _ (merkleHashInput_merkleInput _ _ _ _ _)]
      · rfl

theorem KeygenRunRelation.topTreeNode_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    ∀ (levels : Nat) (node : TopNode),
      topTreeNode leftCache parameter (fun key => leftStart (.inr key)) levels node =
        topTreeNode rightCache parameter (fun key => rightStart (.inr key)) levels node := by
  intro levels
  induction levels with
  | zero =>
      intro node
      rw [topTreeNode_zero_eq, topTreeNode_zero_eq]
      exact KeygenRunRelation.keyLeafHash_eq hleftWarm hrightWarm hrel (.inr node)
  | succ levels ih =>
      intro node
      rw [topTreeNode_succ_eq, topTreeNode_succ_eq, ih, ih]
      split
      · unfold Concrete.CacheView.topMerkleHash Concrete.CacheView.digestAt
        rw [hrel.2.2.merkle _ (merkleHashInput_topMerkleInput _ _ _ _ _)]
      · rfl

theorem KeygenRunRelation.authenticationPath_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache)
    (leftSigned rightSigned : TopIndex → Option (Randomness × Encoding)) (leafIndex : LeafIndex) :
    authenticationPath leftCache (startSecretKey parameter leftStart leftSigned) leafIndex =
      authenticationPath rightCache (startSecretKey parameter rightStart rightSigned) leafIndex := by
  funext level
  exact KeygenRunRelation.treeNode_eq hleftWarm hrightWarm hrel level.val _

theorem KeygenRunRelation.honestTopPath_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache)
    (leftSigned rightSigned : TopIndex → Option (Randomness × Encoding)) (key : TopIndex)
    (level : Nat) :
    Concrete.honestTopPath leftCache (startSecretKey parameter leftStart leftSigned) key level =
      Concrete.honestTopPath rightCache (startSecretKey parameter rightStart rightSigned) key
        level := by
  unfold Concrete.honestTopPath
  split
  · exact KeygenRunRelation.topTreeNode_eq hleftWarm hrightWarm hrel level _
  · rfl

end Replay

/-- Key generation from two presampled trajectory materials couples with equal outputs. -/
theorem relTriple_programmedMaterial_honestKeygenFrom_run
    (parameter : PublicParameter) (left right : GlobalChainTrajectoryMaterial)
    (hleft : left ∈ support (programmedGlobalChainTrajectoryMaterial parameter))
    (hright : right ∈ support (programmedGlobalChainTrajectoryMaterial parameter))
    (topBase : TopIndex → Randomness) :
    RelTriple
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter left.1 topBase)).run
        left.2.2)
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter right.1 topBase)).run
        right.2.2)
      (KeygenRunResult parameter left.1 right.1 left.2.2 right.2.2) :=
  relTriple_honestKeygenFrom_run
    (programmedGlobalChainTrajectoryMaterial_chainsWarm parameter left hleft)
    (programmedGlobalChainTrajectoryMaterial_chainsWarm parameter right hright) topBase
    left.2.2 right.2.2
    (programmedGlobalChainTrajectoryMaterial_initialRelation parameter left right hleft hright)

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalChainOutputSimulation.lean
section

@[expose] public section

/-!
# Presampling every chain from a tape of hash outputs

The programmed presampling of every chain samples a digest pair per step;
`outputGlobalChainTrajectoryMaterial` samples a whole hash output instead and caches it, with the
same distribution (`evalDist_programmedGlobalChainTrajectoryMaterial_eq_output`).
`outputGlobalChainTrajectoryMaterialTrace` also logs those outputs in order: the chain starts and
the tape are uniform (`evalDist_outputTraceRandomness_eq_uniform`), and the tape, read as a table
over the chain edges, is what the cache holds at each edge's input
(`globalChainEdgeOutputTableOfOutputTrace_eq_cached`). `CappedGlobalChainOutputUniformity` uses
both.
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

/-- Computations equal in distribution reach the same outputs. -/
private theorem mem_support_iff_of_evalDistEq {α : Type} {mx my : ProbComp α}
    (h : mx =ᵈ my) (x : α) : x ∈ support mx ↔ x ∈ support my := by
  rw [OracleComp.support_eq_of_evalDistEq h]

noncomputable def outputChainExtension {n : ℕ}
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec) :
    ProbComp (Vector Digest ((n + 1) + 1) × QueryCache HashSpec) := do
  let output ← $ᵗ HashOutput
  pure (values.push (truncateHash output),
    cache.cacheQuery
      (Concrete.CacheView.keyChainInput parameter key chain step values.back)
      output)

theorem evalDist_programmedChainExtension_eq_output {n : ℕ}
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec) :
    (programmedChainExtension parameter key chain step values cache) =ᵈ
      (outputChainExtension parameter key chain step values cache) := by
  unfold programmedChainExtension outputChainExtension
  exact Rom.evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind
    (fun sampled => pure (values.push sampled.1,
      cache.cacheQuery
        (Concrete.CacheView.keyChainInput parameter key chain step values.back)
        sampled.2))

noncomputable def outputChainTrajectory
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : (steps : Nat) → Digest → QueryCache HashSpec →
      ProbComp (Vector Digest (steps + 1) × QueryCache HashSpec)
  | 0, value, cache => pure (Vector.ofFn (fun _ => value), cache)
  | steps + 1, value, cache => do
      let prior ← outputChainTrajectory parameter key chain position
        steps value cache
      if hvalid : position + steps < chainLength - 1 then
        outputChainExtension parameter key chain ⟨position + steps, hvalid⟩
          prior.1 prior.2
      else
        pure (prior.1.push 0, prior.2)

theorem evalDist_programmedChainTrajectory_eq_output
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (value : Digest)
      (cache : QueryCache HashSpec),
      (programmedChainTrajectory parameter key chain position steps
        value cache) =ᵈ
      (outputChainTrajectory parameter key chain position steps
        value cache) := by
  intro steps
  induction steps with
  | zero =>
      intro value cache
      rfl
  | succ steps ih =>
      intro value cache
      rw [programmedChainTrajectory, outputChainTrajectory]
      refine (ih value cache).bind fun prior => ?_
      by_cases hvalid : position + steps < chainLength - 1
      · simp only [hvalid, ↓reduceDIte]
        exact evalDist_programmedChainExtension_eq_output parameter key chain
          ⟨position + steps, hvalid⟩ prior.1 prior.2
      · simp [hvalid]

noncomputable def outputFixedSeedChainTrajectoriesFromCache
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    QueryCache HashSpec → List ChainKey →
      ProbComp (List (Vector Digest (steps + 1)) × QueryCache HashSpec)
  | cache, [] => pure ([], cache)
  | cache, key :: keys => do
      let first ← outputChainTrajectory parameter key chain 0 steps
        (start key chain) cache
      let rest ← outputFixedSeedChainTrajectoriesFromCache parameter start
        chain steps first.2 keys
      pure (first.1 :: rest.1, rest.2)

theorem outputFixedSeedChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (cache : QueryCache HashSpec)
    (key : ChainKey) (keys : List ChainKey) :
    outputFixedSeedChainTrajectoriesFromCache parameter start chain steps cache
      (key :: keys) = (do
        let first ← outputChainTrajectory parameter key chain 0 steps
          (start key chain) cache
        let rest ← outputFixedSeedChainTrajectoriesFromCache parameter start
          chain steps first.2 keys
        pure (first.1 :: rest.1, rest.2)) := rfl

theorem evalDist_programmedFixedSeedChainTrajectories_eq_output
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    ∀ (keys : List ChainKey) (cache : QueryCache HashSpec),
      (programmedFixedSeedChainTrajectoriesFromCache parameter start
        chain steps cache keys) =ᵈ
      (outputFixedSeedChainTrajectoriesFromCache parameter start chain
        steps cache keys) := by
  intro keys
  induction keys with
  | nil =>
      intro cache
      rfl
  | cons key keys ih =>
      intro cache
      rw [programmedFixedSeedChainTrajectoriesFromCache_cons,
        outputFixedSeedChainTrajectoriesFromCache_cons]
      calc
        _ =ᵈ (outputChainTrajectory parameter key chain 0 steps
              (start key chain) cache >>= fun first =>
            programmedFixedSeedChainTrajectoriesFromCache parameter start chain
              steps first.2 keys >>= fun rest =>
            pure (first.1 :: rest.1, rest.2)) :=
          (evalDist_programmedChainTrajectory_eq_output parameter key chain 0
            steps (start key chain) cache).bind_left _
        _ =ᵈ _ := by
          apply EvalDistEq.bind_right
          intro first
          exact (ih first.2).bind_left _



noncomputable def outputAllChainTrajectoriesFromCache
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    QueryCache HashSpec → List ChainIndex →
      ProbComp (AllChainTrajectories × QueryCache HashSpec)
  | cache, [] => pure (fun _ => [], cache)
  | cache, chain :: chains => do
      let first ← outputFixedSeedChainTrajectoriesFromCache parameter start
        chain (chainLength - 1) cache allChainKeys
      let rest ← outputAllChainTrajectoriesFromCache parameter start first.2
        chains
      pure (Function.update rest.1 chain first.1, rest.2)

theorem outputAllChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) (chain : ChainIndex)
    (chains : List ChainIndex) :
    outputAllChainTrajectoriesFromCache parameter start cache
      (chain :: chains) = (do
        let first ← outputFixedSeedChainTrajectoriesFromCache parameter start
          chain (chainLength - 1) cache allChainKeys
        let rest ← outputAllChainTrajectoriesFromCache parameter start first.2
          chains
        pure (Function.update rest.1 chain first.1, rest.2)) := rfl

theorem evalDist_programmedAllChainTrajectories_eq_output
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec),
      (programmedAllChainTrajectoriesFromCache parameter start cache
        chains) =ᵈ
      (outputAllChainTrajectoriesFromCache parameter start cache
        chains) := by
  intro chains
  induction chains with
  | nil =>
      intro cache
      rfl
  | cons chain chains ih =>
      intro cache
      rw [programmedAllChainTrajectoriesFromCache_cons,
        outputAllChainTrajectoriesFromCache_cons]
      calc
        _ =ᵈ (outputFixedSeedChainTrajectoriesFromCache parameter start
              chain (chainLength - 1) cache allChainKeys >>= fun first =>
            programmedAllChainTrajectoriesFromCache parameter start first.2
              chains >>= fun rest =>
            pure (Function.update rest.1 chain first.1, rest.2)) :=
          (evalDist_programmedFixedSeedChainTrajectories_eq_output parameter
            start chain (chainLength - 1) allChainKeys cache).bind_left _
        _ =ᵈ _ := by
          apply EvalDistEq.bind_right
          intro first
          exact (ih first.2).bind_left _



noncomputable def outputGlobalChainTrajectoryMaterial
    (parameter : PublicParameter) : ProbComp GlobalChainTrajectoryMaterial := do
  let start ← Concrete.sampleChainStarts
  let trajectories ← outputAllChainTrajectoriesFromCache parameter start ∅
    allChains
  pure (start, trajectories)

theorem evalDist_programmedGlobalChainTrajectoryMaterial_eq_output
    (parameter : PublicParameter) :
    (programmedGlobalChainTrajectoryMaterial parameter) =ᵈ
      (outputGlobalChainTrajectoryMaterial parameter) := by
  unfold programmedGlobalChainTrajectoryMaterial
    outputGlobalChainTrajectoryMaterial
  apply EvalDistEq.bind_right
  intro start
  exact (evalDist_programmedAllChainTrajectories_eq_output parameter start allChains
    ∅).bind_left _

theorem outputGlobalChainTrajectoryMaterial_support_as_programmed
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (outputGlobalChainTrajectoryMaterial parameter)) :
    material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter) :=
  (mem_support_iff_of_evalDistEq
    (evalDist_programmedGlobalChainTrajectoryMaterial_eq_output parameter)
    material).mpr hmaterial

theorem outputGlobalChainTrajectoryMaterial_support_as_actual
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (outputGlobalChainTrajectoryMaterial parameter)) :
    material.2 ∈ support
      (Concrete.allChainTrajectoriesFromCache parameter material.1 ∅
        allChains) := by
  have hprogrammed :=
    outputGlobalChainTrajectoryMaterial_support_as_programmed parameter material
      hmaterial
  have hprogrammedTrajectories :=
    programmedGlobalChainTrajectoryMaterial_support_trajectories parameter
      material hprogrammed
  have heq := evalDist_allChainTrajectories_eq_programmed parameter material.1
    allChains ∅ allChains_nodup (by simp [AllChainAddressesAbsent])
  exact (mem_support_iff_of_evalDistEq heq material.2).mpr
    hprogrammedTrajectories

theorem outputGlobalChainTrajectoryMaterial_seedsMatch
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (outputGlobalChainTrajectoryMaterial parameter))
    (topSigned : TopIndex → Option (Randomness × Encoding)) :
    GlobalChainTableSeedsMatch
      (startSecretKey parameter material.1 topSigned)
      (globalChainTrajectoryMaterialTable material) := by
  have hactual := outputGlobalChainTrajectoryMaterial_support_as_actual
    parameter material hmaterial
  have htable := Concrete.allChainTrajectoriesFromCache_globalTable_eq
    parameter material.1 material.2 material.2.2 hactual le_rfl
    (startSecretKey parameter material.1 topSigned) rfl (startSecretKey_keyChainStart _ _ _)
  intro key chain
  rw [globalChainTrajectoryMaterialTable, htable]
  simp [globalKeygenChainValueTable, keygenChainValueTable]

theorem Concrete.allChainTrajectoriesFromCache_edgesMatch
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (result : AllChainTrajectories × QueryCache HashSpec)
    (hresult : result ∈ support
      (Concrete.allChainTrajectoriesFromCache parameter start ∅ allChains)) :
    GlobalChainTableEdgesMatch result.2 parameter
      (globalChainValueTableOfTrajectories result.1) := by
  have htable := Concrete.allChainTrajectoriesFromCache_globalTable_eq
    parameter start result result.2 hresult le_rfl
    (startSecretKey parameter start (fun _ => none)) rfl (startSecretKey_keyChainStart _ _ _)
  rw [htable]
  rintro ⟨chain, key, step⟩
  have hwarm := Concrete.allChainTrajectoriesFromCache_chainsWarm parameter start ∅ result hresult
  obtain ⟨output, hcached⟩ := (hwarm key chain (chainLength - 1) le_rfl).keyChainInput_cached
    step step.isLt
  refine ⟨output, ?_, ?_⟩
  · unfold globalChainTableEdgeInput globalKeygenChainValueTable keygenChainValueTable
    rw [startSecretKey_keyChainStart_apply]
    exact hcached
  · let stepFunction :=
      Concrete.CacheView.keyChainStep result.2 parameter key chain
    calc
      truncateHash output = Concrete.CacheView.digestAt result.2
          (Concrete.CacheView.keyChainInput parameter key chain step
            (Wots.walk stepFunction 0 step.val (start key chain))) :=
        (Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached).symm
      _ = stepFunction step.val
          (Wots.walk stepFunction 0 step.val (start key chain)) := by
        symm
        exact Concrete.CacheView.keyChainStep_eq result.2 parameter key chain
          step.val _ step.isLt
      _ = globalChainTableEdgeTarget
          (globalKeygenChainValueTable result.2
            (startSecretKey parameter start (fun _ => none)))
          (chain, key, step) := by
        simp only [globalChainTableEdgeTarget, globalKeygenChainValueTable, keygenChainValueTable,
          startSecretKey_keyChainStart, startSecretKey_parameter, chainStepNextDigit, Wots.walk,
          zero_add]
        rfl

theorem programmedGlobalChainTrajectoryMaterial_edgesMatch
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (programmedGlobalChainTrajectoryMaterial parameter)) :
    GlobalChainTableEdgesMatch material.2.2 parameter
      (globalChainTrajectoryMaterialTable material) := by
  have hprogrammedTrajectories :=
    programmedGlobalChainTrajectoryMaterial_support_trajectories parameter
      material hmaterial
  have heq := evalDist_allChainTrajectories_eq_programmed parameter material.1
    allChains ∅ allChains_nodup (by simp [AllChainAddressesAbsent])
  have hactual := (mem_support_iff_of_evalDistEq heq material.2).mpr
    hprogrammedTrajectories
  exact Concrete.allChainTrajectoriesFromCache_edgesMatch parameter material.1
    material.2 hactual

theorem outputGlobalChainTrajectoryMaterial_edgesMatch
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (outputGlobalChainTrajectoryMaterial parameter)) :
    GlobalChainTableEdgesMatch material.2.2 parameter
      (globalChainTrajectoryMaterialTable material) :=
  programmedGlobalChainTrajectoryMaterial_edgesMatch parameter material
    (outputGlobalChainTrajectoryMaterial_support_as_programmed parameter
      material hmaterial)



abbrev OutputTrace (α : Type) := α × List HashOutput

theorem outputTrace_bind_fst {α : Type _} {β : Type _} {γ : Type _}
    (first : ProbComp (OutputTrace α))
    (rest : α → List HashOutput → ProbComp (OutputTrace β))
    (erasedFirst : ProbComp α) (erasedRest : α → ProbComp β)
    (combine : α → β → γ)
    (hfirst : Prod.fst <$> first = erasedFirst)
    (hrest : ∀ value outputs,
      Prod.fst <$> rest value outputs = erasedRest value) :
    Prod.fst <$> (do
      let left ← first
      let right ← rest left.1 left.2
      pure (combine left.1 right.1, right.2)) = (do
      let left ← erasedFirst
      let right ← erasedRest left
      pure (combine left right)) := by
  calc
    _ = (first >>= fun left =>
        (Prod.fst <$> rest left.1 left.2) >>= fun right =>
        pure (combine left.1 right)) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ = (first >>= fun left =>
        erasedRest left.1 >>= fun right =>
        pure (combine left.1 right)) := by
      apply bind_congr
      intro left
      rw [hrest]
    _ = ((Prod.fst <$> first) >>= fun left =>
        erasedRest left >>= fun right => pure (combine left right)) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ = _ := by rw [hfirst]

theorem evalDist_outputTrace_bind_snd {α : Type _} {β : Type _} {γ : Type _}
    (first : ProbComp (OutputTrace α))
    (rest : α → List HashOutput → ProbComp (OutputTrace β))
    (combine : α → β → γ) (outputs : List HashOutput)
    (firstCount secondCount : Nat)
    (hfirst : (Prod.snd <$> first) =ᵈ
      ((outputs ++ ·) <$>
        uniformSnocList HashOutput firstCount))
    (hrest : ∀ value nextOutputs,
      (Prod.snd <$> rest value nextOutputs) =ᵈ
      ((nextOutputs ++ ·) <$>
        uniformSnocList HashOutput secondCount)) :
    (Prod.snd <$> (do
      let left ← first
      let right ← rest left.1 left.2
      pure (combine left.1 right.1, right.2))) =ᵈ
    ((outputs ++ ·) <$>
      uniformSnocList HashOutput (firstCount + secondCount)) := by
  calc
    _ =ᵈ (first >>= fun left =>
        Prod.snd <$> rest left.1 left.2) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ (first >>= fun left =>
        (left.2 ++ ·) <$> uniformSnocList HashOutput secondCount) := by
      apply EvalDistEq.bind_right
      intro left
      exact hrest left.1 left.2
    _ =ᵈ ((Prod.snd <$> first) >>= fun leftOutputs =>
        (leftOutputs ++ ·) <$>
          uniformSnocList HashOutput secondCount) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ (((outputs ++ ·) <$>
          uniformSnocList HashOutput firstCount) >>= fun leftOutputs =>
        (leftOutputs ++ ·) <$>
          uniformSnocList HashOutput secondCount) :=
      hfirst.bind_left _
    _ =ᵈ ((outputs ++ ·) <$>
        (do
          let left ← uniformSnocList HashOutput firstCount
          let right ← uniformSnocList HashOutput secondCount
          pure (left ++ right))) := by
      simp [map_eq_bind_pure_comp, bind_assoc, List.append_assoc]
    _ = _ := by rw [uniformSnocList_append]

noncomputable def outputChainTrajectoryTrace
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : (steps : Nat) → Digest → QueryCache HashSpec →
      List HashOutput →
      ProbComp (OutputTrace (Vector Digest (steps + 1) × QueryCache HashSpec))
  | 0, value, cache, outputs =>
      pure ((Vector.ofFn (fun _ => value), cache), outputs)
  | steps + 1, value, cache, outputs => do
      let prior ← outputChainTrajectoryTrace parameter key chain position
        steps value cache outputs
      if hvalid : position + steps < chainLength - 1 then
        let output ← $ᵗ HashOutput
        pure ((prior.1.1.push (truncateHash output),
          prior.1.2.cacheQuery
            (Concrete.CacheView.keyChainInput parameter key chain
              ⟨position + steps, hvalid⟩ prior.1.1.back)
            output), prior.2 ++ [output])
      else
        pure ((prior.1.1.push 0, prior.1.2), prior.2)

noncomputable def outputFixedSeedChainTrajectoriesTrace
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    QueryCache HashSpec → List ChainKey → List HashOutput →
      ProbComp (OutputTrace
        (List (Vector Digest (steps + 1)) × QueryCache HashSpec))
  | cache, [], outputs => pure (([], cache), outputs)
  | cache, key :: keys, outputs => do
      let first ← outputChainTrajectoryTrace parameter key chain 0 steps
        (start key chain) cache outputs
      let rest ← outputFixedSeedChainTrajectoriesTrace parameter start chain
        steps first.1.2 keys first.2
      pure ((first.1.1 :: rest.1.1, rest.1.2), rest.2)

noncomputable def outputAllChainTrajectoriesTrace
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    QueryCache HashSpec → List ChainIndex → List HashOutput →
      ProbComp (OutputTrace (AllChainTrajectories × QueryCache HashSpec))
  | cache, [], outputs => pure ((fun _ => [], cache), outputs)
  | cache, chain :: chains, outputs => do
      let first ← outputFixedSeedChainTrajectoriesTrace parameter start chain
        (chainLength - 1) cache allChainKeys outputs
      let rest ← outputAllChainTrajectoriesTrace parameter start first.1.2
        chains first.2
      pure ((Function.update rest.1.1 chain first.1.1, rest.1.2), rest.2)

noncomputable def outputGlobalChainTrajectoryMaterialTrace
    (parameter : PublicParameter) :
    ProbComp (OutputTrace GlobalChainTrajectoryMaterial) := do
  let start ← Concrete.sampleChainStarts
  let trajectories ← outputAllChainTrajectoriesTrace parameter start ∅
    allChains []
  let material : GlobalChainTrajectoryMaterial :=
    (start, (trajectories.1.1, trajectories.1.2))
  pure (material, trajectories.2)

theorem outputChainTrajectoryTrace_fst
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (value : Digest)
      (cache : QueryCache HashSpec) (outputs : List HashOutput),
      Prod.fst <$> outputChainTrajectoryTrace parameter key chain position
        steps value cache outputs =
      outputChainTrajectory parameter key chain position steps value cache := by
  intro steps
  induction steps with
  | zero =>
      intro value cache outputs
      simp [outputChainTrajectoryTrace, outputChainTrajectory]
  | succ steps ih =>
      intro value cache outputs
      rw [outputChainTrajectoryTrace, outputChainTrajectory]
      calc
        _ = ((Prod.fst <$> outputChainTrajectoryTrace parameter key chain
              position steps value cache outputs) >>= fun prior =>
            if hvalid : position + steps < chainLength - 1 then
              outputChainExtension parameter key chain
                ⟨position + steps, hvalid⟩ prior.1 prior.2
            else
              pure (prior.1.push 0, prior.2)) := by
          by_cases hvalid : position + steps < chainLength - 1
          · simp [hvalid, outputChainExtension, map_eq_bind_pure_comp,
              bind_assoc]
          · simp [hvalid, map_eq_bind_pure_comp, bind_assoc]
        _ = _ := by rw [ih value cache outputs]

theorem outputFixedSeedChainTrajectoriesTrace_fst
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) : ∀ (keys : List ChainKey)
      (cache : QueryCache HashSpec) (outputs : List HashOutput),
      Prod.fst <$> outputFixedSeedChainTrajectoriesTrace parameter start chain
        steps cache keys outputs =
      outputFixedSeedChainTrajectoriesFromCache parameter start chain steps
        cache keys := by
  intro keys
  induction keys with
  | nil =>
      intro cache outputs
      simp [outputFixedSeedChainTrajectoriesTrace,
        outputFixedSeedChainTrajectoriesFromCache]
  | cons key keys ih =>
      intro cache outputs
      rw [outputFixedSeedChainTrajectoriesTrace,
        outputFixedSeedChainTrajectoriesFromCache]
      exact outputTrace_bind_fst
        (outputChainTrajectoryTrace parameter key chain 0 steps
          (start key chain) cache outputs)
        (fun first nextOutputs =>
          outputFixedSeedChainTrajectoriesTrace parameter start chain steps
            first.2 keys nextOutputs)
        (outputChainTrajectory parameter key chain 0 steps
          (start key chain) cache)
        (fun first => outputFixedSeedChainTrajectoriesFromCache parameter start
          chain steps first.2 keys)
        (fun first rest => (first.1 :: rest.1, rest.2))
        (outputChainTrajectoryTrace_fst parameter key chain 0 steps
          (start key chain) cache outputs)
        (fun first nextOutputs => ih first.2 nextOutputs)

theorem outputAllChainTrajectoriesTrace_fst
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (outputs : List HashOutput),
      Prod.fst <$> outputAllChainTrajectoriesTrace parameter start cache chains
        outputs =
      outputAllChainTrajectoriesFromCache parameter start cache chains := by
  intro chains
  induction chains with
  | nil =>
      intro cache outputs
      simp [outputAllChainTrajectoriesTrace,
        outputAllChainTrajectoriesFromCache]
  | cons chain chains ih =>
      intro cache outputs
      rw [outputAllChainTrajectoriesTrace,
        outputAllChainTrajectoriesFromCache]
      exact outputTrace_bind_fst
        (outputFixedSeedChainTrajectoriesTrace parameter start chain
          (chainLength - 1) cache allChainKeys outputs)
        (fun first nextOutputs => outputAllChainTrajectoriesTrace parameter
          start first.2 chains nextOutputs)
        (outputFixedSeedChainTrajectoriesFromCache parameter start chain
          (chainLength - 1) cache allChainKeys)
        (fun first => outputAllChainTrajectoriesFromCache parameter start
          first.2 chains)
        (fun first rest =>
          (Function.update rest.1 chain first.1, rest.2))
        (outputFixedSeedChainTrajectoriesTrace_fst parameter start chain
          (chainLength - 1) allChainKeys cache outputs)
        (fun first nextOutputs => ih first.2 nextOutputs)

theorem outputGlobalChainTrajectoryMaterialTrace_fst
    (parameter : PublicParameter) :
    Prod.fst <$> outputGlobalChainTrajectoryMaterialTrace parameter =
      outputGlobalChainTrajectoryMaterial parameter := by
  unfold outputGlobalChainTrajectoryMaterialTrace
    outputGlobalChainTrajectoryMaterial
  simp only [map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro start
  rw [← outputAllChainTrajectoriesTrace_fst parameter start allChains ∅ []]
  simp [map_eq_bind_pure_comp, bind_assoc]

theorem evalDist_outputChainTrajectoryTrace_snd
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (value : Digest)
      (cache : QueryCache HashSpec) (outputs : List HashOutput),
      position + steps ≤ chainLength - 1 →
      (Prod.snd <$> outputChainTrajectoryTrace parameter key chain
        position steps value cache outputs) =ᵈ
      ((outputs ++ ·) <$> uniformSnocList HashOutput steps) := by
  intro steps
  induction steps with
  | zero =>
      intro value cache outputs _hsteps
      simp [outputChainTrajectoryTrace, uniformSnocList]
  | succ steps ih =>
      intro value cache outputs hsteps
      have hvalid : position + steps < chainLength - 1 := by omega
      rw [outputChainTrajectoryTrace]
      simp only [hvalid, ↓reduceDIte]
      calc
        _ =ᵈ ((Prod.snd <$> outputChainTrajectoryTrace parameter key
              chain position steps value cache outputs) >>= fun prior =>
            ($ᵗ HashOutput) >>= fun output => pure (prior ++ [output])) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (((outputs ++ ·) <$>
              uniformSnocList HashOutput steps) >>= fun prior =>
            ($ᵗ HashOutput) >>= fun output => pure (prior ++ [output])) :=
          (ih value cache outputs (by omega)).bind_left _
        _ =ᵈ ((outputs ++ ·) <$>
              uniformSnocList HashOutput (steps + 1)) := by
          simp [uniformSnocList, map_eq_bind_pure_comp, bind_assoc,
            List.append_assoc]

theorem evalDist_outputFixedSeedChainTrajectoriesTrace_snd
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    ∀ (keys : List ChainKey) (cache : QueryCache HashSpec)
      (outputs : List HashOutput),
      (Prod.snd <$> outputFixedSeedChainTrajectoriesTrace parameter
        start chain steps cache keys outputs) =ᵈ
      ((outputs ++ ·) <$>
        uniformSnocList HashOutput (keys.length * steps)) := by
  intro keys
  induction keys with
  | nil =>
      intro cache outputs
      simp [outputFixedSeedChainTrajectoriesTrace, uniformSnocList]
  | cons key keys ih =>
      intro cache outputs
      rw [outputFixedSeedChainTrajectoriesTrace]
      calc
        _ =ᵈ ((outputs ++ ·) <$> uniformSnocList HashOutput
              (steps + keys.length * steps)) :=
          evalDist_outputTrace_bind_snd
            (outputChainTrajectoryTrace parameter key chain 0 steps
              (start key chain) cache outputs)
            (fun first nextOutputs =>
              outputFixedSeedChainTrajectoriesTrace parameter start chain
                steps first.2 keys nextOutputs)
            (fun first rest => (first.1 :: rest.1, rest.2)) outputs steps
            (keys.length * steps)
            (evalDist_outputChainTrajectoryTrace_snd parameter key chain 0
              steps (start key chain) cache outputs
                (by simpa using hsteps))
            (fun first nextOutputs => ih first.2 nextOutputs)
        _ = _ := by
          congr 2
          simp [Nat.succ_mul, Nat.add_comm]

theorem evalDist_outputAllChainTrajectoriesTrace_snd
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex) (cache : QueryCache HashSpec)
      (outputs : List HashOutput),
      (Prod.snd <$> outputAllChainTrajectoriesTrace parameter start
        cache chains outputs) =ᵈ
      ((outputs ++ ·) <$> uniformSnocList HashOutput
        (chains.length * (allChainKeys.length * (chainLength - 1)))) := by
  intro chains
  induction chains with
  | nil =>
      intro cache outputs
      simp [outputAllChainTrajectoriesTrace, uniformSnocList]
  | cons chain chains ih =>
      intro cache outputs
      rw [outputAllChainTrajectoriesTrace]
      let blockSize := allChainKeys.length * (chainLength - 1)
      calc
        _ =ᵈ ((outputs ++ ·) <$> uniformSnocList HashOutput
              (blockSize + chains.length * blockSize)) :=
          evalDist_outputTrace_bind_snd
            (outputFixedSeedChainTrajectoriesTrace parameter start chain
              (chainLength - 1) cache allChainKeys outputs)
            (fun first nextOutputs => outputAllChainTrajectoriesTrace parameter
              start first.2 chains nextOutputs)
            (fun first rest =>
              (Function.update rest.1 chain first.1, rest.2))
            outputs blockSize (chains.length * blockSize)
            (evalDist_outputFixedSeedChainTrajectoriesTrace_snd parameter start
              chain (chainLength - 1) le_rfl allChainKeys cache outputs)
            (fun first nextOutputs => ih first.2 nextOutputs)
        _ = _ := by
          congr 2
          simp [blockSize, Nat.succ_mul, Nat.add_comm]

noncomputable def outputTraceRandomness
    (trace : OutputTrace GlobalChainTrajectoryMaterial) :
    (ChainKey → ChainIndex → Digest) × GlobalChainEdgeOutputTable :=
  (trace.1.1, globalChainEdgeOutputTableOfOutputTape trace.2)

theorem evalDist_outputTraceRandomness_eq_uniform
    (parameter : PublicParameter) :
    (outputTraceRandomness <$>
      outputGlobalChainTrajectoryMaterialTrace parameter) =ᵈ
    uniformGlobalChainKeygenRandomness := by
  have hconditional (start : ChainKey → ChainIndex → Digest) :
      ((fun result =>
        (start, globalChainEdgeOutputTableOfOutputTape result.2)) <$>
          outputAllChainTrajectoriesTrace parameter start ∅ allChains []) =ᵈ
      ((fun table => (start, table)) <$>
        (globalChainEdgeOutputTableOfOutputTape <$>
          uniformSnocList HashOutput globalOutputEdgeOrder.length)) := by
    let trace := outputAllChainTrajectoriesTrace parameter start ∅ allChains []
    have htape : (Prod.snd <$> trace) =ᵈ
        (uniformSnocList HashOutput globalOutputEdgeOrder.length) := by
      calc
        _ =ᵈ (uniformSnocList HashOutput
            (allChains.length *
              (allChainKeys.length * (chainLength - 1)))) := by
          simpa [trace] using
            evalDist_outputAllChainTrajectoriesTrace_snd parameter start
              allChains ∅ []
        _ = _ := by rw [globalOutputEdgeOrder_length]
    calc
      _ =ᵈ ((fun table => (start, table)) <$>
          (globalChainEdgeOutputTableOfOutputTape <$>
            (Prod.snd <$> trace))) := by
        simp [trace, Functor.map_map]
      _ =ᵈ _ := (htape.map _).map _
  calc
    _ =ᵈ (Concrete.sampleChainStarts >>= fun start =>
        (fun table => (start, table)) <$>
          (globalChainEdgeOutputTableOfOutputTape <$>
            uniformSnocList HashOutput globalOutputEdgeOrder.length)) := by
      unfold outputTraceRandomness outputGlobalChainTrajectoryMaterialTrace
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      apply EvalDistEq.bind_right
      intro start
      simpa [map_eq_bind_pure_comp] using hconditional start
    _ =ᵈ uniformGlobalChainKeygenRandomness := by
      rw [uniformGlobalChainKeygenRandomness, seq_eq_bind_map, bind_map_left]
      exact EvalDistEq.bind_right _ fun _ =>
        (evalDist_globalChainEdgeOutputTableOfOutputTape_uniformSnoc_eq_uniform.trans
          (EvalDistEq.of_forall_prEvent_eq
            (SampleableType.prEvent_uniformSample_inst_irrel _ _))).map _

theorem outputChainTrajectoryTrace_support_info
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (value : Digest)
      (cache : QueryCache HashSpec) (initialOutputs : List HashOutput)
      (hsteps : position + steps ≤ chainLength - 1),
      ∀
      (result : OutputTrace
        (Vector Digest (steps + 1) × QueryCache HashSpec)),
      result ∈ support (outputChainTrajectoryTrace parameter key chain
        position steps value cache initialOutputs) →
      ∃ sampled : Fin steps → HashOutput,
        result.2 = initialOutputs ++ List.ofFn sampled ∧
        ∀ index : Fin steps,
          result.1.1[index.succ] = truncateHash (sampled index) ∧
          result.1.2
              (Concrete.CacheView.keyChainInput parameter key chain
                ⟨position + index.val, by omega⟩
                result.1.1[index.castSucc]) =
            some (sampled index) := by
  intro steps
  induction steps with
  | zero =>
      intro value cache initialOutputs _hsteps result hresult
      simp only [outputChainTrajectoryTrace, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      refine ⟨Fin.elim0, by simp, ?_⟩
      exact fun index => Fin.elim0 index
  | succ steps ih =>
      intro value cache initialOutputs hsteps result hresult
      have hvalid : position + steps < chainLength - 1 := by omega
      rw [outputChainTrajectoryTrace, mem_support_bind_iff] at hresult
      obtain ⟨prior, hprior, hrest⟩ := hresult
      simp only [hvalid, ↓reduceDIte, mem_support_bind_iff] at hrest
      obtain ⟨output, _houtput, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      obtain ⟨sampled, htape, hsampled⟩ :=
        ih value cache initialOutputs (by omega) prior hprior
      let extended : Fin (steps + 1) → HashOutput :=
        Fin.lastCases output sampled
      refine ⟨extended, ?_, ?_⟩
      · rw [htape, List.ofFn_succ']
        simp [extended, List.append_assoc]
      · intro index
        refine Fin.lastCases ?_ (fun priorIndex => ?_) index
        · dsimp only [Prod.fst, Prod.snd]
          constructor
          · simp [extended]
          · have hsource :
                (prior.1.1.push
                  (truncateHash output))[(Fin.last steps).castSucc] =
                    prior.1.1.back := by
              simp [Vector.back]
            rw [hsource]
            let input := Concrete.CacheView.keyChainInput parameter key chain
                ⟨position + steps, hvalid⟩ prior.1.1.back
            convert QueryCache.cacheQuery_self prior.1.2 input output using 1 <;>
              simp [input, extended]
        · dsimp only [Prod.fst, Prod.snd]
          have hpriorInfo := hsampled priorIndex
          constructor
          · simpa [extended] using hpriorInfo.1
          · have hsource :
                (prior.1.1.push
                  (truncateHash output))[priorIndex.castSucc.castSucc] =
                    prior.1.1[priorIndex.castSucc] := by
              simp
            rw [hsource]
            let priorStep : ChainStep :=
                ⟨position + priorIndex.val, by omega⟩
            let newStep : ChainStep := ⟨position + steps, hvalid⟩
            let priorInput := Concrete.CacheView.keyChainInput parameter key
              chain priorStep prior.1.1[priorIndex.castSucc]
            let newInput := Concrete.CacheView.keyChainInput parameter key chain
              newStep prior.1.1.back
            have hinputNe : priorInput ≠ newInput := by
              intro heq
              have hparts := (Concrete.CacheView.keyChainInput_eq_iff parameter
                key key chain chain priorStep newStep
                prior.1.1[priorIndex.castSucc] prior.1.1.back).mp heq
              have hstep := congrArg Fin.val hparts.2.2.1
              simp [priorStep, newStep] at hstep
              omega
            have hcache : (prior.1.2.cacheQuery newInput output) priorInput =
                some (sampled priorIndex) := by
              rw [QueryCache.cacheQuery_of_ne _ _ hinputNe]
              simpa [priorInput, priorStep] using hpriorInfo.2
            simpa [priorInput, newInput, priorStep, newStep, extended] using
              hcache

def chainTrajectoryOutputTable
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (trajectory : FullChainTrajectory) (cache : QueryCache HashSpec) :
    ChainStep → HashOutput := fun step =>
  (cache (Concrete.CacheView.keyChainInput parameter key chain step
    (trajectory.get step.castSucc))).getD 0

theorem outputChainTrajectoryTrace_full_tape
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (value : Digest) (cache : QueryCache HashSpec)
    (initialOutputs : List HashOutput)
    (result : OutputTrace (FullChainTrajectory × QueryCache HashSpec))
    (hresult : result ∈ support
      (outputChainTrajectoryTrace parameter key chain 0 (chainLength - 1)
        value cache initialOutputs)) :
    result.2 = initialOutputs ++ outputChainSteps.map
      (chainTrajectoryOutputTable parameter key chain result.1.1
        result.1.2) := by
  obtain ⟨sampled, htape, hsampled⟩ :=
    outputChainTrajectoryTrace_support_info parameter key chain 0
      (chainLength - 1) value cache initialOutputs le_rfl result hresult
  rw [htape]
  congr 1
  rw [show outputChainSteps.map
      (chainTrajectoryOutputTable parameter key chain result.1.1 result.1.2) =
      List.ofFn (chainTrajectoryOutputTable parameter key chain result.1.1
        result.1.2) by simp [outputChainSteps]]
  congr 1
  funext step
  have hinfo := hsampled step
  have hstep : (⟨0 + step.val, by omega⟩ : ChainStep) = step := by
    apply Fin.ext
    simp
  rw [hstep] at hinfo
  have hcache : result.1.2
      (Concrete.CacheView.keyChainInput parameter key chain step
        (result.1.1.get step.castSucc)) = some (sampled step) :=
    hinfo.2
  simp [chainTrajectoryOutputTable, hcache]

theorem outputChainTrajectoryTrace_preserves_other
    (parameter : PublicParameter) (key targetLeafIndex : ChainKey)
    (chain targetChain : ChainIndex) (targetStep : ChainStep)
    (targetValue : Digest) (hother : targetLeafIndex ≠ key ∨ targetChain ≠ chain)
    (position steps : Nat) (value : Digest) (cache : QueryCache HashSpec)
    (initialOutputs : List HashOutput)
    (result : OutputTrace
      (Vector Digest (steps + 1) × QueryCache HashSpec))
    (hresult : result ∈ support
      (outputChainTrajectoryTrace parameter key chain position steps value
        cache initialOutputs)) :
    result.1.2 (Concrete.CacheView.keyChainInput parameter targetLeafIndex targetChain
        targetStep targetValue) =
      cache (Concrete.CacheView.keyChainInput parameter targetLeafIndex targetChain
        targetStep targetValue) := by
  induction steps with
  | zero =>
      simp only [outputChainTrajectoryTrace, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      rfl
  | succ steps ih =>
      rw [outputChainTrajectoryTrace, mem_support_bind_iff] at hresult
      obtain ⟨prior, hprior, hrest⟩ := hresult
      split at hrest
      · rename_i hvalid
        rw [mem_support_bind_iff] at hrest
        obtain ⟨output, _houtput, hpure⟩ := hrest
        simp only [support_pure, Set.mem_singleton_iff] at hpure
        subst result
        dsimp only [Prod.fst, Prod.snd]
        have hinputNe :
            Concrete.CacheView.keyChainInput parameter targetLeafIndex targetChain
                targetStep targetValue ≠
              Concrete.CacheView.keyChainInput parameter key chain
                ⟨position + steps, hvalid⟩ prior.1.1.back := by
          intro heq
          have hparts := (Concrete.CacheView.keyChainInput_eq_iff parameter
            targetLeafIndex key targetChain chain targetStep
            ⟨position + steps, hvalid⟩ targetValue prior.1.1.back).mp heq
          exact hother.elim (· hparts.1) (· hparts.2.1)
        rw [QueryCache.cacheQuery_of_ne _ _ hinputNe]
        exact ih prior hprior
      · simp only [support_pure, Set.mem_singleton_iff] at hrest
        subst result
        dsimp only [Prod.fst, Prod.snd]
        exact ih prior hprior

theorem outputFixedSeedChainTrajectoriesTrace_preserves_other
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain targetChain : ChainIndex) (targetLeafIndex : ChainKey)
    (targetStep : ChainStep) (targetValue : Digest) (steps : Nat)
    (keys : List ChainKey) (cache : QueryCache HashSpec)
    (initialOutputs : List HashOutput)
    (result : OutputTrace
      (List (Vector Digest (steps + 1)) × QueryCache HashSpec))
    (hother : targetChain ≠ chain ∨ targetLeafIndex ∉ keys)
    (hresult : result ∈ support
      (outputFixedSeedChainTrajectoriesTrace parameter start chain steps cache
        keys initialOutputs)) :
    result.1.2 (Concrete.CacheView.keyChainInput parameter targetLeafIndex targetChain
        targetStep targetValue) =
      cache (Concrete.CacheView.keyChainInput parameter targetLeafIndex targetChain
        targetStep targetValue) := by
  induction keys generalizing cache initialOutputs result with
  | nil =>
      simp only [outputFixedSeedChainTrajectoriesTrace, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      rfl
  | cons key keys ih =>
      rw [outputFixedSeedChainTrajectoriesTrace,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      have hheadOther : targetLeafIndex ≠ key ∨ targetChain ≠ chain := by
        rcases hother with hchain | hleafIndices
        · exact Or.inr hchain
        · exact Or.inl (fun heq => hleafIndices (by simp [heq]))
      have htailOther : targetChain ≠ chain ∨ targetLeafIndex ∉ keys := by
        rcases hother with hchain | hleafIndices
        · exact Or.inl hchain
        · exact Or.inr (fun hmem => hleafIndices (by simp [hmem]))
      calc
        rest.1.2 (Concrete.CacheView.keyChainInput parameter targetLeafIndex
            targetChain targetStep targetValue) =
            first.1.2 (Concrete.CacheView.keyChainInput parameter targetLeafIndex
              targetChain targetStep targetValue) :=
          ih first.1.2 first.2 rest htailOther hrest
        _ = cache (Concrete.CacheView.keyChainInput parameter targetLeafIndex
            targetChain targetStep targetValue) :=
          outputChainTrajectoryTrace_preserves_other parameter key
            targetLeafIndex chain targetChain targetStep targetValue hheadOther 0
              steps (start key chain) cache initialOutputs first hfirst

theorem outputAllChainTrajectoriesTrace_preserves_other
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (targetChain : ChainIndex) (targetLeafIndex : ChainKey)
    (targetStep : ChainStep) (targetValue : Digest)
    (chains : List ChainIndex) (cache : QueryCache HashSpec)
    (initialOutputs : List HashOutput)
    (result : OutputTrace (AllChainTrajectories × QueryCache HashSpec))
    (hother : targetChain ∉ chains)
    (hresult : result ∈ support
      (outputAllChainTrajectoriesTrace parameter start cache chains
        initialOutputs)) :
    result.1.2 (Concrete.CacheView.keyChainInput parameter targetLeafIndex targetChain
        targetStep targetValue) =
      cache (Concrete.CacheView.keyChainInput parameter targetLeafIndex targetChain
        targetStep targetValue) := by
  induction chains generalizing cache initialOutputs result with
  | nil =>
      simp only [outputAllChainTrajectoriesTrace, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      rfl
  | cons chain chains ih =>
      rw [outputAllChainTrajectoriesTrace, mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      have hhead : targetChain ≠ chain :=
        fun heq => hother (by simp [heq])
      have htail : targetChain ∉ chains :=
        fun hmem => hother (by simp [hmem])
      calc
        rest.1.2 (Concrete.CacheView.keyChainInput parameter targetLeafIndex
            targetChain targetStep targetValue) =
            first.1.2 (Concrete.CacheView.keyChainInput parameter targetLeafIndex
              targetChain targetStep targetValue) :=
          ih first.1.2 first.2 rest htail hrest
        _ = cache (Concrete.CacheView.keyChainInput parameter targetLeafIndex
            targetChain targetStep targetValue) :=
          outputFixedSeedChainTrajectoriesTrace_preserves_other parameter
            start chain targetChain targetLeafIndex targetStep targetValue
              (chainLength - 1) allChainKeys cache initialOutputs first
                (Or.inl hhead) hfirst

def fixedChainOutputTape
    (parameter : PublicParameter) (chain : ChainIndex) :
    List ChainKey → List FullChainTrajectory → QueryCache HashSpec →
      List HashOutput
  | [], _, _ => []
  | _, [], _ => []
  | key :: keys, trajectory :: trajectories, cache =>
      outputChainSteps.map
          (chainTrajectoryOutputTable parameter key chain trajectory cache) ++
        fixedChainOutputTape parameter chain keys trajectories cache

theorem outputFixedSeedChainTrajectoriesTrace_full_tape
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) : ∀ (keys : List ChainKey), keys.Nodup →
    ∀ (cache : QueryCache HashSpec) (initialOutputs : List HashOutput)
      (result : OutputTrace
        (List FullChainTrajectory × QueryCache HashSpec)),
      result ∈ support
        (outputFixedSeedChainTrajectoriesTrace parameter start chain
          (chainLength - 1) cache keys initialOutputs) →
      result.2 = initialOutputs ++
        fixedChainOutputTape parameter chain keys result.1.1 result.1.2 := by
  intro keys hnodup
  induction keys with
  | nil =>
      intro cache initialOutputs result hresult
      simp only [outputFixedSeedChainTrajectoriesTrace, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      simp [fixedChainOutputTape]
  | cons key keys ih =>
      intro cache initialOutputs result hresult
      obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hnodup
      rw [outputFixedSeedChainTrajectoriesTrace,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      have hfirstTape := outputChainTrajectoryTrace_full_tape parameter key
        chain (start key chain) cache initialOutputs first hfirst
      have hrestTape := ih htail first.1.2 first.2 rest hrest
      have hblock : outputChainSteps.map
          (chainTrajectoryOutputTable parameter key chain first.1.1
            first.1.2) =
          outputChainSteps.map
          (chainTrajectoryOutputTable parameter key chain first.1.1
            rest.1.2) := by
        apply List.map_congr_left
        intro step _hstep
        unfold chainTrajectoryOutputTable
        have hpreserve :=
          outputFixedSeedChainTrajectoriesTrace_preserves_other parameter
            start chain chain key step (first.1.1.get step.castSucc)
              (chainLength - 1) keys first.1.2 first.2 rest
                (Or.inr hhead) hrest
        rw [hpreserve]
      rw [hrestTape, hfirstTape, hblock]
      simp [fixedChainOutputTape, List.append_assoc]

theorem fixedChainOutputTape_cache_eq_of_otherChain
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (targetChain : ChainIndex) (keys : List ChainKey)
    (trajectories : List FullChainTrajectory)
    (chains : List ChainIndex) (cache : QueryCache HashSpec)
    (initialOutputs : List HashOutput)
    (result : OutputTrace (AllChainTrajectories × QueryCache HashSpec))
    (hother : targetChain ∉ chains)
    (hresult : result ∈ support
      (outputAllChainTrajectoriesTrace parameter start cache chains
        initialOutputs)) :
    fixedChainOutputTape parameter targetChain keys trajectories result.1.2 =
      fixedChainOutputTape parameter targetChain keys trajectories cache := by
  induction keys generalizing trajectories with
  | nil => simp [fixedChainOutputTape]
  | cons key keys ih =>
      cases trajectories with
      | nil => simp [fixedChainOutputTape]
      | cons trajectory trajectories =>
          rw [fixedChainOutputTape, fixedChainOutputTape]
          congr 1
          · apply List.map_congr_left
            intro step _hstep
            unfold chainTrajectoryOutputTable
            rw [outputAllChainTrajectoriesTrace_preserves_other parameter
              start targetChain key step (trajectory.get step.castSucc)
                chains cache initialOutputs result hother hresult]
          · exact ih trajectories

noncomputable def allChainOutputTape
    (parameter : PublicParameter) : List ChainIndex → AllChainTrajectories →
      QueryCache HashSpec → List HashOutput
  | [], _, _ => []
  | chain :: chains, trajectories, cache =>
      fixedChainOutputTape parameter chain allChainKeys (trajectories chain) cache ++
        allChainOutputTape parameter chains trajectories cache

theorem allChainOutputTape_update_of_not_mem
    (parameter : PublicParameter) (chains : List ChainIndex)
    (trajectories : AllChainTrajectories) (updatedChain : ChainIndex)
    (updatedTrajectories : List FullChainTrajectory)
    (cache : QueryCache HashSpec) (hnot : updatedChain ∉ chains) :
    allChainOutputTape parameter chains
        (Function.update trajectories updatedChain updatedTrajectories) cache =
      allChainOutputTape parameter chains trajectories cache := by
  induction chains with
  | nil => rfl
  | cons chain chains ih =>
      have hne : chain ≠ updatedChain := fun heq => hnot (by simp [heq])
      have htail : updatedChain ∉ chains :=
        fun hmem => hnot (by simp [hmem])
      rw [allChainOutputTape, allChainOutputTape,
        Function.update_of_ne hne, ih htail]

theorem outputAllChainTrajectoriesTrace_full_tape
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest) :
    ∀ (chains : List ChainIndex), chains.Nodup →
    ∀ (cache : QueryCache HashSpec) (initialOutputs : List HashOutput)
      (result : OutputTrace (AllChainTrajectories × QueryCache HashSpec)),
      result ∈ support
        (outputAllChainTrajectoriesTrace parameter start cache chains
          initialOutputs) →
      result.2 = initialOutputs ++
        allChainOutputTape parameter chains result.1.1 result.1.2 := by
  intro chains hnodup
  induction chains with
  | nil =>
      intro cache initialOutputs result hresult
      simp only [outputAllChainTrajectoriesTrace, support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      simp [allChainOutputTape]
  | cons chain chains ih =>
      intro cache initialOutputs result hresult
      obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hnodup
      rw [outputAllChainTrajectoriesTrace, mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      dsimp only [Prod.fst, Prod.snd]
      have hfirstTape :=
        outputFixedSeedChainTrajectoriesTrace_full_tape parameter start chain
          allChainKeys allChainKeys_nodup cache initialOutputs first hfirst
      have hrestTape := ih htail first.1.2 first.2 rest hrest
      have hblock := fixedChainOutputTape_cache_eq_of_otherChain parameter start
        chain allChainKeys first.1.1 chains first.1.2 first.2 rest hhead hrest
      rw [hrestTape, hfirstTape, ← hblock]
      rw [allChainOutputTape]
      rw [Function.update_self]
      rw [allChainOutputTape_update_of_not_mem parameter chains rest.1.1 chain
        first.1.1 rest.1.2 hhead]
      simp [List.append_assoc]

noncomputable def globalCachedOutputOfTrajectories
    (parameter : PublicParameter) (trajectories : AllChainTrajectories)
    (cache : QueryCache HashSpec) : GlobalChainEdgeOutputTable := fun edge =>
  (cache (globalChainTableEdgeInput parameter
    (globalChainValueTableOfTrajectories trajectories) edge)).getD 0

noncomputable def fixedCachedOutputOfTrajectories
    (parameter : PublicParameter) (chain : ChainIndex)
    (trajectories : List FullChainTrajectory)
    (cache : QueryCache HashSpec) : ChainKey × ChainStep → HashOutput := fun edge =>
  (cache (Concrete.CacheView.keyChainInput parameter edge.1 chain edge.2
    (chainValueTableOfList trajectories
      (edge.1, chainStepDigit edge.2)))).getD 0

theorem fixedChainOutputTape_eq_edgeMap
    (parameter : PublicParameter) (chain : ChainIndex)
    (trajectories : List FullChainTrajectory) (cache : QueryCache HashSpec)
    (hlength : trajectories.length = Fintype.card ChainKey) :
    fixedChainOutputTape parameter chain allChainKeys trajectories cache =
      (allChainKeys ×ˢ outputChainSteps).map
        (fixedCachedOutputOfTrajectories parameter chain trajectories cache) := by
  let table := chainValueTableOfList trajectories
  have hinverse : listOfChainValueTable table = trajectories :=
    listOfChainValueTable_chainValueTableOfList trajectories hlength
  rw [← hinverse]
  change fixedChainOutputTape parameter chain allChainKeys
      (allChainKeys.map fun key => FullChainTrajectory.ofDigitTable fun digit =>
        table (key, digit)) cache = _
  have hgeneral : ∀ keys : List ChainKey,
      fixedChainOutputTape parameter chain keys
          (keys.map fun key => FullChainTrajectory.ofDigitTable fun digit =>
            table (key, digit)) cache =
        (keys ×ˢ outputChainSteps).map fun edge =>
          (cache (Concrete.CacheView.keyChainInput parameter edge.1 chain edge.2
            (table (edge.1, chainStepDigit edge.2)))).getD 0 := by
    intro keys
    induction keys with
    | nil => simp [fixedChainOutputTape]
    | cons key keys ih =>
        rw [List.map_cons, fixedChainOutputTape, List.product_cons,
          List.map_append, ih]
        congr 1
  rw [hgeneral allChainKeys]
  apply List.map_congr_left
  rintro ⟨key, step⟩ _hedge
  simp only [fixedCachedOutputOfTrajectories]
  rw [hinverse]

theorem allChainOutputTape_eq_edgeMap
    (parameter : PublicParameter) (trajectories : AllChainTrajectories)
    (cache : QueryCache HashSpec)
    (hlength : ∀ chain, (trajectories chain).length = Fintype.card ChainKey) :
    allChainOutputTape parameter allChains trajectories cache =
      globalOutputEdgeOrder.map
        (globalCachedOutputOfTrajectories parameter trajectories cache) := by
  unfold globalOutputEdgeOrder
  have hgeneral : ∀ chains : List ChainIndex,
      allChainOutputTape parameter chains trajectories cache =
        (chains ×ˢ (allChainKeys ×ˢ outputChainSteps)).map
          (globalCachedOutputOfTrajectories parameter trajectories cache) := by
    intro chains
    induction chains with
    | nil => simp [allChainOutputTape]
    | cons chain chains ih =>
        rw [allChainOutputTape, List.product_cons, List.map_append, ih]
        rw [fixedChainOutputTape_eq_edgeMap parameter chain
          (trajectories chain) cache (hlength chain)]
        rw [List.map_map]
        congr 1
  exact hgeneral allChains

theorem outputGlobalChainTrajectoryMaterialTrace_material_support
    (parameter : PublicParameter)
    (trace : OutputTrace GlobalChainTrajectoryMaterial)
    (htrace : trace ∈ support
      (outputGlobalChainTrajectoryMaterialTrace parameter)) :
    trace.1 ∈ support (outputGlobalChainTrajectoryMaterial parameter) := by
  have hmapped : trace.1 ∈ support
      (Prod.fst <$> outputGlobalChainTrajectoryMaterialTrace parameter) := by
    rw [support_map]
    exact ⟨trace, htrace, rfl⟩
  rw [outputGlobalChainTrajectoryMaterialTrace_fst parameter] at hmapped
  exact hmapped

theorem outputGlobalChainTrajectoryMaterialTrace_full_tape
    (parameter : PublicParameter)
    (trace : OutputTrace GlobalChainTrajectoryMaterial)
    (htrace : trace ∈ support
      (outputGlobalChainTrajectoryMaterialTrace parameter)) :
    trace.2 = allChainOutputTape parameter allChains trace.1.2.1
      trace.1.2.2 := by
  rw [outputGlobalChainTrajectoryMaterialTrace,
    mem_support_bind_iff] at htrace
  obtain ⟨start, _hsecret, htrace⟩ := htrace
  rw [mem_support_bind_iff] at htrace
  obtain ⟨trajectories, htrajectories, hpure⟩ := htrace
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst trace
  simpa using outputAllChainTrajectoriesTrace_full_tape parameter start
    allChains allChains_nodup ∅ [] trajectories htrajectories

theorem globalChainEdgeOutputTableOfOutputTrace_eq_cached
    (parameter : PublicParameter)
    (trace : OutputTrace GlobalChainTrajectoryMaterial)
    (htrace : trace ∈ support
      (outputGlobalChainTrajectoryMaterialTrace parameter)) :
    globalChainEdgeOutputTableOfOutputTape trace.2 =
      globalCachedOutputOfTrajectories parameter trace.1.2.1 trace.1.2.2 := by
  have hmaterial :=
    outputGlobalChainTrajectoryMaterialTrace_material_support parameter trace
      htrace
  have hactual := outputGlobalChainTrajectoryMaterial_support_as_actual
    parameter trace.1 hmaterial
  have hinfo := Concrete.allChainTrajectoriesFromCache_support_info parameter
    trace.1.1 allChains ∅ trace.1.2 allChains_nodup hactual
  have hlength : ∀ chain, (trace.1.2.1 chain).length = Fintype.card ChainKey := by
    intro chain
    exact (hinfo.2 chain (mem_allChains chain)).1
  rw [outputGlobalChainTrajectoryMaterialTrace_full_tape parameter trace htrace,
    allChainOutputTape_eq_edgeMap parameter trace.1.2.1 trace.1.2.2 hlength,
    globalChainEdgeOutputTableOfOutputTape_map]


end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/CappedGlobalChainOutputUniformity.lean
section

@[expose] public section

/-!
# Presampled chains as uniform key generation randomness

`globalChainRandomnessOfMaterial` reads presampled chain material as chain starts and a table of
hash outputs over the chain edges: the starts are the material's
(`globalChainRandomnessOfMaterial_secret`) and each edge's output is what the material's cache holds
at its input (`globalChainRandomnessOfMaterial_output_cached`). Over
`outputGlobalChainTrajectoryMaterial` it is distributed as `uniformGlobalChainKeygenRandomness`
(`evalDist_outputGlobalChainRandomness_eq_uniform`), which `CappedGlobalChainHighSetup` uses.
-/

open OracleComp OracleSpec

namespace XmssSecurity.CappedChain

noncomputable def globalChainTableHighViewOfMaterial
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial) :
    (GlobalChainValueIndex → Digest) × (GlobalChainEdgeIndex → Digest) :=
  let table := globalChainTrajectoryMaterialTable material
  (table, globalChainEdgeHighTableOfCache material.2.2 parameter table)

noncomputable def globalChainRandomnessOfMaterial
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial) :
    (ChainKey → ChainIndex → Digest) × GlobalChainEdgeOutputTable :=
  globalChainKeygenRandomnessOfView
    (globalChainTableHighViewOfMaterial parameter material)

theorem globalChainRandomnessOfMaterial_secret
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (outputGlobalChainTrajectoryMaterial parameter)) :
    (globalChainRandomnessOfMaterial parameter material).1 = material.1 := by
  have hseeds := outputGlobalChainTrajectoryMaterial_seedsMatch parameter
    material hmaterial (fun _ => none)
  change (globalChainTableMaterialEquiv
    (globalChainTrajectoryMaterialTable material)).1 = material.1
  funext key chain
  have h := (hseeds key chain).symm
  rw [startSecretKey_keyChainStart_apply] at h
  exact h

theorem globalChainRandomnessOfMaterial_output_cached
    (parameter : PublicParameter) (material : GlobalChainTrajectoryMaterial)
    (hmaterial : material ∈ support
      (outputGlobalChainTrajectoryMaterial parameter))
    (edge : GlobalChainEdgeIndex) :
    material.2.2
        (globalChainTableEdgeInput parameter
          (globalChainTrajectoryMaterialTable material) edge) =
      some ((globalChainRandomnessOfMaterial parameter material).2 edge) := by
  have hmatches := outputGlobalChainTrajectoryMaterial_edgesMatch parameter
    material hmaterial
  obtain ⟨output, hcached, htarget⟩ := hmatches edge
  have houtput : (globalChainRandomnessOfMaterial parameter material).2 edge =
      output := by
    change globalChainEdgeOutputFromHigh
        (globalChainEdgeHighTableOfCache material.2.2 parameter
          (globalChainTrajectoryMaterialTable material))
        (globalChainTrajectoryMaterialTable material) edge = output
    exact globalChainEdgeOutputFromHigh_eq_cached material.2.2 parameter
      (globalChainTrajectoryMaterialTable material) edge output hcached htarget
  rw [houtput]
  exact hcached

theorem globalChainRandomnessOfMaterial_eq_outputTraceRandomness
    (parameter : PublicParameter)
    (trace : OutputTrace GlobalChainTrajectoryMaterial)
    (htrace : trace ∈ support
      (outputGlobalChainTrajectoryMaterialTrace parameter)) :
    globalChainRandomnessOfMaterial parameter trace.1 =
      outputTraceRandomness trace := by
  have hmaterial :=
    outputGlobalChainTrajectoryMaterialTrace_material_support parameter trace
      htrace
  apply Prod.ext
  · exact globalChainRandomnessOfMaterial_secret parameter trace.1 hmaterial
  · change (globalChainRandomnessOfMaterial parameter trace.1).2 =
      globalChainEdgeOutputTableOfOutputTape trace.2
    rw [globalChainEdgeOutputTableOfOutputTrace_eq_cached parameter trace
      htrace]
    funext edge
    unfold globalCachedOutputOfTrajectories
    symm
    change (trace.1.2.2 (globalChainTableEdgeInput parameter
      (globalChainTrajectoryMaterialTable trace.1) edge)).getD 0 = _
    rw [globalChainRandomnessOfMaterial_output_cached parameter trace.1
      hmaterial edge]
    simp

theorem evalDist_outputGlobalChainRandomness_eq_uniform
    (parameter : PublicParameter) :
    (globalChainRandomnessOfMaterial parameter <$>
      outputGlobalChainTrajectoryMaterial parameter) =ᵈ
    uniformGlobalChainKeygenRandomness := by
  calc
    _ =ᵈ ((globalChainRandomnessOfMaterial parameter ∘ Prod.fst) <$>
        outputGlobalChainTrajectoryMaterialTrace parameter) := by
      rw [← outputGlobalChainTrajectoryMaterialTrace_fst parameter,
        Functor.map_map]
      rfl
    _ =ᵈ (outputTraceRandomness <$>
        outputGlobalChainTrajectoryMaterialTrace parameter) := by
      refine EvalDistEq.of_eq ?_
      simp only [map_eq_bind_pure_comp]
      apply OracleComp.bind_congr_of_forall_mem_support
      intro trace htrace
      change pure (globalChainRandomnessOfMaterial parameter trace.1) =
        pure (outputTraceRandomness trace)
      rw [globalChainRandomnessOfMaterial_eq_outputTraceRandomness parameter
        trace htrace]
    _ =ᵈ uniformGlobalChainKeygenRandomness :=
      evalDist_outputTraceRandomness_eq_uniform parameter

end XmssSecurity.CappedChain
end

end

-- XmssSecurity/Proof/ChainWalkCache.lean
section

@[expose] public section

/-!
# Chain walks answered from a matching table

When a chain table's first values are the keys' chain starts (`ChainTableSeedsMatch`) and the cache
answers each of its edges with the table's next value (`ChainTableEdgesMatch`), a chain walk of a
key of either layer returns the table's value without sampling or changing the cache
(`simulate_keyChainWalk_run_eq_pure_of_table_matches`), and so does a leaf index's walk
(`simulate_chainWalk_run_eq_pure_of_table_matches`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem simulate_keyChainWalk_run_eq_pure_of_table_matches
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (chain : ChainIndex) (table : ChainValueIndex → Digest)
    (hseeds : ChainTableSeedsMatch secretKey chain table)
    (hedges : ChainTableEdgesMatch cache secretKey.parameter chain table)
    (leafIndex : ChainKey) : ∀ (steps : Nat) (hsteps : steps < chainLength),
    (simulateQ randomOracle
      (Concrete.keyChainWalk secretKey.parameter leafIndex chain 0 steps
        (secretKey.keyChainStart leafIndex chain) : OracleComp HashSpec Digest)).run cache =
      pure (table (leafIndex, ⟨steps, hsteps⟩), cache) := by
  intro steps
  induction steps with
  | zero =>
      intro hsteps
      simp [Concrete.keyChainWalk, hseeds leafIndex]
  | succ steps ih =>
      intro hsteps
      have hprevious : steps < chainLength := by omega
      have hedgeStep : steps < chainLength - 1 := by omega
      rw [Concrete.keyChainWalk, simulateQ_bind, StateT.run_bind,
        ih hprevious]
      simp only [pure_bind]
      split
      · rename_i hvalid
        simp only [zero_add] at hvalid ⊢
        let edge : ChainEdgeIndex := (leafIndex, ⟨steps, hedgeStep⟩)
        obtain ⟨output, hcached, htruncate⟩ := hedges edge
        let input := chainTableEdgeInput
          secretKey.parameter chain table edge
        rw [Concrete.simulateQ_keyChainHash_run]
        change (fun result : HashOutput × QueryCache HashSpec =>
          (truncateHash result.1, result.2)) <$>
            (randomOracle input).run cache = _
        rw [randomOracle, QueryImpl.withCaching_run_some _ hcached]
        simp [htruncate, chainTableEdgeTarget, chainStepNextDigit, edge]
      · rename_i hinvalid
        omega

theorem simulate_chainWalk_run_eq_pure_of_table_matches
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (chain : ChainIndex) (table : ChainValueIndex → Digest)
    (hseeds : ChainTableSeedsMatch secretKey chain table)
    (hedges : ChainTableEdgesMatch cache secretKey.parameter chain table)
    (leafIndex : LeafIndex) (steps : Nat) (hsteps : steps < chainLength) :
    (simulateQ randomOracle
      (Concrete.chainWalk secretKey.parameter leafIndex chain 0 steps
        (secretKey.chainStart leafIndex chain))).run cache =
      pure (table (.inl leafIndex, ⟨steps, hsteps⟩), cache) := by
  rw [← Concrete.keyChainWalk_inl]
  exact simulate_keyChainWalk_run_eq_pure_of_table_matches cache secretKey chain table hseeds
    hedges (.inl leafIndex) steps hsteps


end XmssSecurity
end

end

-- XmssSecurity/Proof/EncodingEventProbability.lean
section

@[expose] public section

/-!
# A winning encoding event in the signing trace

A winning encoding event is a returned signature and a distinct forged encoding input at its leaf
index with the same cached digest (`winning_encoding_event_has_signed_collision`). Located in the
signing trace, its colliding input was cached before that signature or was fresh when the signer
installed it (`winning_encoding_event_trace_temporal_decomposition`), so the event is a cached
selection with a colliding input, a fresh selection landing on an older digest, or a fresh selection
hit by a later digest (`winning_encoding_event_trace_monitor_decomposition`, which
`LossDecomposition` uses).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- A winning encoding event identifies a genuine returned signature and a distinct forged encoding input with the same cached 128-bit digest. Its transcript contains at most one request per leaf index. -/
theorem winning_encoding_event_has_signed_collision
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (hevent : WinningOutcomeBadEventOccurs cache outcome .encoding) :
    SigningTranscript.Valid outcome.signingLog ∧
    outcome.signingLog.length ≤ lifetime ∧
    ∃ request signature signedOutput forgedOutput,
      SigningTranscript.Returned outcome.signingLog request signature ∧
      request.leafIndex = outcome.forgery.leafIndex ∧
      Concrete.CacheView.encodingInput outcome.secretKey.parameter request.leafIndex
          (request.message, signature.randomness) ≠
        Concrete.CacheView.encodingInput outcome.secretKey.parameter request.leafIndex
          (outcome.forgery.message, outcome.forgery.signature.randomness) ∧
      cache (Concrete.CacheView.encodingInput outcome.secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some signedOutput ∧
      cache (Concrete.CacheView.encodingInput outcome.secretKey.parameter request.leafIndex
          (outcome.forgery.message, outcome.forgery.signature.randomness)) =
        some forgedOutput ∧
      truncateHash signedOutput = truncateHash forgedOutput := by
  refine ⟨hevent.signingTranscript_valid,
    hevent.signingLog_length_le_lifetime, ?_⟩
  rcases hevent.2.2 with hsame | hfresh
  · obtain ⟨request, signature, signedEncoding, forgedEncoding, hsignedDecode,
      hforgedDecode, hreturned, hleafIndex, hencoding⟩ := hsame
    change (request.message, signature.randomness) ≠
        (outcome.forgery.message, outcome.forgery.signature.randomness) ∧
      Concrete.CacheView.encodingHash cache outcome.secretKey.parameter request.leafIndex
          (request.message, signature.randomness) =
        Concrete.CacheView.encodingHash cache outcome.secretKey.parameter request.leafIndex
          (outcome.forgery.message, outcome.forgery.signature.randomness) at hencoding
    obtain ⟨signedOutput, hsignedCached⟩ :=
      Concrete.CacheView.encodingInput_cached_of_decode_some cache
        outcome.secretKey.parameter request.leafIndex request.message signature.randomness
        signedEncoding hsignedDecode
    obtain ⟨forgedOutput, hforgedCached⟩ :=
      Concrete.CacheView.encodingInput_cached_of_decode_some cache
        outcome.secretKey.parameter request.leafIndex outcome.forgery.message
        outcome.forgery.signature.randomness forgedEncoding hforgedDecode
    refine ⟨request, signature, signedOutput, forgedOutput, hreturned, hleafIndex, ?_,
      hsignedCached, hforgedCached, ?_⟩
    · intro hinput
      exact hencoding.1
        (Concrete.CacheView.encodingInput_injective outcome.secretKey.parameter request.leafIndex
          hinput)
    · rw [Concrete.CacheView.encodingHash,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some hsignedCached,
        Concrete.CacheView.encodingHash,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some hforgedCached] at hencoding
      exact hencoding.2
  · simp [Concrete.FreshLeafIndexBadEventOccurs,
      XmssSecurity.FreshLeafIndexBadEventOccurs] at hfresh

/-- A winning encoding collision is oriented at the matching signing boundary: either the forged encoding input was already cached before signing, or it was still fresh when the signer installed the honest target. -/
theorem winning_encoding_event_trace_temporal_decomposition
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (trace : SigningCacheTrace)
    (hlog : trace.toSigningLog = outcome.signingLog)
    (hcaches : trace.CachesLe cache)
    (hcached : trace.SuccessfulEncodingsCached outcome.secretKey)
    (hevent : WinningOutcomeBadEventOccurs cache outcome .encoding) :
    ∃ entry ∈ trace,
      entry.PreexistingEncodingCollision outcome.secretKey ∨
        entry.FreshForgedEncodingCollision outcome.secretKey outcome.forgery cache := by
  obtain ⟨_hvalid, _hlength, request, signature, signedOutput, forgedOutput,
    hreturned, hleafIndex, hne, hsigned, hforged, hdigest⟩ :=
    winning_encoding_event_has_signed_collision cache outcome hevent
  have hreturnedTrace :
      SigningTranscript.Returned trace.toSigningLog request signature := by
    rw [hlog]
    exact hreturned
  obtain ⟨entry, hentry, hrequest, hsignature⟩ :=
    (SigningTranscript.returned_toSigningLog_iff trace request signature).mp
      hreturnedTrace
  subst request
  obtain ⟨localSignedOutput, hlocalSigned⟩ :=
    hcached entry hentry signature hsignature
  have hlocalFinal := (hcaches entry hentry).2 hlocalSigned
  have houtput : localSignedOutput = signedOutput :=
    Option.some.inj (hlocalFinal.symm.trans hsigned)
  subst localSignedOutput
  let forgedInput := Concrete.CacheView.encodingInput outcome.secretKey.parameter
    outcome.forgery.leafIndex
      (outcome.forgery.message, outcome.forgery.signature.randomness)
  have hforgedFinal : cache forgedInput = some forgedOutput := by
    dsimp [forgedInput]
    rw [← hleafIndex]
    exact hforged
  have hdistinct :
      Concrete.CacheView.encodingInput outcome.secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness) ≠ forgedInput := by
    dsimp [forgedInput]
    rw [← hleafIndex]
    exact hne
  cases hinitial : entry.initialCache forgedInput with
  | none =>
      refine ⟨entry, hentry, Or.inr ?_⟩
      refine ⟨signature, signedOutput, forgedOutput, hsignature, hleafIndex,
        hinitial, hlocalSigned, hforgedFinal, hdistinct, hdigest⟩
  | some oldOutput =>
      have holdFinal := (hcaches entry hentry).1 hinitial
      have holdOutput : oldOutput = forgedOutput :=
        Option.some.inj (holdFinal.symm.trans hforgedFinal)
      subst oldOutput
      refine ⟨entry, hentry, Or.inl ?_⟩
      refine ⟨signature, signedOutput,
        (outcome.forgery.message, outcome.forgery.signature.randomness),
        forgedOutput, hsignature, hlocalSigned, ?_, ?_, hdigest⟩
      · rw [hleafIndex]
        exact hinitial
      · intro heq
        apply hdistinct
        dsimp [forgedInput]
        rw [← hleafIndex]
        exact congrArg
          (Concrete.CacheView.encodingInput outcome.secretKey.parameter
            entry.request.leafIndex) heq.symm

/-- A winning encoding event is a cached selection with a colliding input, a fresh selection landing on an older digest, or a fresh selection hit by a later digest. -/
theorem winning_encoding_event_trace_monitor_decomposition
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (trace : SigningCacheTrace)
    (hlog : trace.toSigningLog = outcome.signingLog)
    (hcaches : trace.CachesLe cache)
    (hcached : trace.SuccessfulEncodingsCached outcome.secretKey)
    (hevent : WinningOutcomeBadEventOccurs cache outcome .encoding) :
    ∃ entry ∈ trace,
      entry.CachedSelectionCollision outcome.secretKey cache ∨
        entry.FreshSigningEncodingCollision outcome.secretKey ∨
          (entry.FreshForgedEncodingCollision outcome.secretKey outcome.forgery cache ∧
            ∃ signature, entry.signature = some signature ∧
              entry.initialCache
                (Concrete.CacheView.encodingInput outcome.secretKey.parameter
                  entry.request.leafIndex (entry.request.message, signature.randomness)) = none) := by
  obtain ⟨entry, hentry, hpreexisting | hfresh⟩ :=
    winning_encoding_event_trace_temporal_decomposition cache outcome trace
      hlog hcaches hcached hevent
  · obtain ⟨signature, signedOutput, oldInput, oldOutput, hsignature,
      hsigned, hold, hne, hdigest⟩ := hpreexisting
    cases hinitial : entry.initialCache
        (Concrete.CacheView.encodingInput outcome.secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness)) with
    | none =>
        exact ⟨entry, hentry, Or.inr (Or.inl ⟨signature, signedOutput, oldInput, oldOutput,
          hsignature, hinitial, hsigned, hold, hne, hdigest⟩)⟩
    | some output =>
        have houtput : output = signedOutput := Option.some.inj
          (((hcaches entry hentry).1 hinitial).symm.trans ((hcaches entry hentry).2 hsigned))
        subst output
        exact ⟨entry, hentry, Or.inl ⟨signature, signedOutput, oldInput, oldOutput, hsignature,
          hinitial, (hcaches entry hentry).1 hold, hne, hdigest⟩⟩
  · obtain ⟨signature, signedOutput, forgedOutput, hsignature, hleafIndex, hforgedInitial,
      hsigned, hforged, hdistinct, hdigest⟩ := hfresh
    cases hinitial : entry.initialCache
        (Concrete.CacheView.encodingInput outcome.secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness)) with
    | none =>
        exact ⟨entry, hentry, Or.inr (Or.inr ⟨⟨signature, signedOutput, forgedOutput, hsignature,
          hleafIndex, hforgedInitial, hsigned, hforged, hdistinct, hdigest⟩,
          signature, hsignature, hinitial⟩)⟩
    | some output =>
        have houtput : output = signedOutput := Option.some.inj
          (((hcaches entry hentry).1 hinitial).symm.trans ((hcaches entry hentry).2 hsigned))
        subst output
        refine ⟨entry, hentry, Or.inl ⟨signature, signedOutput,
          (outcome.forgery.message, outcome.forgery.signature.randomness), forgedOutput,
          hsignature, hinitial, ?_, ?_, hdigest⟩⟩
        · rw [hleafIndex]
          exact hforged
        · intro heq
          apply hdistinct
          rw [← hleafIndex, ← heq]

end XmssSecurity
end

end

-- XmssSecurity/Proof/TopVerificationQueryPresence.lean
section

@[expose] public section

/-!
# The top layer's queries in a successful verification

A successful verification runs the top check on the bottom root its bottom layer reaches, and that
check caches its top message digest input, its top chain steps from the forged digits on, its top leaf
and every top node on its path.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

attribute [local irreducible] Concrete.topAuthenticationRoot

/-- A successful verification runs the top check on the bottom root, as the cache computes it. -/
theorem verify_true_verifyTop_run
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (encoding : Encoding) (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)).run initialCache))
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache publicKey.parameter leafIndex
        (message, signature.randomness)) = some encoding)
    (hle : resultCache ≤ largerCache) :
    ∃ topCache, (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verifyTop publicKey (topKeyOf leafIndex)
          (Merkle.ascend (Concrete.CacheView.nodeHash largerCache publicKey.parameter leafIndex)
            (Concrete.signaturePath signature) 0 treeHeight
            (Concrete.CacheView.leafHash largerCache publicKey.parameter leafIndex
              (recoveredEndpoints
                (fun chain => Concrete.CacheView.chainStep largerCache publicKey.parameter
                  leafIndex chain)
                encoding signature.chainValue)))
          signature.top : OracleComp HashSpec Bool)).run topCache) := by
  have leafRun :=
    ((verify_true_digestRun publicKey leafIndex message signature initialCache resultCache
      hmem).toEndpointsRun).toLeafRun
  obtain ⟨actualEncoding, digestCache, endpointsCache, leafCache, digest, endpoints, leaf,
      hdigest, hactualDecode, hendpoints, hleaf, hafterLeaf, hdigestLe,
      hendpointsLe, hleafLe⟩ := leafRun
  have hdigestEval := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.encodingHash publicKey.parameter leafIndex message signature.randomness :
      OracleComp HashSpec Digest)
    initialCache digestCache largerCache digest hdigest (hdigestLe.trans hle)
  rw [eval_encodingHash] at hdigestEval
  have hencoding : actualEncoding = encoding := by
    rw [hdigestEval, hactualDecode] at hdecode
    exact Option.some.inj hdecode
  subst actualEncoding
  have hendpointsEval := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature :
      OracleComp HashSpec (ChainIndex → Digest))
    digestCache endpointsCache largerCache endpoints hendpoints (hendpointsLe.trans hle)
  rw [eval_recoverEndpoints] at hendpointsEval
  have hleafEval := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.leafHash publicKey.parameter leafIndex endpoints : OracleComp HashSpec Digest)
    endpointsCache leafCache largerCache leaf hleaf (hleafLe.trans hle)
  rw [eval_leafHash] at hleafEval
  rw [← verificationAfterLeafRoot_eq] at hafterLeaf
  unfold verificationAfterLeafRoot at hafterLeaf
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hafterLeaf
  obtain ⟨⟨root, rootCache⟩, hroot, htop⟩ := hafterLeaf
  dsimp only at htop
  have hrootLe : rootCache ≤ resultCache :=
    randomOracle_cache_le
      (Concrete.verifyTop publicKey (topKeyOf leafIndex) root signature.top :
        OracleComp HashSpec Bool) rootCache (true, resultCache) htop
  have hrootEval := eval_answerFn_largerCache_eq_of_mem_support
    (authenticationRootComputation publicKey.parameter leafIndex signature treeHeight leaf)
    leafCache rootCache largerCache root hroot (hrootLe.trans hle)
  unfold authenticationRootComputation at hrootEval
  rw [eval_authenticationRoot] at hrootEval
  refine ⟨rootCache, ?_⟩
  rw [hendpointsEval, hleafEval, hrootEval]
  exact htop

theorem topAuthenticationRoot_query_cached_as_in_largerCache
    (parameter : PublicParameter) (key : TopIndex) (path : Fin treeHeight → Digest)
    (levels : Nat) (leaf : Digest) (target : MerkleLevel)
    (htarget : target.val < levels) (hlevels : levels ≤ treeHeight)
    (initialCache resultCache largerCache : QueryCache HashSpec) (root : Digest)
    (hmem : (root, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.topAuthenticationRoot parameter key path levels leaf :
          OracleComp HashSpec Digest)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, resultCache
      (Concrete.CacheView.topNodeInput parameter key target
        (Merkle.ascend (Concrete.CacheView.topNodeHash largerCache parameter key)
          (Concrete.layerPath ⟨0, fun _ => 0, path⟩) 0 target.val leaf)
        (Concrete.layerPath ⟨0, fun _ => 0, path⟩ target.val)) = some output := by
  induction levels generalizing initialCache resultCache root with
  | zero => omega
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      rw [Concrete.topAuthenticationRoot, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨current, currentCache⟩, hcurrent, hnode⟩ := hmem
      simp only [hlevel, ↓reduceDIte] at hnode
      have hcurrentLe : currentCache ≤ resultCache :=
        randomOracle_cache_le _ currentCache (root, resultCache) hnode
      by_cases heq : target.val = levels
      · have htargetEq : target = ⟨levels, hlevel⟩ := Fin.ext heq
        subst target
        have hcurrentEval := eval_answerFn_largerCache_eq_of_mem_support
          (Concrete.topAuthenticationRoot parameter key path levels leaf :
            OracleComp HashSpec Digest)
          initialCache currentCache largerCache current hcurrent (hcurrentLe.trans hle)
        rw [eval_topAuthenticationRoot] at hcurrentEval
        have hsibling : Concrete.layerPath ⟨0, fun _ => 0, path⟩ levels = path ⟨levels, hlevel⟩ := by
          simp [Concrete.layerPath, hlevel]
        rw [hcurrentEval, hsibling]
        by_cases hbit : key.val.testBit levels = true
        · simp only [hbit, ↓reduceIte] at hnode
          obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached parameter
            (.topMerkle ⟨levels, hlevel⟩ (Concrete.topNodeIndex key levels))
            (Concrete.nodePayload (path ⟨levels, hlevel⟩) current)
            currentCache resultCache root (by simpa [Concrete.topNodeHash] using hnode)
          refine ⟨output, ?_⟩
          change resultCache (XmssSecurity.tweakableHashInput parameter
            (.topMerkle ⟨levels, hlevel⟩ (Concrete.topNodeIndex key levels))
            (if key.val.testBit levels then
              Concrete.nodePayload (path ⟨levels, hlevel⟩) current
            else Concrete.nodePayload current (path ⟨levels, hlevel⟩))) = some output
          rw [ite_eq_left hbit]
          exact hcached
        · have hbitFalse : key.val.testBit levels = false :=
            Bool.eq_false_of_not_eq_true hbit
          simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte] at hnode
          obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached parameter
            (.topMerkle ⟨levels, hlevel⟩ (Concrete.topNodeIndex key levels))
            (Concrete.nodePayload current (path ⟨levels, hlevel⟩))
            currentCache resultCache root (by simpa [Concrete.topNodeHash] using hnode)
          refine ⟨output, ?_⟩
          change resultCache (XmssSecurity.tweakableHashInput parameter
            (.topMerkle ⟨levels, hlevel⟩ (Concrete.topNodeIndex key levels))
            (if key.val.testBit levels then
              Concrete.nodePayload (path ⟨levels, hlevel⟩) current
            else Concrete.nodePayload current (path ⟨levels, hlevel⟩))) = some output
          rw [ite_eq_right hbit]
          exact hcached
      · have htargetLt : target.val < levels := by omega
        obtain ⟨output, hcached⟩ := ih htargetLt (Nat.le_of_succ_le hlevels)
          initialCache currentCache current hcurrent (hcurrentLe.trans hle)
        exact ⟨output, hcurrentLe hcached⟩

/-- What a successful top check caches: its digest input, the forged top chains from their digits,
the top leaf and the top nodes on its path. -/
def TopQueriesCached (cache : QueryCache HashSpec) (parameter : PublicParameter) (key : TopIndex)
    (root : Digest) (part : LayerSignature) : Prop :=
  ∃ encoding,
    TargetSum.decodeDigest
      (Concrete.CacheView.topEncodingHash cache parameter key (root, part.randomness)) =
        some encoding ∧
    (∃ output, cache (Concrete.CacheView.topEncodingInput parameter key (root, part.randomness)) =
      some output) ∧
    (∀ chain offset (hoffset : offset < chainLength - 1 - (encoding chain).val),
      ∃ output, cache
        (Concrete.CacheView.topChainInput parameter key chain
          ⟨(encoding chain).val + offset, by omega⟩
          (Wots.walk (Concrete.CacheView.topChainStep cache parameter key chain)
            (encoding chain).val offset (part.chainValue chain))) = some output) ∧
    (∃ output, cache
      (Concrete.CacheView.topLeafInput parameter key
        (recoveredEndpoints (fun chain => Concrete.CacheView.topChainStep cache parameter key chain)
          encoding part.chainValue)) = some output) ∧
    (∀ level : MerkleLevel, ∃ output, cache
      (Concrete.CacheView.topNodeInput parameter key level
        (Merkle.ascend (Concrete.CacheView.topNodeHash cache parameter key)
          (Concrete.layerPath part) 0 level.val
          (Concrete.CacheView.topLeafHash cache parameter key
            (recoveredEndpoints
              (fun chain => Concrete.CacheView.topChainStep cache parameter key chain)
              encoding part.chainValue)))
        (Concrete.layerPath part level.val)) = some output)

theorem verifyTop_true_queries_cached
    (publicKey : PublicKey) (key : TopIndex) (root : Digest) (part : LayerSignature)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verifyTop publicKey key root part : OracleComp HashSpec Bool)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    TopQueriesCached largerCache publicKey.parameter key root part := by
  unfold Concrete.verifyTop at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨digest, digestCache⟩, hdigest, hafterDigest⟩ := hmem
  cases hdecode : TargetSum.decodeDigest digest with
  | none =>
      simp only [hdecode, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq, Bool.true_eq_false] at hafterDigest
      exact hafterDigest.1.elim
  | some encoding =>
      simp only [hdecode] at hafterDigest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hafterDigest
      obtain ⟨⟨endpoints, endpointsCache⟩, hendpoints, hafterEndpoints⟩ := hafterDigest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hafterEndpoints
      obtain ⟨⟨leaf, leafCache⟩, hleaf, hafterLeaf⟩ := hafterEndpoints
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hafterLeaf
      obtain ⟨⟨topRoot, rootCache⟩, hroot, hfinal⟩ := hafterLeaf
      dsimp only at hendpoints hleaf hroot
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hfinal
      have hrootLarger : rootCache ≤ largerCache := by
        rw [← hfinal.2]
        exact hle
      have hleafLe : leafCache ≤ rootCache :=
        randomOracle_cache_le _ leafCache (topRoot, rootCache) hroot
      have hendpointsLe : endpointsCache ≤ rootCache :=
        (randomOracle_cache_le _ endpointsCache (leaf, leafCache) hleaf).trans hleafLe
      have hdigestLe : digestCache ≤ rootCache :=
        (randomOracle_cache_le _ digestCache (endpoints, endpointsCache) hendpoints).trans
          hendpointsLe
      have hdigestEval := eval_answerFn_largerCache_eq_of_mem_support
        (Concrete.topEncodingHash publicKey.parameter key root part.randomness :
          OracleComp HashSpec Digest)
        initialCache digestCache largerCache digest hdigest (hdigestLe.trans hrootLarger)
      have hdigestView : evalWithAnswerFn (answerFn largerCache)
          (Concrete.topEncodingHash publicKey.parameter key root part.randomness :
            OracleComp HashSpec Digest) =
          Concrete.CacheView.topEncodingHash largerCache publicKey.parameter key
            (root, part.randomness) := by
        simp [Concrete.topEncodingHash, Concrete.CacheView.topEncodingHash,
          Concrete.CacheView.topEncodingInput, Concrete.CacheView.tweakableHash]
      have hendpointsEval := eval_answerFn_largerCache_eq_of_mem_support _
        digestCache endpointsCache largerCache endpoints hendpoints (hendpointsLe.trans hrootLarger)
      simp only [eval_sequenceFin, eval_topChainWalk] at hendpointsEval
      have hleafEval := eval_answerFn_largerCache_eq_of_mem_support
        (Concrete.topLeafHash publicKey.parameter key endpoints : OracleComp HashSpec Digest)
        endpointsCache leafCache largerCache leaf hleaf (hleafLe.trans hrootLarger)
      have hleafView : evalWithAnswerFn (answerFn largerCache)
          (Concrete.topLeafHash publicKey.parameter key endpoints : OracleComp HashSpec Digest) =
          Concrete.CacheView.topLeafHash largerCache publicKey.parameter key endpoints := by
        simp [Concrete.topLeafHash, Concrete.CacheView.topLeafHash,
          Concrete.CacheView.topLeafInput, Concrete.CacheView.tweakableHash]
      rw [hleafView] at hleafEval
      have hendpointsEq : endpoints = recoveredEndpoints
          (fun chain => Concrete.CacheView.topChainStep largerCache publicKey.parameter key chain)
          encoding part.chainValue := by
        rw [← hendpointsEval]
        rfl
      refine ⟨encoding, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hdigestView, hdigestEval, hdecode]
      · obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached publicKey.parameter
          (.topEncoding key) (Concrete.topEncodingPayload root part.randomness)
          initialCache digestCache digest (by simpa [Concrete.topEncodingHash] using hdigest)
        exact ⟨output, hrootLarger (hdigestLe hcached)⟩
      · intro chain offset hoffset
        obtain ⟨beforeCache, afterCache, value, hchain, hchainLe⟩ :=
          sequenceFin_component_support_in_largerCache
            (fun index => Concrete.topChainWalk publicKey.parameter key index
              (encoding index).val (chainLength - 1 - (encoding index).val)
              (part.chainValue index) : ChainIndex → OracleComp HashSpec Digest)
            chain digestCache endpointsCache largerCache endpoints hendpoints
            (hendpointsLe.trans hrootLarger)
        exact keyChainWalk_query_cached_in_largerCache publicKey.parameter
          (.inr key) chain (encoding chain).val (chainLength - 1 - (encoding chain).val)
          (part.chainValue chain) offset hoffset (by omega) beforeCache afterCache largerCache
          value (by rwa [Concrete.keyChainWalk_inr]) hchainLe
      · obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached publicKey.parameter
          (.topLeaf key) (Concrete.leafPayload endpoints)
          endpointsCache leafCache leaf (by simpa [Concrete.topLeafHash] using hleaf)
        refine ⟨output, ?_⟩
        rw [← hendpointsEq]
        exact hrootLarger (hleafLe hcached)
      · intro level
        obtain ⟨output, hcached⟩ := topAuthenticationRoot_query_cached_as_in_largerCache
          publicKey.parameter key part.authPath treeHeight leaf level level.isLt le_rfl
          leafCache rootCache largerCache topRoot hroot hrootLarger
        refine ⟨output, ?_⟩
        rw [← hendpointsEq, hleafEval]
        exact hrootLarger hcached

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/VerificationChainQuery.lean
section

@[expose] public section

/-!
# An accepting verification caches its chain steps

If `Concrete.verify` accepts and a cache above its final one decodes the signature's digest to
`encoding`, that cache holds every chain step verification walks from the signature's chain values
(`verify_true_chain_query_cached_as_in_largerCache`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

theorem verify_true_chain_query_cached_as_in_largerCache
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (encoding : Encoding) (chain : ChainIndex) (offset : Nat)
    (hoffset : offset < chainLength - 1 - (encoding chain).val)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)).run initialCache))
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache publicKey.parameter leafIndex
        (message, signature.randomness)) = some encoding)
    (hle : resultCache ≤ largerCache) :
    ∃ output, largerCache
      (Concrete.CacheView.chainInput publicKey.parameter leafIndex chain
        ⟨(encoding chain).val + offset, by omega⟩
        (Wots.walk (Concrete.CacheView.chainStep largerCache publicKey.parameter leafIndex chain)
          (encoding chain).val offset (signature.chainValue chain))) = some output := by
  unfold Concrete.verify at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨digest, digestCache⟩, hdigest, hafterDigest⟩ := hmem
  cases hactualDecode : TargetSum.decodeDigest digest with
  | none =>
      simp only [hactualDecode, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq, Bool.true_eq_false] at hafterDigest
      exact hafterDigest.1.elim
  | some actualEncoding =>
      have hdigestResultLe : digestCache ≤ resultCache :=
        randomOracle_cache_le
          (do
            let endpoints ← Concrete.recoverEndpoints publicKey.parameter leafIndex
              actualEncoding signature
            let leaf ← Concrete.leafHash publicKey.parameter leafIndex endpoints
            Concrete.verifyAfterLeaf publicKey leafIndex signature leaf :
            OracleComp HashSpec Bool)
          digestCache (true, resultCache) (by
            simpa only [hactualDecode] using hafterDigest)
      have hdigestEval := eval_answerFn_largerCache_eq_of_mem_support
        (Concrete.encodingHash publicKey.parameter leafIndex message signature.randomness :
          OracleComp HashSpec Digest)
        initialCache digestCache largerCache digest hdigest (hdigestResultLe.trans hle)
      rw [eval_encodingHash] at hdigestEval
      have hencoding : actualEncoding = encoding := by
        rw [hdigestEval, hactualDecode] at hdecode
        exact Option.some.inj hdecode
      subst actualEncoding
      simp only [hactualDecode] at hafterDigest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hafterDigest
      obtain ⟨⟨endpoints, endpointsCache⟩, hendpoints, hafterEndpoints⟩ := hafterDigest
      have hendpointsResultLe : endpointsCache ≤ resultCache :=
        randomOracle_cache_le
          (do
            let leaf ← Concrete.leafHash publicKey.parameter leafIndex endpoints
            Concrete.verifyAfterLeaf publicKey leafIndex signature leaf :
            OracleComp HashSpec Bool)
          endpointsCache (true, resultCache) hafterEndpoints
      unfold Concrete.recoverEndpoints at hendpoints
      obtain ⟨beforeCache, afterCache, value, hchain, hchainLe⟩ :=
        sequenceFin_component_support_in_largerCache
          (fun index => Concrete.recoverChain publicKey.parameter leafIndex index
            (encoding index) (signature.chainValue index) :
            ChainIndex → OracleComp HashSpec Digest)
          chain digestCache endpointsCache largerCache endpoints hendpoints
          (hendpointsResultLe.trans hle)
      unfold Concrete.recoverChain at hchain
      exact keyChainWalk_query_cached_in_largerCache publicKey.parameter (.inl leafIndex) chain
        (encoding chain).val (chainLength - 1 - (encoding chain).val)
        (signature.chainValue chain) offset hoffset (by omega) beforeCache afterCache
        largerCache value (by rwa [Concrete.keyChainWalk_inl]) hchainLe

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/Bridge/Naturality.lean
section

@[expose] public section

/-!
# The model's key generation is natural in its monad

Simulating a computation of the model's key generation, written against one oracle capability, gives
the same computation against another, provided each hash query is simulated by a hash query.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Bridge

theorem nat_sequenceFin {ι : Type} {s₁ : OracleSpec ι} {m₂ : Type → Type} [Monad m₂] [LawfulMonad m₂]
    (impl : QueryImpl s₁ m₂) {α : Type} {n : Nat} (c : Fin n → OracleComp s₁ α) :
    simulateQ impl (Concrete.sequenceFin c) = Concrete.sequenceFin fun i => simulateQ impl (c i) := by
  induction n with
  | zero => simp [Concrete.sequenceFin]
  | succ n ih =>
      simp only [Concrete.sequenceFin, simulateQ_bind, simulateQ_pure, ih (fun i => c i.succ)]

variable {ι : Type} {s₁ : OracleSpec ι} [inst₁ : HasQuery HashSpec (OracleComp s₁)]
  {m₂ : Type → Type} [Monad m₂] [LawfulMonad m₂] [inst₂ : HasQuery HashSpec m₂]
  (impl : QueryImpl s₁ m₂)
  (hq : ∀ x, simulateQ impl (HasQuery.query (spec := HashSpec) (m := OracleComp s₁) x) =
    HasQuery.query (spec := HashSpec) (m := m₂) x)

include hq

theorem nat_tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    simulateQ impl (Concrete.tweakableHash (m := OracleComp s₁) parameter domain payload) =
      Concrete.tweakableHash (m := m₂) parameter domain payload := by
  simp only [Concrete.tweakableHash, Concrete.oracleHash, simulateQ_bind, simulateQ_pure, hq]

theorem nat_chainWalk (parameter : PublicParameter) (index : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    simulateQ impl (Concrete.chainWalk (m := OracleComp s₁) parameter index chain start steps value) =
      Concrete.chainWalk (m := m₂) parameter index chain start steps value := by
  induction steps with
  | zero => simp [Concrete.chainWalk]
  | succ steps ih =>
      rw [Concrete.chainWalk, Concrete.chainWalk, simulateQ_bind, ih]
      apply bind_congr
      intro previous
      split
      · exact nat_tweakableHash impl hq _ _ _
      · simp

theorem nat_topChainWalk (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    simulateQ impl (Concrete.topChainWalk (m := OracleComp s₁) parameter key chain start steps value) =
      Concrete.topChainWalk (m := m₂) parameter key chain start steps value := by
  induction steps with
  | zero => simp [Concrete.topChainWalk]
  | succ steps ih =>
      rw [Concrete.topChainWalk, Concrete.topChainWalk, simulateQ_bind, ih]
      apply bind_congr
      intro previous
      split
      · exact nat_tweakableHash impl hq _ _ _
      · simp

theorem nat_treeNode (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    simulateQ impl (Concrete.treeNode (m := OracleComp s₁) parameter secret levels node) =
      Concrete.treeNode (m := m₂) parameter secret levels node := by
  induction levels generalizing node with
  | zero =>
      simp only [Concrete.treeNode_zero_eq, Concrete.leafAt, Concrete.oneTimePublicKey, Concrete.leafHash,
        simulateQ_bind, nat_sequenceFin impl, nat_chainWalk impl hq, nat_tweakableHash impl hq]
  | succ levels ih =>
      simp only [Concrete.treeNode_succ_eq, simulateQ_bind, ih]
      apply bind_congr
      intro left
      apply bind_congr
      intro right
      split
      · exact nat_tweakableHash impl hq _ _ _
      · simp

theorem nat_topTreeNode (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (levels : Nat) (node : TopNode) :
    simulateQ impl (Concrete.topTreeNode (m := OracleComp s₁) parameter topSecret levels node) =
      Concrete.topTreeNode (m := m₂) parameter topSecret levels node := by
  induction levels generalizing node with
  | zero =>
      simp only [Concrete.topTreeNode, Concrete.topLeafAt, Concrete.topOneTimePublicKey,
        Concrete.topLeafHash, simulateQ_bind, nat_sequenceFin impl, nat_topChainWalk impl hq,
        nat_tweakableHash impl hq]
  | succ levels ih =>
      simp only [Concrete.topTreeNode, simulateQ_bind, ih]
      apply bind_congr
      intro left
      apply bind_congr
      intro right
      split
      · exact nat_tweakableHash impl hq _ _ _
      · simp

theorem nat_topSignFrom (parameter : PublicParameter) (key : TopIndex) (root : Digest) (base : Randomness)
    (attempts trial : Nat) :
    simulateQ impl (Concrete.topSignFrom (m := OracleComp s₁) parameter key root base attempts trial) =
      Concrete.topSignFrom (m := m₂) parameter key root base attempts trial := by
  induction attempts generalizing trial with
  | zero => simp [Concrete.topSignFrom]
  | succ attempts ih =>
      simp only [Concrete.topSignFrom, Concrete.topEncodingHash, simulateQ_bind, nat_tweakableHash impl hq]
      apply bind_congr
      intro digest
      split
      · simp
      · exact ih _

theorem nat_honestKeygen (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Digest → OracleComp s₁ Randomness) :
    simulateQ impl (Concrete.honestKeygen (m := OracleComp s₁) parameter secret topSecret topBase) =
      Concrete.honestKeygen (m := m₂) parameter secret topSecret
        fun key root => simulateQ impl (topBase key root) := by
  simp only [Concrete.honestKeygen, simulateQ_bind, simulateQ_pure, nat_sequenceFin impl,
    nat_treeNode impl hq, nat_topSignFrom impl hq, nat_topTreeNode impl hq]

end XmssSecurity.Bridge
end

end
