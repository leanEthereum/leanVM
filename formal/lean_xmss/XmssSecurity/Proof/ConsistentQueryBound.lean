module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.QueryTracking.ExpectedQueryCount
public import VCVio.OracleComp.ProbComp
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Constructions.SampleableType
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.ENNReal.Operations
public import VCVio.ProgramLogic.Relational.Basic
public import Mathlib.Data.BitVec
public import VCVio.OracleComp.QueryTracking.Unpredictability
public import VCVio.OracleComp.QueryTracking.SubSpec

-- XmssSecurity/Proof/Deterministic/Replay.lean
section

@[expose] public section

/-!
# Computations resolved by a cache

`Resolves cache computation value` says the cache answers every query along the computation's run,
which then returns `value`. A lazy random-oracle run only grows its cache (`cache_le_of_run`) and
its final cache resolves the computation to its output (`resolves_of_run`); a larger cache still
resolves it (`Resolves.mono`).
-/

open OracleComp OracleSpec

namespace DeterministicSigning

variable {D R : Type} [DecidableEq D]

/-- All queries along this execution have the stated answers in the cache. -/
inductive Resolves (cache : QueryCache (D →ₒ R)) {α : Type} : OracleComp (D →ₒ R) α → α → Prop
  | pure (value : α) : Resolves cache (pure value) value
  | query (input : D) (answer : R) (hanswer : cache input = some answer)
      (next : R → OracleComp (D →ₒ R) α) (value : α)
      (tail : Resolves cache (next answer) value) :
      Resolves cache (liftM ((D →ₒ R).query input) >>= next) value

omit [DecidableEq D] in
theorem Resolves.mono {α : Type} {left right : QueryCache (D →ₒ R)}
    {computation : OracleComp (D →ₒ R) α} {value : α}
    (h : Resolves left computation value) (hle : left ≤ right) : Resolves right computation value := by
  induction h with
  | pure value => exact .pure value
  | query input answer hanswer next value _ ih => exact .query input answer (hle hanswer) next value ih

variable [SampleableType R]

theorem cache_le_of_run {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (result : α × QueryCache (D →ₒ R))
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) : before ≤ result.2 := by
  induction computation using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at h
      subst result
      exact le_rfl
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨step, hstep, htail⟩ := h
      exact (QueryImpl.withCaching_cache_le _ input before step hstep).trans (ih step.1 step.2 result htail)

theorem query_caches (input : D) (before : QueryCache (D →ₒ R))
    (result : R × QueryCache (D →ₒ R))
    (h : result ∈ support ((randomOracle (spec := D →ₒ R) input).run before)) :
    result.2 input = some result.1 := by
  cases hc : before input with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, support_map] at h
      obtain ⟨answer, _, rfl⟩ := h
      exact QueryCache.cacheQuery_self _ _ _
  | some answer =>
      rw [QueryImpl.withCaching_run_some _ hc, mem_support_pure_iff] at h
      subst result
      exact hc

theorem resolves_of_run {α : Type} (computation : OracleComp (D →ₒ R) α)
    (before : QueryCache (D →ₒ R)) (result : α × QueryCache (D →ₒ R))
    (h : result ∈ support ((simulateQ randomOracle computation).run before)) :
    Resolves result.2 computation result.1 := by
  induction computation using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at h
      subst result
      exact .pure value
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨step, hstep, htail⟩ := h
      have hle := cache_le_of_run (next step.1) step.2 result htail
      exact .query input step.1 (hle (query_caches input before step hstep)) next result.1
        (ih step.1 step.2 result htail)

end DeterministicSigning
end

end

-- XmssSecurity/Proof/EvalDistEq.lean
section

@[expose] public section

/-! Elaboration aids for equality in distribution (`=ᵈ`). -/

universe v

/-- Elaborate both sides of `=ᵈ` against a common type, as `=` does, so a side whose monad is
only known from the other (a `do` block or `pure` in a `calc` step) elaborates. -/
macro_rules | `($a =ᵈ $b) => `(binrel% EvalDistEq $a $b)

/-- Syntactically equal computations are equal in distribution. -/
theorem EvalDistEq.of_eq {m : Type → Type v} [Monad m] [EvalDistSemantics m] {α : Type}
    {mx my : m α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- Every uniform sampler of a type is equal in distribution to every other. -/
theorem SampleableType.uniformSample_evalDistEq_of_inst {A : Type} (i₁ i₂ : SampleableType A) :
    (@uniformSample A i₁) =ᵈ (@uniformSample A i₂) :=
  EvalDistEq.of_forall_prEvent_eq fun p => SampleableType.prEvent_uniformSample_inst_irrel i₁ i₂ p

/-- Overwriting one cell of a uniform table with an independent uniform value leaves the table
uniform, before any continuation. -/
theorem evalDistEq_uniformSample_bind_update {D R α : Type} [Finite D] [DecidableEq D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)] (t : D) (f : (D → R) → ProbComp α) :
    ($ᵗ R >>= fun u => $ᵗ (D → R) >>= fun g => f (Function.update g t u)) =ᵈ
      ($ᵗ (D → R) >>= f) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let : MeasurableSpace R := ⊤
  let : MeasurableSpace α := ⊤
  exact evalDist_bind_bind_update ($ᵗ R) ($ᵗ (D → R)) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample t f

/-- Restricting a uniform table along an injection gives a uniform table. -/
theorem evalDistEq_uniformSample_map_comp_injective {A B R : Type} [Finite A] [Finite B]
    [Finite R] [Nonempty R] [SampleableType (A → R)] [SampleableType (B → R)]
    {e : A → B} (he : Function.Injective e) :
    ((fun g : B → R => g ∘ e) <$> ($ᵗ (B → R))) =ᵈ ($ᵗ (A → R)) :=
  let : MeasurableSpace R := ⊤
  EvalDistEq.of_evalDist_eq (evalDist_map_table_comp_injective ($ᵗ (A → R)) ($ᵗ (B → R))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample he)

open MeasureTheory in
/-- Continuation events within `ε` of each other at every possible output of a common prefix
stay within `ε` after the prefix. -/
theorem OracleComp.prEvent_bind_congr_le_add {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α β : Type} {mx : OracleComp spec α}
    {my oc : α → OracleComp spec β} {q : β → Prop} {ε : ENNReal}
    (h : ∀ x ∈ support mx, Pr{let y ← my x}[q y] ≤ Pr{let y ← oc x}[q y] + ε) :
    Pr{let y ← mx >>= my}[q y] ≤ Pr{let y ← mx >>= oc}[q y] + ε := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  calc ∫⁻ x, Pr{let y ← my x}[q y] ∂𝒟[mx]
      ≤ ∫⁻ x, (Pr{let y ← oc x}[q y] + ε) ∂𝒟[mx] :=
        lintegral_mono_ae (OracleComp.ae_evalDist_of_forall_mem_support mx h)
    _ = (∫⁻ x, Pr{let y ← oc x}[q y] ∂𝒟[mx]) + ε * 𝒟[mx] Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ (∫⁻ x, Pr{let y ← oc x}[q y] ∂𝒟[mx]) + ε := by
        gcongr
        exact mul_le_of_le_one_right' prob_le_one
end

end

-- XmssSecurity/Proof/ExpectedQueryCount.lean
section

@[expose] public section

/-!
# The expected query count as a sum

VCVio's `OracleComp.expectedSimulatedQueryCount` (an integral against the output measure) read as a
sum over the outcomes of a `ProbComp` run, the form the proofs' other expectations
(`expectedSimulatedCost`, `expectedFinal`) take.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace XmssSecurity

/-- The expectation of a value over a `ProbComp` is the sum over its outcomes. -/
theorem lintegral_id_evalDist_map_eq_tsum {α : Type} (computation : ProbComp α) (f : α → ℝ≥0∞) :
    ∫⁻ r, r ∂𝒟[f <$> computation] = ∑' x, Pr{let y ← computation}[y = x] * f x := by
  let : MeasurableSpace α := ⊤
  rw [lintegral_evalDist_map computation .of_discrete measurable_id']
  exact lintegral_evalDist_eq_tsum computation f

variable {ι : Type} {spec : OracleSpec ι} {α β state : Type}
  (implementation : QueryImpl spec (StateT state ProbComp))
  (predicate : spec.Domain → Prop) [DecidablePred predicate]

theorem expectedSimulatedQueryCount_query_bind_tsum (input : spec.Domain)
    (next : spec.Range input → OracleComp spec α) (initialState : state) :
    expectedSimulatedQueryCount implementation predicate
        (liftM (spec.query input) >>= next) initialState =
      (if predicate input then 1 else 0) +
        ∑' result, Pr{let x ← (implementation input).run initialState}[x = result] *
          expectedSimulatedQueryCount implementation predicate (next result.1) result.2 := by
  rw [expectedSimulatedQueryCount_query_bind, lintegral_id_evalDist_map_eq_tsum]

/-- The expected count of a bind: the head's plus the expected continuation's. -/
theorem expectedSimulatedQueryCount_bind_tsum (head : OracleComp spec α)
    (continuation : α → OracleComp spec β) (initialState : state) :
    expectedSimulatedQueryCount implementation predicate (head >>= continuation) initialState =
      expectedSimulatedQueryCount implementation predicate head initialState +
        ∑' result, Pr{let x ← (simulateQ implementation head).run initialState}[x = result] *
          expectedSimulatedQueryCount implementation predicate (continuation result.1) result.2 := by
  rw [expectedSimulatedQueryCount_bind, lintegral_id_evalDist_map_eq_tsum]

end XmssSecurity
end

end

-- XmssSecurity/Proof/QueryCounting.lean
section

@[expose] public section

/-!
# Counting selected queries

`counted selected` pairs a computation's result with the number of its queries that satisfy
`selected`. Simulated, it is the cost of the implementation charging one per selected query
(`simulate_withCost`); it leaves the result unchanged (`counted_forget`) and adds over a bind
(`counted_bind`). `ConsistentQueryBound` counts hash queries with it.
-/

namespace XmssSecurity.QueryCounting

open _root_.OracleComp OracleSpec

variable {Index : Type} {spec : OracleSpec Index} {Result Next : Type}
  (selected : Index → Prop) [DecidablePred selected]

noncomputable def counted (computation : OracleComp spec Result) : OracleComp spec (Result × Nat) :=
  OracleComp.construct (fun result => pure (result, 0))
    (fun input _ next => do
      let answer ← liftM (spec.query input)
      let result ← next answer
      pure (result.1, (if selected input then 1 else 0) + result.2)) computation

theorem counted_pure (result : Result) : counted selected (pure result : OracleComp spec Result) = pure (result, 0) := rfl

theorem counted_query_bind (input : spec.Domain) (next : spec.Range input → OracleComp spec Result) :
    counted selected (liftM (spec.query input) >>= next) = (do
      let answer ← liftM (spec.query input)
      let result ← counted selected (next answer)
      pure (result.1, (if selected input then 1 else 0) + result.2)) := rfl

theorem simulate_withCost {α : Type _} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (computation : OracleComp spec α) :
    simulateQ impl (counted selected computation) =
      (simulateQ (impl.withAddCost (fun input => if selected input then 1 else (0 : Nat))) computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      simp only [counted_query_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, ih,
        WriterT.run_bind]
      simp [QueryImpl.withAddCost, QueryImpl.withCost,
        WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell, map_eq_bind_pure_comp, bind_assoc]
      rfl

theorem counted_forget (computation : OracleComp spec Result) :
    Prod.fst <$> counted selected computation = computation := by
  induction computation using OracleComp.inductionOn with
  | pure result => simp only [counted_pure, map_pure]
  | query_bind input next ih =>
      simp only [counted_query_bind, map_bind, bind_pure_comp, Functor.map_map, ih]

theorem counted_bind (computation : OracleComp spec Result) (next : Result → OracleComp spec Next) :
    counted selected (computation >>= next) = (do
      let first ← counted selected computation
      let second ← counted selected (next first.1)
      pure (second.1, first.2 + second.2)) := by
  induction computation using OracleComp.inductionOn with
  | pure result => simp only [pure_bind, counted_pure, zero_add, Prod.mk.eta, bind_pure]
  | query_bind input continuation ih =>
      simp only [bind_assoc, counted_query_bind, ih, pure_bind, Nat.add_assoc]

end XmssSecurity.QueryCounting
end

end

-- XmssSecurity/Proof/RandomOraclePresampling.lean
section

@[expose] public section

/-!
# Presampling an entry the computation always caches

For a computation run against the lazy random oracle `randomOracle`, if every execution caches a
given input, sampling that input's answer into the cache first leaves the joint distribution of the
result and the final cache unchanged (`evalDist_randomOracle_run_eq_presample_of_cached`), and so
does querying it first and discarding the answer
(`evalDist_randomOracle_run_eq_query_then_of_cached`).
-/

open OracleComp OracleSpec

namespace OracleComp

variable {D R : Type} [DecidableEq D] [SampleableType R]

omit [SampleableType R] in
theorem QueryCache.cacheQuery_comm_of_ne
    (cache : (D →ₒ R).QueryCache) {left right : D} (h : left ≠ right)
    (leftValue rightValue : R) :
    (cache.cacheQuery left leftValue).cacheQuery right rightValue =
      (cache.cacheQuery right rightValue).cacheQuery left leftValue := by
  ext input
  by_cases hleft : input = left
  · subst input
    simp [QueryCache.cacheQuery_of_ne, h]
  · by_cases hright : input = right
    · subst input
      simp [QueryCache.cacheQuery_of_ne, hleft]
    · simp [QueryCache.cacheQuery_of_ne, hleft, hright]

/-- Sampling one absent entry before a computation preserves the full result and final-cache distribution when every execution of the computation caches that entry. -/
theorem evalDist_randomOracle_run_eq_presample_of_cached
    {α : Type} (computation : OracleComp (D →ₒ R) α)
    (cache : (D →ₒ R).QueryCache) (target : D)
    (habsent : cache target = none)
    (hcached : ∀ result ∈ support
      ((simulateQ randomOracle computation).run cache),
      ∃ output, result.2 target = some output) :
    ((simulateQ randomOracle computation).run cache) =ᵈ (do
        let value ← $ᵗ R
        (simulateQ randomOracle computation).run
          (cache.cacheQuery target value)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      exfalso
      obtain ⟨output, houtput⟩ := hcached (value, cache) (by simp)
      change cache target = some output at houtput
      rw [habsent] at houtput
      simp at houtput
  | query_bind input next ih =>
      have hrun (initialCache : (D →ₒ R).QueryCache) :
          (simulateQ randomOracle
            (liftM ((D →ₒ R).query input) >>= next)).run initialCache =
          ((randomOracle (spec := D →ₒ R) input).run initialCache) >>= fun result =>
            (simulateQ randomOracle (next result.1)).run result.2 := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      by_cases htarget : input = target
      · subst input
        rw [hrun, QueryImpl.withCaching_run_none _ habsent,
          map_eq_bind_pure_comp]
        simp only [Function.comp_apply, bind_assoc, pure_bind]
        apply EvalDistEq.bind_right
        intro sampled
        rw [hrun, QueryImpl.withCaching_run_some _
          (QueryCache.cacheQuery_self cache target sampled), pure_bind]
      · cases hinput : cache input with
        | some answer =>
            rw [hrun, QueryImpl.withCaching_run_some _ hinput, pure_bind]
            have hnextCached : ∀ result ∈ support
                ((simulateQ randomOracle (next answer)).run cache),
                ∃ output, result.2 target = some output := by
              intro result hresult
              apply hcached result
              rw [hrun, mem_support_bind_iff]
              refine ⟨(answer, cache), ?_, hresult⟩
              rw [QueryImpl.withCaching_run_some _ hinput]
              simp
            calc
              ((simulateQ randomOracle (next answer)).run cache) =ᵈ
                  (do
                    let sampled ← $ᵗ R
                    (simulateQ randomOracle (next answer)).run
                      (cache.cacheQuery target sampled) : ProbComp _) :=
                ih answer cache habsent hnextCached
              _ =ᵈ (do
                    let sampled ← $ᵗ R
                    (simulateQ randomOracle
                      (liftM ((D →ₒ R).query input) >>= next)).run
                        (cache.cacheQuery target sampled) : ProbComp _) := by
                apply EvalDistEq.bind_right
                intro sampled
                have hcachedInput :
                    (cache.cacheQuery target sampled) input = some answer := by
                  rw [QueryCache.cacheQuery_of_ne cache sampled htarget]
                  exact hinput
                rw [hrun, QueryImpl.withCaching_run_some _ hcachedInput, pure_bind]
        | none =>
            have htargetAfterInput : ∀ answer : R,
                (cache.cacheQuery input answer) target = none := by
              intro answer
              simpa [QueryCache.cacheQuery_of_ne, Ne.symm htarget] using habsent
            rw [hrun, QueryImpl.withCaching_run_none _ hinput,
              map_eq_bind_pure_comp]
            simp only [Function.comp_apply, bind_assoc, pure_bind]
            have hnextCached : ∀ answer : R, ∀ result ∈ support
                ((simulateQ randomOracle (next answer)).run
                  (cache.cacheQuery input answer)),
                ∃ output, result.2 target = some output := by
              intro answer result hresult
              apply hcached result
              rw [hrun, mem_support_bind_iff]
              refine ⟨(answer, cache.cacheQuery input answer), ?_, hresult⟩
              rw [QueryImpl.withCaching_run_none _ hinput, support_map]
              exact ⟨answer, mem_support_uniformSample R, rfl⟩
            calc
              ($ᵗ R >>= fun answer =>
                  (simulateQ randomOracle (next answer)).run
                    (cache.cacheQuery input answer)) =ᵈ
                  ($ᵗ R >>= fun answer =>
                    $ᵗ R >>= fun sampled =>
                      (simulateQ randomOracle (next answer)).run
                        ((cache.cacheQuery input answer).cacheQuery target sampled)) := by
                apply EvalDistEq.bind_right
                intro answer
                exact ih answer (cache.cacheQuery input answer)
                  (htargetAfterInput answer) (hnextCached answer)
              _ =ᵈ ($ᵗ R >>= fun sampled =>
                    $ᵗ R >>= fun answer =>
                      (simulateQ randomOracle (next answer)).run
                        ((cache.cacheQuery input answer).cacheQuery target sampled)) :=
                OracleComp.EvalDistEq.bind_bind_swap _ _ _
              _ =ᵈ ($ᵗ R >>= fun sampled =>
                    $ᵗ R >>= fun answer =>
                      (simulateQ randomOracle (next answer)).run
                        ((cache.cacheQuery target sampled).cacheQuery input answer)) := by
                apply EvalDistEq.bind_right
                intro sampled
                apply EvalDistEq.bind_right
                intro answer
                rw [QueryCache.cacheQuery_comm_of_ne cache htarget]
              _ =ᵈ (do
                    let sampled ← $ᵗ R
                    (simulateQ randomOracle
                      (liftM ((D →ₒ R).query input) >>= next)).run
                        (cache.cacheQuery target sampled) : ProbComp _) := by
                apply EvalDistEq.bind_right
                intro sampled
                have hnone : (cache.cacheQuery target sampled) input = none := by
                  rw [QueryCache.cacheQuery_of_ne cache sampled htarget]
                  exact hinput
                rw [hrun, QueryImpl.withCaching_run_none _ hnone,
                  map_eq_bind_pure_comp]
                simp only [Function.comp_apply, bind_assoc, pure_bind]
                rfl

/-- Querying one entry and discarding its answer before a computation preserves the full result and final-cache distribution when the computation always caches that entry. -/
theorem evalDist_randomOracle_run_eq_query_then_of_cached
    {α : Type} (computation : OracleComp (D →ₒ R) α)
    (cache : (D →ₒ R).QueryCache) (target : D)
    (hcached : ∀ result ∈ support
      ((simulateQ randomOracle computation).run cache),
      ∃ output, result.2 target = some output) :
    ((simulateQ randomOracle computation).run cache) =ᵈ ((randomOracle (spec := D →ₒ R) target).run cache >>= fun queryResult =>
        (simulateQ randomOracle computation).run queryResult.2) := by
  cases htarget : cache target with
  | none =>
      rw [QueryImpl.withCaching_run_none _ htarget,
        map_eq_bind_pure_comp]
      simp only [Function.comp_apply, bind_assoc, pure_bind]
      exact evalDist_randomOracle_run_eq_presample_of_cached
        computation cache target htarget hcached
  | some output =>
      rw [QueryImpl.withCaching_run_some _ htarget, pure_bind]

end OracleComp
end

end

-- XmssSecurity/Proof/StateLens.lean
section

@[expose] public section

/-!
# Simulating through a state lens

A `StateLens` views one component of a state. If every query of an implementation runs a base
query on the viewed component and overwrites only it, so does the simulation of every computation
(`StateLens.simulateQ_run_eq`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

/-- A view of one state component that can be overwritten without changing the rest of the state. -/
structure StateLens (State BaseState : Type) where
  get : State → BaseState
  set : State → BaseState → State
  set_get : ∀ state, set state (get state) = state
  get_set : ∀ state baseState, get (set state baseState) = baseState
  set_set : ∀ state left right, set (set state left) right = set state right

def StateLens.fst {BaseState : Type _} {AuxState : Type _} : StateLens (BaseState × AuxState) BaseState where
  get := Prod.fst
  set state nextBase := (nextBase, state.2)
  set_get := by simp
  get_set := by simp
  set_set := by simp

/-- If every decorated query runs a base query and only overwrites the viewed state component, the same description holds for every oracle computation. -/
theorem StateLens.simulateQ_run_eq {ι : Type _} {α : Type _}
    {spec : OracleSpec ι} {m : Type → Type*} [Monad m] [LawfulMonad m]
    {State BaseState : Type}
    (lens : StateLens State BaseState)
    (decorated : QueryImpl spec (StateT State m))
    (base : QueryImpl spec (StateT BaseState m))
    (hquery : ∀ input state,
      (decorated input).run state =
        (fun result => (result.1, lens.set state result.2)) <$>
          (base input).run (lens.get state))
    (computation : OracleComp spec α) (initialState : State) :
    (simulateQ decorated computation).run initialState =
      (fun result => (result.1, lens.set initialState result.2)) <$>
        (simulateQ base computation).run (lens.get initialState) := by
  induction computation using OracleComp.inductionOn generalizing initialState with
  | pure value => simp [lens.set_get]
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, StateT.run_bind, map_bind, id_map]
      rw [hquery input initialState, bind_map_left]
      apply bind_congr
      intro head
      rw [ih head.1 (lens.set initialState head.2), lens.get_set]
      simp [lens.set_set]

end XmssSecurity
end

end

-- XmssSecurity/Proof/UniformFiniteTable.lean
section

@[expose] public section

/-!
# A uniform table from a tape of uniform draws

`finiteTableOfTape` reads a list of values as a table over a finite index type, in a fixed order
that lists every index once. Read from independent uniform draws (`drawList`, or `uniformSnocList`,
which appends one draw at a time), the table is a uniform function
(`evalDist_finiteTableOfTape_drawList_eq_uniform`,
`evalDist_finiteTableOfTape_uniformSnoc_eq_uniform`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

def finHeadTailEquiv (α : Type) (count : Nat) :
    (α × (Fin count → α)) ≃ (Fin (count + 1) → α) where
  toFun pair := Fin.cases pair.1 pair.2
  invFun values := (values 0, fun index => values index.succ)
  left_inv pair := by
    apply Prod.ext
    · simp
    · funext index
      simp
  right_inv values := by
    funext index
    cases index using Fin.cases <;> simp

theorem evalDist_independent_uniform_pair
    {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] :
    (do
      let left ← $ᵗ α
      let right ← $ᵗ β
      pure (left, right)) =ᵈ
    ($ᵗ (α × β)) := by
  rw [SampleableType.uniformSample_prod_eq_bind]

noncomputable def uniformSnocList
    (α : Type) [SampleableType α] : Nat → ProbComp (List α)
  | 0 => pure []
  | count + 1 => do
      let prior ← uniformSnocList α count
      let next ← $ᵗ α
      pure (prior ++ [next])

theorem uniformSnocList_append
    (α : Type) [SampleableType α] (firstLength secondLength : Nat) :
    (do
      let first ← uniformSnocList α firstLength
      let second ← uniformSnocList α secondLength
      pure (first ++ second)) =
    uniformSnocList α (firstLength + secondLength) := by
  induction secondLength with
  | zero => simp [uniformSnocList]
  | succ secondLength ih =>
      simp [uniformSnocList, bind_assoc, ← ih, List.append_assoc]

theorem evalDist_uniformSnocList_eq_reverse_drawList
    (α : Type) [SampleableType α] (count : Nat) :
    (uniformSnocList α count) =ᵈ
      (List.reverse <$>
        OracleComp.drawList ($ᵗ α) count) := by
  induction count with
  | zero => simp [uniformSnocList, OracleComp.drawList]
  | succ count ih =>
      rw [uniformSnocList]
      calc
        _ =ᵈ ((List.reverse <$>
              OracleComp.drawList ($ᵗ α) count) >>= fun prior =>
            ($ᵗ α) >>= fun next =>
            pure (prior ++ [next])) :=
          ih.bind_left _
        _ =ᵈ (OracleComp.drawList ($ᵗ α) count >>= fun prior =>
            ($ᵗ α) >>= fun next =>
            pure (prior.reverse ++ [next])) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (($ᵗ α) >>= fun next =>
            OracleComp.drawList ($ᵗ α) count >>= fun prior =>
            pure (prior.reverse ++ [next])) :=
          OracleComp.EvalDistEq.bind_bind_swap
            (OracleComp.drawList ($ᵗ α) count) ($ᵗ α)
              (fun prior next => pure (prior.reverse ++ [next]))
        _ =ᵈ (List.reverse <$>
            OracleComp.drawList ($ᵗ α) (count + 1)) := by
          simp [OracleComp.drawList, map_eq_bind_pure_comp, bind_assoc]

def finInitLastEquiv (α : Type) (count : Nat) :
    ((Fin count → α) × α) ≃ (Fin (count + 1) → α) where
  toFun pair := Fin.lastCases pair.2 pair.1
  invFun values := (fun index => values index.castSucc, values (Fin.last count))
  left_inv pair := by
    apply Prod.ext
    · funext index
      simp
    · simp
  right_inv values := by
    funext index
    cases index using Fin.lastCases <;> simp

theorem evalDist_uniformSnocList_eq_uniformFunction
    (α : Type) [Fintype α] [SampleableType α] (count : Nat) :
    (uniformSnocList α count) =ᵈ
      (List.ofFn <$> ($ᵗ (Fin count → α))) := by
  induction count with
  | zero =>
      rw [uniformSnocList]
      symm
      rw [map_eq_bind_pure_comp]
      calc
        (($ᵗ (Fin 0 → α)) >>= fun values =>
            pure (List.ofFn values)) =ᵈ
            (($ᵗ (Fin 0 → α)) >>= fun _values => pure []) := by
          refine EvalDistEq.bind_right _ fun values => ?_
          have hnil : List.ofFn values = [] :=
            List.eq_nil_of_length_eq_zero (by simp)
          rw [hnil]
        _ =ᵈ (pure [] : ProbComp (List α)) :=
          OracleComp.EvalDistEq.bind_const ($ᵗ (Fin 0 → α)) (pure [])
  | succ count ih =>
      rw [uniformSnocList]
      calc
        _ =ᵈ ((List.ofFn <$> ($ᵗ (Fin count → α))) >>= fun prior =>
            ($ᵗ α) >>= fun next => pure (prior ++ [next])) :=
          ih.bind_left _
        _ =ᵈ (List.ofFn <$> (finInitLastEquiv α count <$> (do
              let prior ← $ᵗ (Fin count → α)
              let next ← $ᵗ α
              pure (prior, next)))) := by
          refine EvalDistEq.of_eq ?_
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
            Function.comp_apply]
          apply bind_congr
          intro prior
          apply bind_congr
          intro next
          congr 1
          rw [List.ofFn_succ']
          simp [finInitLastEquiv]
        _ =ᵈ (List.ofFn <$> (finInitLastEquiv α count <$>
              ($ᵗ ((Fin count → α) × α)))) :=
          (evalDist_independent_uniform_pair.map _).map _
        _ =ᵈ (List.ofFn <$> ($ᵗ (Fin (count + 1) → α))) :=
          (SampleableType.map_uniformSample_evalDistEq_of_bijective
            (finInitLastEquiv α count).bijective).map _

theorem evalDist_drawList_uniform_eq_uniformFunction
    (α : Type) [Fintype α] [SampleableType α] (count : Nat) :
    (OracleComp.drawList ($ᵗ α) count) =ᵈ
      (List.ofFn <$> ($ᵗ (Fin count → α))) := by
  induction count with
  | zero =>
      rw [OracleComp.drawList]
      symm
      rw [map_eq_bind_pure_comp]
      calc
        (($ᵗ (Fin 0 → α)) >>= fun values =>
            pure (List.ofFn values)) =ᵈ
            (($ᵗ (Fin 0 → α)) >>= fun _values => pure []) := by
          refine EvalDistEq.bind_right _ fun values => ?_
          have hnil : List.ofFn values = [] :=
            List.eq_nil_of_length_eq_zero (by simp)
          rw [hnil]
        _ =ᵈ (pure [] : ProbComp (List α)) :=
          OracleComp.EvalDistEq.bind_const ($ᵗ (Fin 0 → α)) (pure [])
  | succ count ih =>
      rw [OracleComp.drawList]
      calc
        _ =ᵈ (($ᵗ α) >>= fun first =>
              (List.ofFn <$> ($ᵗ (Fin count → α))) >>= fun rest =>
              pure (first :: rest)) := by
          apply EvalDistEq.bind_right
          intro first
          exact ih.bind_left _
        _ =ᵈ (List.ofFn <$> (finHeadTailEquiv α count <$> (do
              let first ← $ᵗ α
              let rest ← $ᵗ (Fin count → α)
              pure (first, rest)))) := by
          simp [finHeadTailEquiv, map_eq_bind_pure_comp, bind_assoc]
        _ =ᵈ (List.ofFn <$> (finHeadTailEquiv α count <$>
              ($ᵗ (α × (Fin count → α))))) :=
          (evalDist_independent_uniform_pair.map _).map _
        _ =ᵈ (List.ofFn <$> ($ᵗ (Fin (count + 1) → α))) :=
          (SampleableType.map_uniformSample_evalDistEq_of_bijective
            (finHeadTailEquiv α count).bijective).map _

noncomputable def finiteTableTapeEquiv
    {ι α : Type} [DecidableEq ι] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order) :
    (ι → α) ≃ (Fin order.length → α) :=
  (Equiv.piCongrLeft (fun _ : ι => α)
    (hnodup.getEquivOfForallMemList order hcover)).symm

theorem listOfFn_finiteTableTapeEquiv
    {ι α : Type} [DecidableEq ι] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order)
    (table : ι → α) :
    List.ofFn (finiteTableTapeEquiv order hnodup hcover table) =
      order.map table := by
  rw [← List.ofFn_get (order.map table)]
  apply List.ext_get
  · simp
  · intro index hleft hright
    simp [finiteTableTapeEquiv]

noncomputable def finiteTableOfTape
    {ι α : Type} [DecidableEq ι] [Inhabited α] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order)
    (targets : List α) : ι → α :=
  if hlength : targets.length = order.length then
    (finiteTableTapeEquiv order hnodup hcover).symm fun index =>
      targets.get (Fin.cast hlength.symm index)
  else
    default

@[simp]
theorem finiteTableOfTape_map
    {ι α : Type} [DecidableEq ι] [Inhabited α] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order)
    (table : ι → α) :
    finiteTableOfTape order hnodup hcover (order.map table) = table := by
  unfold finiteTableOfTape
  split
  · rename_i hlength
    apply (finiteTableTapeEquiv order hnodup hcover).injective
    rw [(finiteTableTapeEquiv order hnodup hcover).apply_symm_apply]
    funext index
    simp [finiteTableTapeEquiv]
  · rename_i hlength
    exact (hlength (by simp)).elim

theorem evalDist_finiteTableOfTape_drawList_eq_uniform
    {ι α : Type} [DecidableEq ι] [Inhabited α] [Fintype α]
    [SampleableType α] [Fintype ι] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order) :
    (finiteTableOfTape order hnodup hcover <$>
      OracleComp.drawList ($ᵗ α) order.length) =ᵈ ($ᵗ (ι → α)) := by
  have htape : ((fun table : ι → α => order.map table) <$>
      ($ᵗ (ι → α))) =ᵈ
      (OracleComp.drawList ($ᵗ α) order.length) := by
    calc
      _ =ᵈ (List.ofFn <$>
          (finiteTableTapeEquiv order hnodup hcover <$>
            ($ᵗ (ι → α)))) := by
        simp only [Functor.map_map]
        refine EvalDistEq.of_eq ?_
        congr 1
        funext table
        exact (listOfFn_finiteTableTapeEquiv order hnodup hcover table).symm
      _ =ᵈ (List.ofFn <$>
          ($ᵗ (Fin order.length → α))) :=
        (SampleableType.map_uniformSample_evalDistEq_of_bijective
          (finiteTableTapeEquiv order hnodup hcover).bijective).map _
      _ =ᵈ _ := (evalDist_drawList_uniform_eq_uniformFunction α
        order.length).symm
  calc
    _ =ᵈ (finiteTableOfTape order hnodup hcover <$>
        ((fun table : ι → α => order.map table) <$>
          ($ᵗ (ι → α)))) :=
      (htape.symm.map _)
    _ =ᵈ ($ᵗ (ι → α)) := by
      simp [Functor.map_map]

theorem evalDist_finiteTableOfTape_uniformSnoc_eq_uniform
    {ι α : Type} [DecidableEq ι] [Inhabited α] [Fintype α]
    [SampleableType α] [Fintype ι] (order : List ι)
    (hnodup : order.Nodup) (hcover : ∀ index, index ∈ order) :
    (finiteTableOfTape order hnodup hcover <$>
      uniformSnocList α order.length) =ᵈ ($ᵗ (ι → α)) := by
  calc
    _ =ᵈ (finiteTableOfTape order hnodup hcover <$>
        OracleComp.drawList ($ᵗ α) order.length) :=
      ((evalDist_uniformSnocList_eq_uniformFunction α order.length).trans
          (evalDist_drawList_uniform_eq_uniformFunction α order.length).symm).map _
    _ =ᵈ _ := evalDist_finiteTableOfTape_drawList_eq_uniform order hnodup hcover

end XmssSecurity
end

end

-- XmssSecurity/Proof/Wots.lean
section

@[expose] public section

/-! The WOTS chain walk: the first-order form of the statement's monadic `chainWalk`, used by the proof's pure cache replays and extraction arguments. -/

namespace XmssSecurity.Wots

/-- Walk `steps` edges of a domain-separated hash chain starting at `position`. -/
def walk {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | _, 0, value => value
  | position, steps + 1, value => step (position + steps) (walk step position steps value)

end XmssSecurity.Wots
end

end

-- XmssSecurity/Proof/Deterministic/FreshRequests.lean
section

@[expose] public section

/-!
# A random table read only at fresh requests

`FreshRequests used computation` says no branch of the computation repeats a request (nor makes one
in `used`). For such a computation, answering request `r` with `sign r (table r)` from a uniform
table (`tableRun`) has the distribution of sampling an independent tape at each request
(`freshRun`): `FreshRequests.evalDist_tableRun`. The state may carry query costs.
-/

open OracleComp OracleSpec

namespace DeterministicSigning

variable {ι : Type} {base : OracleSpec ι} {Request Answer : Type}

/-- Every request is new, on every branch of the computation. -/
inductive FreshRequests {α : Type} :
    Set Request → OracleComp (base + (Request →ₒ Answer)) α → Prop
  | pure {used : Set Request} (value : α) : FreshRequests used (pure value)
  | base {used : Set Request} (input : base.Domain) (next : base.Range input → OracleComp (base + (Request →ₒ Answer)) α)
      (tail : ∀ answer, FreshRequests used (next answer)) :
      FreshRequests used (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= next)
  | request {used : Set Request} (input : Request) (hnew : input ∉ used)
      (next : Answer → OracleComp (base + (Request →ₒ Answer)) α)
      (tail : ∀ answer, FreshRequests (insert input used) (next answer)) :
      FreshRequests used (liftM ((base + (Request →ₒ Answer)).query (.inr input)) >>= next)

theorem FreshRequests.map {α β : Type} {used : Set Request}
    {computation : OracleComp (base + (Request →ₒ Answer)) α}
    (h : FreshRequests used computation) (f : α → β) : FreshRequests used (f <$> computation) := by
  induction h with
  | pure value => simpa only [map_pure] using FreshRequests.pure (f value)
  | base input next _ ih =>
      rw [map_bind]
      apply FreshRequests.base
      exact ih
  | request input hnew next _ ih =>
      rw [map_bind]
      apply FreshRequests.request _ hnew
      exact ih

theorem FreshRequests.bind {α β : Type} {used : Set Request}
    {computation : OracleComp (base + (Request →ₒ Answer)) α}
    (h : FreshRequests used computation) (next : α → OracleComp (base + (Request →ₒ Answer)) β)
    (htail : ∀ value used', FreshRequests used' (next value)) :
    FreshRequests used (computation >>= next) := by
  induction h with
  | pure value => simpa only [pure_bind] using htail value _
  | base input tail _ ih =>
      rw [bind_assoc]
      exact .base input _ ih
  | request input hnew tail _ ih =>
      rw [bind_assoc]
      exact .request input hnew _ ih

def baseLift {α : Type} (computation : OracleComp base α) :
    OracleComp (base + (Request →ₒ Answer)) α :=
  simulateQ (fun input => (liftM ((base + (Request →ₒ Answer)).query (.inl input)) :
    OracleComp (base + (Request →ₒ Answer)) (base.Range input))) computation

theorem baseLift_eq_liftM {α : Type} (computation : OracleComp base α) :
    baseLift (Request := Request) (Answer := Answer) computation =
      (liftM computation : OracleComp (base + (Request →ₒ Answer)) α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      simp only [baseLift, simulateQ_bind, simulateQ_spec_query, liftM_bind]
      change (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= _) =
        (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= _)
      exact bind_congr ih

theorem simulateQ_baseLift {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (handler : QueryImpl base m) (other : QueryImpl (Request →ₒ Answer) m) (computation : OracleComp base α) :
    simulateQ (handler + other) (baseLift computation) = simulateQ handler computation := by
  rw [baseLift_eq_liftM, QueryImpl.simulateQ_add_liftM_left]

theorem freshRequests_base_bind {α β : Type} (used : Set Request) (first : OracleComp base α)
    (next : α → OracleComp (base + (Request →ₒ Answer)) β)
    (hnext : ∀ value, FreshRequests used (next value)) :
    FreshRequests used (baseLift first >>= next) := by
  rw [baseLift_eq_liftM]
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [liftM_pure, pure_bind] using hnext value
  | query_bind input tail ih =>
      simp only [liftM_bind, bind_assoc]
      change FreshRequests used (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= _)
      exact .base input _ ih

variable {Tape State : Type} [DecidableEq Request]

noncomputable def tableRun {α : Type}
    (handler : QueryImpl base (StateT State ProbComp))
    (sign : Request → Tape → StateT State ProbComp Answer) (table : Request → Tape)
    (computation : OracleComp (base + (Request →ₒ Answer)) α) : StateT State ProbComp α :=
  simulateQ (handler + fun request => sign request (table request)) computation

theorem FreshRequests.tableRun_update {α : Type} {used : Set Request}
    {computation : OracleComp (base + (Request →ₒ Answer)) α}
    (h : FreshRequests used computation)
    (handler : QueryImpl base (StateT State ProbComp))
    (sign : Request → Tape → StateT State ProbComp Answer) (table : Request → Tape)
    (request : Request) (tape : Tape) (hused : request ∈ used) :
    tableRun handler sign (Function.update table request tape) computation =
      tableRun handler sign table computation := by
  induction h with
  | pure value => rfl
  | base input next _ ih =>
      change (handler input >>= fun answer => tableRun handler sign (Function.update table request tape) (next answer)) =
        (handler input >>= fun answer => tableRun handler sign table (next answer))
      exact congrArg (fun k : base.Range input → StateT State ProbComp α => handler input >>= k)
        (funext fun answer => ih answer hused)
  | request input hnew next _ ih =>
      have hne : input ≠ request := fun heq => hnew (heq ▸ hused)
      change (sign input (Function.update table request tape input) >>= fun answer =>
          tableRun handler sign (Function.update table request tape) (next answer)) =
        (sign input (table input) >>= fun answer => tableRun handler sign table (next answer))
      rw [Function.update_of_ne hne]
      exact congrArg (fun k : Answer → StateT State ProbComp α => sign input (table input) >>= k)
        (funext fun answer => ih answer (Set.mem_insert_of_mem _ hused))

variable [Finite Request] [Finite Tape] [Nonempty Tape]
    [SampleableType Tape] [SampleableType (Request → Tape)]

noncomputable def freshRun {α : Type}
    (handler : QueryImpl base (StateT State ProbComp))
    (sign : Request → Tape → StateT State ProbComp Answer)
    (computation : OracleComp (base + (Request →ₒ Answer)) α) : StateT State ProbComp α :=
  simulateQ (handler + fun request => do
    let tape ← liftM ($ᵗ Tape : ProbComp Tape)
    sign request tape) computation

theorem evalDist_table_refresh {α : Type} (request : Request)
    (next : (Request → Tape) → ProbComp α) :
    (do let table ← $ᵗ (Request → Tape); next table) =ᵈ (do
        let tape ← $ᵗ Tape
        let table ← $ᵗ (Request → Tape)
        next (Function.update table request tape)) :=
  (evalDistEq_uniformSample_bind_update request next).symm

/-- Independent tapes may be sampled when a request first appears. The state can include query costs. -/
theorem FreshRequests.evalDist_tableRun {α : Type} {used : Set Request}
    {computation : OracleComp (base + (Request →ₒ Answer)) α}
    (h : FreshRequests used computation)
    (handler : QueryImpl base (StateT State ProbComp))
    (sign : Request → Tape → StateT State ProbComp Answer) (state : State) :
    (do
      let table ← $ᵗ (Request → Tape)
      (tableRun handler sign table computation).run state) =ᵈ ((freshRun handler sign computation).run state) := by
  induction h generalizing state with
  | pure value =>
      simp only [tableRun, freshRun, simulateQ_pure, StateT.run_pure]
      exact OracleComp.EvalDistEq.bind_const _ _
  | base input next _ ih =>
      simp only [tableRun, freshRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do
        let table ← $ᵗ (Request → Tape)
        let result ← (handler input).run state
        (tableRun handler sign table (next result.1)).run result.2) =ᵈ
          (do
            let result ← (handler input).run state
            (freshRun handler sign (next result.1)).run result.2)
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      apply EvalDistEq.bind_right
      intro result
      exact ih result.1 result.2
  | request input hnew next htail ih =>
      refine (evalDist_table_refresh input _).trans ?_
      simp only [tableRun, freshRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do
        let tape ← $ᵗ Tape
        let table ← $ᵗ (Request → Tape)
        let result ← (sign input (Function.update table input tape input)).run state
        (tableRun handler sign (Function.update table input tape) (next result.1)).run result.2) =ᵈ
          (do
            let result ← ((do
              let tape ← liftM ($ᵗ Tape : ProbComp Tape)
              sign input tape) : StateT State ProbComp Answer).run state
            (freshRun handler sign (next result.1)).run result.2)
      simp only [Function.update_self, StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
      apply EvalDistEq.bind_right
      intro tape
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_

      apply EvalDistEq.bind_right
      intro result
      have hsame : ∀ table : Request → Tape,
          tableRun handler sign (Function.update table input tape) (next result.1) =
            tableRun handler sign table (next result.1) := fun table =>
        (htail result.1).tableRun_update handler sign table input tape (Set.mem_insert _ _)
      simp_rw [hsame]
      exact ih result.1 result.2

end DeterministicSigning
end

end

-- XmssSecurity/Proof/Deterministic/Memoize.lean
section

@[expose] public section

/-!
# Memoizing repeated requests

`memoize` forwards a request's first occurrence and replays its answer on every repetition, base
queries untouched. It commutes with `map` (`memoize_map`) and with a base continuation
(`memoize_baseLift_bind`), and its requests are fresh beyond its cache (`freshRequests_memoize`).
-/

open OracleComp OracleSpec

namespace DeterministicSigning

variable {ι : Type} {base : OracleSpec ι} {Request Answer : Type} [DecidableEq Request]

/-- Forward the first request and replay its answer on every repetition. -/
def memoize {α : Type} (computation : OracleComp (base + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer)) : OracleComp (base + (Request →ₒ Answer)) α :=
  OracleComp.recOn computation (fun value _ => pure value)
    (fun input _ ih cached => match input with
      | .inl input => liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= fun answer => ih answer cached
      | .inr request => match cached request with
        | some answer => ih answer cached
        | none => liftM ((base + (Request →ₒ Answer)).query (.inr request)) >>= fun answer =>
            ih answer (cached.cacheQuery request answer)) cache

theorem memoize_pure {α : Type} (value : α) (cache : QueryCache (Request →ₒ Answer)) :
    memoize (pure value : OracleComp (base + (Request →ₒ Answer)) α) cache = pure value := rfl

theorem memoize_base {α : Type} (input : base.Domain)
    (next : base.Range input → OracleComp (base + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer)) :
    memoize (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= next) cache =
      (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= fun answer => memoize (next answer) cache) := rfl

theorem memoize_request {α : Type} (input : Request)
    (next : Answer → OracleComp (base + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer)) :
    memoize (liftM ((base + (Request →ₒ Answer)).query (.inr input)) >>= next) cache =
      match cache input with
      | some answer => memoize (next answer) cache
      | none => liftM ((base + (Request →ₒ Answer)).query (.inr input)) >>= fun answer =>
          memoize (next answer) (cache.cacheQuery input answer) := rfl

theorem memoize_map {α β : Type} (f : α → β)
    (computation : OracleComp (base + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer)) :
    memoize (f <$> computation) cache = f <$> memoize computation cache := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => simp only [map_pure, memoize_pure]
  | query_bind input next ih =>
      cases input with
      | inl input =>
          simp only [map_bind, memoize_base]
          exact bind_congr fun answer => ih answer cache
      | inr input =>
          simp only [map_bind, memoize_request]
          cases h : cache input with
          | some answer => exact ih answer cache
          | none =>
              simp only [map_bind]
              exact bind_congr fun answer => ih answer _

theorem freshRequests_memoize {α : Type} (computation : OracleComp (base + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer)) :
    FreshRequests {request | cache request ≠ none} (memoize computation cache) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => exact .pure value
  | query_bind input next ih =>
      cases input with
      | inl input =>
          rw [memoize_base]
          exact .base input _ (fun answer => ih answer cache)
      | inr input =>
          rw [memoize_request]
          cases hc : cache input with
          | some answer => exact ih answer cache
          | none =>
              apply FreshRequests.request (used := {request | cache request ≠ none}) input (fun h => h hc)
              intro answer
              have hset : {request | (cache.cacheQuery input answer) request ≠ none} =
                  insert input {request | cache request ≠ none} := by
                ext request
                by_cases h : request = input
                · subst request
                  simp only [QueryCache.cacheQuery_self, ne_eq, reduceCtorEq, not_false_eq_true,
                    Set.mem_ofPred_eq, Set.mem_insert_iff, true_or]
                · simp [h]
              rw [← hset]
              exact ih answer _

theorem memoize_baseLift_bind {α β : Type}
    (computation : OracleComp (base + (Request →ₒ Answer)) α)
    (next : α → OracleComp base β) (cache : QueryCache (Request →ₒ Answer)) :
    memoize (computation >>= fun value => baseLift (next value)) cache =
      (memoize computation cache >>= fun value => baseLift (next value)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [pure_bind, memoize_pure]
      induction next value using OracleComp.inductionOn with
      | pure value => rfl
      | query_bind input tail ih =>
          simp only [baseLift, simulateQ_bind, simulateQ_spec_query]
          exact bind_congr ih
  | query_bind input tail ih =>
      simp only [bind_assoc]
      cases input with
      | inl input =>
          simp only [memoize_base, bind_assoc]
          exact bind_congr (fun answer => ih answer cache)
      | inr input =>
          simp only [memoize_request]
          cases hc : cache input with
          | some answer => exact ih answer cache
          | none =>
              simp only [bind_assoc]
              exact bind_congr (fun answer => ih answer (cache.cacheQuery input answer))

end DeterministicSigning
end

end

-- XmssSecurity/Proof/Deterministic/MemoLog.lean
section

@[expose] public section

/-!
# The request log under memoization

`withRequestLog` records a computation's requests and their answers, leaving its base queries
unlogged and its output unchanged (`fst_withRequestLog`), and keeps requests fresh
(`FreshRequests.withRequestLog`). Under `memoize`, which forwards only a request's first occurrence,
the forwarded requests form a sublist of the original log (`memoize_log_sublist`).
-/

open OracleComp OracleSpec

namespace DeterministicSigning

variable {ι : Type} {base : OracleSpec ι} {Request Answer : Type}

abbrev RequestLog (Request Answer : Type) := QueryLog (Request →ₒ Answer)

def withRequestLog {α : Type} (computation : OracleComp (base + (Request →ₒ Answer)) α) :
    OracleComp (base + (Request →ₒ Answer)) (α × RequestLog Request Answer) :=
  OracleComp.recOn computation (fun value => pure (value, []))
    (fun input _ ih => match input with
      | .inl input => liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= ih
      | .inr input => liftM ((base + (Request →ₒ Answer)).query (.inr input)) >>= fun answer =>
          (fun result => (result.1, ⟨input, answer⟩ :: result.2)) <$> ih answer)

theorem withRequestLog_pure {α : Type} (value : α) :
    withRequestLog (pure value : OracleComp (base + (Request →ₒ Answer)) α) = pure (value, []) := rfl

theorem withRequestLog_base {α : Type} (input : base.Domain)
    (next : base.Range input → OracleComp (base + (Request →ₒ Answer)) α) :
    withRequestLog (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= next) =
      (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= fun answer => withRequestLog (next answer)) := rfl

theorem withRequestLog_request {α : Type} (input : Request)
    (next : Answer → OracleComp (base + (Request →ₒ Answer)) α) :
    withRequestLog (liftM ((base + (Request →ₒ Answer)).query (.inr input)) >>= next) =
      (liftM ((base + (Request →ₒ Answer)).query (.inr input)) >>= fun answer =>
        (fun result => (result.1, ⟨input, answer⟩ :: result.2)) <$> withRequestLog (next answer)) := rfl

theorem withRequestLog_map {α β : Type} (f : α → β)
    (computation : OracleComp (base + (Request →ₒ Answer)) α) :
    withRequestLog (f <$> computation) = (fun result => (f result.1, result.2)) <$> withRequestLog computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [map_pure, withRequestLog_pure]
  | query_bind input next ih =>
      cases input with
      | inl input =>
          simp only [map_bind, withRequestLog_base]
          exact bind_congr ih
      | inr input =>
          simp only [map_bind, withRequestLog_request]
          apply bind_congr
          intro answer
          rw [ih answer]
          simp only [Functor.map_map]

theorem fst_withRequestLog {α : Type}
    (computation : OracleComp (base + (Request →ₒ Answer)) α) :
    Prod.fst <$> withRequestLog computation = computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      cases input with
      | inl input =>
          simp only [withRequestLog_base, map_bind]
          exact bind_congr ih
      | inr input =>
          simp only [withRequestLog_request, map_bind, Functor.map_map]
          exact bind_congr ih

theorem FreshRequests.withRequestLog {α : Type} {used : Set Request}
    {computation : OracleComp (base + (Request →ₒ Answer)) α}
    (h : FreshRequests used computation) : FreshRequests used (withRequestLog computation) := by
  induction h with
  | pure value => exact .pure _
  | base input next _ ih =>
      rw [withRequestLog_base]
      exact .base input _ ih
  | request input hnew next _ ih =>
      rw [withRequestLog_request]
      exact .request input hnew _ (fun answer => (ih answer).map _)

variable [DecidableEq Request]

theorem withRequestLog_memoize_forget {α : Type}
    (computation : OracleComp (base + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer)) :
    (fun result => (result.1.1, result.2)) <$> withRequestLog (memoize (withRequestLog computation) cache) =
      withRequestLog (memoize computation cache) := by
  rw [← withRequestLog_map Prod.fst, ← memoize_map, fst_withRequestLog]

/-- Forwarded signing requests form a sublist of the original transcript. -/
theorem memoize_log_sublist {α : Type} (computation : OracleComp (base + (Request →ₒ Answer)) α)
    (cache : QueryCache (Request →ₒ Answer))
    (result : (α × RequestLog Request Answer) × RequestLog Request Answer)
    (h : result ∈ support (withRequestLog (memoize (withRequestLog computation) cache))) :
    result.2.Sublist result.1.2 := by
  induction computation using OracleComp.inductionOn generalizing cache result with
  | pure value =>
      simp only [withRequestLog_pure, memoize_pure, mem_support_pure_iff] at h
      subst result
      exact .slnil
  | query_bind input next ih =>
      cases input with
      | inl input =>
          simp only [withRequestLog_base, memoize_base, mem_support_bind_iff] at h
          obtain ⟨answer, _, h⟩ := h
          exact ih answer cache result h
      | inr input =>
          rw [withRequestLog_request, memoize_request] at h
          cases hc : cache input with
          | some answer =>
              simp only [hc, memoize_map, withRequestLog_map, support_map, Set.mem_image] at h
              obtain ⟨tail, htail, rfl⟩ := h
              exact (ih answer cache tail htail).cons _
          | none =>
              simp only [hc, withRequestLog_request, memoize_map, withRequestLog_map,
                mem_support_bind_iff, support_map, Set.mem_image] at h
              obtain ⟨answer, _, middle, hmiddle, rfl⟩ := h
              obtain ⟨tail, htail, rfl⟩ := hmiddle
              exact (ih answer (cache.cacheQuery input answer) tail htail).cons_cons _

end DeterministicSigning
end

end

-- XmssSecurity/Scan/Frame.lean
section

@[expose] public section

/-!
# Potentials along a simulated run

For a stateful oracle implementation, `expectedSimulatedCost` is the expected total of a
state-dependent per-query cost along a run and `expectedFinal` the expectation of a potential `f` at
the final state. A potential that each query raises in expectation by at most (at least) the cost,
on states satisfying an invariant, ends at most (at least) `f s` plus the expected cost
(`expectedFinal_le`, `expectedFinal_ge`). `const_mul_probEvent_le_expectedFinal` bounds the
probability of a final event by the potential, and `expectedSimulatedCost_indicator` reads an
indicator cost as an expected query count. The adversary phase's potentials (`Proof/OwnSecondLane.lean`)
go through these.
-/

open OracleSpec OracleComp ENNReal

namespace XmssSecurity

section Frame

variable {ι : Type} {spec : OracleSpec ι} {α σ : Type}

/-- The expected total of a state-dependent per-query cost along a simulated run. -/
noncomputable def expectedSimulatedCost
    (implementation : QueryImpl spec (StateT σ ProbComp))
    (cost : spec.Domain → σ → ℝ≥0∞) (computation : OracleComp spec α) (s : σ) : ℝ≥0∞ :=
  (OracleComp.recOn (motive := fun _ => σ → ℝ≥0∞) computation
    (fun _ _ => 0)
    (fun input _ continuation s =>
      cost input s + ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
        continuation r.1 r.2)) s

/-- The expectation of `f` at the final state of a simulated run. -/
noncomputable def expectedFinal
    (implementation : QueryImpl spec (StateT σ ProbComp))
    (f : σ → ℝ≥0∞) (computation : OracleComp spec α) (s : σ) : ℝ≥0∞ :=
  ∑' r, Pr{let x ← (simulateQ implementation computation).run s}[x = r] * f r.2

variable (implementation : QueryImpl spec (StateT σ ProbComp))

@[simp]
theorem expectedSimulatedCost_pure (cost : spec.Domain → σ → ℝ≥0∞) (value : α) (s : σ) :
    expectedSimulatedCost implementation cost (pure value : OracleComp spec α) s = 0 :=
  rfl

@[simp]
theorem expectedSimulatedCost_query_bind (cost : spec.Domain → σ → ℝ≥0∞)
    (input : spec.Domain) (next : spec.Range input → OracleComp spec α) (s : σ) :
    expectedSimulatedCost implementation cost (liftM (spec.query input) >>= next) s =
      cost input s + ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
        expectedSimulatedCost implementation cost (next r.1) r.2 :=
  rfl

@[simp]
theorem expectedFinal_pure (f : σ → ℝ≥0∞) (value : α) (s : σ) :
    expectedFinal implementation f (pure value : OracleComp spec α) s = f s := by
  rw [expectedFinal, simulateQ_pure, StateT.run_pure, OracleComp.tsum_prEvent_pure_mul]

theorem expectedFinal_query_bind (f : σ → ℝ≥0∞)
    (input : spec.Domain) (next : spec.Range input → OracleComp spec α) (s : σ) :
    expectedFinal implementation f (liftM (spec.query input) >>= next) s =
      ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
        expectedFinal implementation f (next r.1) r.2 := by
  rw [expectedFinal, simulateQ_bind, StateT.run_bind, simulateQ_query,
    OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

theorem expectedFinal_le {Inv : σ → Prop}
    (hinv : ∀ input s, Inv s → ∀ r ∈ support ((implementation input).run s), Inv r.2)
    (f : σ → ℝ≥0∞) (cost : spec.Domain → σ → ℝ≥0∞)
    (hstep : ∀ input s, Inv s →
      ∑' r, Pr{let x ← (implementation input).run s}[x = r] * f r.2 ≤ f s + cost input s)
    (computation : OracleComp spec α) (s : σ) (hs : Inv s) :
    expectedFinal implementation f computation s ≤
      f s + expectedSimulatedCost implementation cost computation s := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind input next ih =>
      rw [expectedFinal_query_bind, expectedSimulatedCost_query_bind]
      calc
        _ ≤ ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
              (f r.2 + expectedSimulatedCost implementation cost (next r.1) r.2) := by
            refine tsum_le_tsum fun r => ?_
            by_cases hr : r ∈ support ((implementation input).run s)
            · exact mul_le_mul_right (ih r.1 r.2 (hinv input s hs r hr)) _
            · simp [(prEvent_eq_zero_of_not_mem_support _) hr]
        _ = (∑' r, Pr{let x ← (implementation input).run s}[x = r] * f r.2) +
              ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
                expectedSimulatedCost implementation cost (next r.1) r.2 := by
            simp_rw [mul_add]
            exact tsum_add
        _ ≤ (f s + cost input s) + ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
              expectedSimulatedCost implementation cost (next r.1) r.2 :=
            add_le_add (hstep input s hs) le_rfl
        _ = _ := add_assoc _ _ _

theorem expectedFinal_ge {Inv : σ → Prop}
    (hinv : ∀ input s, Inv s → ∀ r ∈ support ((implementation input).run s), Inv r.2)
    (f : σ → ℝ≥0∞) (cost : spec.Domain → σ → ℝ≥0∞)
    (hstep : ∀ input s, Inv s →
      f s + cost input s ≤ ∑' r, Pr{let x ← (implementation input).run s}[x = r] * f r.2)
    (computation : OracleComp spec α) (s : σ) (hs : Inv s) :
    f s + expectedSimulatedCost implementation cost computation s ≤
      expectedFinal implementation f computation s := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind input next ih =>
      rw [expectedFinal_query_bind, expectedSimulatedCost_query_bind]
      calc
        _ = (f s + cost input s) + ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
              expectedSimulatedCost implementation cost (next r.1) r.2 :=
            (add_assoc _ _ _).symm
        _ ≤ (∑' r, Pr{let x ← (implementation input).run s}[x = r] * f r.2) +
              ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
                expectedSimulatedCost implementation cost (next r.1) r.2 :=
            add_le_add (hstep input s hs) le_rfl
        _ = ∑' r, Pr{let x ← (implementation input).run s}[x = r] *
              (f r.2 + expectedSimulatedCost implementation cost (next r.1) r.2) := by
            simp_rw [mul_add]
            exact tsum_add.symm
        _ ≤ _ := by
            refine tsum_le_tsum fun r => ?_
            by_cases hr : r ∈ support ((implementation input).run s)
            · exact mul_le_mul_right (ih r.1 r.2 (hinv input s hs r hr)) _
            · simp [(prEvent_eq_zero_of_not_mem_support _) hr]

theorem expectedSimulatedCost_mono {left right : spec.Domain → σ → ℝ≥0∞}
    (hle : ∀ input s, left input s ≤ right input s)
    (computation : OracleComp spec α) (s : σ) :
    expectedSimulatedCost implementation left computation s ≤
      expectedSimulatedCost implementation right computation s := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind input next ih =>
      simp only [expectedSimulatedCost_query_bind]
      gcongr with r
      · exact hle input s
      · exact ih r.1 r.2

theorem expectedSimulatedCost_add (left right : spec.Domain → σ → ℝ≥0∞)
    (computation : OracleComp spec α) (s : σ) :
    expectedSimulatedCost implementation (fun input s => left input s + right input s)
        computation s =
      expectedSimulatedCost implementation left computation s +
        expectedSimulatedCost implementation right computation s := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind input next ih =>
      simp only [expectedSimulatedCost_query_bind, ih, mul_add]
      rw [tsum_add]
      ac_rfl

theorem expectedSimulatedCost_const_mul (c : ℝ≥0∞) (cost : spec.Domain → σ → ℝ≥0∞)
    (computation : OracleComp spec α) (s : σ) :
    expectedSimulatedCost implementation (fun input s => c * cost input s) computation s =
      c * expectedSimulatedCost implementation cost computation s := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind input next ih =>
      simp only [expectedSimulatedCost_query_bind, ih, mul_add]
      rw [← ENNReal.tsum_mul_left]
      congr 1
      refine tsum_congr fun r => ?_
      ac_rfl

theorem expectedSimulatedCost_indicator (predicate : spec.Domain → Prop)
    [DecidablePred predicate] (computation : OracleComp spec α) (s : σ) :
    expectedSimulatedCost implementation (fun input _ => if predicate input then 1 else 0)
        computation s =
      expectedSimulatedQueryCount implementation predicate computation s := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind input next ih =>
      simp only [expectedSimulatedCost_query_bind, expectedSimulatedQueryCount_query_bind_tsum, ih]

theorem const_mul_probEvent_le_expectedFinal (f : σ → ℝ≥0∞) (E : σ → Prop) (c : ℝ≥0∞)
    (hf : ∀ s, E s → c ≤ f s) (computation : OracleComp spec α) (s : σ) :
    c * Pr{let r ← (simulateQ implementation computation).run s}[E r.2] ≤
      expectedFinal implementation f computation s := by
  classical
  rw [OracleComp.prEvent_eq_tsum_ite, expectedFinal, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun r => ?_
  split_ifs with hr
  · rw [mul_comm]
    exact mul_le_mul_right (hf r.2 hr) _
  · simp

end Frame

end XmssSecurity
end

end

-- XmssSecurity/Scan/LoopWalk.lean
section

@[expose] public section

/-!
# The value of the scan loop `R = R0 + i`

A signer that derives one start `R0` per message and tries `R0, R0 + 1, ...` is, for one message and
one state of the digest cache, a walk over positions: a position is `fresh` (digest not queried: it
lands with probability `p`), a cached `miss` (the walk goes on) or a cached `hit` (the walk stops
there). `walk` is the expected payoff of the walk from a start, with a payoff `item x` at a cached
hit `x`, `fr` at a fresh position that lands and `ex` when the attempts are exhausted.

Main results, for a successor `σ` that does not return to a position within the attempt limit:

* `sum_reach_le`: the fresh starts reach a given position with total weight at most `(1 − p)/p`,
  where `reach` is the probability that a start reaches it.
* `sum_fresh_hit_le`: the fresh starts end at a cached hit with total weight at most `(1 − p)/p` per
  hit.

Nothing here mentions hashing.
-/

open ENNReal

namespace XmssSecurity.LoopWalk

/-- The status of a position for one message: digest not queried, queried and rejected, queried and
landing. -/
inductive St
  | fresh
  | miss
  | hit
  deriving DecidableEq

variable {α : Type} (σ : Equiv.Perm α) (p : ℝ≥0∞)

/-- Expected payoff of the scan from a start with a number of attempts. -/
noncomputable def walk (st : α → St) (item : α → ℝ≥0∞) (fr ex : ℝ≥0∞) : ℕ → α → ℝ≥0∞
  | 0, _ => ex
  | A + 1, r =>
      match st r with
      | .hit => item r
      | .miss => walk st item fr ex A (σ r)
      | .fresh => p * fr + (1 - p) * walk st item fr ex A (σ r)

variable {σ p}

theorem walk_zero (st : α → St) (item : α → ℝ≥0∞) (fr ex : ℝ≥0∞) (r : α) :
    walk σ p st item fr ex 0 r = ex := rfl

theorem walk_succ_hit {st : α → St} (item : α → ℝ≥0∞) (fr ex : ℝ≥0∞) (A : ℕ) {r : α} (h : st r = .hit) :
    walk σ p st item fr ex (A + 1) r = item r := by
  rw [walk, h]

theorem walk_succ_miss {st : α → St} (item : α → ℝ≥0∞) (fr ex : ℝ≥0∞) (A : ℕ) {r : α} (h : st r = .miss) :
    walk σ p st item fr ex (A + 1) r = walk σ p st item fr ex A (σ r) := by
  rw [walk, h]

theorem walk_succ_fresh {st : α → St} (item : α → ℝ≥0∞) (fr ex : ℝ≥0∞) (A : ℕ) {r : α} (h : st r = .fresh) :
    walk σ p st item fr ex (A + 1) r = p * fr + (1 - p) * walk σ p st item fr ex A (σ r) := by
  rw [walk, h]

/-- The walk is monotone in its payoffs. -/
theorem walk_mono (st : α → St) {item item' : α → ℝ≥0∞} {fr fr' ex ex' : ℝ≥0∞} (hi : ∀ x, item x ≤ item' x)
    (hf : fr ≤ fr') (he : ex ≤ ex') :
    ∀ (A : ℕ) (r : α), walk σ p st item fr ex A r ≤ walk σ p st item' fr' ex' A r
  | 0, _ => he
  | A + 1, r => by
      cases h : st r with
      | hit =>
          rw [walk_succ_hit _ _ _ _ h, walk_succ_hit _ _ _ _ h]
          exact hi r
      | miss =>
          rw [walk_succ_miss _ _ _ _ h, walk_succ_miss _ _ _ _ h]
          exact walk_mono st hi hf he A (σ r)
      | fresh =>
          rw [walk_succ_fresh _ _ _ _ h, walk_succ_fresh _ _ _ _ h]
          have := walk_mono st hi hf he A (σ r)
          gcongr

/-- Constant payoffs: the walk pays the constant. -/
theorem walk_const (hp : p ≤ 1) (st : α → St) (c : ℝ≥0∞) :
    ∀ (A : ℕ) (r : α), walk σ p st (fun _ => c) c c A r = c
  | 0, _ => rfl
  | A + 1, r => by
      cases h : st r with
      | hit => rw [walk_succ_hit _ _ _ _ h]
      | miss =>
          rw [walk_succ_miss _ _ _ _ h]
          exact walk_const hp st c A (σ r)
      | fresh =>
          rw [walk_succ_fresh _ _ _ _ h, walk_const hp st c A (σ r), ← add_mul, add_tsub_cancel_of_le hp, one_mul]

/-- Payoffs at most `B`: the walk pays at most `B`. -/
theorem walk_le (hp : p ≤ 1) (st : α → St) {item : α → ℝ≥0∞} {fr ex B : ℝ≥0∞} (hi : ∀ x, item x ≤ B)
    (hf : fr ≤ B) (he : ex ≤ B) (A : ℕ) (r : α) : walk σ p st item fr ex A r ≤ B :=
  (walk_mono st hi hf he A r).trans (le_of_eq (walk_const hp st B A r))

/-! ### Reaching a position -/

variable (σ p) in
/-- Probability that the walk from a start reaches the position `y` (at `y` itself: one). -/
noncomputable def reach [DecidableEq α] (st : α → St) (y : α) : ℕ → α → ℝ≥0∞
  | 0, _ => 0
  | A + 1, r =>
      if r = y then 1 else
        match st r with
        | .hit => 0
        | .miss => reach st y A (σ r)
        | .fresh => (1 - p) * reach st y A (σ r)

section Reach

variable [DecidableEq α]

theorem reach_self (st : α → St) (y : α) (A : ℕ) : reach σ p st y (A + 1) y = 1 := by
  rw [reach, ite_eq_left rfl]

theorem reach_succ_hit {st : α → St} {y r : α} (A : ℕ) (hr : r ≠ y) (h : st r = .hit) :
    reach σ p st y (A + 1) r = 0 := by
  rw [reach, ite_eq_right hr, h]

theorem reach_succ_miss {st : α → St} {y r : α} (A : ℕ) (hr : r ≠ y) (h : st r = .miss) :
    reach σ p st y (A + 1) r = reach σ p st y A (σ r) := by
  rw [reach, ite_eq_right hr, h]

theorem reach_succ_fresh {st : α → St} {y r : α} (A : ℕ) (hr : r ≠ y) (h : st r = .fresh) :
    reach σ p st y (A + 1) r = (1 - p) * reach σ p st y A (σ r) := by
  rw [reach, ite_eq_right hr, h]

theorem reach_le_one (st : α → St) (y : α) : ∀ (A : ℕ) (r : α), reach σ p st y A r ≤ 1
  | 0, _ => zero_le_one
  | A + 1, r => by
      by_cases hr : r = y
      · rw [hr, reach_self]
      · cases h : st r with
        | hit => rw [reach_succ_hit A hr h]; exact zero_le_one
        | miss => rw [reach_succ_miss A hr h]; exact reach_le_one st y A (σ r)
        | fresh =>
            rw [reach_succ_fresh A hr h]
            exact (mul_le_mul' tsub_le_self (reach_le_one st y A (σ r))).trans (by rw [one_mul])

theorem reach_ne_top (st : α → St) (y : α) (A : ℕ) (r : α) : reach σ p st y A r ≠ ⊤ :=
  ne_top_of_le_ne_top one_ne_top (reach_le_one st y A r)

/-! ### The fresh starts that reach a position -/

/-- Probability of passing the `i` positions before `y` (from the farthest one). -/
noncomputable def pass (σ : Equiv.Perm α) (p : ℝ≥0∞) (st : α → St) (y : α) : ℕ → ℝ≥0∞
  | 0 => 1
  | i + 1 =>
      (match st ((σ⁻¹ ^ (i + 1)) y) with
        | .hit => 0
        | .miss => 1
        | .fresh => 1 - p) * pass σ p st y i

/-- A start that reaches `y` is one of the positions before it. -/
theorem reach_ne_zero (st : α → St) (y : α) :
    ∀ (A : ℕ) (r : α), r ≠ y → reach σ p st y A r ≠ 0 → ∃ i, 0 < i ∧ i < A ∧ r = (σ⁻¹ ^ i) y
  | 0, r, _, h => absurd rfl h
  | A + 1, r, hr, h => by
      have hnext : reach σ p st y A (σ r) ≠ 0 := by
        cases h' : st r with
        | hit => rw [reach_succ_hit A hr h'] at h; exact absurd rfl h
        | miss => rwa [reach_succ_miss A hr h'] at h
        | fresh =>
            rw [reach_succ_fresh A hr h'] at h
            exact fun h0 => h (by rw [h0, mul_zero])
      by_cases hσ : σ r = y
      · refine ⟨1, Nat.one_pos, ?_, ?_⟩
        · rcases A with _ | A
          · exact absurd rfl hnext
          · omega
        · rw [pow_one, ← hσ]; simp
      · obtain ⟨i, h0, hi, hri⟩ := reach_ne_zero st y A (σ r) hσ hnext
        refine ⟨i + 1, Nat.succ_pos i, Nat.succ_lt_succ hi, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ← hri]
        simp

/-- The `i`-th position before `y` reaches `y` with probability at most `pass i`. -/
theorem reach_le_pass (st : α → St) (y : α) (A : ℕ) (hA : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) :
    ∀ (i : ℕ), 0 < i → i < A → ∀ n, reach σ p st y n ((σ⁻¹ ^ i) y) ≤ pass σ p st y i := by
  have hne : ∀ i, 0 < i → i < A → (σ⁻¹ ^ i) y ≠ y := by
    intro i h0 hi heq
    apply hA i h0 hi
    have : (σ ^ i) ((σ⁻¹ ^ i) y) = y := by
      rw [inv_pow]
      simp
    rw [heq] at this
    exact this
  have hstep : ∀ i, σ ((σ⁻¹ ^ (i + 1)) y) = (σ⁻¹ ^ i) y := by
    intro i
    rw [pow_succ', Equiv.Perm.mul_apply]
    simp
  intro i
  induction i with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ i ih =>
      intro _ hi n
      have hr := hne (i + 1) (Nat.succ_pos i) hi
      have hprev : ∀ m, reach σ p st y m ((σ⁻¹ ^ i) y) ≤ pass σ p st y i := by
        intro m
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          exact reach_le_one st y m _
        · exact ih h0 (Nat.lt_of_succ_lt hi) m
      rcases n with _ | n
      · exact bot_le
      · rw [pass]
        cases h : st ((σ⁻¹ ^ (i + 1)) y) with
        | hit => rw [reach_succ_hit n hr h]; exact bot_le
        | miss =>
            rw [reach_succ_miss n hr h, hstep, one_mul]
            exact hprev n
        | fresh =>
            rw [reach_succ_fresh n hr h, hstep]
            exact mul_le_mul' le_rfl (hprev n)

/-- The fresh positions among the `j` positions before `y`, weighted by their passing
probabilities. -/
noncomputable def back (σ : Equiv.Perm α) (p : ℝ≥0∞) (st : α → St) (y : α) : ℕ → ℝ≥0∞
  | 0 => 0
  | j + 1 => back σ p st y j + (if st ((σ⁻¹ ^ (j + 1)) y) = .fresh then pass σ p st y (j + 1) else 0)

omit [DecidableEq α] in
/-- The invariant of the backward scan: `p · back + (1 − p) · pass ≤ 1 − p`. -/
theorem back_le (hp : p ≤ 1) (st : α → St) (y : α) :
    ∀ j, p * back σ p st y j + (1 - p) * pass σ p st y j ≤ 1 - p
  | 0 => by simp [back, pass]
  | j + 1 => by
      have ih := back_le hp st y j
      rw [back, pass]
      cases h : st ((σ⁻¹ ^ (j + 1)) y) with
      | hit =>
          simp only [zero_mul, mul_zero, add_zero, reduceCtorEq, ite_false]
          exact le_trans le_self_add ih
      | miss =>
          simp only [one_mul, reduceCtorEq, ite_false, add_zero]
          exact ih
      | fresh =>
          simp only [ite_true]
          set P := pass σ p st y j
          set B := back σ p st y j
          calc p * (B + (1 - p) * P) + (1 - p) * ((1 - p) * P)
              = p * B + (p + (1 - p)) * ((1 - p) * P) := by ring
            _ = p * B + (1 - p) * P := by rw [add_tsub_cancel_of_le hp, one_mul]
            _ ≤ _ := ih

omit [DecidableEq α] in
theorem sum_range_back (st : α → St) (y : α) (h : α → ℝ≥0∞) (hh : ∀ x, h x = if st x = .fresh then 1 else 0) :
    ∀ A, ∑ i ∈ Finset.range A, (if 0 < i then h ((σ⁻¹ ^ i) y) * pass σ p st y i else 0) =
      back σ p st y (A - 1)
  | 0 => rfl
  | 1 => by simp [back]
  | A + 2 => by
      have hb : back σ p st y (A + 1) = back σ p st y A +
          (if st ((σ⁻¹ ^ (A + 1)) y) = .fresh then pass σ p st y (A + 1) else 0) := rfl
      rw [Finset.sum_range_succ, sum_range_back st y h hh (A + 1)]
      simp only [Nat.add_sub_cancel, Nat.succ_pos, ite_true]
      rw [show A + 2 - 1 = A + 1 from rfl, hb, hh]
      split_ifs <;> simp

variable [Fintype α]

/-- **The fresh starts that reach a position** weigh at most `(1 − p)/p`. -/
theorem sum_reach_le (hp : p ≤ 1) (st : α → St) (y : α) (A : ℕ) (hA : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) :
    p * ∑ r, (if r ≠ y ∧ st r = .fresh then reach σ p st y A r else 0) ≤ 1 - p := by
  set h : α → ℝ≥0∞ := fun x => if st x = .fresh then 1 else 0 with hdef
  have hpoint : ∀ r, (if r ≠ y ∧ st r = .fresh then reach σ p st y A r else 0) ≤
      ∑ i ∈ Finset.range A, (if (σ⁻¹ ^ i) y = r then
        (if 0 < i then h ((σ⁻¹ ^ i) y) * pass σ p st y i else 0) else 0) := by
    intro r
    split_ifs with hr
    · by_cases h0 : reach σ p st y A r = 0
      · rw [h0]; exact bot_le
      · obtain ⟨i, hi0, hiA, hri⟩ := reach_ne_zero st y A r hr.1 h0
        subst hri
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => if (σ⁻¹ ^ j) y = (σ⁻¹ ^ i) y then
          (if 0 < j then h ((σ⁻¹ ^ j) y) * pass σ p st y j else 0) else 0) (fun _ _ => bot_le)
          (Finset.mem_range.2 hiA))
        have hh : h ((σ⁻¹ ^ i) y) = 1 := ite_eq_left hr.2
        rw [ite_eq_left rfl, ite_eq_left hi0, hh, one_mul]
        exact reach_le_pass st y A hA i hi0 hiA A
    · exact bot_le
  calc p * ∑ r, (if r ≠ y ∧ st r = .fresh then reach σ p st y A r else 0)
      ≤ p * ∑ r, ∑ i ∈ Finset.range A, (if (σ⁻¹ ^ i) y = r then
          (if 0 < i then h ((σ⁻¹ ^ i) y) * pass σ p st y i else 0) else 0) := by
        gcongr with r _
        exact hpoint r
    _ = p * ∑ i ∈ Finset.range A, (if 0 < i then h ((σ⁻¹ ^ i) y) * pass σ p st y i else 0) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = p * back σ p st y (A - 1) := by rw [sum_range_back st y h (fun _ => rfl)]
    _ ≤ p * back σ p st y (A - 1) + (1 - p) * pass σ p st y (A - 1) := le_self_add
    _ ≤ 1 - p := back_le hp st y _

end Reach

/-! ### The value of a message: all starts -/

section Group

variable [DecidableEq α] [Fintype α]

/-! ### The mass that stays on the identity -/

/-- A walk that ends at a cached hit reached one. -/
theorem hit_le_sum_reach (st : α → St) :
    ∀ (A : ℕ) (r : α), walk σ p st (fun _ => 1) 0 0 A r ≤
      ∑ x, (if st x = .hit then reach σ p st x A r else 0)
  | 0, _ => bot_le
  | A + 1, r => by
      cases h : st r with
      | hit =>
          rw [walk_succ_hit _ _ _ _ h]
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ r))
          rw [ite_eq_left h, reach_self]
      | miss =>
          rw [walk_succ_miss _ _ _ _ h]
          refine le_trans (hit_le_sum_reach st A (σ r)) (Finset.sum_le_sum fun x _ => ?_)
          split_ifs with hx
          · rw [reach_succ_miss A (fun hrx => by rw [hrx, hx] at h; cases h) h]
          · exact le_rfl
      | fresh =>
          rw [walk_succ_fresh _ _ _ _ h, mul_zero, zero_add]
          refine le_trans (mul_le_mul' le_rfl (hit_le_sum_reach st A (σ r))) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with hx
          · rw [reach_succ_fresh A (fun hrx => by rw [hrx, hx] at h; cases h) h]
          · rw [mul_zero]

/-- The fresh starts end at a cached hit with total weight at most `(1 − p)/p` per hit. -/
theorem sum_fresh_hit_le (hp : p ≤ 1) (st : α → St) (A : ℕ) (hA : ∀ x j, 0 < j → j < A → (σ ^ j) x ≠ x) :
    p * ∑ r, (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) ≤
      (Finset.univ.filter fun x => st x = .hit).card * (1 - p) := by
  calc p * ∑ r, (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0)
      ≤ p * ∑ r, ∑ x, (if st x = .hit then (if r ≠ x ∧ st r = .fresh then reach σ p st x A r else 0) else 0) := by
        gcongr with r _
        split_ifs with hr
        · refine le_trans (hit_le_sum_reach st A r) (Finset.sum_le_sum fun x _ => ?_)
          split_ifs with hx hrx
          · exact le_rfl
          · exact absurd ⟨fun h => (by rw [h, hx] at hr; cases hr), hr⟩ hrx
          · exact le_rfl
        · exact bot_le
    _ = ∑ x, (if st x = .hit then p * ∑ r, (if r ≠ x ∧ st r = .fresh then reach σ p st x A r else 0) else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rfl
        · simp
    _ ≤ ∑ x, (if st x = .hit then (1 - p) else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact sum_reach_le hp st x A (hA x)
        · exact le_rfl
    _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

end Group

end XmssSecurity.LoopWalk
end

end

-- XmssSecurity/Scan/Moment.lean
section

@[expose] public section

/-!
# A quadratic potential for the landed count

`X = V / p` rescales the landed count, `D = X - n` its drift from the query count. `Λ` is a
supermartingale of an encoding step (a query that lands with probability `p`, caching one input and
spending one unit of budget), so `X C + (1 - p) X²` is bounded in mean by `A n`.
-/

namespace XmssSecurity.Partner

noncomputable def momentK : ℝ := 2 ^ 76

noncomputable def momentκ : ℝ := 1 / 2 ^ 74

noncomputable def momentA (p : ℝ) (Q : ℕ) : ℝ := (2 - p) * Q + momentK

/-- The potential: landed count `V`, cached count `C`, query count `n`, remaining budget `F`. -/
noncomputable def Λ (p : ℝ) (Q V C n F : ℕ) : ℝ :=
  (V / p) * C + (1 - p) * (V / p) ^ 2 - momentA p Q * n + (2 - p) * (Q * n - n ^ 2)
    + momentκ * (V / p - n) ^ 2 * F

theorem encoding_step {p : ℝ} {Q V C n F : ℕ} (hp : 1 / 2 ^ 21 ≤ p) (hp' : p ≤ 1 / 2 ^ 20)
    (hQ : Q ≤ 2 ^ 127) (hC : C ≤ n) (hF : 1 ≤ F) (hnF : n + F ≤ Q) :
    p * Λ p Q (V + 1) (C + 1) (n + 1) (F - 1) + (1 - p) * Λ p Q V (C + 1) (n + 1) (F - 1)
      ≤ Λ p Q V C n F := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hp1 : p ≤ 1 := hp'.trans (by norm_num)
  have hFc : ((F - 1 : ℕ) : ℝ) = F - 1 := by rw [Nat.cast_sub hF, Nat.cast_one]
  have hCn : (C : ℝ) ≤ n := by exact_mod_cast hC
  have hFQ : (F : ℝ) - 1 ≤ 2 ^ 127 := by
    have : (F : ℝ) ≤ Q := by exact_mod_cast (Nat.le_add_left F n).trans hnF
    have : (Q : ℝ) ≤ 2 ^ 127 := by exact_mod_cast hQ
    linarith
  have hF1 : (0 : ℝ) ≤ F - 1 := by
    have : (1 : ℝ) ≤ F := by exact_mod_cast hF
    linarith
  set u := 1 / p with hu
  have hpu : p * u = 1 := by rw [hu]; field_simp
  have hu21 : u ≤ 2 ^ 21 := by
    rw [hu, div_le_iff₀ hp0]
    have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 ^ 21)
    field_simp at this ⊢
    linarith
  have hu0 : 0 ≤ u := by positivity
  set x := (V : ℝ) / p with hx
  have hxV : ((V + 1 : ℕ) : ℝ) / p = x + u := by push_cast; rw [hx, hu, add_div]
  set D := x - n with hD
  -- The one-step drift, as an identity.
  have key : p * Λ p Q (V + 1) (C + 1) (n + 1) (F - 1) + (1 - p) * Λ p Q V (C + 1) (n + 1) (F - 1)
      - Λ p Q V C n F
      = (3 - 2 * p) * x + C + 1 + (1 - p) * u - momentK - (2 - p) * (2 * n + 1) - momentκ * D ^ 2
        + momentκ * (F - 1) * (1 - p) * u := by
    simp only [Λ, momentA, hFc, hxV]
    rw [← hx, hD]
    push_cast
    linear_combination
      (C + 1 + (1 - p) * (2 * x + u) + momentκ * (F - 1) * (2 * (x - n - 1) + u)) * hpu
        + momentκ * (F - 1) * mul_inv_cancel₀ hp0.ne'
  -- AM-GM on the drift term.
  have hsq := sq_nonneg (momentκ * D - (3 - 2 * p) / 2)
  have hκ : momentκ = 1 / 2 ^ 74 := rfl
  have hamgm : (3 - 2 * p) * D - momentκ * D ^ 2 ≤ 9 * 2 ^ 72 := by
    have h9 : (3 - 2 * p) ^ 2 ≤ 9 := by
      linarith only [mul_nonneg hp0.le (by linarith only [hp1] : (0 : ℝ) ≤ 3 - p)]
    have h1 : momentκ * ((3 - 2 * p) * D - momentκ * D ^ 2) ≤ 9 / 4 := by linarith only [hsq, h9]
    rw [hκ] at h1 ⊢
    linarith only [h1]
  have hbud : momentκ * (F - 1) * (1 - p) * u ≤ 2 ^ 74 := by
    have : (F - 1) * (1 - p) * u ≤ 2 ^ 127 * 2 ^ 21 := by
      have h1 : (F - 1) * (1 - p) ≤ 2 ^ 127 := by linarith only [mul_nonneg hF1 hp0.le, hFQ]
      have h2 : 0 ≤ (F - 1) * (1 - p) := mul_nonneg hF1 (by linarith)
      calc (F - 1) * (1 - p) * u ≤ 2 ^ 127 * u := mul_le_mul_of_nonneg_right h1 hu0
        _ ≤ 2 ^ 127 * 2 ^ 21 := by gcongr
    rw [hκ, mul_assoc, mul_assoc, ← mul_assoc ((F : ℝ) - 1)]
    linarith only [this]
  have hlin : (1 - p) * u ≤ 2 ^ 21 := by linarith only [hu21, hpu]
  have hK : momentK = 2 ^ 76 := rfl
  have hCn' : (C : ℝ) - (2 - p) * (2 * n) ≤ -(3 - 2 * p) * n := by linarith only [hCn]
  have : (3 - 2 * p) * x - (3 - 2 * p) * n = (3 - 2 * p) * D := by rw [hD]; ring
  linarith

theorem budget_step (p : ℝ) {Q V C n F : ℕ} (hF : 1 ≤ F) : Λ p Q V C n (F - 1) ≤ Λ p Q V C n F := by
  have hFc : ((F - 1 : ℕ) : ℝ) = F - 1 := by rw [Nat.cast_sub hF, Nat.cast_one]
  have : 0 ≤ momentκ * ((V : ℝ) / p - n) ^ 2 := by rw [momentκ]; positivity
  simp only [Λ, hFc]
  nlinarith

theorem Λ_zero (p : ℝ) (Q F : ℕ) : Λ p Q 0 0 0 F = 0 := by simp [Λ]

theorem final_bound {p : ℝ} {Q V C n : ℕ} (F : ℕ) (hp : p ≤ 2) (hn : n ≤ Q) :
    (V / p) * C + (1 - p) * (V / p) ^ 2 ≤ Λ p Q V C n F + momentA p Q * n := by
  have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
  have h1 : 0 ≤ (2 - p) * (Q * n - n ^ 2 : ℝ) := mul_nonneg (by linarith) (by nlinarith [n.cast_nonneg (α := ℝ)])
  have h2 : 0 ≤ momentκ * ((V : ℝ) / p - n) ^ 2 * F := by rw [momentκ]; positivity
  simp only [Λ]
  linarith

end XmssSecurity.Partner
end

end

-- XmssSecurity/Scan/MomentLift.lean
section

@[expose] public section

/-!
# The quadratic potential in `ℝ≥0∞`

`F3` is `Λ + A n` with the remaining budget `Q - k`, and `⊤` once the count passes the budget. It is a
supermartingale of an encoding step up to `A`, and bounds `V (p n + (1 - p) V)` by `p² F3`.
-/

open ENNReal

namespace XmssSecurity.Partner

noncomputable def F3 (p : ℝ) (Q n v k : ℕ) : ℝ≥0∞ :=
  if n ≤ Q then ENNReal.ofReal (Λ p Q v n n (Q - k) + momentA p Q * n) else ⊤

variable {p : ℝ} {Q : ℕ}

theorem F3_zero (p : ℝ) (Q : ℕ) : F3 p Q 0 0 0 = 0 := by
  simp [F3, Λ_zero]

theorem Λ_add_nonneg (hp0 : 0 < p) (hp1 : p ≤ 1) {n v : ℕ} (k : ℕ) (hn : n ≤ Q) :
    0 ≤ Λ p Q v n n (Q - k) + momentA p Q * n := by
  have h := final_bound (V := v) (C := n) (Q - k) (by linarith) hn
  have : 0 ≤ (v / p : ℝ) * n + (1 - p) * (v / p) ^ 2 := by
    have : (0 : ℝ) ≤ 1 - p := by linarith
    positivity
  linarith

theorem F3_budget {n v k : ℕ} (hk : k < Q) : F3 p Q n v (k + 1) ≤ F3 p Q n v k := by
  unfold F3
  split_ifs
  · refine ENNReal.ofReal_le_ofReal ?_
    have h := budget_step p (V := v) (C := n) (n := n) (Q := Q) (F := Q - k) (by omega)
    rw [show Q - k - 1 = Q - (k + 1) by omega] at h
    linarith
  · exact le_rfl

theorem F3_encoding (hp : 1 / 2 ^ 21 ≤ p) (hp' : p ≤ 1 / 2 ^ 20) (hQ : Q ≤ 2 ^ 127) {n v k : ℕ}
    (hn : n ≤ k) (hk : k < Q) :
    ENNReal.ofReal p * F3 p Q (n + 1) (v + 1) (k + 1) + ENNReal.ofReal (1 - p) * F3 p Q (n + 1) v (k + 1) ≤
      F3 p Q n v k + ENNReal.ofReal (momentA p Q) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hp1 : p ≤ 1 := hp'.trans (by norm_num)
  have hn1 : n + 1 ≤ Q := by omega
  have hnQ : n ≤ Q := by omega
  have hA : 0 ≤ momentA p Q := by unfold momentA momentK; have : (0 : ℝ) ≤ 2 - p := by linarith
                                  positivity
  unfold F3
  rw [ite_eq_left hn1, ite_eq_left hn1, ite_eq_left hnQ, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg hp0.le (Λ_add_nonneg hp0 hp1 _ hn1))
      (mul_nonneg (by linarith) (Λ_add_nonneg hp0 hp1 _ hn1)),
    ← ENNReal.ofReal_add (Λ_add_nonneg hp0 hp1 _ hnQ) hA]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := encoding_step (V := v) (C := n) (n := n) (F := Q - k) hp hp' hQ le_rfl (by omega) (by omega)
  rw [show Q - k - 1 = Q - (k + 1) by omega] at h
  push_cast
  nlinarith

/-- **The pointwise bound.** -/
theorem ofReal_le_F3 (hp0 : 0 < p) (hp1 : p ≤ 1) (n v k : ℕ) :
    ENNReal.ofReal (p * v * n + (1 - p) * v ^ 2) ≤ ENNReal.ofReal (p ^ 2) * F3 p Q n v k := by
  unfold F3
  split_ifs with hn
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := final_bound (V := v) (C := n) (Q - k) (by linarith) hn
    have hid : p * v * n + (1 - p) * v ^ 2 = p ^ 2 * ((v / p : ℝ) * n + (1 - p) * (v / p) ^ 2) := by
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top

end XmssSecurity.Partner
end

end

-- XmssSecurity/Scan/Reach.lean
section

@[expose] public section

/-!
# Reaching positions under one more query

* `reach_update_self`: the reach to `x` ignores the status of `x`.
* `reach_probe`: a query at a fresh position is a martingale for the reach to any position.
* `hitReach`: the probability that the walk stops at a cached hit. It equals the walk paying one at
  a hit (`hitReach_eq_walk`), so it is at most one and a new hit does not lower it.
* `mass_hit_le`: the starts weigh at most `card (cached) + card (hits) · (1 − p)/p` on the hits.
-/

open ENNReal

namespace XmssSecurity.LoopWalk

variable {α : Type} {σ : Equiv.Perm α} {p : ℝ≥0∞} [DecidableEq α]

/-- The reach to `x` does not depend on the status of `x`. -/
theorem reach_update_self (st : α → St) (x : α) (s : St) :
    ∀ (A : ℕ) (r : α), reach σ p (Function.update st x s) x A r = reach σ p st x A r
  | 0, _ => rfl
  | A + 1, r => by
      by_cases hr : r = x
      · rw [hr, reach_self, reach_self]
      · have hst : Function.update st x s r = st r := Function.update_of_ne hr _ _
        have ih := reach_update_self st x s A (σ r)
        cases h : st r with
        | hit => rw [reach_succ_hit A hr (hst.trans h), reach_succ_hit A hr h]
        | miss => rw [reach_succ_miss A hr (hst.trans h), reach_succ_miss A hr h, ih]
        | fresh => rw [reach_succ_fresh A hr (hst.trans h), reach_succ_fresh A hr h, ih]

/-- A position that the walk does not visit does not matter to the reach. -/
theorem reach_update_of_not_visit (st : α → St) (y x : α) (s : St) :
    ∀ (A : ℕ) (r : α), (∀ i, i < A → (σ ^ i) r ≠ x) →
      reach σ p (Function.update st x s) y A r = reach σ p st y A r
  | 0, _, _ => rfl
  | A + 1, r, h => by
      have hrx : r ≠ x := by simpa using h 0 (Nat.succ_pos A)
      have hnext : ∀ i, i < A → (σ ^ i) (σ r) ≠ x := fun i hi => by
        have := h (i + 1) (Nat.succ_lt_succ hi)
        rwa [pow_succ, Equiv.Perm.mul_apply] at this
      have hst : Function.update st x s r = st r := Function.update_of_ne hrx _ _
      have ih := reach_update_of_not_visit st y x s A (σ r) hnext
      by_cases hr : r = y
      · rw [hr, reach_self, reach_self]
      · cases h' : st r with
        | hit => rw [reach_succ_hit A hr (hst.trans h'), reach_succ_hit A hr h']
        | miss => rw [reach_succ_miss A hr (hst.trans h'), reach_succ_miss A hr h', ih]
        | fresh => rw [reach_succ_fresh A hr (hst.trans h'), reach_succ_fresh A hr h', ih]

/-- **One query is a martingale for the reach.** A query at the fresh position `x` (hit w.p. `p`,
miss otherwise) leaves the mean reach to any position unchanged. -/
theorem reach_probe (hp : p ≤ 1) (st : α → St) {x : α} (hx : st x = .fresh) (y : α) :
    ∀ (A : ℕ), (∀ j, 0 < j → j < A → (σ ^ j) x ≠ x) → ∀ r : α,
      p * reach σ p (Function.update st x .hit) y A r + (1 - p) * reach σ p (Function.update st x .miss) y A r =
        reach σ p st y A r
  | 0, _, r => by simp [reach]
  | A + 1, hA, r => by
      by_cases hry : r = y
      · rw [hry, reach_self, reach_self, reach_self, mul_one, mul_one, add_tsub_cancel_of_le hp]
      · by_cases hrx : r = x
        · rw [hrx] at hry ⊢
          have hmiss : reach σ p (Function.update st x .miss) y A (σ x) = reach σ p st y A (σ x) :=
            reach_update_of_not_visit st y x .miss A (σ x) (fun i hi => by
              have := hA (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)
              rwa [pow_succ, Equiv.Perm.mul_apply] at this)
          rw [reach_succ_hit A hry (Function.update_self ..), reach_succ_miss A hry (Function.update_self ..),
            reach_succ_fresh A hry hx, hmiss, mul_zero, zero_add]
        · have hsth : Function.update st x St.hit r = st r := Function.update_of_ne hrx _ _
          have hstm : Function.update st x St.miss r = st r := Function.update_of_ne hrx _ _
          have ih := reach_probe hp st hx y A (fun j h0 hj => hA j h0 (Nat.lt_succ_of_lt hj)) (σ r)
          cases h : st r with
          | hit =>
              rw [reach_succ_hit A hry (hsth.trans h), reach_succ_hit A hry (hstm.trans h),
                reach_succ_hit A hry h, mul_zero, mul_zero, add_zero]
          | miss =>
              rw [reach_succ_miss A hry (hsth.trans h), reach_succ_miss A hry (hstm.trans h),
                reach_succ_miss A hry h, ih]
          | fresh =>
              rw [reach_succ_fresh A hry (hsth.trans h), reach_succ_fresh A hry (hstm.trans h),
                reach_succ_fresh A hry h, ← ih]
              ring

variable [Fintype α]

variable (σ p) in
/-- Probability that the walk from `r` stops at a cached hit. -/
noncomputable def hitReach (st : α → St) (A : ℕ) (r : α) : ℝ≥0∞ :=
  ∑ z, if st z = .hit then reach σ p st z A r else 0

/-- The hits reached are the walk that pays one at a hit. -/
theorem hitReach_eq_walk (st : α → St) :
    ∀ (A : ℕ) (r : α), hitReach σ p st A r = walk σ p st (fun _ => 1) 0 0 A r
  | 0, r => by simp [hitReach, reach, walk_zero]
  | A + 1, r => by
      cases h : st r with
      | hit =>
          rw [walk_succ_hit _ _ _ _ h, hitReach, Finset.sum_eq_single r]
          · rw [ite_eq_left h, reach_self]
          · intro z _ hz
            split_ifs
            · exact reach_succ_hit A (Ne.symm hz) h
            · rfl
          · simp
      | miss =>
          rw [walk_succ_miss _ _ _ _ h, ← hitReach_eq_walk st A (σ r), hitReach, hitReach]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with hz
          · exact reach_succ_miss A (fun hrz => by rw [hrz, hz] at h; cases h) h
          · rfl
      | fresh =>
          rw [walk_succ_fresh _ _ _ _ h, mul_zero, zero_add, ← hitReach_eq_walk st A (σ r), hitReach, hitReach,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with hz
          · exact reach_succ_fresh A (fun hrz => by rw [hrz, hz] at h; cases h) h
          · rw [mul_zero]

/-- The walk stops at a cached hit with probability at most one. -/
theorem hitReach_le_one (hp : p ≤ 1) (st : α → St) (A : ℕ) (r : α) : hitReach σ p st A r ≤ 1 := by
  rw [hitReach_eq_walk]
  exact walk_le hp st (fun _ => le_rfl) zero_le_one zero_le_one A r

omit [Fintype α] in
/-- A new hit, paying the most, does not lower the walk that pays one at a hit. -/
theorem walk_one_le_update (hp : p ≤ 1) (st : α → St) (x : α) :
    ∀ (A : ℕ) (r : α),
      walk σ p st (fun _ => 1) 0 0 A r ≤ walk σ p (Function.update st x .hit) (fun _ => 1) 0 0 A r
  | 0, _ => le_rfl
  | A + 1, r => by
      by_cases hr : r = x
      · rw [hr, walk_succ_hit _ _ _ _ (Function.update_self ..)]
        exact walk_le hp st (fun _ => le_rfl) zero_le_one zero_le_one _ x
      · have hst : Function.update st x St.hit r = st r := Function.update_of_ne hr _ _
        have ih := walk_one_le_update hp st x A (σ r)
        cases h : st r with
        | hit => rw [walk_succ_hit _ _ _ _ h, walk_succ_hit _ _ _ _ (hst.trans h)]
        | miss => rw [walk_succ_miss _ _ _ _ h, walk_succ_miss _ _ _ _ (hst.trans h)]; exact ih
        | fresh =>
            rw [walk_succ_fresh _ _ _ _ h, walk_succ_fresh _ _ _ _ (hst.trans h)]
            gcongr

/-- **Landing never lowers the hit mass.** -/
theorem hitReach_le_update (hp : p ≤ 1) (st : α → St) (x : α) (A : ℕ) (r : α) :
    hitReach σ p st A r ≤ hitReach σ p (Function.update st x .hit) A r := by
  rw [hitReach_eq_walk, hitReach_eq_walk]
  exact walk_one_le_update hp st x A r

/-- **The mass on the hits.** The starts reach the cached hits with total weight at most the number
of cached positions plus `(1 − p)/p` per cached hit. -/
theorem mass_hit_le (hp : p ≤ 1) (st : α → St) (A : ℕ) (hA : ∀ x j, 0 < j → j < A → (σ ^ j) x ≠ x) :
    p * ∑ z, (if st z = .hit then ∑ r, reach σ p st z A r else 0) ≤
      p * (Finset.univ.filter fun r => st r ≠ .fresh).card +
        (Finset.univ.filter fun z => st z = .hit).card * (1 - p) := by
  have hswap : ∑ z, (if st z = .hit then ∑ r, reach σ p st z A r else 0) = ∑ r, hitReach σ p st A r := by
    simp only [hitReach]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  have hsplit : ∀ r, hitReach σ p st A r ≤
      (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) + (if st r ≠ .fresh then 1 else 0) := by
    intro r
    by_cases hr : st r = .fresh
    · rw [ite_eq_left hr, ite_eq_right (not_not.2 hr), add_zero, hitReach_eq_walk]
    · rw [ite_eq_right hr, ite_eq_left hr, zero_add]
      exact hitReach_le_one hp st A r
  have hcard : ∑ r, (if st r ≠ .fresh then (1 : ℝ≥0∞) else 0) = (Finset.univ.filter fun r => st r ≠ .fresh).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  calc p * ∑ r, hitReach σ p st A r
      ≤ p * ∑ r, ((if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) +
          (if st r ≠ .fresh then 1 else 0)) := by
        gcongr with r _
        exact hsplit r
    _ = p * (Finset.univ.filter fun r => st r ≠ .fresh).card +
          p * ∑ r, (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) := by
        rw [Finset.sum_add_distrib, hcard]; ring
    _ ≤ _ := add_le_add le_rfl (sum_fresh_hit_le hp st A hA)

end XmssSecurity.LoopWalk
end

end

-- XmssSecurity/Scheme.lean
section

@[expose] public section

/-!
# The leanXMSS model

The scheme of `LeanXmss/Scheme.lean` (`doc/lean_xmss`) with precomputed keys: two layers of XMSS of
height 16. The bottom layer is a forest of `2^16` trees over the `2^32` bottom one-time keys, its node
indices global; top key `b` signs the root of bottom tree `b` once, at key generation. Every hash
input is byte for byte the one of `LeanXmss`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-! ## The instance: parameters, types, and hash-input layout -/

def digestBits : Nat := 128
def hashOutputBits : Nat := 256
def messageBits : Nat := 256
def publicParameterBits : Nat := 128
def randomnessBits : Nat := 128
/-- Encoding attempts per signature, `A_max`. -/
def signingAttemptLimit : Nat := 2 ^ 32
/-- The height `h` of each layer's trees. -/
def treeHeight : Nat := 16
/-- Leaf indices `idx < 2^32`, the bottom one-time keys. -/
def lifetime : Nat := 2 ^ (2 * treeHeight)
/-- The top one-time keys, one per bottom tree. -/
def topLifetime : Nat := 2 ^ treeHeight
/-- Bit 23 of `hi`, set on the top layer. -/
def topFlag : Nat := 2 ^ 23
def winternitzBits : Nat := 2
def chainLength : Nat := 2 ^ winternitzBits
def numChains : Nat := 58
def targetSum : Nat := 106

abbrev MasterSeed := BitVec 256

abbrev Digest := BitVec digestBits
abbrev HashOutput := BitVec hashOutputBits
abbrev Message := BitVec messageBits
abbrev PublicParameter := BitVec publicParameterBits
abbrev Randomness := BitVec randomnessBits
/-- `idx < 2^32`, a bottom one-time key. -/
abbrev LeafIndex := Fin lifetime
/-- `b < 2^16`, a top one-time key and the bottom tree it signs. -/
abbrev TopIndex := Fin topLifetime
abbrev ChainIndex := Fin numChains
abbrev Digit := Fin chainLength
/-- A chain step; the tweak carries the step, and the chain index follows the value. -/
abbrev ChainStep := Fin (chainLength - 1)
/-- A level of the stored tree, `0` the leaves and `h` the root. -/
abbrev MerkleHeight := Fin (treeHeight + 1)
/-- A level of the authentication path, below the root; the tweak carries `level + 1`. -/
abbrev MerkleLevel := Fin treeHeight
/-- A bottom node within a level, numbered globally across the forest. Level `ℓ` only uses the values
below `2^(2h - ℓ)`. -/
abbrev MerkleNode := Fin lifetime
/-- A top node within a level. Level `ℓ` only uses the values below `2^(h - ℓ)`. -/
abbrev TopNode := Fin topLifetime
/-- A pair of chains `(2t, 2t + 1)`, `t < 29`: one seed derivation. -/
abbrev ChainPair := Fin (numChains / 2)
abbrev Encoding := ChainIndex → Digit
abbrev HashInput := List UInt8

/-- Keep the first 128 output bits, the low bits of the little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- The second 16 bytes of a hash output. Only the seed derivations of chain starts use them. -/
def upperHash (output : HashOutput) : Digest :=
  output.extractLsb' digestBits digestBits

/-- The half of a derivation that starts chain `n`: the first for even `n`, the second for odd `n`. -/
def hashHalf (n : Nat) (output : HashOutput) : Digest :=
  if n % 2 = 0 then truncateHash output else upperHash output

/-- The pair of chains a chain belongs to. -/
def chainPair (chain : ChainIndex) : ChainPair :=
  ⟨chain.val / 2, by have h : chain.val < 58 := chain.isLt; show chain.val / 2 < 29; omega⟩

/-- The top key of a leaf index, `idx / 2^16`. -/
def topKeyOf (leafIndex : LeafIndex) : TopIndex :=
  ⟨leafIndex.val / 2 ^ treeHeight, by
    have h := leafIndex.isLt
    simp only [lifetime, topLifetime, treeHeight] at h ⊢
    omega⟩

/-- `pk = (root, P)`. -/
structure PublicKey where
  root : Digest
  parameter : PublicParameter

/-- One layer's signature: the randomizer, the `v` chain values and the authentication path. -/
structure LayerSignature where
  randomness : Randomness
  chainValue : ChainIndex → Digest
  authPath : Fin treeHeight → Digest
deriving DecidableEq

/-- Cached chain starts, chain values and Merkle nodes of both layers, the top signature of every
bottom tree (its randomizer and codeword, `none` if its grinding failed), and the public parameter. -/
structure SecretKey where
  parameter : PublicParameter
  chainStart : LeafIndex → ChainIndex → Digest
  chainValue : LeafIndex → ChainIndex → Digit → Digest
  treeValue : MerkleHeight → MerkleNode → Digest
  topChainStart : TopIndex → ChainIndex → Digest
  topChainValue : TopIndex → ChainIndex → Digit → Digest
  topTreeValue : MerkleHeight → TopNode → Digest
  topSigned : TopIndex → Option (Randomness × Encoding)

/-- The bottom layer's randomizer, chain values and path, then the top layer's signature. The leaf
index travels with the request and the forgery. -/
structure Signature where
  randomness : Randomness
  chainValue : ChainIndex → Digest
  authPath : Fin treeHeight → Digest
  top : LayerSignature
deriving DecidableEq

/-- Serialize a bit vector into a fixed number of bytes, least significant byte first. -/
def bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- The address of a hash call: its type `tag < 32`, a chain step `step < 8`, and two fields
`hi < 2^24` and `lo < 2^32`. -/
structure TweakFields where
  tag : BitVec 5
  step : BitVec 3
  hi : BitVec 24
  lo : BitVec 32

/-- The 16 address bytes `lo || hi || (tag + 32 * step) || 0^8`: `lo` on 4 bytes, `hi` on 3 bytes,
each least significant byte first, then the type byte, then 8 zero bytes. -/
def fieldBytes (fields : TweakFields) : List UInt8 :=
  bytesLE 4 fields.lo ++ bytesLE 3 fields.hi ++ bytesLE 1 (fields.step ++ fields.tag) ++ bytesLE 8 0

/-- Convert the four integer fields to their fixed widths. -/
def tweakFields (tag step hi lo : Nat) : TweakFields :=
  ⟨BitVec.ofNat 5 tag, BitVec.ofNat 3 step, BitVec.ofNat 24 hi, BitVec.ofNat 32 lo⟩

/-- The verification hash domains of both layers: `TWEAK_CHAIN = 1`, `TWEAK_LEAF = 2`,
`TWEAK_NODE = 3`, `TWEAK_MSG = 12`, the top layer's `hi` carrying `topFlag`. -/
inductive HashDomain where
  | chain (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
  | leaf (leafIndex : LeafIndex)
  | merkle (level : MerkleLevel) (node : MerkleNode)
  | encoding (leafIndex : LeafIndex)
  | topChain (key : TopIndex) (chain : ChainIndex) (step : ChainStep)
  | topLeaf (key : TopIndex)
  | topMerkle (level : MerkleLevel) (node : TopNode)
  | topEncoding (key : TopIndex)
deriving DecidableEq

/-- Serialize a typed hash domain into the fields of a tweak. -/
def hashDomainFields : HashDomain → TweakFields
  | .chain leafIndex _ step => tweakFields 1 step 0 leafIndex
  | .leaf leafIndex => tweakFields 2 0 0 leafIndex
  | .merkle level node => tweakFields 3 0 (level.val + 1) node
  | .encoding leafIndex => tweakFields 12 0 0 leafIndex
  | .topChain key _ step => tweakFields 1 step topFlag key
  | .topLeaf key => tweakFields 2 0 topFlag key
  | .topMerkle level node => tweakFields 3 0 (topFlag + level.val + 1) node
  | .topEncoding key => tweakFields 12 0 topFlag key

/-- The exact 16 bytes supplied by the specification as a hash tweak. -/
def tweakBytes (domain : HashDomain) : List UInt8 :=
  fieldBytes (hashDomainFields domain)

/-- What a domain appends after the payload: a chain step's `LE_128(i)`, nothing otherwise. The chain
index is not in the address, so a key's chains share their step addresses. -/
def domainSuffix : HashDomain → HashInput
  | .chain _ chain _ => bytesLE 16 (BitVec.ofNat 128 chain.val)
  | .topChain _ chain _ => bytesLE 16 (BitVec.ofNat 128 chain.val)
  | _ => []

/-- The random-oracle input of every tweakable hash call: `P || A || payload`, where a chain step's
payload is its value followed by `domainSuffix`. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (message : HashInput) : HashInput :=
  bytesLE 16 parameter ++ tweakBytes domain ++ message ++ domainSuffix domain

/-! ### The target-sum code

`v = 58` digits of `w = 2` bits, the low `2v = 116` bits of the digest; the code is the words of digit sum `T = 106` whose top `12` bits, the last `6` base-4 digits, are zero. -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding) : Nat := ∑ i, (x i).val

/-- Membership in the code `C`: digit sum `T`. -/
def Valid (x : Encoding) : Prop := sum x = targetSum

instance : DecidablePred Valid :=
  fun x => inferInstanceAs (Decidable (sum x = targetSum))

/-- The bits above the `v` digits: `128 - 2v = 12`, which a codeword holds at zero. -/
def zeroBits : Nat := digestBits - winternitzBits * numChains

/-- Offset of a two-bit digit. -/
def digitOffset (i : ChainIndex) : Nat := winternitzBits * i.val

/-- `x_i`, the two bits of the digest at the digit's offset. -/
def digestEncoding (digest : Digest) : Encoding :=
  fun i => (digest.extractLsb' (digitOffset i) winternitzBits).toFin

/-- The top `128 - 2v` bits of a digest. -/
def digestTop (digest : Digest) : BitVec zeroBits :=
  digest.extractLsb' (winternitzBits * numChains) zeroBits

/-- A digest is a codeword when its last `64 - v` base-4 digits, its top 12 bits, are zero and its
first `v` digits sum to `T`. -/
def decodeDigest (digest : Digest) : Option Encoding :=
  if digestTop digest = 0 ∧ Valid (digestEncoding digest)
  then some (digestEncoding digest) else none

end TargetSum

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and signing. Hashing routines work in any monad with access to `HashSpec`. The experiment samples the master seed and charges every hash call, including repeated calls. Out-of-range branches only make the definitions total; honest algorithms never reach them. -/

/-- A hash query takes an arbitrary byte string and returns 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- Private uniform sampling and the shared hash oracle. Only hash calls count toward the query budget. -/
abbrev OracleWorld := unifSpec + HashSpec

/-- Enter a query log into a cache, in order. -/
def extendHashCacheWithLog (initialCache : QueryCache HashSpec) :
    QueryLog HashSpec → QueryCache HashSpec
  | [] => initialCache
  | ⟨input, output⟩ :: tail =>
      extendHashCacheWithLog (initialCache.cacheQuery input output) tail

/-- The cache a query log records. -/
def hashCacheOfLog (log : QueryLog HashSpec) : QueryCache HashSpec :=
  extendHashCacheWithLog ∅ log

namespace Concrete

/-- `m || rho`: with `P || A`, 80 bytes, one block of the leanVM hash, so a trial is one Keccak-f
permutation. -/
def encodingPayload (message : Message) (randomness : Randomness) : HashInput :=
  bytesLE 32 message ++ bytesLE 16 randomness

/-- `pk_0 || ... || pk_{v-1}`. -/
def leafPayload (endpoints : ChainIndex → Digest) : HashInput :=
  (List.ofFn endpoints).flatMap (bytesLE 16)

/-- `r_b || rho`: the top layer signs a 16-byte bottom root. -/
def topEncodingPayload (root : Digest) (randomness : Randomness) : HashInput :=
  bytesLE 16 root ++ bytesLE 16 randomness

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest) : HashInput :=
  bytesLE 16 left ++ bytesLE 16 right

/-- Run the `n` computations in index order and collect their results. -/
def sequenceFin {α : Type _} {m : Type → Type} [Monad m] {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return Fin.cases head tail

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One query to the random oracle `H`. -/
def oracleHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, tw, M) = Truncate_n(H(tw || P || M))`. -/
def tweakableHash
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) : m Digest := do
  let output ← oracleHash (tweakableHashInput parameter domain payload)
  return truncateHash output

/-- The digest `D` of `IncEnc(P, m, rho, idx)`. -/
def encodingHash (parameter : PublicParameter) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : m Digest :=
  tweakableHash parameter (.encoding leafIndex) (encodingPayload message randomness)

/-- One chain step, under `tweak_chain(idx, i, step + 1)`. -/
def chainHash (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) : m Digest :=
  tweakableHash parameter (.chain leafIndex chain step) (bytesLE 16 value)

/-- `X_{0,idx}`, the hash of the `v` public values. -/
def leafHash (parameter : PublicParameter) (leafIndex : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.leaf leafIndex) (leafPayload endpoints)

/-- `X_{level+1,node}` from its two children. -/
def nodeHash (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) : m Digest :=
  tweakableHash parameter (.merkle level node) (nodePayload left right)

/-- The top layer's message digest of a bottom root. -/
def topEncodingHash (parameter : PublicParameter) (key : TopIndex)
    (root : Digest) (randomness : Randomness) : m Digest :=
  tweakableHash parameter (.topEncoding key) (topEncodingPayload root randomness)

def topChainHash (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) : m Digest :=
  tweakableHash parameter (.topChain key chain step) (bytesLE 16 value)

def topLeafHash (parameter : PublicParameter) (key : TopIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.topLeaf key) (leafPayload endpoints)

def topNodeHash (parameter : PublicParameter) (level : MerkleLevel) (node : TopNode)
    (left right : Digest) : m Digest :=
  tweakableHash parameter (.topMerkle level node) (nodePayload left right)

/-! ### Verification -/

/-- `A_level`, or `0` above the tree. -/
def signaturePath (signature : Signature) (level : Nat) : Digest :=
  if hlevel : level < treeHeight then signature.authPath ⟨level, hlevel⟩ else 0

/-- `Chain_{i,idx}(P, start, steps, value)`: the step onto position `start + steps + 1` carries step `start + steps` in its address and `i` after its value. -/
def chainWalk (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | position, steps + 1, value => do
      let previous ← chainWalk parameter leafIndex chain position steps value
      if hposition : position + steps < chainLength - 1 then
        chainHash parameter leafIndex chain ⟨position + steps, hposition⟩ previous
      else
        pure 0

/-- The verifier's half of a chain: walk the remaining `2^w - 1 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) : m Digest :=
  chainWalk parameter leafIndex chain digit.val (chainLength - 1 - digit.val) value

/-- `pk'_{idx,i}` for every chain. -/
def recoverEndpoints (parameter : PublicParameter) (leafIndex : LeafIndex)
    (encoding : Encoding) (signature : Signature) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    recoverChain parameter leafIndex chain (encoding chain) (signature.chainValue chain)

/-- The index of the Merkle node on the path of `leafIndex` one level above `level`. -/
def nodeIndex (leafIndex : LeafIndex) (level : Nat) : MerkleNode :=
  ⟨leafIndex.val / 2 ^ (level + 1), by
    have hle := Nat.div_le_self leafIndex.val (2 ^ (level + 1))
    exact hle.trans_lt leafIndex.isLt⟩

/-- `Z_{level+1}` from `Z_level` and `A_level`, in the order bit `level` of the leaf index dictates. -/
def authenticationNodeHash (parameter : PublicParameter) (leafIndex : LeafIndex)
    (level : Nat) (current sibling : Digest) : m Digest :=
  if hlevel : level < treeHeight then
    if leafIndex.val.testBit level then
      nodeHash parameter ⟨level, hlevel⟩ (nodeIndex leafIndex level) sibling current
    else
      nodeHash parameter ⟨level, hlevel⟩ (nodeIndex leafIndex level) current sibling
  else
    pure 0

/-- `Z_levels`, folded up from the leaf `Z_0`. -/
def authenticationRoot (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) : Nat → Digest → m Digest
  | 0, leaf => pure leaf
  | levels + 1, leaf => do
      let current ← authenticationRoot parameter leafIndex signature levels leaf
      authenticationNodeHash parameter leafIndex levels current (signaturePath signature levels)

/-- A top chain walk, as `chainWalk`. -/
def topChainWalk (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | position, steps + 1, value => do
      let previous ← topChainWalk parameter key chain position steps value
      if hposition : position + steps < chainLength - 1 then
        topChainHash parameter key chain ⟨position + steps, hposition⟩ previous
      else
        pure 0

/-- The top node on the path of key `b` one level above `level`. -/
def topNodeIndex (key : TopIndex) (level : Nat) : TopNode :=
  ⟨key.val / 2 ^ (level + 1), by
    have hle := Nat.div_le_self key.val (2 ^ (level + 1))
    exact hle.trans_lt key.isLt⟩

/-- `Z_levels` of the top tree, folded up from the top leaf. -/
def topAuthenticationRoot (parameter : PublicParameter) (key : TopIndex)
    (path : Fin treeHeight → Digest) : Nat → Digest → m Digest
  | 0, leaf => pure leaf
  | levels + 1, leaf => do
      let current ← topAuthenticationRoot parameter key path levels leaf
      if hlevel : levels < treeHeight then
        let sibling := path ⟨levels, hlevel⟩
        if key.val.testBit levels then
          topNodeHash parameter ⟨levels, hlevel⟩ (topNodeIndex key levels) sibling current
        else
          topNodeHash parameter ⟨levels, hlevel⟩ (topNodeIndex key levels) current sibling
      else
        pure 0

/-- The top layer's check: its signature of bottom root `root` by key `b` reaches the public root. -/
def verifyTop (publicKey : PublicKey) (key : TopIndex) (root : Digest) (part : LayerSignature) :
    m Bool := do
  let digest ← topEncodingHash publicKey.parameter key root part.randomness
  let some encoding := TargetSum.decodeDigest digest | return false
  let endpoints ← sequenceFin fun chain =>
    topChainWalk publicKey.parameter key chain (encoding chain).val
      (chainLength - 1 - (encoding chain).val) (part.chainValue chain)
  let leaf ← topLeafHash publicKey.parameter key endpoints
  let topRoot ← topAuthenticationRoot publicKey.parameter key part.authPath treeHeight leaf
  return decide (topRoot = publicKey.root)

/-- Fold the bottom leaf to its tree's root, then check the top layer's signature of that root. -/
def verifyAfterLeaf
    (publicKey : PublicKey) (leafIndex : LeafIndex) (signature : Signature) (leaf : Digest) : m Bool := do
  let root ← authenticationRoot publicKey.parameter leafIndex signature treeHeight leaf
  verifyTop publicKey (topKeyOf leafIndex) root signature.top

/-- `Ver(pk, idx, m, sigma)`. -/
def verify (publicKey : PublicKey) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature) : m Bool := do
  let digest ← encodingHash publicKey.parameter leafIndex message signature.randomness
  let some encoding := TargetSum.decodeDigest digest | return false
  let endpoints ← recoverEndpoints publicKey.parameter leafIndex encoding signature
  let leaf ← leafHash publicKey.parameter leafIndex endpoints
  verifyAfterLeaf publicKey leafIndex signature leaf

/-! ### Precomputed chains and tree -/

/-- `pk_{idx,i} = Chain(P, 0, 2^w - 1, sk_{idx,i})` for every chain. -/
def oneTimePublicKey (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) : m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    chainWalk parameter leafIndex chain 0 (chainLength - 1) (secret leafIndex chain)

/-- `X_{0,idx}` from the secrets. -/
def leafAt (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) : m Digest := do
  let endpoints ← oneTimePublicKey parameter secret leafIndex
  leafHash parameter leafIndex endpoints

/-- A natural read as a node index. -/
def merkleNodeOfNat (value : Nat) : MerkleNode :=
  ⟨value % lifetime,
    Nat.mod_lt _ (by simp [lifetime])⟩

/-- `2j` or `2j + 1`. -/
def childNode (node : MerkleNode) (right : Bool) : MerkleNode :=
  merkleNodeOfNat (2 * node.val + if right then 1 else 0)

/-- `X_{levels,node}`, the Merkle tree over the one-time leaves. -/
def treeNode (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    Nat → MerkleNode → m Digest
  | 0, node => leafAt parameter secret node
  | levels + 1, node => do
      let left ← treeNode parameter secret levels (childNode node false)
      let right ← treeNode parameter secret levels (childNode node true)
      if hlevel : levels < treeHeight then
        nodeHash parameter ⟨levels, hlevel⟩ node left right
      else
        pure 0

/-- The root of bottom tree `b`: node `b` of level `h`. -/
def bottomRootNode (key : TopIndex) : MerkleNode :=
  ⟨key.val, key.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by simp [treeHeight]))⟩

/-- The top chain ends of key `b`. -/
def topOneTimePublicKey (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (key : TopIndex) : m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    topChainWalk parameter key chain 0 (chainLength - 1) (topSecret key chain)

/-- The top leaf of key `b`. -/
def topLeafAt (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (key : TopIndex) : m Digest := do
  let endpoints ← topOneTimePublicKey parameter topSecret key
  topLeafHash parameter key endpoints

def topNodeOfNat (value : Nat) : TopNode :=
  ⟨value % topLifetime, Nat.mod_lt _ (by simp [topLifetime])⟩

def topChildNode (node : TopNode) (right : Bool) : TopNode :=
  topNodeOfNat (2 * node.val + if right then 1 else 0)

/-- `X_{levels,node}` of the top tree. -/
def topTreeNode (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest) :
    Nat → TopNode → m Digest
  | 0, node => topLeafAt parameter topSecret node
  | levels + 1, node => do
      let left ← topTreeNode parameter topSecret levels (topChildNode node false)
      let right ← topTreeNode parameter topSecret levels (topChildNode node true)
      if hlevel : levels < treeHeight then
        topNodeHash parameter ⟨levels, hlevel⟩ node left right
      else
        pure 0

/-- The public root is node `0` of the top tree's level `h`. -/
def rootNode : TopNode :=
  ⟨0, by simp [topLifetime]⟩

/-- The top grinding of bottom root `root` by key `b` from the base `R0`: the least trial whose digest
is a codeword, with that codeword. -/
def topSignFrom (parameter : PublicParameter) (key : TopIndex) (root : Digest) (base : Randomness) :
    Nat → Nat → m (Option (Randomness × Encoding))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomness := base + BitVec.ofNat randomnessBits trial
      let digest ← topEncodingHash parameter key root randomness
      match TargetSum.decodeDigest digest with
      | some encoding => return some (randomness, encoding)
      | none => topSignFrom parameter key root base attempts (trial + 1)

/-- The honest computation of key generation: every bottom root and its top signature (from the base
`topBase b r_b`), then the top tree's root. -/
def honestKeygen (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Digest → m Randomness) :
    m (Digest × (TopIndex → Option (Randomness × Encoding))) := do
  let topSigned ← sequenceFin fun key => do
    let bottomRoot ← treeNode parameter secret treeHeight (bottomRootNode key)
    let base ← topBase key bottomRoot
    topSignFrom parameter key bottomRoot base signingAttemptLimit 0
  let root ← topTreeNode parameter topSecret treeHeight rootNode
  return (root, topSigned)

/-- Answer a hash query from a recorded query cache, and by 0 for an unrecorded input. -/
def replayHash (cache : QueryCache HashSpec) : QueryImpl HashSpec Id :=
  fun input => (cache input).getD 0

/-- Compute the stored chain values and nodes of both layers by replaying the key-generation query
log. -/
def precomputedSecretKey (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (topSecret : TopIndex → ChainIndex → Digest)
    (topSigned : TopIndex → Option (Randomness × Encoding)) (cache : QueryCache HashSpec) :
    SecretKey where
  parameter := parameter
  chainStart := secret
  chainValue := fun leafIndex chain digit =>
    evalWithAnswerFn (replayHash cache)
      (chainWalk parameter leafIndex chain 0 digit.val (secret leafIndex chain) :
        OracleComp HashSpec Digest)
  treeValue := fun height node =>
    evalWithAnswerFn (replayHash cache)
      (treeNode parameter secret height.val node : OracleComp HashSpec Digest)
  topChainStart := topSecret
  topChainValue := fun key chain digit =>
    evalWithAnswerFn (replayHash cache)
      (topChainWalk parameter key chain 0 digit.val (topSecret key chain) :
        OracleComp HashSpec Digest)
  topTreeValue := fun height node =>
    evalWithAnswerFn (replayHash cache)
      (topTreeNode parameter topSecret height.val node : OracleComp HashSpec Digest)
  topSigned := topSigned

/-! ### Signing -/

/-- `floor(idx / 2^level) xor 1`, the sibling on the path. -/
def authenticationPathNode (leafIndex : LeafIndex) (level : MerkleLevel) : MerkleNode :=
  merkleNodeOfNat (Nat.xor (leafIndex.val / 2 ^ level.val) 1)

/-- The sibling on the top path of key `b`. -/
def topPathNode (key : TopIndex) (level : MerkleLevel) : TopNode :=
  topNodeOfNat (Nat.xor (key.val / 2 ^ level.val) 1)

/-- The top layer's signature of bottom tree `b`, read from the key (zeros if its grinding failed). -/
def topPart (secretKey : SecretKey) (key : TopIndex) : LayerSignature :=
  match secretKey.topSigned key with
  | some (randomness, encoding) =>
      { randomness := randomness
        chainValue := fun chain => secretKey.topChainValue key chain (encoding chain)
        authPath := fun level => secretKey.topTreeValue level.castSucc (topPathNode key level) }
  | none => ⟨0, fun _ => 0, fun _ => 0⟩

/-- The signature once the encoding is found. -/
def precomputedSignWithEncoding (secretKey : SecretKey) (leafIndex : LeafIndex)
    (randomness : Randomness) (encoding : Encoding) : Signature :=
  { randomness := randomness
    chainValue := fun chain => secretKey.chainValue leafIndex chain (encoding chain)
    authPath := fun level => secretKey.treeValue level.castSucc (authenticationPathNode leafIndex level)
    top := topPart secretKey (topKeyOf leafIndex) }

/-- One attempt: hash once, and sign if the digest encodes. -/
def precomputedSignAttempt (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : m (Option Signature) := do
  let digest ← encodingHash secretKey.parameter leafIndex message randomness
  let some encoding := TargetSum.decodeDigest digest | return none
  return some (precomputedSignWithEncoding secretKey leafIndex randomness encoding)

/-- Signing fails at every leaf index of a bottom tree whose top grinding failed. -/
def topSignedAt (secretKey : SecretKey) (leafIndex : LeafIndex) : Bool :=
  (secretKey.topSigned (topKeyOf leafIndex)).isSome

attribute [irreducible] verifyAfterLeaf treeNode

end Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace Seeded

/-- The scheme's seed `S` and the chain and tree values and top signatures computed during key
generation. -/
structure SecretKey where
  seed : MasterSeed
  precomputed : XmssSecurity.SecretKey

/-- Try the randomizers `base + trial, base + trial + 1, ...`, stopping at the first admissible
encoding. -/
def signFrom (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) (base : Randomness) :
    Nat → Nat → m (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomness := base + BitVec.ofNat randomnessBits trial
      match ← Concrete.precomputedSignAttempt secretKey.precomputed leafIndex message randomness with
      | some signature => return some signature
      | none => signFrom secretKey leafIndex message base attempts (trial + 1)

end Seeded

end XmssSecurity
end

end

-- XmssSecurity/Statement.lean
section

@[expose] public section

/-!
# The model's signing requests and forgeries

The requests, forgeries and signing transcripts of the model's SUF-CMA game (`Proof/ConsistentQueryBound.lean`) for the scheme in `Scheme.lean`.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-! ## The security experiment -/

/-- A signing request contains a 32-bit leaf index and a 32-byte message. -/
structure SignRequest where
  leafIndex : LeafIndex
  message : Message
deriving DecidableEq

/-- A claimed forgery: a leaf index, a message, and a signature. -/
structure Forgery where
  leafIndex : LeafIndex
  message : Message
  signature : Signature

/-- The request a forgery claims to answer. -/
def Forgery.request (forgery : Forgery) : SignRequest :=
  ⟨forgery.leafIndex, forgery.message⟩

/-- The signing oracle answers a request with either a signature or `none` if the signer fails. -/
abbrev SigningSpec := SignRequest →ₒ Option Signature

namespace SigningTranscript

/-- A signing transcript is valid exactly when no leaf index occurs twice. Thus the adversary may make adaptive signing requests, but may not request two signatures at the same leaf index. -/
def Valid (log : QueryLog SigningSpec) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

instance (log : QueryLog SigningSpec) : Decidable (Valid log) :=
  inferInstanceAs (Decidable ((log.map fun entry => entry.1.leafIndex).Nodup))

/-- The signer returned the claimed forgery exactly when the transcript contains the same leaf index, message, and signature. A different signature for a signed message is therefore a valid strong forgery. -/
def Contains (log : QueryLog SigningSpec) (forgery : Forgery) : Prop :=
  ∃ entry ∈ log, entry.1 = forgery.request ∧ entry.2 = some forgery.signature

instance (log : QueryLog SigningSpec) (forgery : Forgery) : Decidable (Contains log forgery) :=
  inferInstanceAs
    (Decidable (∃ entry ∈ log, entry.1 = forgery.request ∧ entry.2 = some forgery.signature))

end SigningTranscript

end XmssSecurity
end

end

-- XmssSecurity/Proof/AdaptiveLeafIndexCollision.lean
section

@[expose] public section

/-!
# The encoding monitor and its collision pairs

`EncodingMonitor` replays a list of observed actions, each a query or a signature at a leaf index
with its hash output. Its `State` keeps the digests (`truncateHash` of the output) queried at each
unsigned leaf index and the digest a signature installs; `runObserved` hits when a query's digest is
the signed one at its leaf index, or a signature's digest was queried before at its leaf index. With
distinct signed leaf indices, a hit from `State.empty` is exactly a `HasCollisionPair`, a query and
a signature at one leaf index with equal digests in either order
(`runObserved_empty_eq_true_of_collisionPair`, `collisionPair_of_runObserved_empty_eq_true`), so a
hit persists in every list containing the actions as a sublist, its signed leaf indices still
distinct (`runObserved_empty_eq_true_mono_sublist`).
-/

open OracleComp ENNReal
open scoped BigOperators

namespace XmssSecurity.EncodingMonitor

structure State where
  pending : LeafIndex → Finset Digest
  signed : LeafIndex → Option Digest

def State.pendingCount (state : State) : Nat :=
  ∑ leafIndex, (state.pending leafIndex).card

def State.addPending (state : State) (leafIndex : LeafIndex) (digest : Digest) : State :=
  { state with pending := Function.update state.pending leafIndex (insert digest (state.pending leafIndex)) }

def State.install (state : State) (leafIndex : LeafIndex) (digest : Digest) : State :=
  { pending := Function.update state.pending leafIndex ∅
    signed := Function.update state.signed leafIndex (some digest) }

theorem State.pendingCount_addPending_le (state : State) (leafIndex : LeafIndex)
    (digest : Digest) :
    (state.addPending leafIndex digest).pendingCount ≤ state.pendingCount + 1 := by
  classical
  unfold pendingCount addPending
  change (∑ candidate,
      (Function.update state.pending leafIndex
        (insert digest (state.pending leafIndex)) candidate).card) ≤ _
  have hupdate :
      (fun candidate =>
        (Function.update state.pending leafIndex
          (insert digest (state.pending leafIndex)) candidate).card) =
        Function.update (fun candidate => (state.pending candidate).card) leafIndex
          (insert digest (state.pending leafIndex)).card := by
    funext candidate
    by_cases heq : candidate = leafIndex <;> simp [heq]
  rw [hupdate]
  rw [Finset.sum_update_of_mem (Finset.mem_univ leafIndex)]
  have hsum := Finset.sum_erase_add Finset.univ
    (fun candidate => (state.pending candidate).card) (Finset.mem_univ leafIndex)
  calc
    (insert digest (state.pending leafIndex)).card +
        ∑ candidate ∈ Finset.univ \ {leafIndex}, (state.pending candidate).card ≤
      ((state.pending leafIndex).card + 1) +
        ∑ candidate ∈ Finset.univ \ {leafIndex}, (state.pending candidate).card := by
          gcongr
          exact Finset.card_insert_le digest (state.pending leafIndex)
    _ = (∑ candidate ∈ Finset.univ \ {leafIndex},
          (state.pending candidate).card) + (state.pending leafIndex).card + 1 := by
      omega
    _ = (∑ candidate, (state.pending candidate).card) + 1 := by
      rw [Finset.sdiff_singleton_eq_erase, hsum]

theorem State.pendingCount_install_add (state : State) (leafIndex : LeafIndex)
    (digest : Digest) :
    (state.install leafIndex digest).pendingCount + (state.pending leafIndex).card =
      state.pendingCount := by
  classical
  unfold pendingCount install
  change (∑ candidate,
      (Function.update state.pending leafIndex ∅ candidate).card) +
        (state.pending leafIndex).card = _
  have hupdate :
      (fun candidate =>
        (Function.update state.pending leafIndex ∅ candidate).card) =
        Function.update (fun candidate => (state.pending candidate).card) leafIndex 0 := by
    funext candidate
    by_cases heq : candidate = leafIndex <;> simp [heq]
  rw [hupdate]
  rw [Finset.sum_update_of_mem (Finset.mem_univ leafIndex)]
  rw [zero_add, Finset.sdiff_singleton_eq_erase]
  exact Finset.sum_erase_add Finset.univ
    (fun candidate => (state.pending candidate).card) (Finset.mem_univ leafIndex)

theorem State.pendingCount_install_eq (state : State) (leafIndex : LeafIndex)
    (left right : Digest) :
    (state.install leafIndex left).pendingCount =
      (state.install leafIndex right).pendingCount := by
  rfl

def State.empty : State :=
  { pending := fun _ => ∅
    signed := fun _ => none }

@[simp]
theorem State.pendingCount_empty : State.empty.pendingCount = 0 := by
  unfold empty pendingCount
  simp

attribute [irreducible] State.pendingCount

inductive ObservedAction where
  | query (leafIndex : LeafIndex) (output : HashOutput)
  | sign (leafIndex : LeafIndex) (output : HashOutput)

def observedSignLeafIndices : List ObservedAction → List LeafIndex
  | [] => []
  | .query _ _ :: actions => observedSignLeafIndices actions
  | .sign leafIndex _ :: actions => leafIndex :: observedSignLeafIndices actions

@[simp]
theorem observedSignLeafIndices_append (left right : List ObservedAction) :
    observedSignLeafIndices (left ++ right) =
      observedSignLeafIndices left ++ observedSignLeafIndices right := by
  induction left with
  | nil => rfl
  | cons action left ih =>
      cases action <;> simp [observedSignLeafIndices, ih]

def State.applyObserved (state : State) : ObservedAction → Option (State × Bool)
  | .query leafIndex output =>
      let digest := truncateHash output
      match state.signed leafIndex with
      | some target => some (state, digest = target)
      | none => some (state.addPending leafIndex digest, false)
  | .sign leafIndex output =>
      match state.signed leafIndex with
      | some _ => none
      | none =>
          let digest := truncateHash output
          some (state.install leafIndex digest, digest ∈ state.pending leafIndex)

def runObserved : State → List ObservedAction → Bool
  | _state, [] => false
  | state, action :: actions =>
      match state.applyObserved action with
      | none => false
      | some (nextState, hit) => hit || runObserved nextState actions

@[simp]
theorem runObserved_cons (state : State) (action : ObservedAction)
    (actions : List ObservedAction) :
    runObserved state (action :: actions) =
      match state.applyObserved action with
      | none => false
      | some (nextState, hit) => hit || runObserved nextState actions := rfl

structure ReplayResult where
  state : State
  hit : Bool
  valid : Bool

def State.applyObservedTotal (state : State) : ObservedAction → ReplayResult
  | .query leafIndex output =>
      let digest := truncateHash output
      match state.signed leafIndex with
      | some target => ⟨state, digest = target, true⟩
      | none => ⟨state.addPending leafIndex digest, false, true⟩
  | .sign leafIndex output =>
      match state.signed leafIndex with
      | some _ => ⟨state, false, false⟩
      | none =>
          let digest := truncateHash output
          ⟨state.install leafIndex digest, digest ∈ state.pending leafIndex, true⟩

def replayObserved : State → List ObservedAction → ReplayResult
  | state, [] => ⟨state, false, true⟩
  | state, action :: actions =>
      let head := state.applyObservedTotal action
      let tail := replayObserved head.state actions
      ⟨tail.state, head.hit || tail.hit, head.valid && tail.valid⟩

@[simp]
theorem replayObserved_cons (state : State) (action : ObservedAction)
    (actions : List ObservedAction) :
    replayObserved state (action :: actions) =
      let head := state.applyObservedTotal action
      let tail := replayObserved head.state actions
      ⟨tail.state, head.hit || tail.hit, head.valid && tail.valid⟩ := rfl

theorem replayObserved_valid_iff (state : State) (actions : List ObservedAction) :
    (replayObserved state actions).valid = true ↔
      (∀ leafIndex ∈ observedSignLeafIndices actions, state.signed leafIndex = none) ∧
        (observedSignLeafIndices actions).Nodup := by
  induction actions generalizing state with
  | nil => simp [replayObserved, observedSignLeafIndices]
  | cons action actions ih =>
      cases action with
      | query leafIndex output =>
          cases hsigned : state.signed leafIndex <;>
            simp [replayObserved, State.applyObservedTotal, observedSignLeafIndices,
              hsigned, ih, State.addPending]
      | sign leafIndex output =>
          cases hsigned : state.signed leafIndex with
          | none =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned, Bool.true_and, ih,
                observedSignLeafIndices, List.mem_cons, forall_eq_or_imp, List.nodup_cons]
              have htail :
                  (∀ candidate ∈ observedSignLeafIndices actions,
                      (state.install leafIndex (truncateHash output)).signed candidate = none) ↔
                    leafIndex ∉ observedSignLeafIndices actions ∧
                      ∀ candidate ∈ observedSignLeafIndices actions,
                        state.signed candidate = none := by
                constructor
                · intro hall
                  constructor
                  · intro hleafIndex
                    have := hall leafIndex hleafIndex
                    simp [State.install] at this
                  · intro candidate hcandidate
                    have hnone := hall candidate hcandidate
                    have hne : candidate ≠ leafIndex := by
                      intro heq
                      subst candidate
                      have := hall leafIndex hcandidate
                      simp [State.install] at this
                    simpa [State.install, hne] using hnone
                · rintro ⟨hleafIndex, hall⟩ candidate hcandidate
                  have hne : candidate ≠ leafIndex := by
                    intro heq
                    subst candidate
                    exact hleafIndex hcandidate
                  simpa [State.install, hne] using
                    hall candidate hcandidate
              rw [htail]
              simp [and_assoc, and_comm]
          | some target =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned, Bool.false_and,
                Bool.false_eq_true, false_iff, observedSignLeafIndices, List.mem_cons,
                forall_eq_or_imp]
              simp

@[simp]
theorem replayObserved_empty_valid_iff (actions : List ObservedAction) :
    (replayObserved State.empty actions).valid = true ↔
      (observedSignLeafIndices actions).Nodup := by
  rw [replayObserved_valid_iff]
  simp [State.empty]

theorem runObserved_eq_replayObserved_hit_of_valid
    (state : State) (actions : List ObservedAction)
    (hvalid : (replayObserved state actions).valid = true) :
    runObserved state actions = (replayObserved state actions).hit := by
  induction actions generalizing state with
  | nil => rfl
  | cons action actions ih =>
      cases action with
      | query leafIndex output =>
          cases hsigned : state.signed leafIndex <;>
            simp only [runObserved, State.applyObserved, hsigned, replayObserved,
              State.applyObservedTotal, Bool.true_and] at hvalid ⊢
          · rw [ih _ hvalid]
          · rw [ih _ hvalid]
      | sign leafIndex output =>
          cases hsigned : state.signed leafIndex with
          | none =>
              simp only [runObserved, State.applyObserved, hsigned, replayObserved,
                State.applyObservedTotal, Bool.true_and] at hvalid ⊢
              rw [ih _ hvalid]
          | some target =>
              simp [replayObserved, State.applyObservedTotal, hsigned] at hvalid

theorem replayObserved_append (state : State)
    (left right : List ObservedAction) :
    replayObserved state (left ++ right) =
      let firstResult := replayObserved state left
      let secondResult := replayObserved firstResult.state right
      ⟨secondResult.state, firstResult.hit || secondResult.hit,
        firstResult.valid && secondResult.valid⟩ := by
  induction left generalizing state with
  | nil => rfl
  | cons action left ih =>
      simp only [List.cons_append, replayObserved_cons]
      rw [ih]
      simp [Bool.or_assoc, Bool.and_assoc]

theorem replayObserved_state_signed_eq_of_not_mem
    (state : State) (actions : List ObservedAction) (leafIndex : LeafIndex)
    (hnot : leafIndex ∉ observedSignLeafIndices actions) :
    (replayObserved state actions).state.signed leafIndex = state.signed leafIndex := by
  induction actions generalizing state with
  | nil => rfl
  | cons action actions ih =>
      cases action with
      | query queriedLeafIndex output =>
          have htail : leafIndex ∉ observedSignLeafIndices actions := by
            simpa [observedSignLeafIndices] using hnot
          cases hsigned : state.signed queriedLeafIndex with
          | some target =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              exact ih state htail
          | none =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              exact (ih (state.addPending queriedLeafIndex (truncateHash output)) htail).trans
                (by rfl)
      | sign signedLeafIndex output =>
          have hsignedNe : signedLeafIndex ≠ leafIndex := by
            intro heq
            subst signedLeafIndex
            exact hnot (by simp [observedSignLeafIndices])
          have htail : leafIndex ∉ observedSignLeafIndices actions := by
            intro hmem
            exact hnot (by simp [observedSignLeafIndices, hmem])
          cases hsigned : state.signed signedLeafIndex with
          | none =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              rw [ih (state.install signedLeafIndex (truncateHash output)) htail]
              simp [State.install, Ne.symm hsignedNe]
          | some target =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              exact ih state htail

theorem replayObserved_pending_mono_of_not_mem
    (state : State) (actions : List ObservedAction) (leafIndex : LeafIndex)
    (hnot : leafIndex ∉ observedSignLeafIndices actions) :
    state.pending leafIndex ⊆ (replayObserved state actions).state.pending leafIndex := by
  induction actions generalizing state with
  | nil => exact fun _ hmem => hmem
  | cons action actions ih =>
      cases action with
      | query queriedLeafIndex output =>
          have htail : leafIndex ∉ observedSignLeafIndices actions := by
            simpa [observedSignLeafIndices] using hnot
          cases hsigned : state.signed queriedLeafIndex with
          | some target =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              exact ih state htail
          | none =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              refine fun digest hdigest => ih (state.addPending queriedLeafIndex
                (truncateHash output)) htail ?_
              by_cases heq : queriedLeafIndex = leafIndex
              · subst queriedLeafIndex
                simpa [State.addPending] using Finset.mem_insert_of_mem hdigest
              · simpa [State.addPending, Ne.symm heq] using hdigest
      | sign signedLeafIndex output =>
          have hsignedNe : signedLeafIndex ≠ leafIndex := by
            intro heq
            subst signedLeafIndex
            exact hnot (by simp [observedSignLeafIndices])
          have htail : leafIndex ∉ observedSignLeafIndices actions := by
            intro hmem
            exact hnot (by simp [observedSignLeafIndices, hmem])
          cases hsigned : state.signed signedLeafIndex with
          | some target =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              exact ih state htail
          | none =>
              rw [replayObserved_cons]
              simp only [State.applyObservedTotal, hsigned]
              refine fun digest hdigest => ih (state.install signedLeafIndex
                (truncateHash output)) htail ?_
              simpa [State.install, Ne.symm hsignedNe] using hdigest

theorem replayObserved_hit_of_query_before_sign
    (state : State) (leafIndex : LeafIndex) (queriedOutput signedOutput : HashOutput)
    (middle after : List ObservedAction)
    (hsigned : state.signed leafIndex = none)
    (hnoMiddleSign : leafIndex ∉ observedSignLeafIndices middle)
    (hcollision : truncateHash queriedOutput = truncateHash signedOutput) :
    (replayObserved state
      (.query leafIndex queriedOutput :: middle ++ .sign leafIndex signedOutput :: after)).hit =
        true := by
  simp only [List.cons_append]
  rw [congrArg ReplayResult.hit (replayObserved_cons state
    (.query leafIndex queriedOutput) (middle ++ .sign leafIndex signedOutput :: after))]
  simp only [State.applyObservedTotal, hsigned, Bool.false_or]
  rw [replayObserved_append]
  let middleResult := replayObserved
    (state.addPending leafIndex (truncateHash queriedOutput)) middle
  have hmiddleSigned : middleResult.state.signed leafIndex = none := by
    calc
      middleResult.state.signed leafIndex =
          (state.addPending leafIndex (truncateHash queriedOutput)).signed leafIndex :=
        replayObserved_state_signed_eq_of_not_mem _ middle leafIndex hnoMiddleSign
      _ = none := hsigned
  have hinitialPending : truncateHash queriedOutput ∈
      (state.addPending leafIndex (truncateHash queriedOutput)).pending leafIndex := by
    simp [State.addPending]
  have hmiddlePending : truncateHash signedOutput ∈ middleResult.state.pending leafIndex := by
    rw [← hcollision]
    exact replayObserved_pending_mono_of_not_mem _ middle leafIndex hnoMiddleSign
      hinitialPending
  change (middleResult.hit ||
    (replayObserved middleResult.state (.sign leafIndex signedOutput :: after)).hit) = true
  rw [congrArg ReplayResult.hit (replayObserved_cons middleResult.state
    (.sign leafIndex signedOutput) after)]
  simp [State.applyObservedTotal, hmiddleSigned, hmiddlePending]

theorem replayObserved_hit_of_sign_before_query
    (state : State) (leafIndex : LeafIndex) (signedOutput queriedOutput : HashOutput)
    (middle after : List ObservedAction)
    (hsigned : state.signed leafIndex = none)
    (hnoMiddleSign : leafIndex ∉ observedSignLeafIndices middle)
    (hcollision : truncateHash signedOutput = truncateHash queriedOutput) :
    (replayObserved state
      (.sign leafIndex signedOutput :: middle ++ .query leafIndex queriedOutput :: after)).hit =
        true := by
  simp only [List.cons_append]
  rw [congrArg ReplayResult.hit (replayObserved_cons state
    (.sign leafIndex signedOutput) (middle ++ .query leafIndex queriedOutput :: after))]
  simp only [State.applyObservedTotal, hsigned]
  rw [replayObserved_append]
  let middleResult := replayObserved
    (state.install leafIndex (truncateHash signedOutput)) middle
  have hmiddleSigned : middleResult.state.signed leafIndex =
      some (truncateHash signedOutput) := by
    calc
      middleResult.state.signed leafIndex =
          (state.install leafIndex (truncateHash signedOutput)).signed leafIndex :=
        replayObserved_state_signed_eq_of_not_mem _ middle leafIndex hnoMiddleSign
      _ = some (truncateHash signedOutput) := by simp [State.install]
  change (decide (truncateHash signedOutput ∈ state.pending leafIndex) ||
    (middleResult.hit ||
      (replayObserved middleResult.state (.query leafIndex queriedOutput :: after)).hit)) = true
  rw [congrArg ReplayResult.hit (replayObserved_cons middleResult.state
    (.query leafIndex queriedOutput) after)]
  simp [State.applyObservedTotal, hmiddleSigned, hcollision]

theorem runObserved_empty_eq_true_of_query_before_sign
    (leafIndex : LeafIndex) (queriedOutput signedOutput : HashOutput)
    (before middle after : List ObservedAction)
    (hnoBeforeSign : leafIndex ∉ observedSignLeafIndices before)
    (hnoMiddleSign : leafIndex ∉ observedSignLeafIndices middle)
    (hcollision : truncateHash queriedOutput = truncateHash signedOutput)
    (hvalid : (observedSignLeafIndices
      (before ++ [ObservedAction.query leafIndex queriedOutput] ++ middle ++
        [ObservedAction.sign leafIndex signedOutput] ++ after)).Nodup) :
    runObserved State.empty
      (before ++ [ObservedAction.query leafIndex queriedOutput] ++ middle ++
        [ObservedAction.sign leafIndex signedOutput] ++ after) = true := by
  let tail := .query leafIndex queriedOutput :: middle ++ .sign leafIndex signedOutput :: after
  have hlist : before ++ [ObservedAction.query leafIndex queriedOutput] ++ middle ++
      [ObservedAction.sign leafIndex signedOutput] ++ after = before ++ tail := by
    simp [tail, List.append_assoc]
  rw [hlist]
  have hreplayValid : (replayObserved State.empty (before ++ tail)).valid = true :=
    replayObserved_empty_valid_iff (before ++ tail) |>.2 (by simpa [← hlist] using hvalid)
  rw [runObserved_eq_replayObserved_hit_of_valid _ _ hreplayValid]
  rw [replayObserved_append]
  let beforeResult := replayObserved State.empty before
  have hbeforeSigned : beforeResult.state.signed leafIndex = none := by
    calc
      beforeResult.state.signed leafIndex = State.empty.signed leafIndex :=
        replayObserved_state_signed_eq_of_not_mem State.empty before leafIndex hnoBeforeSign
      _ = none := rfl
  have htailHit : (replayObserved beforeResult.state tail).hit = true :=
    replayObserved_hit_of_query_before_sign beforeResult.state leafIndex queriedOutput
      signedOutput middle after hbeforeSigned hnoMiddleSign hcollision
  change (beforeResult.hit || (replayObserved beforeResult.state tail).hit) = true
  simp [htailHit]

theorem runObserved_empty_eq_true_of_sign_before_query
    (leafIndex : LeafIndex) (signedOutput queriedOutput : HashOutput)
    (before middle after : List ObservedAction)
    (hnoBeforeSign : leafIndex ∉ observedSignLeafIndices before)
    (hnoMiddleSign : leafIndex ∉ observedSignLeafIndices middle)
    (hcollision : truncateHash signedOutput = truncateHash queriedOutput)
    (hvalid : (observedSignLeafIndices
      (before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
        [ObservedAction.query leafIndex queriedOutput] ++ after)).Nodup) :
    runObserved State.empty
      (before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
        [ObservedAction.query leafIndex queriedOutput] ++ after) = true := by
  let tail := .sign leafIndex signedOutput :: middle ++ .query leafIndex queriedOutput :: after
  have hlist : before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
      [ObservedAction.query leafIndex queriedOutput] ++ after = before ++ tail := by
    simp [tail, List.append_assoc]
  rw [hlist]
  have hreplayValid : (replayObserved State.empty (before ++ tail)).valid = true :=
    replayObserved_empty_valid_iff (before ++ tail) |>.2 (by simpa [← hlist] using hvalid)
  rw [runObserved_eq_replayObserved_hit_of_valid _ _ hreplayValid]
  rw [replayObserved_append]
  let beforeResult := replayObserved State.empty before
  have hbeforeSigned : beforeResult.state.signed leafIndex = none := by
    calc
      beforeResult.state.signed leafIndex = State.empty.signed leafIndex :=
        replayObserved_state_signed_eq_of_not_mem State.empty before leafIndex hnoBeforeSign
      _ = none := rfl
  have htailHit : (replayObserved beforeResult.state tail).hit = true :=
    replayObserved_hit_of_sign_before_query beforeResult.state leafIndex signedOutput
      queriedOutput middle after hbeforeSigned hnoMiddleSign hcollision
  change (beforeResult.hit || (replayObserved beforeResult.state tail).hit) = true
  simp [htailHit]

theorem observedSignLeafIndices_not_mem_around_sign
    (leafIndex : LeafIndex) (output : HashOutput)
    (before after : List ObservedAction)
    (hvalid : (observedSignLeafIndices
      (before ++ [ObservedAction.sign leafIndex output] ++ after)).Nodup) :
    leafIndex ∉ observedSignLeafIndices before ∧ leafIndex ∉ observedSignLeafIndices after := by
  have hnormalized :
      (observedSignLeafIndices before ++ leafIndex :: observedSignLeafIndices after).Nodup := by
    simpa [observedSignLeafIndices, List.append_assoc] using hvalid
  have hparts := List.nodup_append.mp hnormalized
  constructor
  · intro hmem
    exact hparts.2.2 leafIndex hmem leafIndex (by simp) rfl
  · exact (List.nodup_cons.mp hparts.2.1).1

theorem runObserved_empty_eq_true_of_query_before_sign_of_nodup
    (leafIndex : LeafIndex) (queriedOutput signedOutput : HashOutput)
    (before middle after : List ObservedAction)
    (hcollision : truncateHash queriedOutput = truncateHash signedOutput)
    (hvalid : (observedSignLeafIndices
      (before ++ [ObservedAction.query leafIndex queriedOutput] ++ middle ++
        [ObservedAction.sign leafIndex signedOutput] ++ after)).Nodup) :
    runObserved State.empty
      (before ++ [ObservedAction.query leafIndex queriedOutput] ++ middle ++
        [ObservedAction.sign leafIndex signedOutput] ++ after) = true := by
  have haround := observedSignLeafIndices_not_mem_around_sign leafIndex signedOutput
    (before ++ [ObservedAction.query leafIndex queriedOutput] ++ middle) after (by
      simpa [List.append_assoc] using hvalid)
  have hnoPrefix : leafIndex ∉ observedSignLeafIndices before := by
    intro hmem
    apply haround.1
    simp [hmem]
  have hnoMiddle : leafIndex ∉ observedSignLeafIndices middle := by
    intro hmem
    apply haround.1
    have : leafIndex ∈ observedSignLeafIndices before ++ observedSignLeafIndices middle :=
      List.mem_append_right _ hmem
    simpa [observedSignLeafIndices, List.append_assoc] using this
  exact runObserved_empty_eq_true_of_query_before_sign leafIndex queriedOutput
    signedOutput before middle after hnoPrefix hnoMiddle hcollision hvalid

theorem runObserved_empty_eq_true_of_sign_before_query_of_nodup
    (leafIndex : LeafIndex) (signedOutput queriedOutput : HashOutput)
    (before middle after : List ObservedAction)
    (hcollision : truncateHash signedOutput = truncateHash queriedOutput)
    (hvalid : (observedSignLeafIndices
      (before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
        [ObservedAction.query leafIndex queriedOutput] ++ after)).Nodup) :
    runObserved State.empty
      (before ++ [ObservedAction.sign leafIndex signedOutput] ++ middle ++
        [ObservedAction.query leafIndex queriedOutput] ++ after) = true := by
  have haround := observedSignLeafIndices_not_mem_around_sign leafIndex signedOutput before
    (middle ++ [ObservedAction.query leafIndex queriedOutput] ++ after) (by
      simpa [List.append_assoc] using hvalid)
  have hnoMiddle : leafIndex ∉ observedSignLeafIndices middle := by
    intro hmem
    apply haround.2
    have : leafIndex ∈ observedSignLeafIndices middle ++ observedSignLeafIndices after :=
      List.mem_append_left _ hmem
    simpa [observedSignLeafIndices, List.append_assoc] using this
  exact runObserved_empty_eq_true_of_sign_before_query leafIndex signedOutput
    queriedOutput before middle after haround.1 hnoMiddle hcollision hvalid

theorem pair_sublist_iff {α : Type _} (first second : α) (actions : List α) :
    List.Sublist [first, second] actions ↔
      ∃ before middle after,
        actions = before ++ (first :: (middle ++ (second :: after))) := by
  constructor
  · intro hsub
    induction actions with
    | nil => simp at hsub
    | cons action actions ih =>
        cases hsub with
        | cons _ htail =>
            obtain ⟨before, middle, after, hactions⟩ := ih htail
            exact ⟨action :: before, middle, after, by simp [hactions]⟩
        | cons_cons _ htail =>
            have hsecond : second ∈ actions :=
              List.singleton_sublist.mp htail
            obtain ⟨middle, after, hactions⟩ := List.append_of_mem hsecond
            exact ⟨[], middle, after, by simp [hactions]⟩
  · rintro ⟨before, middle, after, rfl⟩
    have hsecond : List.Sublist [second] (middle ++ second :: after) :=
      List.singleton_sublist.mpr (List.mem_append_right middle (by simp))
    have hprefix : List.Sublist (first :: (middle ++ (second :: after)))
        (before ++ (first :: (middle ++ (second :: after)))) :=
      List.sublist_append_right before _
    exact (hsecond.cons_cons first).trans hprefix

theorem observedSignLeafIndices_sublist {left right : List ObservedAction}
    (hsub : List.Sublist left right) :
    List.Sublist (observedSignLeafIndices left) (observedSignLeafIndices right) := by
  induction hsub with
  | slnil => exact .slnil
  | cons action hsub ih =>
      cases action with
      | query leafIndex output => exact ih
      | sign leafIndex output => exact ih.cons leafIndex
  | cons_cons action hsub ih =>
      cases action with
      | query leafIndex output => exact ih
      | sign leafIndex output => exact ih.cons_cons leafIndex

def HasCollisionPair (actions : List ObservedAction) : Prop :=
  ∃ leafIndex queriedOutput signedOutput,
    truncateHash queriedOutput = truncateHash signedOutput ∧
      (List.Sublist [.query leafIndex queriedOutput, .sign leafIndex signedOutput] actions ∨
        List.Sublist [.sign leafIndex signedOutput, .query leafIndex queriedOutput] actions)

theorem HasCollisionPair.mono {left right : List ObservedAction}
    (hcollision : HasCollisionPair left) (hsub : List.Sublist left right) :
    HasCollisionPair right := by
  obtain ⟨leafIndex, queriedOutput, signedOutput, hdigest, hpair⟩ := hcollision
  exact ⟨leafIndex, queriedOutput, signedOutput, hdigest,
    hpair.imp (·.trans hsub) (·.trans hsub)⟩

def StateRepresentedBy (state : State) (actions : List ObservedAction) : Prop :=
  (∀ leafIndex digest, state.signed leafIndex = some digest →
      ∃ output, .sign leafIndex output ∈ actions ∧ truncateHash output = digest) ∧
    (∀ leafIndex digest, digest ∈ state.pending leafIndex →
      ∃ output, .query leafIndex output ∈ actions ∧ truncateHash output = digest)

theorem StateRepresentedBy.empty : StateRepresentedBy State.empty [] := by
  constructor
  · intro leafIndex digest hsigned
    simp [State.empty] at hsigned
  · intro leafIndex digest hpending
    simp [State.empty] at hpending

theorem StateRepresentedBy.applyObservedTotal
    {state : State} {actions : List ObservedAction}
    (hrepresented : StateRepresentedBy state actions)
    (action : ObservedAction) :
    StateRepresentedBy (state.applyObservedTotal action).state
      (actions ++ [action]) := by
  rcases hrepresented with ⟨hsignedRep, hpendingRep⟩
  cases action with
  | query leafIndex output =>
      cases hsigned : state.signed leafIndex with
      | some target =>
          simp only [State.applyObservedTotal, hsigned]
          constructor
          · intro candidate digest hcandid
            obtain ⟨oldOutput, hold, hdigest⟩ :=
              hsignedRep candidate digest hcandid
            exact ⟨oldOutput, List.mem_append_left _ hold, hdigest⟩
          · intro candidate digest hcandid
            obtain ⟨oldOutput, hold, hdigest⟩ :=
              hpendingRep candidate digest hcandid
            exact ⟨oldOutput, List.mem_append_left _ hold, hdigest⟩
      | none =>
          simp only [State.applyObservedTotal, hsigned]
          constructor
          · intro candidate digest hcandid
            obtain ⟨oldOutput, hold, hdigest⟩ :=
              hsignedRep candidate digest hcandid
            exact ⟨oldOutput, List.mem_append_left _ hold, hdigest⟩
          · intro candidate digest hcandid
            by_cases heq : candidate = leafIndex
            · subst candidate
              simp only [State.addPending, Function.update_self,
                Finset.mem_insert] at hcandid
              rcases hcandid with hcandid | hcandid
              · subst digest
                exact ⟨output, by simp, rfl⟩
              · obtain ⟨oldOutput, hold, hdigest⟩ :=
                  hpendingRep leafIndex digest hcandid
                exact ⟨oldOutput, List.mem_append_left _ hold, hdigest⟩
            · have hold : digest ∈ state.pending candidate := by
                simpa [State.addPending, heq] using hcandid
              obtain ⟨oldOutput, hmem, hdigest⟩ :=
                hpendingRep candidate digest hold
              exact ⟨oldOutput, List.mem_append_left _ hmem, hdigest⟩
  | sign leafIndex output =>
      cases hsigned : state.signed leafIndex with
      | some target =>
          simp only [State.applyObservedTotal, hsigned]
          constructor
          · intro candidate digest hcandid
            obtain ⟨oldOutput, hold, hdigest⟩ :=
              hsignedRep candidate digest hcandid
            exact ⟨oldOutput, List.mem_append_left _ hold, hdigest⟩
          · intro candidate digest hcandid
            obtain ⟨oldOutput, hold, hdigest⟩ :=
              hpendingRep candidate digest hcandid
            exact ⟨oldOutput, List.mem_append_left _ hold, hdigest⟩
      | none =>
          simp only [State.applyObservedTotal, hsigned]
          constructor
          · intro candidate digest hcandid
            by_cases heq : candidate = leafIndex
            · subst candidate
              simp only [State.install, Function.update_self,
                Option.some.injEq] at hcandid
              subst digest
              exact ⟨output, by simp, rfl⟩
            · have hold : state.signed candidate = some digest := by
                simpa [State.install, heq] using hcandid
              obtain ⟨oldOutput, hmem, hdigest⟩ :=
                hsignedRep candidate digest hold
              exact ⟨oldOutput, List.mem_append_left _ hmem, hdigest⟩
          · intro candidate digest hcandid
            by_cases heq : candidate = leafIndex
            · subst candidate
              simp [State.install] at hcandid
            · have hold : digest ∈ state.pending candidate := by
                simpa [State.install, heq] using hcandid
              obtain ⟨oldOutput, hmem, hdigest⟩ :=
                hpendingRep candidate digest hold
              exact ⟨oldOutput, List.mem_append_left _ hmem, hdigest⟩

theorem replayObserved_hit_eq_true_hasCollisionPair
    (state : State) (actionsBefore tail : List ObservedAction)
    (hrepresented : StateRepresentedBy state actionsBefore)
    (hhit : (replayObserved state tail).hit = true) :
    HasCollisionPair (actionsBefore ++ tail) := by
  induction tail generalizing state actionsBefore with
  | nil => simp [replayObserved] at hhit
  | cons action tail ih =>
      rw [replayObserved_cons] at hhit
      let head := state.applyObservedTotal action
      let rest := replayObserved head.state tail
      change (head.hit || rest.hit) = true at hhit
      rw [Bool.or_eq_true] at hhit
      rcases hhit with hhead | htail
      · cases action with
        | query leafIndex output =>
            cases hsigned : state.signed leafIndex with
            | none => simp [head, State.applyObservedTotal, hsigned] at hhead
            | some target =>
                have hquery : truncateHash output = target := by
                  simpa [head, State.applyObservedTotal, hsigned] using hhead
                obtain ⟨signedOutput, hsignedMem, hsignedDigest⟩ :=
                  hrepresented.1 leafIndex target hsigned
                have hpair : List.Sublist
                    [.sign leafIndex signedOutput, .query leafIndex output]
                    (actionsBefore ++ .query leafIndex output :: tail) := by
                  have hbase := (List.singleton_sublist.mpr hsignedMem).append
                    (List.Sublist.refl [.query leafIndex output])
                  exact hbase.trans (by simp)
                exact ⟨leafIndex, output, signedOutput,
                  hquery.trans hsignedDigest.symm, Or.inr hpair⟩
        | sign leafIndex output =>
            cases hsigned : state.signed leafIndex with
            | some target => simp [head, State.applyObservedTotal, hsigned] at hhead
            | none =>
                have hpending : truncateHash output ∈ state.pending leafIndex := by
                  simpa [head, State.applyObservedTotal, hsigned] using hhead
                obtain ⟨queriedOutput, hqueryMem, hqueryDigest⟩ :=
                  hrepresented.2 leafIndex (truncateHash output) hpending
                have hpair : List.Sublist
                    [.query leafIndex queriedOutput, .sign leafIndex output]
                    (actionsBefore ++ .sign leafIndex output :: tail) := by
                  have hbase := (List.singleton_sublist.mpr hqueryMem).append
                    (List.Sublist.refl [.sign leafIndex output])
                  exact hbase.trans (by simp)
                exact ⟨leafIndex, queriedOutput, output, hqueryDigest,
                  Or.inl hpair⟩
      · have htailPair := ih head.state (actionsBefore ++ [action])
          (hrepresented.applyObservedTotal action) htail
        simpa [head, List.append_assoc] using htailPair

theorem runObserved_empty_eq_true_of_collisionPair
    (actions : List ObservedAction)
    (hnodup : (observedSignLeafIndices actions).Nodup)
    (hcollision : HasCollisionPair actions) :
    runObserved State.empty actions = true := by
  obtain ⟨leafIndex, queriedOutput, signedOutput, hdigest, hpair | hpair⟩ := hcollision
  · obtain ⟨before, middle, after, hactions⟩ :=
      (pair_sublist_iff _ _ _).mp hpair
    subst actions
    simpa [List.append_assoc] using
      runObserved_empty_eq_true_of_query_before_sign_of_nodup
        leafIndex queriedOutput signedOutput before middle after hdigest
          (by simpa [List.append_assoc] using hnodup)
  · obtain ⟨before, middle, after, hactions⟩ :=
      (pair_sublist_iff _ _ _).mp hpair
    subst actions
    simpa [List.append_assoc] using
      runObserved_empty_eq_true_of_sign_before_query_of_nodup
        leafIndex signedOutput queriedOutput before middle after hdigest.symm
          (by simpa [List.append_assoc] using hnodup)

theorem collisionPair_of_runObserved_empty_eq_true
    (actions : List ObservedAction)
    (hnodup : (observedSignLeafIndices actions).Nodup)
    (hhit : runObserved State.empty actions = true) :
    HasCollisionPair actions := by
  have hvalid : (replayObserved State.empty actions).valid = true :=
    (replayObserved_empty_valid_iff actions).mpr hnodup
  have hreplay := runObserved_eq_replayObserved_hit_of_valid
    State.empty actions hvalid
  rw [hreplay] at hhit
  simpa using replayObserved_hit_eq_true_hasCollisionPair
    State.empty [] actions StateRepresentedBy.empty hhit

theorem runObserved_empty_eq_true_mono_sublist
    {left right : List ObservedAction}
    (hsub : List.Sublist left right)
    (hnodup : (observedSignLeafIndices right).Nodup)
    (hhit : runObserved State.empty left = true) :
    runObserved State.empty right = true := by
  have hsignSub := observedSignLeafIndices_sublist hsub
  have hleftNodup := hsignSub.nodup hnodup
  exact runObserved_empty_eq_true_of_collisionPair right hnodup
    ((collisionPair_of_runObserved_empty_eq_true left hleftNodup hhit).mono hsub)

end XmssSecurity.EncodingMonitor
end

end

-- XmssSecurity/Proof/AdaptiveRevealMonitor.lean
section

@[expose] public section

/-!
# The reveal monitor's state

`AdaptiveRevealMonitor.State` holds the digests probed at each index (`pending`) and the value
revealed there (`revealed`). Adding a pending digest raises `State.pendingCount` by at most one
(`State.pendingCount_addPending_le`), and installing a reveal removes the index's pending digests
from it (`State.pendingCount_install_add`); `RevealProbeOracleSimulation` runs its monitor on this
state.
-/

open OracleComp ENNReal
open scoped BigOperators

namespace XmssSecurity.AdaptiveRevealMonitor

variable {Index : Type} [Fintype Index] [DecidableEq Index]

structure State (Index : Type) where
  pending : Index → Finset Digest
  revealed : Index → Option Digest

def State.pendingCount (state : State Index) : Nat :=
  ∑ index, (state.pending index).card

def State.addPending (state : State Index) (index : Index) (digest : Digest) : State Index :=
  { state with pending := Function.update state.pending index (insert digest (state.pending index)) }

def State.install (state : State Index) (index : Index) (digest : Digest) : State Index :=
  { pending := Function.update state.pending index ∅
    revealed := Function.update state.revealed index (some digest) }

theorem State.pendingCount_addPending_le
    (state : State Index) (index : Index) (digest : Digest) :
    (state.addPending index digest).pendingCount ≤ state.pendingCount + 1 := by
  classical
  unfold pendingCount addPending
  change (∑ candidate,
      (Function.update state.pending index
        (insert digest (state.pending index)) candidate).card) ≤ _
  have hupdate :
      (fun candidate =>
        (Function.update state.pending index
          (insert digest (state.pending index)) candidate).card) =
        Function.update (fun candidate => (state.pending candidate).card) index
          (insert digest (state.pending index)).card := by
    funext candidate
    by_cases heq : candidate = index <;> simp [heq]
  rw [hupdate, Finset.sum_update_of_mem (Finset.mem_univ index)]
  have hsum := Finset.sum_erase_add Finset.univ
    (fun candidate => (state.pending candidate).card) (Finset.mem_univ index)
  calc
    (insert digest (state.pending index)).card +
        ∑ candidate ∈ Finset.univ \ {index}, (state.pending candidate).card ≤
      ((state.pending index).card + 1) +
        ∑ candidate ∈ Finset.univ \ {index}, (state.pending candidate).card := by
          gcongr
          exact Finset.card_insert_le digest (state.pending index)
    _ = (∑ candidate ∈ Finset.univ \ {index},
          (state.pending candidate).card) + (state.pending index).card + 1 := by
      omega
    _ = (∑ candidate, (state.pending candidate).card) + 1 := by
      rw [Finset.sdiff_singleton_eq_erase, hsum]

theorem State.pendingCount_install_add
    (state : State Index) (index : Index) (digest : Digest) :
    (state.install index digest).pendingCount + (state.pending index).card =
      state.pendingCount := by
  classical
  unfold pendingCount install
  change (∑ candidate,
      (Function.update state.pending index ∅ candidate).card) +
        (state.pending index).card = _
  have hupdate :
      (fun candidate =>
        (Function.update state.pending index ∅ candidate).card) =
        Function.update (fun candidate => (state.pending candidate).card) index 0 := by
    funext candidate
    by_cases heq : candidate = index <;> simp [heq]
  rw [hupdate, Finset.sum_update_of_mem (Finset.mem_univ index), zero_add,
    Finset.sdiff_singleton_eq_erase]
  exact Finset.sum_erase_add Finset.univ
    (fun candidate => (state.pending candidate).card) (Finset.mem_univ index)

def State.empty : State Index :=
  { pending := fun _ => ∅
    revealed := fun _ => none }

omit [DecidableEq Index] in
@[simp]
theorem State.pendingCount_empty : (State.empty : State Index).pendingCount = 0 := by
  simp [State.empty, State.pendingCount]

end XmssSecurity.AdaptiveRevealMonitor
end

end

-- XmssSecurity/Proof/CacheAgreement.lean
section

@[expose] public section

/-!
# Caches that agree on a set of inputs

`HashCachesAgreeOn inputs left right` says two hash caches answer alike on every input in `inputs`;
caching the same answer at one input, or at inputs outside the set, keeps it
(`HashCachesAgreeOn.cacheQuery`, `HashCachesAgreeOn.cacheQuery_distinct`). A coupling also
strengthens with the supports of both sides (`relTriple_strengthen_support`,
`relTriple_with_support`).
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity

def HashCachesAgreeOn (inputs : HashInput → Prop)
    (left right : QueryCache HashSpec) : Prop :=
  ∀ input, inputs input → left input = right input

theorem HashCachesAgreeOn.cacheQuery
    (inputs : HashInput → Prop)
    (left right : QueryCache HashSpec)
    (hagrees : HashCachesAgreeOn inputs left right)
    (input : HashInput) (output : HashOutput) :
    HashCachesAgreeOn inputs
      (left.cacheQuery input output) (right.cacheQuery input output) := by
  intro candidate hcandidate
  by_cases heq : candidate = input
  · subst candidate
    simp
  · rw [QueryCache.cacheQuery_of_ne left output heq,
      QueryCache.cacheQuery_of_ne right output heq]
    exact hagrees candidate hcandidate

theorem HashCachesAgreeOn.cacheQuery_distinct
    (inputs : HashInput → Prop)
    (left right : QueryCache HashSpec)
    (hagrees : HashCachesAgreeOn inputs left right)
    (leftInput rightInput : HashInput) (output : HashOutput)
    (hleft : ∀ candidate, inputs candidate → candidate ≠ leftInput)
    (hright : ∀ candidate, inputs candidate → candidate ≠ rightInput) :
    HashCachesAgreeOn inputs
      (left.cacheQuery leftInput output)
      (right.cacheQuery rightInput output) := by
  intro candidate hcandidate
  rw [QueryCache.cacheQuery_of_ne left output (hleft candidate hcandidate),
    QueryCache.cacheQuery_of_ne right output (hright candidate hcandidate)]
  exact hagrees candidate hcandidate

theorem relTriple_strengthen_support
    {alpha beta : Type}
    {left : ProbComp alpha} {right : ProbComp beta}
    {relation : alpha → beta → Prop}
    {leftProperty : alpha → Prop} {rightProperty : beta → Prop}
    (hrel : RelTriple left right relation)
    (hleft : ∀ result ∈ support left, leftProperty result)
    (hright : ∀ result ∈ support right, rightProperty result) :
    RelTriple left right (fun leftResult rightResult =>
      relation leftResult rightResult ∧
        leftProperty leftResult ∧ rightProperty rightResult) := by
  rw [relTriple_iff_relWP, relWP_iff_couplingPost] at hrel ⊢
  obtain ⟨coupling, hcoupling⟩ := hrel
  refine ⟨coupling, ?_⟩
  filter_upwards [hcoupling,
    OracleComp.ProgramLogic.Relational.ae_mem_support_prod coupling] with pair hpair hsupport
  exact ⟨hpair, hleft pair.1 hsupport.1, hright pair.2 hsupport.2⟩


theorem relTriple_with_support
    {alpha beta : Type}
    {left : ProbComp alpha} {right : ProbComp beta}
    {relation : alpha → beta → Prop}
    (hrel : RelTriple left right relation) :
    RelTriple left right (fun leftResult rightResult =>
      relation leftResult rightResult ∧
        leftResult ∈ support left ∧ rightResult ∈ support right) :=
  relTriple_strengthen_support hrel
    (fun _ hresult => hresult) (fun _ hresult => hresult)

end XmssSecurity
end

end

-- XmssSecurity/Proof/CacheQuerySupport.lean
section

@[expose] public section

/-!
# What a query bound says about the lazy oracle's cache

Two facts about a computation run against the lazy random oracle `randomOracle`:
`cache_none_of_zero_query_bound` (an input the computation never queries and the cache does not
hold stays absent) and `cache_unique_of_query_bound_one` (a computation making at most one query to
a class of inputs, none of them cached at the start, leaves at most one input of that class cached).
The tree and key generation cache lemmas apply them address by address.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

/-- A computation making no query to an absent input leaves that input absent from the lazy-oracle cache. -/
theorem cache_none_of_zero_query_bound {α : Type}
    (computation : OracleComp HashSpec α) (target : HashInput)
    (initialCache finalCache : QueryCache HashSpec) (result : α)
    (hbound : computation.IsQueryBoundP (· = target) 0)
    (hnone : initialCache target = none)
    (hmem : (result, finalCache) ∈
      support ((simulateQ randomOracle computation).run initialCache)) :
    finalCache target = none := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache finalCache result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hnone
  | query_bind queried next ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hbound
      have hne : queried ≠ target := by
        simpa using hbound.1
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      have hmiddle : middleCache target = none := by
        cases hqueried : initialCache queried with
        | none =>
            rw [QueryImpl.withCaching_run_none _ hqueried, support_map] at hquery
            obtain ⟨sampled, _hsampled, heq⟩ := hquery
            cases heq
            simpa only [QueryCache.cacheQuery_of_ne initialCache output hne.symm] using hnone
        | some cached =>
            rw [QueryImpl.withCaching_run_some _ hqueried, support_pure,
              Set.mem_singleton_iff] at hquery
            cases hquery
            exact hnone
      exact ih output middleCache finalCache result
        (by simpa [hne] using hbound.2 output) hmiddle hrest

/-- From an initially empty address class, one query to that class can cache at most one input in it. -/
theorem cache_unique_of_query_bound_one {α : Type}
    (computation : OracleComp HashSpec α) (p : HashInput → Prop) [DecidablePred p]
    (initialCache finalCache : QueryCache HashSpec) (result : α)
    (hbound : computation.IsQueryBoundP p 1)
    (hinitial : ∀ input, p input → initialCache input = none)
    (hmem : (result, finalCache) ∈
      support ((simulateQ randomOracle computation).run initialCache))
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : p left) (hrightP : p right)
    (hleft : finalCache left = some leftOutput)
    (hright : finalCache right = some rightOutput) :
    left = right := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache finalCache result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rw [hmem.2, hinitial left hleftP] at hleft
      simp at hleft
  | query_bind queried next ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hbound
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      by_cases hqueriedP : p queried
      · have hcontinuation : (next output).IsQueryBoundP p 0 := by
          simpa [hqueriedP] using hbound.2 output
        have hentry_eq (input : HashInput) (inputOutput : HashOutput)
            (hinputP : p input) (hinput : finalCache input = some inputOutput) :
            input = queried := by
          by_contra hne
          have hmiddle : middleCache input = none := by
            cases hqueried : initialCache queried with
            | none =>
                rw [QueryImpl.withCaching_run_none _ hqueried, support_map] at hquery
                obtain ⟨sampled, _hsampled, heq⟩ := hquery
                cases heq
                simpa only [QueryCache.cacheQuery_of_ne initialCache output hne] using
                  hinitial input hinputP
            | some cached =>
                rw [QueryImpl.withCaching_run_some _ hqueried, support_pure,
                  Set.mem_singleton_iff] at hquery
                cases hquery
                exact hinitial input hinputP
          have hexact : (next output).IsQueryBoundP (· = input) 0 :=
            OracleComp.IsQueryBoundP.of_imp
              (fun candidate heq => heq ▸ hinputP) hcontinuation
          have hnone := cache_none_of_zero_query_bound (next output) input
            middleCache finalCache result hexact hmiddle hrest
          rw [hinput] at hnone
          simp at hnone
        exact (hentry_eq left leftOutput hleftP hleft).trans
          (hentry_eq right rightOutput hrightP hright).symm
      · have hmiddle : ∀ input, p input → middleCache input = none := by
          intro input hinputP
          have hne : input ≠ queried := fun heq => hqueriedP (heq ▸ hinputP)
          cases hqueried : initialCache queried with
          | none =>
              rw [QueryImpl.withCaching_run_none _ hqueried, support_map] at hquery
              obtain ⟨sampled, _hsampled, heq⟩ := hquery
              cases heq
              simpa only [QueryCache.cacheQuery_of_ne initialCache output hne] using
                hinitial input hinputP
          | some cached =>
              rw [QueryImpl.withCaching_run_some _ hqueried, support_pure,
                Set.mem_singleton_iff] at hquery
              cases hquery
              exact hinitial input hinputP
        exact ih output middleCache finalCache result
          (by simpa [hqueriedP] using hbound.2 output) hmiddle hrest hleft hright

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/EncodingLemmas.lean
section

@[expose] public section

namespace XmssSecurity

def verificationChainHashes : Nat := numChains * (chainLength - 1) - targetSum

namespace TargetSum

open scoped BigOperators

def PointwiseLE (x y : Encoding) : Prop := ∀ i, x i ≤ y i

def Incomparable (x y : Encoding) : Prop := ¬PointwiseLE x y ∧ ¬PointwiseLE y x

def verificationWork (x : Encoding) : Nat :=
  ∑ i, (chainLength - 1 - (x i).val)

/-- The verifier's domain-separated WOTS chain positions for one encoding. -/
abbrev SuffixPosition (x : Encoding) :=
  Σ i : ChainIndex, Fin (chainLength - 1 - (x i).val)

/-- Every valid encoding makes the verifier walk exactly 68 WOTS chain edges. -/
theorem verificationWork_eq (x : Encoding) (hx : Valid x) :
    verificationWork x = verificationChainHashes := by
  unfold Valid sum at hx
  unfold verificationWork verificationChainHashes
  rw [Finset.sum_tsub_distrib Finset.univ]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact congrArg (numChains * (chainLength - 1) - ·) hx
  · intro i _
    exact Nat.le_pred_of_lt (x i).isLt

theorem card_suffixPosition (x : Encoding) (hx : Valid x) :
    Fintype.card (SuffixPosition x) = verificationChainHashes := by
  rw [Fintype.card_sigma]
  simpa [verificationWork] using verificationWork_eq x hx

noncomputable def enumerateSuffixPositions (x : Encoding) (hx : Valid x) :
    SuffixPosition x ≃ Fin verificationChainHashes :=
  Fintype.equivFinOfCardEq (card_suffixPosition x hx)

/-! The encoding-view decomposition of a digest: the 58 two-bit digits together with the top 12 bits.
The statement's `decodeDigest` tests the top bits; `decodeDigest_eq_decodeView` restates it through this
view. -/

/-- The top bits accompany the 58 two-bit digits. -/
abbrev EncodingView := Encoding × BitVec zeroBits

def digestView (digest : Digest) : EncodingView :=
  (digestEncoding digest, digestTop digest)

def ValidView (view : EncodingView) : Prop :=
  view.2 = 0 ∧ Valid view.1

noncomputable def decodeView (view : EncodingView) : Option Encoding := by
  classical
  exact if ValidView view then some view.1 else none

theorem decodeDigest_eq_decodeView (digest : Digest) :
    decodeDigest digest = decodeView (digestView digest) := by
  classical
  unfold decodeDigest decodeView
  refine if_congr ?_ rfl rfl
  simp only [ValidView, digestView]

theorem digestView_injective : Function.Injective digestView := by
  intro left right hview
  have hencoding : digestEncoding left = digestEncoding right :=
    congrArg Prod.fst hview
  have htop : digestTop left = digestTop right :=
    congrArg Prod.snd hview
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hbelow128 : bit < 128 := by simpa [digestBits] using hbit
  by_cases hlow : bit < winternitzBits * numChains
  · let chain : ChainIndex := ⟨bit / winternitzBits, by
      change bit / 2 < 58
      simp only [winternitzBits, numChains] at hlow
      omega⟩
    let offsetBit := bit % winternitzBits
    have hoffsetBit : offsetBit < winternitzBits := Nat.mod_lt bit (by decide)
    have hoffset : digitOffset chain + offsetBit = bit := by
      unfold digitOffset
      change 2 * (bit / 2) + bit % 2 = bit
      omega
    have hextract :
        left.extractLsb' (digitOffset chain) winternitzBits =
          right.extractLsb' (digitOffset chain) winternitzBits := by
      apply BitVec.toFin_injective
      exact congrFun hencoding chain
    have hlocalBit := congrArg (fun value => value.getLsbD offsetBit) hextract
    simpa [BitVec.getLsbD_extractLsb', hoffsetBit, hoffset] using hlocalBit
  · have hrel : bit - winternitzBits * numChains < zeroBits := by
      simp only [zeroBits, digestBits, winternitzBits, numChains] at hlow ⊢
      omega
    have hlocalBit := congrArg (fun value => value.getLsbD (bit - winternitzBits * numChains)) htop
    have hsum : winternitzBits * numChains + (bit - winternitzBits * numChains) = bit := by omega
    simpa [digestTop, BitVec.getLsbD_extractLsb', hrel, hsum] using hlocalBit

theorem decodeView_eq_some_iff {view : EncodingView} {x : Encoding} :
    decodeView view = some x ↔ view = (x, 0) ∧ Valid x := by
  classical
  rcases view with ⟨digits, padding⟩
  simp only [decodeView]
  by_cases hview : ValidView (digits, padding)
  · rw [ite_eq_left hview]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro hdigits
      subst x
      exact ⟨⟨rfl, hview.1⟩, hview.2⟩
    · exact fun h => h.1.1
  · rw [ite_eq_right hview]
    simp only [Prod.mk.injEq]
    constructor
    · intro heq
      cases heq
    · rintro ⟨⟨hdigits, hpadding⟩, hvalid⟩
      exfalso
      apply hview
      refine ⟨hpadding, ?_⟩
      exact hdigits.symm ▸ hvalid

theorem decodeDigest_eq_some_iff {digest : Digest} {x : Encoding} :
    decodeDigest digest = some x ↔ digestView digest = (x, 0) ∧ Valid x := by
  rw [decodeDigest_eq_decodeView]
  exact decodeView_eq_some_iff

theorem decodeDigest_zero_eq_none : decodeDigest (0 : Digest) = none := by
  cases hdecode : decodeDigest (0 : Digest) with
  | none => rfl
  | some encoding =>
      exfalso
      have hview := decodeDigest_eq_some_iff.mp hdecode
      have hencoding : digestEncoding (0 : Digest) = encoding :=
        congrArg Prod.fst hview.1
      rw [← hencoding] at hview
      have hsum : sum (digestEncoding (0 : Digest)) = 0 := by
        unfold sum
        apply Finset.sum_eq_zero
        intro chain _
        simp [digestEncoding]
      unfold Valid at hview
      rw [hsum] at hview
      exact (by decide : (0 : Nat) ≠ targetSum) hview.2

/-- A valid target-sum encoding and zero padding determine one exact 128-bit digest. -/
theorem digest_eq_of_decodeDigest_eq_some {left right : Digest} {x : Encoding}
    (hleft : decodeDigest left = some x) (hright : decodeDigest right = some x) :
  left = right := by
  apply digestView_injective
  rw [(decodeDigest_eq_some_iff.mp hleft).1, (decodeDigest_eq_some_iff.mp hright).1]

/-- Two distinct encoding-hash inputs decoding to the same valid encoding form a target collision. -/
theorem hash_collision_of_same_decodedEncoding {α : Type} (hash : α → Digest)
    {left right : α} {x : Encoding} (hne : left ≠ right)
    (hleft : decodeDigest (hash left) = some x)
    (hright : decodeDigest (hash right) = some x) :
    left ≠ right ∧ hash left = hash right :=
  ⟨hne, digest_eq_of_decodeDigest_eq_some hleft hright⟩

theorem eq_of_pointwiseLE_of_valid {x y : Encoding} (hx : Valid x) (hy : Valid y)
    (hxy : PointwiseLE x y) : x = y := by
  by_contra hne
  have hlt : ∃ i ∈ Finset.univ, (x i).val < (y i).val := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact Fin.ext (Nat.le_antisymm (hxy i) (h i (Finset.mem_univ i)))
  have hsum : sum x < sum y := by
    apply Finset.sum_lt_sum
    · intro i _
      exact hxy i
    · exact hlt
  exact (Nat.ne_of_lt hsum) (hx.trans hy.symm)

theorem incomparable_of_valid_of_ne {x y : Encoding} (hx : Valid x) (hy : Valid y)
    (hne : x ≠ y) : Incomparable x y := by
  constructor
  · exact fun hxy => hne (eq_of_pointwiseLE_of_valid hx hy hxy)
  · exact fun hyx => hne (eq_of_pointwiseLE_of_valid hy hx hyx).symm

/-- A different valid encoding moves backward on at least one chain. -/
theorem exists_forged_lt_signed {signedEncoding forgedEncoding : Encoding}
    (hsigned : Valid signedEncoding) (hforged : Valid forgedEncoding)
    (hne : signedEncoding ≠ forgedEncoding) :
    ∃ i, forgedEncoding i < signedEncoding i := by
  have hnot := (incomparable_of_valid_of_ne hsigned hforged hne).1
  simpa only [PointwiseLE, not_forall, not_le] using hnot

end TargetSum

end XmssSecurity
end

end

-- XmssSecurity/Proof/BadEvent.lean
section

@[expose] public section

namespace XmssSecurity

/-- The elementary bad events of the reduction, one per part of a signature a forgery can break. -/
inductive BadEvent where
  | encoding
  | chain (chain : ChainIndex)
  | suffixCollision (step : Fin verificationChainHashes)
  | leaf
  | merkle (level : Fin treeHeight)

end XmssSecurity
end

end

-- XmssSecurity/Proof/FirstLaneOracleSimulation.lean
section

@[expose] public section

/-!
# The first-lane oracle

`World` is the oracle of the first-lane experiment: uniform samples, encoding queries and encoding
signing attempts at a leaf index (answered by hash outputs), probes of a table entry against a
target digest, and reveals of a table entry. Its hazards are the encoding queries and the probes
(`IsHazardQuery`), and `liftProbComp` lifts a probabilistic computation through its uniform queries.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.FirstLaneOracleSimulation

variable {Index : Type} [Fintype Index] [DecidableEq Index]

inductive Query (Index : Type) where
  | uniform (n : Nat)
  | encodingQuery (leafIndex : LeafIndex)
  | encodingSignAttempt (leafIndex : LeafIndex)
  | probe (index : Index) (target : Digest)
  | reveal (index : Index)

@[reducible]
def World (Index : Type) : OracleSpec (Query Index) :=
  OracleSpec.ofFn fun
  | .uniform n => Fin (n + 1)
  | .encodingQuery _ => HashOutput
  | .encodingSignAttempt _ => HashOutput
  | .probe _ _ => Unit
  | .reveal _ => Digest

def uniformQuery (n : Nat) : OracleComp (World Index) (Fin (n + 1)) :=
  liftM ((World Index).query (.uniform n))

def encodingQuery (leafIndex : LeafIndex) :
    OracleComp (World Index) HashOutput :=
  liftM ((World Index).query (.encodingQuery leafIndex))

def encodingSignAttemptQuery (leafIndex : LeafIndex) :
    OracleComp (World Index) HashOutput :=
  liftM ((World Index).query (.encodingSignAttempt leafIndex))

def probeQuery (index : Index) (target : Digest) :
    OracleComp (World Index) Unit :=
  liftM ((World Index).query (.probe index target))

def revealQuery (index : Index) : OracleComp (World Index) Digest :=
  liftM ((World Index).query (.reveal index))

def uniformForwardImpl : QueryImpl unifSpec (OracleComp (World Index)) :=
  fun n => uniformQuery n

def liftProbComp {α : Type _} (computation : ProbComp α) : OracleComp (World Index) α :=
  simulateQ uniformForwardImpl computation

def IsHazardQuery : (World Index).Domain → Prop
  | .encodingQuery _ => True
  | .probe _ _ => True
  | _ => False

noncomputable instance : DecidablePred (IsHazardQuery (Index := Index)) :=
  Classical.decPred _

end XmssSecurity.FirstLaneOracleSimulation
end

end

-- XmssSecurity/Proof/FreshHashQuery.lean
section

@[expose] public section

/-!
# Uniform answers to fresh hash queries

A fresh query to the lazy random oracle samples `uniformHashOutput` and caches it
(`randomOracle_run_none_eq_uniformHashOutput`). `EncodingSampleKind` tags such a sample as an
adversary's query, a signing attempt or a side sample, which the first-lane experiment answers with
an encoding query, an encoding signing attempt or a plain uniform sample
(`globalFirstLaneFreshEncodingQuery`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

inductive EncodingSampleKind where
  | side
  | query
  | sign
deriving DecidableEq

noncomputable def uniformHashOutput : ProbComp HashOutput :=
  $ᵗ HashOutput

theorem uniformSampleImpl_hash_eq (input : HashInput) :
    (uniformSampleImpl (spec := HashSpec)) input = uniformHashOutput := by
  rfl

theorem randomOracle_run_none_eq_uniformHashOutput
    (input : HashInput) (cache : QueryCache HashSpec)
    (hcache : cache input = none) :
    (randomOracle input).run cache =
      (fun output => (output, cache.cacheQuery input output)) <$>
        uniformHashOutput := by
  rw [randomOracle, QueryImpl.withCaching_run_none _ hcache]
  rw [uniformSampleImpl_hash_eq]

end XmssSecurity
end

end

-- XmssSecurity/Proof/IndexedHiddenValue.lean
section

@[expose] public section

/-!
# One coordinate of a uniform table

A coordinate of a uniform table of digests equals any fixed target with probability
`2^-digestBits` (`uniform_table_coordinate_probability`). `RevealProbeOracleSimulation` uses it to
bound the probes of hidden values.
-/

namespace XmssSecurity.HiddenValue

theorem card_digest : Fintype.card Digest = 2 ^ digestBits := by
  simp

end XmssSecurity.HiddenValue

open OracleComp ENNReal

namespace XmssSecurity.IndexedHiddenValue

variable {Index : Type} [Fintype Index] [DecidableEq Index]

noncomputable local instance : SampleableType Digest :=
  SampleableType.ofFintype Digest

noncomputable local instance : SampleableType (Index → Digest) :=
  SampleableType.ofFintype (Index → Digest)

theorem uniform_table_coordinate_probability (index : Index) (target : Digest) :
    Pr{let table ← $ᵗ (Index → Digest)}[table index = target] =
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  classical
  let embed : Unit → Index := fun _ => index
  have hembed : Function.Injective embed := by
    intro left right _
    cases left
    cases right
    rfl
  let evaluate : (Unit → Digest) → Digest := fun table => table ()
  have hevaluate : Function.Bijective evaluate := by
    constructor
    · intro left right heq
      funext input
      cases input
      exact heq
    · intro value
      exact ⟨fun _ => value, rfl⟩
  have hmarginal :
      (evaluate <$> ((fun table : Index → Digest => table ∘ embed) <$> ($ᵗ (Index → Digest)))) =ᵈ ($ᵗ Digest) := by
    have hrestrict :
        ((fun table : Index → Digest => table ∘ embed) <$> ($ᵗ (Index → Digest))) =ᵈ
          ($ᵗ (Unit → Digest)) :=
      evalDistEq_uniformSample_map_comp_injective (R := Digest) hembed
    exact (hrestrict.map evaluate).trans
      (SampleableType.map_uniformSample_evalDistEq_of_bijective hevaluate)
  calc
    Pr{let table ← $ᵗ (Index → Digest)}[table index = target] =
        Pr{let value ← evaluate <$> ((fun table : Index → Digest => table ∘ embed) <$> ($ᵗ (Index → Digest)))}[value = target] := by
      rw [prEvent_map, prEvent_map]
      rfl
    _ = Pr{let value ← $ᵗ Digest}[value = target] :=
      hmarginal.prEvent_eq (· = target)
    _ = ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
      rw [SampleableType.prEvent_uniformSample_eq_singleton, HiddenValue.card_digest]

end XmssSecurity.IndexedHiddenValue
end

end

-- XmssSecurity/Proof/Merkle.lean
section

@[expose] public section

/-!
# Equal Merkle roots: same path or a node collision

`Merkle.ascend` climbs a tree with an arbitrary node hash. Two climbs reaching the same root start
from the same leaf along the same path or collide at one level (`samePath_or_hasNodeCollision`);
`sameXmssPath_or_hasCollision` states it over the `treeHeight` levels of an XMSS path, for
`ForgeryCases`.
-/

namespace XmssSecurity.Merkle

/-- Ascend `steps` levels, starting at `position`, using the supplied authentication path. -/
def ascend {α β : Type} (nodeHash : Nat → α → β → α) (path : Nat → β) :
    Nat → Nat → α → α
  | _, 0, leaf => leaf
  | position, steps + 1, leaf =>
      nodeHash (position + steps) (ascend nodeHash path position steps leaf)
        (path (position + steps))

def SamePathSegment {β : Type} (leftPath rightPath : Nat → β)
    (position steps : Nat) : Prop :=
  ∀ offset, offset < steps → leftPath (position + offset) = rightPath (position + offset)

def HasNodeCollision {α β : Type} (nodeHash : Nat → α → β → α)
    (leftPath rightPath : Nat → β) (position steps : Nat) (left right : α) : Prop :=
  ∃ offset, offset < steps ∧
    (ascend nodeHash leftPath position offset left, leftPath (position + offset)) ≠
      (ascend nodeHash rightPath position offset right, rightPath (position + offset)) ∧
    nodeHash (position + offset) (ascend nodeHash leftPath position offset left)
        (leftPath (position + offset)) =
      nodeHash (position + offset) (ascend nodeHash rightPath position offset right)
        (rightPath (position + offset))

/-- Equal Merkle roots imply identical leaves and paths, or an explicit collision at one level. -/
theorem samePath_or_hasNodeCollision {α β : Type} (nodeHash : Nat → α → β → α)
    (leftPath rightPath : Nat → β) (position steps : Nat) (left right : α)
    (hroot : ascend nodeHash leftPath position steps left =
      ascend nodeHash rightPath position steps right) :
    (left = right ∧ SamePathSegment leftPath rightPath position steps) ∨
      HasNodeCollision nodeHash leftPath rightPath position steps left right := by
  induction steps with
  | zero =>
      left
      exact ⟨by simpa [ascend] using hroot, by simp [SamePathSegment]⟩
  | succ steps ih =>
      let leftInput :=
        (ascend nodeHash leftPath position steps left, leftPath (position + steps))
      let rightInput :=
        (ascend nodeHash rightPath position steps right, rightPath (position + steps))
      by_cases hinput : leftInput = rightInput
      · have hmid : ascend nodeHash leftPath position steps left =
            ascend nodeHash rightPath position steps right := congrArg Prod.fst hinput
        have hsibling : leftPath (position + steps) = rightPath (position + steps) :=
          congrArg Prod.snd hinput
        rcases ih hmid with ⟨hleaf, hpath⟩ | hcollision
        · left
          refine ⟨hleaf, ?_⟩
          intro offset hoffset
          by_cases hlt : offset < steps
          · exact hpath offset hlt
          · have heq : offset = steps := by omega
            simpa [heq] using hsibling
        · right
          obtain ⟨offset, hoffset, hne, heq⟩ := hcollision
          exact ⟨offset, Nat.lt_succ_of_lt hoffset, hne, heq⟩
      · right
        exact ⟨steps, Nat.lt_succ_self steps, hinput, by simpa [leftInput, rightInput, ascend] using hroot⟩

def IsXmssPathCollisionAt {α β : Type} (nodeHash : Nat → α → β → α)
    (leftPath rightPath : Nat → β) (left right : α) (level : Fin treeHeight) : Prop :=
  (ascend nodeHash leftPath 0 level.val left, leftPath level.val) ≠
    (ascend nodeHash rightPath 0 level.val right, rightPath level.val) ∧
  nodeHash level.val (ascend nodeHash leftPath 0 level.val left) (leftPath level.val) =
    nodeHash level.val (ascend nodeHash rightPath 0 level.val right) (rightPath level.val)

def HasXmssPathCollision {α β : Type} (nodeHash : Nat → α → β → α)
    (leftPath rightPath : Nat → β) (left right : α) : Prop :=
  ∃ level, IsXmssPathCollisionAt nodeHash leftPath rightPath left right level

/-- An alternative XMSS authentication path reaching the same root is identical or collides at one of 32 levels. -/
theorem sameXmssPath_or_hasCollision {α β : Type} (nodeHash : Nat → α → β → α)
    (leftPath rightPath : Nat → β) (left right : α)
    (hroot : ascend nodeHash leftPath 0 treeHeight left =
      ascend nodeHash rightPath 0 treeHeight right) :
    (left = right ∧ SamePathSegment leftPath rightPath 0 treeHeight) ∨
      HasXmssPathCollision nodeHash leftPath rightPath left right := by
  rcases samePath_or_hasNodeCollision nodeHash leftPath rightPath 0 treeHeight left right hroot with
    hsame | ⟨level, hlevel, hne, heq⟩
  · exact Or.inl hsame
  · refine Or.inr ⟨⟨level, hlevel⟩, ?_, ?_⟩
    · simpa using hne
    · simpa using heq

end XmssSecurity.Merkle
end

end

-- XmssSecurity/Proof/RandomOracle.lean
section

@[expose] public section

/-!
# A 256-bit oracle answer as two digest halves

A random-oracle answer is 256 bits, and the scheme keeps its low 128-bit half (`truncateHash`).
`hashOutputEquivDigestPair` splits an answer into an independent high half and that digest: a
uniform answer gives two independent uniform halves
(`evalDist_split_uniformHashOutput_eq_independent`) and a uniform digest
(`evalDist_truncate_uniformHashOutput`). Choosing the digest first and then a uniform high half
(`sampledHashOutputWithDigest`) is distributed as a uniform answer with its truncation
(`evalDist_sampledHashOutputWithDigest_eq_uniform`), which lets a proof program a digest in place
of an oracle answer. Exactly `2^128` answers truncate to a given digest (`card_matchingOutputs`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

theorem hashOutputBits_eq : hashOutputBits = digestBits + digestBits := by
  decide

/-- A 256-bit oracle output viewed as two digest halves; `truncateHash` keeps the low half. -/
def splitHashOutput (output : HashOutput) : BitVec (digestBits + digestBits) :=
  output.cast hashOutputBits_eq

end XmssSecurity

namespace XmssSecurity.Rom

theorem card_hashOutput : Fintype.card HashOutput = 2 ^ hashOutputBits := by
  simp

def joinDigest (high low : Digest) : HashOutput :=
  (high ++ low).cast hashOutputBits_eq.symm

def highDigest (output : HashOutput) : Digest :=
  (splitHashOutput output).extractLsb' digestBits digestBits

def digestFiberEquiv (target : Digest) :
    Digest ≃ {output : HashOutput // truncateHash output = target} where
  toFun high := ⟨joinDigest high target, by
    change BitVec.extractLsb' 0 digestBits (high ++ target) = target
    exact BitVec.extractLsb'_append_eq_right⟩
  invFun output := highDigest output.val
  left_inv high := by
    change BitVec.extractLsb' digestBits digestBits (high ++ target) = high
    exact BitVec.extractLsb'_append_eq_left
  right_inv output := by
    apply Subtype.ext
    calc
      joinDigest (highDigest output.val) target =
          joinDigest (highDigest output.val) (truncateHash output.val) := by
        rw [output.property]
      _ = (splitHashOutput output.val).cast hashOutputBits_eq.symm :=
        congrArg (BitVec.cast hashOutputBits_eq.symm)
          (BitVec.extractLsb'_append_extractLsb' (x := splitHashOutput output.val))
      _ = output.val := by simp [splitHashOutput]

/-- A 256-bit random-oracle answer is equivalently an independent high half and the 128-bit digest used by XMSS. -/
def hashOutputEquivDigestPair : HashOutput ≃ Digest × Digest where
  toFun output := (highDigest output, truncateHash output)
  invFun halves := joinDigest halves.1 halves.2
  left_inv output := by
    calc
      joinDigest (highDigest output) (truncateHash output) =
          (splitHashOutput output).cast hashOutputBits_eq.symm :=
        congrArg (BitVec.cast hashOutputBits_eq.symm)
          (BitVec.extractLsb'_append_extractLsb' (x := splitHashOutput output))
      _ = output := by simp [splitHashOutput]
  right_inv halves := by
    apply Prod.ext
    · change BitVec.extractLsb' digestBits digestBits (halves.1 ++ halves.2) = halves.1
      exact BitVec.extractLsb'_append_eq_left
    · change BitVec.extractLsb' 0 digestBits (halves.1 ++ halves.2) = halves.2
      exact BitVec.extractLsb'_append_eq_right

noncomputable def independentDigestHalves : ProbComp (Digest × Digest) := do
  let high ← $ᵗ Digest
  let low ← $ᵗ Digest
  return (high, low)

/-- Splitting a uniform 256-bit answer gives two independent uniform 128-bit halves. -/
theorem evalDist_split_uniformHashOutput_eq_independent :
    (hashOutputEquivDigestPair <$> ($ᵗ HashOutput)) =ᵈ independentDigestHalves := by
  calc
    (hashOutputEquivDigestPair <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ (Digest × Digest)) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective
        hashOutputEquivDigestPair.bijective
    _ =ᵈ independentDigestHalves := by
      unfold independentDigestHalves
      rw [SampleableType.uniformSample_prod_eq_bind]

/-- Truncating a uniform 256-bit answer gives a uniform XMSS digest. -/
theorem evalDist_truncate_uniformHashOutput :
    (truncateHash <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ Digest) := by
  calc
    (truncateHash <$> ($ᵗ HashOutput)) =ᵈ
        (Prod.snd <$> (hashOutputEquivDigestPair <$> ($ᵗ HashOutput))) := by
      simp [Functor.map_map, hashOutputEquivDigestPair]
    _ =ᵈ (Prod.snd <$> independentDigestHalves) :=
      evalDist_split_uniformHashOutput_eq_independent.map _
    _ =ᵈ ($ᵗ Digest) := by
      unfold independentDigestHalves
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply, bind_pure]
      exact OracleComp.EvalDistEq.bind_const _ _

/-- Sample a 256-bit oracle answer whose low XMSS digest is fixed while its high half remains uniform. -/
noncomputable def sampleHashOutputWithDigest (target : Digest) :
    ProbComp HashOutput :=
  (fun high => hashOutputEquivDigestPair.symm (high, target)) <$>
    ($ᵗ Digest)

@[simp]
noncomputable def sampledHashOutputWithDigest :
    ProbComp (Digest × HashOutput) := do
  let low ← $ᵗ Digest
  let output ← sampleHashOutputWithDigest low
  return (low, output)

/-- A programmed answer together with its chosen low digest has the same joint distribution as a uniform answer together with its truncation. -/
theorem evalDist_sampledHashOutputWithDigest_eq_uniform :
    sampledHashOutputWithDigest =ᵈ ((fun output : HashOutput => (truncateHash output, output)) <$>
        ($ᵗ HashOutput)) := by
  calc
    (sampledHashOutputWithDigest) =ᵈ
        ($ᵗ Digest >>= fun high =>
          $ᵗ Digest >>= fun low =>
            pure (low, hashOutputEquivDigestPair.symm (high, low))) := by
      unfold sampledHashOutputWithDigest sampleHashOutputWithDigest
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ ((fun halves : Digest × Digest =>
          (halves.2, hashOutputEquivDigestPair.symm halves)) <$>
        independentDigestHalves) := by
      simp [independentDigestHalves, map_eq_bind_pure_comp, bind_assoc]
    _ =ᵈ ((fun halves : Digest × Digest =>
          (halves.2, hashOutputEquivDigestPair.symm halves)) <$>
        (hashOutputEquivDigestPair <$> ($ᵗ HashOutput))) :=
      evalDist_split_uniformHashOutput_eq_independent.symm.map _
    _ =ᵈ ((fun output : HashOutput => (truncateHash output, output)) <$>
        ($ᵗ HashOutput)) := by
      have hfunction :
          (fun halves : Digest × Digest =>
            (halves.2, hashOutputEquivDigestPair.symm halves)) ∘
              hashOutputEquivDigestPair =
            (fun output : HashOutput => (truncateHash output, output)) := by
        funext output
        apply Prod.ext
        · rfl
        · exact hashOutputEquivDigestPair.symm_apply_apply output
      rw [Functor.map_map]
      exact .of_eq (congrArg (· <$> ($ᵗ HashOutput)) hfunction)


/-- A programmed low digest and its independent high half may be replaced by one ordinary random-oracle output inside any continuation. -/
theorem evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind {α : Type _}
    (continuation : Digest × HashOutput → ProbComp α) :
    (sampledHashOutputWithDigest >>= continuation) =ᵈ
      ($ᵗ HashOutput >>= fun output =>
        continuation (truncateHash output, output)) := by
  calc
    (sampledHashOutputWithDigest >>= continuation) =ᵈ
        (((fun output : HashOutput => (truncateHash output, output)) <$>
          ($ᵗ HashOutput)) >>= continuation) :=
      evalDist_sampledHashOutputWithDigest_eq_uniform.bind_left _

    _ =ᵈ ($ᵗ HashOutput >>= fun output =>
          continuation (truncateHash output, output)) := by
      simp [map_eq_bind_pure_comp, bind_assoc]

def matchingOutputs (target : Digest) : Finset HashOutput :=
  Finset.univ.filter (truncateHash · = target)

theorem card_matchingOutputs (target : Digest) :
    (matchingOutputs target).card = 2 ^ digestBits := by
  rw [show matchingOutputs target = Finset.univ.filter (truncateHash · = target) from rfl]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (digestFiberEquiv target)).symm.trans (by simp)

end XmssSecurity.Rom
end

end

-- XmssSecurity/Proof/RandomizedStatement.lean
section

@[expose] public section

/-!
# The model's SUF-CMA game

`romImpl` answers hash queries by the lazy random oracle and forwards uniform sampling. A `Scheme`
has key generation, a signer and a verifier; an `Adversary` gets the public key, the random oracle
and the logged `signingOracle`. `forgeAdvantage` is the probability, from an empty cache, that the
adversary's forgery verifies with a valid transcript that does not contain it, and `countedRomImpl`
counts each hash call.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

namespace Concrete

abbrev digestBytes (value : Digest) : HashInput := bytesLE 16 value

abbrev messageBytes (message : Message) : HashInput := bytesLE 32 message

abbrev randomnessBytes (randomness : Randomness) : HashInput := bytesLE 16 randomness

end Concrete

/-- The random-oracle semantics: hash queries are answered lazily and consistently by uniform sampling and cached; uniform-sampling queries are forwarded unchanged. -/
noncomputable def romImpl : QueryImpl OracleWorld (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec +
    (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))

/-- The interface of a synchronized signature scheme in the random-oracle experiment. -/
structure Scheme (Key : Type := Seeded.SecretKey) where
  keygen : OracleComp OracleWorld (PublicKey × Key)
  sign : Key → LeafIndex → Message → OracleComp OracleWorld (Option Signature)
  verify : PublicKey → LeafIndex → Message → Signature → OracleComp OracleWorld Bool

/-- A classical adaptive adversary. After receiving the public key, it may query the shared random oracle, request signatures, and finally return a claimed forgery. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningSpec) Forgery

/-- The signing oracle used in the game. It records every request and response while forwarding the request to the scheme's signer. -/
def signingOracle {Key : Type} (scheme : Scheme Key) (sk : Key) :
    QueryImpl SigningSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.withLogging fun request => scheme.sign sk request.leafIndex request.message

/-- Forward the shared random oracle and uniform sampling to the adversary unchanged, alongside the logged signing oracle. -/
def forwardOracles :
    QueryImpl OracleWorld (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  fun input => liftM (OracleWorld.query input)

noncomputable def Seeded.gameRest {Key : Type} (randomizedScheme : Scheme Key) (adversary : Adversary)
    (pk : PublicKey) (sk : Key) : OracleComp OracleWorld Bool := do
  let ((forgery, log) : Forgery × QueryLog SigningSpec) ←
    (simulateQ (forwardOracles + signingOracle randomizedScheme sk) (adversary.main pk)).run
  let verified ← randomizedScheme.verify pk forgery.leafIndex forgery.message forgery.signature
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- Key generation, followed by the adversary and final verification. -/
noncomputable def gameCore {Key : Type} (scheme : Scheme Key) (adversary : Adversary) :
    OracleComp OracleWorld Bool := do
  let (pk, sk) ← scheme.keygen
  Seeded.gameRest scheme adversary pk sk

/-- Success probability from an empty random-oracle cache. -/
noncomputable def forgeAdvantage {Key : Type} (scheme : Scheme Key) (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let x ← (simulateQ romImpl (gameCore scheme adversary)).run' ∅}[x = true]

/-- Count one per hash call, including cache hits, and zero per uniform sample. -/
noncomputable def countedRomImpl :=
  romImpl.withAddCost (fun | .inl _ => (0 : Nat) | .inr _ => 1)

end XmssSecurity
end

end

-- XmssSecurity/Proof/ConsistentQueryBound.lean
section

@[expose] public section

/-!
# A hash query bound along the lazy random oracle's runs

`countHashQueries` counts a computation's hash queries, and `HashQueryBound computation cache q`
says that every run of it under the lazy random oracle from `cache` makes at most `q` of them. The
bound splits over a bind (`hashQueryBound_bind`, `hashQueryBound_query_bind`): the head's runs stay
within `q`, and each continuation within what is left from the cache the head ends in. Sampling
costs nothing (`hashQueryBound_of_sampling_bind`).
-/

namespace XmssSecurity

open OracleComp OracleSpec

noncomputable def countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    OracleComp OracleWorld (α × Nat) :=
  QueryCounting.counted (fun input : OracleWorld.Domain => input matches .inr _) computation

def HashQueryBound {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (q : Nat) : Prop :=
  ∀ result ∈ support ((simulateQ romImpl (countHashQueries computation)).run' cache), result.2 ≤ q

theorem countHashQueries_pure {α : Type} (value : α) :
    countHashQueries (pure value) = pure (value, 0) := rfl

theorem countHashQueries_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) :
    countHashQueries (liftM (OracleWorld.query input) >>= next) = (do
      let answer ← liftM (OracleWorld.query input)
      let result ← countHashQueries (next answer)
      pure (result.1, (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0) + result.2)) := rfl

theorem countHashQueries_bind {α β : Type} (first : OracleComp OracleWorld α)
    (next : α → OracleComp OracleWorld β) :
    countHashQueries (first >>= next) = (do
      let a ← countHashQueries first
      let b ← countHashQueries (next a.1)
      pure (b.1, a.2 + b.2)) :=
  QueryCounting.counted_bind (fun input : OracleWorld.Domain => input matches .inr _) first next

theorem probComp_support_nonempty {α : Type} (computation : ProbComp α) :
    (support computation).Nonempty := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact ⟨value, by simp⟩
  | query_bind input next ih =>
      obtain ⟨value, hv⟩ := ih default
      exact ⟨value, (mem_support_bind_iff _ _ _).mpr ⟨default, mem_support_query input default, hv⟩⟩

theorem hashQueryBound_iff_run {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (q : Nat) :
    HashQueryBound computation cache q ↔
      ∀ result ∈ support ((simulateQ romImpl (countHashQueries computation)).run cache), result.1.2 ≤ q := by
  simp only [HashQueryBound, StateT.run'_eq, support_map, Set.forall_mem_image]

theorem hashQueryBound_bind {α β : Type} (first : OracleComp OracleWorld α)
    (next : α → OracleComp OracleWorld β) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound (first >>= next) cache q)
    (result : (α × Nat) × QueryCache HashSpec)
    (hresult : result ∈ support ((simulateQ romImpl (countHashQueries first)).run cache)) :
    result.1.2 ≤ q ∧ HashQueryBound (next result.1.1) result.2 (q - result.1.2) := by
  rw [hashQueryBound_iff_run] at hbound ⊢
  simp only [countHashQueries_bind, simulateQ_bind, StateT.run_bind,
    bind_pure_comp, simulateQ_map, StateT.run_map] at hbound
  have hsum : ∀ tail ∈ support ((simulateQ romImpl (countHashQueries (next result.1.1))).run result.2),
      result.1.2 + tail.1.2 ≤ q := by
    intro tail htail
    apply hbound ((tail.1.1, result.1.2 + tail.1.2), tail.2)
    rw [mem_support_bind_iff]
    refine ⟨result, hresult, ?_⟩
    rw [support_map]
    exact ⟨tail, htail, rfl⟩
  obtain ⟨tail, htail⟩ := probComp_support_nonempty
    ((simulateQ romImpl (countHashQueries (next result.1.1))).run result.2)
  exact ⟨(Nat.le_add_right _ _).trans (hsum tail htail), fun tail ht => by have := hsum tail ht; omega⟩

theorem countHashQueries_lift_prob {α : Type} (computation : ProbComp α) :
    countHashQueries (liftM computation : OracleComp OracleWorld α) =
      (fun value => (value, 0)) <$> (liftM computation : OracleComp OracleWorld α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, countHashQueries_pure, map_pure]
  | query_bind input next ih =>
      rw [liftM_bind]
      change countHashQueries (liftM (OracleWorld.query (.inl input)) >>= _) = _
      simp only [countHashQueries_query_bind, ih, map_bind, bind_pure_comp, Functor.map_map]
      rfl

theorem hashQueryBound_of_sampling_bind {α β : Type} (first : ProbComp α)
    (next : α → OracleComp OracleWorld β) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound ((liftM first : OracleComp OracleWorld α) >>= next) cache q)
    (value : α) (hvalue : value ∈ support first) : HashQueryBound (next value) cache q := by
  have hrun : ((value, 0), cache) ∈
      support ((simulateQ romImpl (countHashQueries (liftM first : OracleComp OracleWorld α))).run cache) := by
    rw [countHashQueries_lift_prob, simulateQ_map, StateT.run_map, romImpl,
      QueryImpl.simulateQ_add_liftM_left, unifFwdImpl.simulateQ_run]
    simp only [Functor.map_map, support_map]
    exact ⟨value, hvalue, rfl⟩
  exact (hashQueryBound_bind _ next cache q hbound _ hrun).2

theorem simulateQ_countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    simulateQ romImpl (countHashQueries computation) = (simulateQ countedRomImpl computation).run := by
  rw [countHashQueries, QueryCounting.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp [countedRomImpl, QueryImpl.withAddCost_apply]

theorem countHashQueries_forget {α : Type} (computation : OracleComp OracleWorld α) :
    Prod.fst <$> countHashQueries computation = computation :=
  QueryCounting.counted_forget _ computation

theorem HashQueryBound.mono {α : Type} {computation : OracleComp OracleWorld α}
    {cache : QueryCache HashSpec} {q r : Nat} (hbound : HashQueryBound computation cache q)
    (hle : q ≤ r) : HashQueryBound computation cache r :=
  fun result hr => (hbound result hr).trans hle

theorem hashQueryBound_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) (cache : QueryCache HashSpec) (q : Nat)
    (hbound : HashQueryBound (liftM (OracleWorld.query input) >>= next) cache q)
    (result : OracleWorld.Range input × QueryCache HashSpec)
    (hr : result ∈ support ((romImpl input).run cache)) :
    (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0) ≤ q ∧
      HashQueryBound (next result.1) result.2 (q - (if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0)) := by
  apply hashQueryBound_bind _ next cache q hbound
    ((result.1, if (fun input : OracleWorld.Domain => input matches .inr _) input then 1 else 0), result.2)
  rw [← bind_pure (liftM (OracleWorld.query input)), countHashQueries_query_bind]
  simp only [countHashQueries_pure, map_pure, Nat.add_zero, bind_pure_comp,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map]
  exact ⟨result, hr, by cases input <;> rfl⟩

end XmssSecurity
end

end
