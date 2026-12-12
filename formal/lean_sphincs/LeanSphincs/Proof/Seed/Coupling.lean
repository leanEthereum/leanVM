module

public import LeanSphincs.Proof.Seed.Model
public import LeanSphincs.Proof.Reduction.OneOracle
public import LeanSphincs.Proof.Base.Prelude
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
public import LeanSphincs.Proof.Scheme.RandomOracle

@[expose] public section

/-! Sampling tools of the seed model: a map with equal fibres preserves uniformity, a query of the random
oracle may be sampled early, and the hash calls of a run are counted (`countHashQueries`). -/

open OracleComp OracleSpec

namespace leanSphincs.Security.SeedCoupling

variable [Params]

theorem evalDist_independent_uniform_pair
    {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [SampleableType (α × β)] :
    (do
      let left ← $ᵗ α
      let right ← $ᵗ β
      pure (left, right)) =ᵈ ($ᵗ (α × β)) := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [SampleableType.prEvent_uniformSample_inst_irrel _ (instSampleableTypeProd α β) p,
    SampleableType.prEvent_uniformSample_prod]
  simp only [prEvent_norm]

open SeedModel Completeness

set_option backward.isDefEq.respectTransparency false

theorem evalDist_map_uniform_of_fiber {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    [DecidableEq B] [SampleableType A] [SampleableType B] (g : A → B) (k : ℕ)
    (hk : ∀ b, (Finset.univ.filter fun a => g a = b).card = k) :
    (g <$> ($ᵗ A : ProbComp A)) =ᵈ ($ᵗ B : ProbComp B) := by
  have hcard : Fintype.card A = Fintype.card B * k := by
    have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)
    rw [Finset.card_univ] at h
    rw [h]
    simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hk0 : k ≠ 0 := by
    intro h0
    have hpos : 0 < Fintype.card A := Fintype.card_pos
    rw [hcard, h0, Nat.mul_zero] at hpos
    exact lt_irrefl 0 hpos
  refine OracleComp.evalDistEq_of_forall_prEvent_eq_output fun b => ?_
  rw [prEvent_map, SampleableType.prEvent_uniformSample, hk,
    SampleableType.prEvent_uniformSample_eq_singleton, hcard, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk0) (ENNReal.natCast_ne_top _), mul_one]

theorem run'_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) :
    (simulateQ romImpl (liftM (OracleWorld.query input) >>= next)).run' cache =
      ((romImpl input).run cache >>= fun result =>
        (simulateQ romImpl (next result.1)).run' result.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem cacheQuery_comm (cache : QueryCache HashSpec) (left right : HashInput)
    (h : left ≠ right) (a b : HashOutput) :
    (cache.cacheQuery left a).cacheQuery right b = (cache.cacheQuery right b).cacheQuery left a := by
  refine QueryCache.ext fun input => ?_
  by_cases hl : input = left
  · subst input
    simp [QueryCache.cacheQuery_of_ne, h]
  · by_cases hr : input = right
    · subst input
      simp [QueryCache.cacheQuery_of_ne, hl]
    · simp [QueryCache.cacheQuery_of_ne, hl, hr]

theorem evalDist_presample_fresh {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) (hfresh : cache target = none) :
    ((simulateQ romImpl computation).run' cache) =ᵈ (do
      let output ← $ᵗ HashOutput
      (simulateQ romImpl computation).run' (cache.cacheQuery target output)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind input next ih =>
      cases input with
      | inl input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inl input)) >>= next)).run' cache =
                ((liftM (unifSpec.query input) : ProbComp _) >>= fun answer =>
                  (simulateQ romImpl (next answer)).run' cache) := by
            rw [run'_query_bind]
            change (((fun answer => (answer, cache)) <$> (liftM (unifSpec.query input) : ProbComp _)) >>= _) = _
            exact bind_map_left (m := ProbComp) (fun answer => (answer, cache))
              (liftM (unifSpec.query input) : ProbComp _)
              (fun result => (simulateQ romImpl (next result.1)).run' result.2)
          rw [hrun]
          refine EvalDistEq.trans (my := do
            let answer ← (liftM (unifSpec.query input) : ProbComp _)
            let output ← $ᵗ HashOutput
            (simulateQ romImpl (next answer)).run' (cache.cacheQuery target output)) ?_ ?_
          · exact EvalDistEq.bind_right _ (fun answer => ih answer cache hfresh)
          · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_right _ fun output => ?_)
            rw [hrun]
      | inr input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inr input)) >>= next)).run' cache =
                ((randomOracle (spec := HashSpec) input).run cache >>= fun result =>
                  (simulateQ romImpl (next result.1)).run' result.2) := run'_query_bind _ _ _
          by_cases heq : input = target
          · subst target
            rw [hrun, QueryImpl.withCaching_run_none _ hfresh, bind_map_left]
            refine EvalDistEq.bind_right _ fun output => ?_
            rw [hrun, QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self _ _ _), pure_bind]
          · have hfresh' (output : HashOutput) : (cache.cacheQuery input output) target = none := by
              rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm heq), hfresh]
            cases hinput : cache input with
            | some answer =>
                rw [hrun, QueryImpl.withCaching_run_some _ hinput, pure_bind]
                refine (ih answer cache hfresh).trans (EvalDistEq.bind_right _ fun output => ?_)
                rw [hrun, QueryImpl.withCaching_run_some _ (by
                  rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), pure_bind]
            | none =>
                rw [hrun, QueryImpl.withCaching_run_none _ hinput, bind_map_left]
                refine EvalDistEq.trans (my := do
                  let answer ← $ᵗ HashOutput
                  let output ← $ᵗ HashOutput
                  (simulateQ romImpl (next answer)).run' ((cache.cacheQuery input answer).cacheQuery target output))
                  ?_ ?_
                · exact EvalDistEq.bind_right _ (fun answer => ih answer _ (hfresh' answer))
                · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
                    (EvalDistEq.bind_right _ fun output => ?_)
                  rw [hrun, QueryImpl.withCaching_run_none _ (by
                    rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), bind_map_left]
                  refine EvalDistEq.bind_right _ fun answer => ?_
                  rw [cacheQuery_comm cache input target heq]

theorem evalDist_presample_query {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) :
    ((simulateQ romImpl computation).run' cache) =ᵈ ((randomOracle (spec := HashSpec) target).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  cases hc : cache target with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
      exact evalDist_presample_fresh computation cache target hc
  | some output =>
      rw [QueryImpl.withCaching_run_some _ hc, pure_bind]

theorem evalDist_presample_computation {α β : Type} (computation : OracleComp OracleWorld α)
    (preparation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) :
    ((simulateQ romImpl computation).run' cache) =ᵈ ((simulateQ romImpl preparation).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  induction preparation using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      refine EvalDistEq.trans (my := (romImpl input).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) ?_ ?_
      · cases input with
        | inl input =>
            have hstep : (romImpl (Sum.inl input)).run cache =
                (fun answer => (answer, cache)) <$> (liftM (unifSpec.query input) : ProbComp _) := rfl
            rw [hstep, bind_map_left]
            exact (OracleComp.EvalDistEq.bind_const _ _).symm
        | inr input => exact evalDist_presample_query computation cache input
      · exact EvalDistEq.bind_right _ (fun result => ih result.1 result.2)

/-- The computation with the count of its hash calls, cached calls included; private draws are free. -/
noncomputable def countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    OracleComp OracleWorld (α × Nat) :=
  QueryCap.counted (fun input : OracleWorld.Domain => input matches .inr _) computation

theorem simulateQ_countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    simulateQ romImpl (countHashQueries computation) = (simulateQ countedOracle computation).run := by
  rw [countHashQueries, QueryCap.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp only [countedOracle, QueryImpl.withAddCost_apply] <;> rfl

theorem countHashQueries_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) :
    countHashQueries (liftM (OracleWorld.query input) >>= next) = (do
      let answer ← liftM (OracleWorld.query input)
      let result ← countHashQueries (next answer)
      pure (result.1, (if (fun query : OracleWorld.Domain => query matches .inr _) input then 1 else 0) + result.2)) := rfl

theorem countHashQueries_lift_prob {α : Type} (computation : ProbComp α) :
    countHashQueries (liftM computation : OracleComp OracleWorld α) =
      (fun value => (value, 0)) <$> (liftM computation : OracleComp OracleWorld α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [liftM_bind]
      change countHashQueries (liftM (OracleWorld.query (.inl input)) >>= _) = _
      simp only [countHashQueries_query_bind, ih, map_bind, bind_pure_comp, Functor.map_map]
      rfl

theorem countHashQueries_sampling_bind {α β : Type} (sampling : ProbComp α)
    (next : α → OracleComp OracleWorld β) :
    countHashQueries ((liftM sampling : OracleComp OracleWorld α) >>= next) =
      (liftM sampling : OracleComp OracleWorld α) >>= fun value => countHashQueries (next value) := by
  rw [countHashQueries, QueryCap.counted_bind]
  change (countHashQueries (liftM sampling : OracleComp OracleWorld α) >>= _) = _
  rw [countHashQueries_lift_prob, bind_map_left]
  simp only [Nat.zero_add, Prod.mk.eta, bind_pure]
  rfl

theorem evalDist_seeded {α : Type} (next : MasterSeed → OracleComp OracleWorld α) :
    ((simulateQ romImpl ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>= next)).run' ∅) =ᵈ
      (sampleMasterSeed >>= fun seed => (simulateQ romImpl (next seed)).run' ∅) := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_lift_prob, bind_map_left, map_bind,
    EvalDistEq.refl]

theorem evalDist_seeded_counted {α : Type} (next : MasterSeed → OracleComp OracleWorld α) :
    ((simulateQ countedOracle
      ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>= next)).run.run' ∅) =ᵈ
      (sampleMasterSeed >>= fun seed => (simulateQ countedOracle (next seed)).run.run' ∅) := by
  rw [← simulateQ_countHashQueries, countHashQueries_sampling_bind]
  simpa only [simulateQ_countHashQueries] using
    evalDist_seeded (fun seed => countHashQueries (next seed))

end leanSphincs.Security.SeedCoupling
