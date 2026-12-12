module

public import LeanSphincs.Model.RandomPermutationModel
public import Common.QueryCost

@[expose] public section

/-! # Worst-case query costs: the algebra of `QueryCostAtMost` -/

open OracleComp OracleSpec

namespace leanSphincs.Transfer

open Model

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α β : Type}

theorem isWeightBound_query_bind_iff (w : ι → ℕ) (t : ι) (k : spec t → OracleComp spec α)
    (Q : ℕ) : QueryCostAtMost (liftM (spec.query t) >>= k) w Q ↔
      w t ≤ Q ∧ ∀ u, QueryCostAtMost (k u) w (Q - w t) :=
  isQueryBound_query_bind_iff t k Q _ _

theorem isWeightBound_pure (a : α) (w : ι → ℕ) (Q : ℕ) :
    QueryCostAtMost (pure a : OracleComp spec α) w Q := trivial

theorem isWeightBound_query (w : ι → ℕ) (t : ι) :
    QueryCostAtMost (liftM (spec.query t) : OracleComp spec (spec.Range t)) w (w t) :=
  (isQueryBound_query_iff t _ _ _).mpr le_rfl

theorem isWeightBound_map (f : α → β) {oa : OracleComp spec α} {w : ι → ℕ} {Q : ℕ}
    (h : QueryCostAtMost oa w Q) : QueryCostAtMost (f <$> oa) w Q := by
  have := h.bind (fun a ↦ isWeightBound_pure (f a) w 0)
  rwa [Nat.add_zero, bind_pure_comp] at this

theorem isWeightBound_run_simulateQ (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (w : ι → ℕ) (w' : ι' → ℕ) (hstep : ∀ t s, QueryCostAtMost ((impl t).run s) w' (w t))
    {oa : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost oa w Q) (s : σ) :
    QueryCostAtMost ((simulateQ impl oa).run s) w' Q := by
  induction oa using OracleComp.inductionOn generalizing Q s with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    exact ((hstep t s).bind fun z ↦ ih z.1 (h.2 z.1) z.2).mono (by omega)

theorem isWeightBound_liftM_probComp {hs : OracleSpec.{0, 0} ι}
    (w : (unifSpec + hs).Domain → ℕ) (hw : ∀ n, w (.inl n) = 0) (p : ProbComp α) :
    QueryCostAtMost (liftM p : OracleComp (unifSpec + hs) α) w 0 := by
  change QueryCostAtMost (OracleComp.liftComp p (unifSpec + hs)) w 0
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change QueryCostAtMost (liftM ((unifSpec + hs).query (.inl n)) >>= fun u ↦
      OracleComp.liftComp (k u) (unifSpec + hs)) w 0
    exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨(hw n).le, fun u ↦ by
      rw [hw n]; exact ih u⟩

end leanSphincs.Transfer
