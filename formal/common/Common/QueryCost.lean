module

public import Common.RandomPermutation
public import VCVio.OracleComp.QueryTracking.WriterCost

@[expose] public section

/-!
# Worst-case query costs

The algebra of `QueryCostAtMost`, VCVio's generalized query bound with budget `ℕ`, a query `t`
allowed when `w t ≤ b` and costing `w t`: through a query, a bind, a map, a larger budget, a
smaller weight and a stateful simulation (`isWeightBound_run_simulateQ`); a bound on a `0/1`
weight bounds the queries it counts (`isQueryBoundP_of_costAtMost`).

`QueryCount.counted selected` pairs a computation's result with the number of its queries that
satisfy `selected`. Simulated, it is the cost of the implementation charging one per selected query
(`simulate_withCost`); it leaves the result unchanged (`counted_forget`) and adds over a bind
(`counted_bind`).
-/

open OracleComp OracleSpec

namespace Common

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α β : Type}

theorem isWeightBound_query_bind_iff (w : ι → ℕ) (t : ι) (k : spec t → OracleComp spec α)
    (Q : ℕ) : QueryCostAtMost (liftM (spec.query t) >>= k) w Q ↔
      w t ≤ Q ∧ ∀ u, QueryCostAtMost (k u) w (Q - w t) :=
  isQueryBound_query_bind_iff t k Q _ _

theorem isWeightBound_pure (a : α) (w : ι → ℕ) (Q : ℕ) :
    QueryCostAtMost (pure a : OracleComp spec α) w Q := trivial

/-- A larger budget is still a bound. -/
theorem QueryCostAtMost.mono {oa : OracleComp spec α} {w : ι → ℕ} {Q Q' : ℕ}
    (h : QueryCostAtMost oa w Q) (hQ : Q ≤ Q') : QueryCostAtMost oa w Q' := by
  induction oa using OracleComp.inductionOn generalizing Q Q' with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    exact ⟨h.1.trans hQ, fun u ↦ ih u (h.2 u) (by omega)⟩

/-- Nothing weighs nothing. -/
theorem QueryCostAtMost.zero_weight (oa : OracleComp spec α) :
    QueryCostAtMost oa (fun _ ↦ 0) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff]
    exact ⟨le_rfl, fun u ↦ ih u⟩

/-- **Two weights' bounds add.** -/
theorem QueryCostAtMost.add_weight {oa : OracleComp spec α} {w₁ w₂ : ι → ℕ} {a b : ℕ}
    (h₁ : QueryCostAtMost oa w₁ a) (h₂ : QueryCostAtMost oa w₂ b) :
    QueryCostAtMost oa (fun t ↦ w₁ t + w₂ t) (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a b with
  | pure x => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h₁ h₂ ⊢
    exact ⟨by omega, fun u ↦ (ih u (h₁.2 u) (h₂.2 u)).mono (by omega)⟩

/-- Weight bounds add along a bind. -/
theorem QueryCostAtMost.bind {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {w : ι → ℕ} {a b : ℕ} (ha : QueryCostAtMost oa w a) (hb : ∀ x, QueryCostAtMost (ob x) w b) :
    QueryCostAtMost (oa >>= ob) w (a + b) :=
  isQueryBound_bind (· + ·)
    (fun t b₁' b₂' b h ↦ ⟨le_add_left h, le_add_right h⟩)
    (fun t b₁' b₂' b h ↦ ⟨by omega, by omega⟩) ha hb

/-- A single query is bounded by its weight. -/
theorem isWeightBound_query (w : ι → ℕ) (t : ι) :
    QueryCostAtMost (liftM (spec.query t) : OracleComp spec (spec.Range t)) w (w t) :=
  (isQueryBound_query_iff t _ _ _).mpr le_rfl

theorem isWeightBound_map (f : α → β) {oa : OracleComp spec α} {w : ι → ℕ} {Q : ℕ}
    (h : QueryCostAtMost oa w Q) : QueryCostAtMost (f <$> oa) w Q := by
  have := h.bind (fun a ↦ isWeightBound_pure (f a) w 0)
  rwa [Nat.add_zero, bind_pure_comp] at this

/-- A smaller weight keeps a bound. -/
theorem QueryCostAtMost.mono_weight {oa : OracleComp spec α} {w w' : ι → ℕ} {Q : ℕ}
    (h : QueryCostAtMost oa w' Q) (hw : ∀ t, w t ≤ w' t) : QueryCostAtMost oa w Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    exact ⟨(hw t).trans h.1, fun u ↦ (ih u (h.2 u)).mono (by have := hw t; omega)⟩

/-- **Weight bounds through a stateful simulation**: if every step of `impl` from every state
weighs at most the query's weight, a simulated run weighs at most the computation's bound. -/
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

/-- **Coins weigh nothing**: a lifted coin computation weighs nothing when coins do. -/
theorem isWeightBound_liftM_probComp {hs : OracleSpec.{0, 0} ι}
    (w : (unifSpec + hs).Domain → ℕ) (hw : ∀ n, w (.inl n) = 0) (p : ProbComp α) :
    QueryCostAtMost (liftM p : OracleComp (unifSpec + hs) α) w 0 := by
  change QueryCostAtMost (OracleComp.liftComp p (unifSpec + hs)) w 0
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change QueryCostAtMost (liftM ((unifSpec + hs).query (.inl n)) >>= fun u ↦
      OracleComp.liftComp (k u) (unifSpec + hs)) w 0
    exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨(hw n).le, fun u ↦ by
      rw [hw n]; exact ih u⟩

/-- A bound on a `0/1` weight is a bound on the number of queries it counts. -/
theorem isQueryBoundP_of_costAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (p : ι → Prop) [DecidablePred p] (w : ι → ℕ) (hw : ∀ t, w t = if p t then 1 else 0) :
    ∀ {oa : OracleComp spec α} {n : ℕ}, QueryCostAtMost oa w n → IsQueryBoundP oa p n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure x => intro n _; trivial
  | query_bind t k ih =>
    intro n h
    rw [isWeightBound_query_bind_iff] at h
    rw [isQueryBoundP_query_bind_iff]
    have hk := fun u ↦ ih u (h.2 u)
    rw [hw t] at h hk
    by_cases hp : p t
    · simp only [hp, ite_true] at h hk ⊢
      exact ⟨Or.inr (by omega), hk⟩
    · simp only [hp, ite_false, Nat.sub_zero, not_false_eq_true, true_or, true_and] at h hk ⊢
      exact hk

/-- **A weight's bound scales.** -/
theorem QueryCostAtMost.mul_weight {oa : OracleComp spec α} {w : ι → ℕ} {a : ℕ} (k : ℕ)
    (h : QueryCostAtMost oa w a) : QueryCostAtMost oa (fun t ↦ k * w t) (k * a) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => trivial
  | query_bind t k' ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    refine ⟨Nat.mul_le_mul_left k h.1, fun u ↦ ?_⟩
    rw [← Nat.mul_sub]
    exact ih u (h.2 u)

/-- Weight bounds add along a bind whose continuation is bounded on the support. -/
theorem QueryCostAtMost.bind_of_support {w : ι → ℕ} {α β : Type} {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} {a b : ℕ} (ha : QueryCostAtMost oa w a)
    (hb : ∀ x ∈ support oa, QueryCostAtMost (ob x) w b) : QueryCostAtMost (oa >>= ob) w (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x =>
    simpa using (hb x (by simp)).mono (Nat.le_add_left b a)
  | query_bind t k ih =>
    rw [bind_assoc, isWeightBound_query_bind_iff]
    rw [isWeightBound_query_bind_iff] at ha
    refine ⟨ha.1.trans (Nat.le_add_right _ _), fun u ↦ ?_⟩
    refine (ih u (ha.2 u) fun x hx ↦ hb x ?_).mono (by omega)
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, hx⟩

namespace QueryCount

variable {Index : Type} {spec : OracleSpec Index} {Result Next : Type}
  (selected : Index → Prop) [DecidablePred selected]

/-- The computation's result and the number of its queries that satisfy `selected`. -/
noncomputable def counted (computation : OracleComp spec Result) : OracleComp spec (Result × Nat) :=
  OracleComp.construct (fun result => pure (result, 0))
    (fun input _ next => do
      let answer ← liftM (spec.query input)
      let result ← next answer
      pure (result.1, (if selected input then 1 else 0) + result.2)) computation

theorem counted_pure (result : Result) :
    counted selected (pure result : OracleComp spec Result) = pure (result, 0) := rfl

theorem counted_query_bind (input : spec.Domain) (next : spec.Range input → OracleComp spec Result) :
    counted selected (liftM (spec.query input) >>= next) = (do
      let answer ← liftM (spec.query input)
      let result ← counted selected (next answer)
      pure (result.1, (if selected input then 1 else 0) + result.2)) := rfl

theorem counted_query (input : spec.Domain) :
    counted selected (liftM (spec.query input)) =
      (fun answer => (answer, if selected input then 1 else 0)) <$>
        (liftM (spec.query input) : OracleComp spec _) := by
  change (do
    let answer ← liftM (spec.query input)
    pure (answer, (if selected input then 1 else 0) + 0)) = _
  simp only [Nat.add_zero, pure_bind, bind_pure_comp]

/-- Simulated, the count is the cost of charging one per selected query. -/
theorem simulate_withCost {α : Type _} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (computation : OracleComp spec α) :
    simulateQ impl (counted selected computation) =
      (simulateQ (impl.withAddCost (fun input => if selected input then 1 else (0 : Nat)))
        computation).run := by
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

theorem counted_map (computation : OracleComp spec Result) (f : Result → Next) :
    counted selected (f <$> computation) =
      (fun result => (f result.1, result.2)) <$> counted selected computation := by
  rw [show f <$> computation = computation >>= fun result => pure (f result) from
    (bind_pure_comp f computation).symm, counted_bind]
  simp only [counted_pure, Nat.add_zero, bind_pure_comp, map_pure]

end QueryCount

end Common
