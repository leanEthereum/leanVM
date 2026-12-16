module

public import Common.Prob
import VCVio.EvalDist.Monad.UniformTable

@[expose] public section

/-!
# Eager sampling of a random oracle on a sub-domain

A hash oracle `D₁ →ₒ R₁` sits beside other oracles `spec'`, all answered over one state `σ`
(a cache, or an ordered log of the queries). On a decidable sub-domain `P` of the hash's inputs
the hash is a lazily sampled random oracle: the state answers an input it knows (`lookup`), and a
fresh input draws a uniform answer that the state records (`record`). Every other query, a hash
input outside `P` or a query of `spec'`, is answered by an arbitrary stateful implementation
`base`: a lazy random oracle on the same state, coins, or anything else that keeps the answers the
state gives on `P`. This is `lazyOn`.

When `P` has finitely many inputs, the answers on `P` can be drawn first: `programmedOn O`
answers a fresh input of `P` by the table `O : {x // P x} → R₁` and records that answer as
`lazyOn` records its draw. For every computation and every initial state, the lazy run has the
distribution of output and final state of drawing a uniform table `O` and running against
`programmedOn O` (`run_lazyOn_evalDistEq`). So an event of the output and final state has in the
lazy run the average of its probabilities in the programmed runs
(`prEvent_run_lazyOn_eq_sum_div`), and a bound that holds for every table holds for the lazy run
(`prEvent_run_lazyOn_le_of_forall`).

The final state of the programmed run is the lazy run's own: nothing in it tells a programmed
answer from a drawn one, beyond `P` of its input. The table shows only where the state reads it:
from a state whose answers on `P` are the table's, every answer of the final state on `P` is the
table's (`lookup_eq_of_mem_support_run_programmedOn`). Every outcome of a programmed run is an
outcome of the lazy run (`support_run_programmedOn_subset`).
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

variable {D₁ R₁ ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ α : Type}
  (P : D₁ → Prop) [DecidablePred P]
  (lookup : σ → D₁ → Option R₁) (record : σ → D₁ → R₁ → σ)
  (base : QueryImpl ((D₁ →ₒ R₁) + spec') (StateT σ ProbComp))

/-- The hash `D₁ →ₒ R₁` lazily sampled on the sub-domain `P`: an input of `P` that the state
answers gets that answer, a fresh one a uniform answer that the state records. Every other query
is `base`'s. -/
def lazyOn [SampleableType R₁] : QueryImpl ((D₁ →ₒ R₁) + spec') (StateT σ ProbComp)
  | .inl x =>
    if P x then StateT.mk fun s ↦
      match lookup s x with
      | some u => pure (u, s)
      | none => ($ᵗ R₁) >>= fun u ↦ pure (u, record s x u)
    else base (.inl x)
  | .inr t => base (.inr t)

/-- The hash `D₁ →ₒ R₁` programmed on the sub-domain `P` by the table `O`: an input of `P` that
the state answers gets that answer, a fresh one the table's answer, which the state records. Every
other query is `base`'s. -/
def programmedOn (O : {x // P x} → R₁) : QueryImpl ((D₁ →ₒ R₁) + spec') (StateT σ ProbComp)
  | .inl x =>
    if h : P x then StateT.mk fun s ↦
      match lookup s x with
      | some u => pure (u, s)
      | none => pure (O ⟨x, h⟩, record s x (O ⟨x, h⟩))
    else base (.inl x)
  | .inr t => base (.inr t)

/-- The state's answers on the sub-domain `P` are those recorded there: recording a fresh answer
adds it to the answers the state gives on `P` and changes no other, and a step of `base` at a
query outside `P` changes none. -/
structure KeepsAnswers [DecidableEq D₁] : Prop where
  /-- After recording at a fresh input `x` of `P`, the state answers `x` by the recorded answer
  and every other input of `P` as before. -/
  ofRecord : ∀ s x u x', P x → P x' → lookup s x = none →
    lookup (record s x u) x' = if x' = x then some u else lookup s x'
  /-- A step of `base` at a query outside `P` changes no answer of the state on `P`. -/
  ofBase : ∀ q, (∀ x, q = .inl x → ¬ P x) → ∀ s, ∀ z ∈ support ((base q).run s),
    ∀ x', P x' → lookup z.2 x' = lookup s x'

section Steps

variable {P lookup record base}

/-- An input of `P` that the state answers gets that answer. -/
theorem lazyOn_run_of_some [SampleableType R₁] {x : D₁} (hx : P x) {s : σ} {u : R₁}
    (hs : lookup s x = some u) :
    (lazyOn P lookup record base (.inl x)).run s = pure (u, s) := by
  simp [lazyOn, hx, hs]

/-- A fresh input of `P` gets a uniform answer, which the state records. -/
theorem lazyOn_run_of_none [SampleableType R₁] {x : D₁} (hx : P x) {s : σ}
    (hs : lookup s x = none) :
    (lazyOn P lookup record base (.inl x)).run s =
      (($ᵗ R₁) >>= fun u ↦ pure (u, record s x u)) := by
  simp [lazyOn, hx, hs]

/-- A hash input outside `P` is `base`'s. -/
theorem lazyOn_inl_of_not [SampleableType R₁] {x : D₁} (hx : ¬ P x) :
    lazyOn P lookup record base (.inl x) = base (.inl x) := by
  simp [lazyOn, hx]

/-- An input of `P` that the state answers gets that answer. -/
theorem programmedOn_run_of_some (O : {x // P x} → R₁) {x : D₁} (hx : P x) {s : σ} {u : R₁}
    (hs : lookup s x = some u) :
    (programmedOn P lookup record base O (.inl x)).run s = pure (u, s) := by
  simp [programmedOn, hx, hs]

/-- A fresh input of `P` gets the table's answer, which the state records. -/
theorem programmedOn_run_of_none (O : {x // P x} → R₁) {x : D₁} (hx : P x) {s : σ}
    (hs : lookup s x = none) :
    (programmedOn P lookup record base O (.inl x)).run s =
      pure (O ⟨x, hx⟩, record s x (O ⟨x, hx⟩)) := by
  simp [programmedOn, hx, hs]

/-- A hash input outside `P` is `base`'s. -/
theorem programmedOn_inl_of_not (O : {x // P x} → R₁) {x : D₁} (hx : ¬ P x) :
    programmedOn P lookup record base O (.inl x) = base (.inl x) := by
  simp [programmedOn, hx]

end Steps

variable {P lookup record base}

/-- Every outcome of a programmed run is an outcome of the lazy run. -/
theorem support_run_programmedOn_subset [SampleableType R₁] (O : {x // P x} → R₁)
    (oa : OracleComp ((D₁ →ₒ R₁) + spec') α) (s : σ) :
    support ((simulateQ (programmedOn P lookup record base O) oa).run s) ⊆
      support ((simulateQ (lazyOn P lookup record base) oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz ⊢
    obtain ⟨w, hw, hz⟩ := hz
    refine ⟨w, ?_, ih w.1 w.2 hz⟩
    rcases q with x | t
    · by_cases hx : P x
      · rcases hs : lookup s x with _ | u
        · rw [programmedOn_run_of_none O hx hs, support_pure, Set.mem_singleton_iff] at hw
          rw [lazyOn_run_of_none hx hs, mem_support_bind_iff]
          exact ⟨O ⟨x, hx⟩, mem_support_uniformSample _, by rw [hw]; simp⟩
        · rw [programmedOn_run_of_some O hx hs] at hw
          rwa [lazyOn_run_of_some hx hs]
      · rw [programmedOn_inl_of_not O hx] at hw
        rwa [lazyOn_inl_of_not hx]
    · exact hw

variable [DecidableEq D₁]

/-- A programmed run reads its table only at the inputs the initial state does not answer: two
tables that agree there give the same distribution of output and final state. -/
theorem run_programmedOn_congr (hk : KeepsAnswers P lookup record base)
    (oa : OracleComp ((D₁ →ₒ R₁) + spec') α) (s : σ) {O O' : {x // P x} → R₁}
    (h : ∀ x : {x // P x}, lookup s x = none → O x = O' x) :
    (simulateQ (programmedOn P lookup record base O) oa).run s =ᵈ
      (simulateQ (programmedOn P lookup record base O') oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hbase : (∀ x, q = .inl x → ¬ P x) → ∀ z ∈ support ((base q).run s),
        ∀ x : {x // P x}, lookup z.2 x = none → O x = O' x := fun hq z hz x hx ↦
      h x (by rw [← hk.ofBase q hq s z hz x x.2]; exact hx)
    rcases q with x | t
    · by_cases hx : P x
      · rcases hs : lookup s x with _ | u
        · rw [programmedOn_run_of_none O hx hs, programmedOn_run_of_none O' hx hs, pure_bind,
            pure_bind, ← h ⟨x, hx⟩ hs]
          refine ih _ _ fun x' hx' ↦ h x' ?_
          have h' := hk.ofRecord s x (O ⟨x, hx⟩) x' hx x'.2 hs
          rw [show lookup (record s x (O ⟨x, hx⟩)) x' = none from hx'] at h'
          by_cases e : (x' : D₁) = x
          · simp [e] at h'
          · simpa [e] using h'.symm
        · rw [programmedOn_run_of_some O hx hs, programmedOn_run_of_some O' hx hs, pure_bind,
            pure_bind]
          exact ih _ _ h
      · rw [programmedOn_inl_of_not O hx, programmedOn_inl_of_not O' hx]
        exact EvalDistEq.bind_congr_of_support _ fun z hz ↦
          ih z.1 z.2 (hbase (fun y hy ↦ Sum.inl.inj hy ▸ hx) z hz)
    · exact EvalDistEq.bind_congr_of_support _ fun z hz ↦
        ih z.1 z.2 (hbase (fun y hy ↦ nomatch hy) z hz)

/-- From a state whose answers on `P` are the table's, a programmed run ends in a state whose
answers on `P` are the table's. -/
theorem lookup_eq_of_mem_support_run_programmedOn (hk : KeepsAnswers P lookup record base)
    (O : {x // P x} → R₁) (oa : OracleComp ((D₁ →ₒ R₁) + spec') α) {s : σ}
    (hs : ∀ x (hx : P x) u, lookup s x = some u → u = O ⟨x, hx⟩) :
    ∀ z ∈ support ((simulateQ (programmedOn P lookup record base O) oa).run s),
      ∀ x (hx : P x) u, lookup z.2 x = some u → u = O ⟨x, hx⟩ := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hs
  | query_bind q k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    refine ih w.1 ?_ z hz
    have hbase : (∀ x, q = .inl x → ¬ P x) → w ∈ support ((base q).run s) →
        ∀ x (hx : P x) u, lookup w.2 x = some u → u = O ⟨x, hx⟩ := fun hq hw x hx u hu ↦
      hs x hx u (by rw [← hk.ofBase q hq s w hw x hx]; exact hu)
    rcases q with x | t
    · by_cases hx : P x
      · rcases hl : lookup s x with _ | u
        · rw [programmedOn_run_of_none O hx hl, support_pure, Set.mem_singleton_iff] at hw
          subst hw
          intro x' hx' u hu
          rw [hk.ofRecord s x _ x' hx hx' hl] at hu
          by_cases e : x' = x
          · subst e; simpa using hu.symm
          · exact hs x' hx' u (by simpa [e] using hu)
        · rw [programmedOn_run_of_some O hx hl, support_pure, Set.mem_singleton_iff] at hw
          subst hw; exact hs
      · rw [programmedOn_inl_of_not O hx] at hw
        exact hbase (fun y hy ↦ Sum.inl.inj hy ▸ hx) hw
    · exact hbase (fun y hy ↦ nomatch hy) hw

variable [Finite {x // P x}] [SampleableType R₁]
  [SampleableType ({x // P x} → R₁)]

/-- **Eager sampling on a sub-domain.** A run against the hash lazily sampled on `P` has the
distribution of output and final state of drawing a uniform table on `P` first and running
against the hash programmed by it. -/
theorem run_lazyOn_evalDistEq (hk : KeepsAnswers P lookup record base)
    (oa : OracleComp ((D₁ →ₒ R₁) + spec') α) (s : σ) :
    (simulateQ (lazyOn P lookup record base) oa).run s =ᵈ
      (($ᵗ ({x // P x} → R₁)) >>= fun O ↦
        (simulateQ (programmedOn P lookup record base O) oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact (EvalDistEq.bind_const _ _).symm
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hbase : (∀ O, programmedOn P lookup record base O q = base q) →
        ((base q).run s >>= fun z ↦
          (simulateQ (lazyOn P lookup record base) (k z.1)).run z.2) =ᵈ
        (($ᵗ ({x // P x} → R₁)) >>= fun O ↦ (programmedOn P lookup record base O q).run s >>=
          fun z ↦ (simulateQ (programmedOn P lookup record base O) (k z.1)).run z.2) :=
      fun hq ↦ by
        simp only [hq]
        exact (EvalDistEq.bind_right ((base q).run s) fun z ↦ ih z.1 z.2).trans
          (EvalDistEq.bind_bind_swap _ _ _)
    rcases q with x | t
    · by_cases hx : P x
      · rcases hs : lookup s x with _ | u
        · simp only [lazyOn_run_of_none hx hs, programmedOn_run_of_none _ hx hs, bind_assoc,
            pure_bind]
          let _ : MeasurableSpace R₁ := ⊤
          let _ : MeasurableSpace (α × σ) := ⊤
          calc (($ᵗ R₁) >>= fun u ↦
                (simulateQ (lazyOn P lookup record base) (k u)).run (record s x u))
              =ᵈ (($ᵗ R₁) >>= fun u ↦ ($ᵗ ({x // P x} → R₁)) >>= fun O ↦
                (simulateQ (programmedOn P lookup record base O) (k u)).run (record s x u)) :=
                EvalDistEq.bind_right _ fun u ↦ ih u _
            _ =ᵈ (($ᵗ R₁) >>= fun u ↦ ($ᵗ ({x // P x} → R₁)) >>= fun O ↦
                (simulateQ (programmedOn P lookup record base (Function.update O ⟨x, hx⟩ u))
                  (k u)).run (record s x u)) :=
                EvalDistEq.bind_right _ fun u ↦ EvalDistEq.bind_right _ fun O ↦
                  run_programmedOn_congr hk _ _ fun x' hx' ↦ by
                    rw [Function.update_of_ne]
                    rintro rfl
                    simp [hk.ofRecord s x u x hx hx hs] at hx'
            _ =ᵈ (($ᵗ ({x // P x} → R₁)) >>= fun O ↦
                (simulateQ (programmedOn P lookup record base O) (k (O ⟨x, hx⟩))).run
                  (record s x (O ⟨x, hx⟩))) :=
                EvalDistEq.of_evalDist_eq (evalDist_bind_cell_extract ($ᵗ R₁)
                  ($ᵗ ({x // P x} → R₁)) SampleableType.evalDist_uniformSample
                  SampleableType.evalDist_uniformSample ⟨x, hx⟩ fun O u ↦
                    (simulateQ (programmedOn P lookup record base O) (k u)).run
                      (record s x u)).symm
        · simp only [lazyOn_run_of_some hx hs, programmedOn_run_of_some _ hx hs, pure_bind]
          exact ih u s
      · rw [lazyOn_inl_of_not hx]
        exact hbase fun O ↦ programmedOn_inl_of_not O hx
    · exact hbase fun O ↦ rfl

/-- An event of the output and final state has the same probability in the lazy run and in the
run that draws the table first. -/
theorem prEvent_run_lazyOn_eq (hk : KeepsAnswers P lookup record base)
    (oa : OracleComp ((D₁ →ₒ R₁) + spec') α) (s : σ) (ev : α × σ → Prop) :
    Pr{let z ← (simulateQ (lazyOn P lookup record base) oa).run s}[ev z] =
      Pr{let z ← (($ᵗ ({x // P x} → R₁)) >>= fun O ↦
        (simulateQ (programmedOn P lookup record base O) oa).run s)}[ev z] :=
  (run_lazyOn_evalDistEq hk oa s).prEvent_eq ev

/-- A bound on an event that holds in the programmed run of every table holds in the lazy run. -/
theorem prEvent_run_lazyOn_le_of_forall (hk : KeepsAnswers P lookup record base)
    (oa : OracleComp ((D₁ →ₒ R₁) + spec') α) (s : σ) (ev : α × σ → Prop) {ε : ℝ≥0∞}
    (h : ∀ O, Pr{let z ← (simulateQ (programmedOn P lookup record base O) oa).run s}[ev z] ≤ ε) :
    Pr{let z ← (simulateQ (lazyOn P lookup record base) oa).run s}[ev z] ≤ ε :=
  (prEvent_run_lazyOn_eq hk oa s ev).trans_le (prEvent_bind_le_of_forall_le _ _ _ h)

/-- **The average over the tables.** The probability of an event of the output and final state in
the lazy run is the average, over the tables on `P`, of its probability in the programmed run. -/
theorem prEvent_run_lazyOn_eq_sum_div [Fintype ({x // P x} → R₁)]
    (hk : KeepsAnswers P lookup record base)
    (oa : OracleComp ((D₁ →ₒ R₁) + spec') α) (s : σ) (ev : α × σ → Prop) :
    Pr{let z ← (simulateQ (lazyOn P lookup record base) oa).run s}[ev z] =
      (∑ O : {x // P x} → R₁,
        Pr{let z ← (simulateQ (programmedOn P lookup record base O) oa).run s}[ev z]) /
          Fintype.card ({x // P x} → R₁) := by
  let _ : MeasurableSpace ({x // P x} → R₁) := ⊤
  rw [prEvent_run_lazyOn_eq hk oa s ev, prEvent_bind_eq_lintegral_of_discrete,
    SampleableType.evalDist_uniformSample, ProbabilityTheory.lintegral_uniformOn_univ]

end Common
