module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.Inv
public import VCVio.OracleComp.EvalDist
public import VCVio.OracleComp.ProbComp
public import Mathlib.Probability.Distributions.Uniform
public import Cslib.Probability.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.EvalDist.Monad.UniformTable
public import Batteries.Data.Fin.Coding
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.SubSpec
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.ProgramLogic.Relational.ProgrammingOracle
public import VCVio.ProgramLogic.Relational.Quantitative
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.ENNReal.BigOperators

-- FORS/Base/Domination.lean
section

@[expose] public section

/-! Potentials of independent virtual disclosures. A potential is a function of the multiset of
disclosed views that is monotone and has increasing differences (supermodular). Independent coins,
each disclosing a multiset with some probability, raise it by at least each coin's probability
times its gain; the gain of one more view grows with the base; and averages over a finite set of
fresh views are linear and monotone. -/

open ENNReal OracleComp

namespace FORS.Base.Domination

variable {V : Type}

/-- Monotone in the disclosed multiset. -/
def Monotone' (f : Multiset V → ℝ≥0∞) : Prop := ∀ small large, small ≤ large → f small ≤ f large

/-- Expected potential after independent coins: `(p, S)` adds `S` with probability `p`. -/
noncomputable def slotValue (f : Multiset V → ℝ≥0∞) : Multiset V → List (ℝ≥0∞ × Multiset V) → ℝ≥0∞
  | current, [] => f current
  | current, (p, extra) :: rest =>
      p * slotValue f (current + extra) rest + (1 - p) * slotValue f current rest

theorem slotValue_ne_top (f : Multiset V → ℝ≥0∞) (hfin : ∀ m, f m ≠ ⊤) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)) (current : Multiset V), (∀ c ∈ coins, c.1 ≤ 1) →
      slotValue f current coins ≠ ⊤
  | [], current, _ => hfin current
  | (p, extra) :: rest, current, hp => by
      have hp1 : p ≤ 1 := hp _ (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, c.1 ≤ 1 := fun c hc => hp c (List.mem_cons_of_mem _ hc)
      have h1 := slotValue_ne_top f hfin rest (current + extra) hrest
      have h2 := slotValue_ne_top f hfin rest current hrest
      simp only [slotValue]
      refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_ h1, ENNReal.mul_ne_top ?_ h2⟩
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top hp1
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

theorem list_sum_ne_top (values : List ℝ≥0∞) (h : ∀ v ∈ values, v ≠ ⊤) : values.sum ≠ ⊤ := by
  induction values with
  | nil => simp
  | cons head tail ih =>
      rw [List.sum_cons]
      exact ENNReal.add_ne_top.2 ⟨h _ (List.mem_cons_self ..), ih fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

/-! ### Averages over fresh views -/

section Slot

variable (U : Finset V)

/-- The average over a finite set of fresh views. -/
noncomputable def freshAvg (g : V → ℝ≥0∞) : ℝ≥0∞ := (U.card : ℝ≥0∞)⁻¹ * ∑ u ∈ U, g u

theorem freshAvg_const (hU : U.Nonempty) (c : ℝ≥0∞) : freshAvg U (fun _ => c) = c := by
  rw [freshAvg, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hU.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]

theorem freshAvg_add (g h : V → ℝ≥0∞) : freshAvg U (fun u => g u + h u) = freshAvg U g + freshAvg U h := by
  simp only [freshAvg, Finset.sum_add_distrib, mul_add]

theorem freshAvg_mono {g h : V → ℝ≥0∞} (hle : ∀ u ∈ U, g u ≤ h u) : freshAvg U g ≤ freshAvg U h := by
  unfold freshAvg
  gcongr with u hu
  exact hle u hu

theorem freshAvg_mul (c : ℝ≥0∞) (g : V → ℝ≥0∞) : freshAvg U (fun u => c * g u) = c * freshAvg U g := by
  simp only [freshAvg, ← Finset.mul_sum]
  ring

end Slot

end FORS.Base.Domination
end

end

-- FORS/Base/Probability.lean
section

@[expose] public section

/-!
# Probability helpers

The output measure of a `PMF`, its monad equations, and uniform-table laws stated as equalities in
distribution.
-/

/-! `PMF` monad unfolding and uniform distributions under bijections. -/

universe u

@[simp]
lemma PMF.monad_pure_eq_pure {α : Type u} (x : α) :
    (Pure.pure x : PMF α) = PMF.pure x := rfl

@[simp]
lemma PMF.monad_bind_eq_bind {α β : Type u}
      (p : PMF α) (q : α → PMF β) : p >>= q = p.bind q := rfl

open Classical in
lemma Cslib.Probability.PMF.uniformOfFintype_map_of_bijective {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β) (hf : Function.Bijective f) :
    (Cslib.Probability.PMF.uniformOfFintype α).map f = Cslib.Probability.PMF.uniformOfFintype β := by
  have heq := Fintype.card_congr (Equiv.ofBijective f hf)
  ext x; obtain ⟨a, rfl⟩ := hf.2 x
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, heq, hf.1.eq_iff, eq_comm (a := a)]
  convert tsum_ite_eq a (fun _ : α => ((Fintype.card β : ENNReal)⁻¹))

/-! The output measure of a `PMF` is `PMF.toMeasure`, so the event notation reads a `PMF` as it
reads any other computation. -/

namespace PMF

open MeasureTheory

theorem toMeasure_eq_sum_dirac {α : Type*} [MeasurableSpace α] (p : PMF α) :
    p.toMeasure = Measure.sum fun a => p a • Measure.dirac a := by
  ext s hs
  rw [p.toMeasure_apply hs, Measure.sum_apply _ hs]
  refine tsum_congr fun a => ?_
  rw [smul_apply, Measure.dirac_apply' a hs, smul_eq_mul]
  by_cases ha : a ∈ s <;> simp [ha]

theorem lintegral_toMeasure {α : Type*} [MeasurableSpace α] (p : PMF α) {f : α → ENNReal}
    (hf : Measurable f) : ∫⁻ a, f a ∂p.toMeasure = ∑' a, p a * f a := by
  rw [toMeasure_eq_sum_dirac, lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  rw [lintegral_smul_measure, lintegral_dirac' a hf, smul_eq_mul]

noncomputable instance instEvalDistSemantics : EvalDistSemantics PMF where
  denote p := p.toMeasure
  apply_univ_le_one p := by simp

instance instLawfulEvalDistSemantics : LawfulEvalDistSemantics PMF where
  denote_pure x := toMeasure_pure x
  denote_bind mx f hf := by
    ext s hs
    rw [Measure.bind_apply hs hf.aemeasurable]
    change (mx.bind f).toMeasure s = ∫⁻ a, (f a).toMeasure s ∂mx.toMeasure
    rw [toMeasure_bind_apply mx f s hs,
      lintegral_toMeasure mx (f := fun a => (f a).toMeasure s) ((Measure.measurable_coe hs).comp hf)]

theorem evalDist_eq_toMeasure {α : Type} [MeasurableSpace α] (p : PMF α) : 𝒟[p] = p.toMeasure :=
  rfl

/-- An event of a `PMF` has its outer measure. -/
theorem prEvent_eq_toOuterMeasure {α : Type} (p : PMF α) (q : α → Prop) :
    Pr{let x ← p}[q x] = p.toOuterMeasure {x | q x} := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, evalDist_eq_toMeasure, toMeasure_apply_eq_toOuterMeasure]

/-- An event of a `PMF` is the sum of the masses of its outcomes. -/
theorem prEvent_eq_tsum_ite {α : Type} (p : PMF α) (q : α → Prop) [DecidablePred q] :
    Pr{let x ← p}[q x] = ∑' x, if q x then p x else 0 := by
  rw [prEvent_eq_toOuterMeasure, toOuterMeasure_apply]
  exact tsum_congr fun x => by by_cases h : q x <;> simp [Set.indicator, h]

/-- A point of a `PMF` has its mass. -/
@[simp] theorem probOutput_eq_apply {α : Type} (p : PMF α) (x : α) :
    Pr{let y ← p}[y = x] = p x := by
  classical
  rw [prEvent_eq_tsum_ite]
  simp

end PMF

/-- Resampling one cell of a uniform table leaves it uniform. -/
theorem uniformSample_bind_update_evalDistEq {D R : Type} [Finite D] [DecidableEq D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)] (t : D) :
    (do
      let u ← ($ᵗ R : ProbComp R)
      let g ← ($ᵗ (D → R) : ProbComp (D → R))
      pure (Function.update g t u)) =ᵈ ($ᵗ (D → R) : ProbComp (D → R)) := by
  let : MeasurableSpace R := ⊤
  have h := evalDist_bind_bind_update_map ($ᵗ R) ($ᵗ (D → R))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample t id
  simp only [id, bind_pure] at h
  exact EvalDistEq.of_evalDist_eq h
end

end

-- FORS/Base/Prelude.lean
section

@[expose] public section

/-!
Generic oracle and sampling lemmas the proof uses: counting selected queries (`QueryCap.counted`),
splitting a uniform table along an injection (`UniformTableSplit.uniform_join`), and extracting one
cell of a uniform table (`FiniteGraphSampling.evalDist_table_extract`).
-/

namespace FORS.QueryCap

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

theorem counted_query (input : spec.Domain) :
    counted selected (liftM (spec.query input)) =
      (fun answer => (answer, if selected input then 1 else 0)) <$>
        (liftM (spec.query input) : OracleComp spec _) := by
  change (do
    let answer ← liftM (spec.query input)
    pure (answer, (if selected input then 1 else 0) + 0)) = _
  simp only [Nat.add_zero, pure_bind, bind_pure_comp]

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
    counted selected (f <$> computation) = (fun result => (f result.1, result.2)) <$> counted selected computation := by
  rw [show f <$> computation = computation >>= fun result => pure (f result) from (bind_pure_comp f computation).symm,
    counted_bind]
  simp only [counted_pure, Nat.add_zero, bind_pure_comp, map_pure]

end FORS.QueryCap

namespace FORS.UniformTableSplit

open _root_.OracleComp ENNReal
attribute [local instance] Classical.propDecidable

variable {Index Cell Answer : Type}

abbrev Outside (embed : Index → Cell) := {cell : Cell // cell ∉ Set.range embed}

noncomputable def split (embed : Index → Cell) (hinj : Function.Injective embed) :
    (Cell → Answer) ≃ (Index → Answer) × (Outside embed → Answer) :=
  (Equiv.arrowCongr ((Equiv.Set.sumCompl (Set.range embed)).symm.trans
    ((Equiv.ofInjective embed hinj).symm.sumCongr (Equiv.refl (Outside embed)))) (Equiv.refl Answer)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)

theorem split_fst (embed : Index → Cell) (hinj : Function.Injective embed) (table : Cell → Answer) :
    (split embed hinj table).1 = table ∘ embed := by
  funext index
  simp [split, Equiv.sumArrowEquivProdArrow, Equiv.ofInjective]

theorem split_snd (embed : Index → Cell) (hinj : Function.Injective embed) (table : Cell → Answer) :
    (split embed hinj table).2 = fun cell => table cell.val := by
  funext cell
  simp [split, Equiv.sumArrowEquivProdArrow, Equiv.ofInjective]
  rfl

noncomputable def join (embed : Index → Cell) (hinj : Function.Injective embed)
    (rows : Index → Answer) (outside : Outside embed → Answer) : Cell → Answer :=
  (split embed hinj).symm (rows, outside)

@[simp] theorem join_embed (embed : Index → Cell) (hinj : Function.Injective embed)
    (rows : Index → Answer) (outside : Outside embed → Answer) (index : Index) :
    join embed hinj rows outside (embed index) = rows index := by
  have h := congrArg Prod.fst ((split embed hinj).apply_symm_apply (rows, outside))
  rw [split_fst] at h
  exact congrFun h index

@[simp] theorem join_outside (embed : Index → Cell) (hinj : Function.Injective embed)
    (rows : Index → Answer) (outside : Outside embed → Answer) (cell : Outside embed) :
    join embed hinj rows outside cell.val = outside cell := by
  have h := congrArg Prod.snd ((split embed hinj).apply_symm_apply (rows, outside))
  rw [split_snd] at h
  exact congrFun h cell

theorem uniform_product {Left Right : Type} [Fintype Left] [Fintype Right] [Nonempty Left] [Nonempty Right] :
    Cslib.Probability.PMF.uniformOfFintype (Left × Right) =
      (Cslib.Probability.PMF.uniformOfFintype Left).bind (fun left => (Cslib.Probability.PMF.uniformOfFintype Right).map (fun right => (left, right))) := by
  classical
  let : DecidableEq Left := Classical.decEq Left
  let : DecidableEq Right := Classical.decEq Right
  apply PMF.ext
  rintro ⟨left, right⟩
  have hmap : ∀ a : Left,
      (Cslib.Probability.PMF.uniformOfFintype Right).map (fun b => (a, b)) (left, right) =
        if a = left then Cslib.Probability.PMF.uniformOfFintype Right right else 0 := by
    intro a
    rw [PMF.map_apply]
    by_cases ha : a = left
    · subst a
      rw [ite_eq_left rfl, tsum_eq_single right]
      · rw [ite_eq_left rfl]
      · intro b hb
        exact ite_eq_right (fun h => hb (congrArg Prod.snd h).symm)
    · rw [ite_eq_right ha]
      apply tsum_eq_zero_iff.mpr
      intro b
      exact ite_eq_right (fun h => ha (congrArg Prod.fst h).symm)
  rw [PMF.bind_apply]
  simp only [hmap, mul_ite, mul_zero]
  rw [tsum_eq_single left]
  · simp only [ite_true, Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
  · intro a ha
    exact ite_eq_right ha

variable [Fintype Index] [Fintype Cell] [Fintype Answer] [Nonempty Answer]
  [DecidableEq Index] [DecidableEq Cell]

theorem uniform_join (embed : Index → Cell) (hinj : Function.Injective embed) :
    Cslib.Probability.PMF.uniformOfFintype (Cell → Answer) =
      (Cslib.Probability.PMF.uniformOfFintype (Index → Answer)).bind (fun rows =>
        (Cslib.Probability.PMF.uniformOfFintype (Outside embed → Answer)).map (join embed hinj rows)) := by
  unfold join
  have h := Cslib.Probability.PMF.uniformOfFintype_map_of_bijective (split (Answer := Answer) embed hinj).symm
    (split embed hinj).symm.bijective
  rw [uniform_product, PMF.map_bind] at h
  simpa only [PMF.map_comp, Function.comp_def] using h.symm

end FORS.UniformTableSplit

namespace FORS.FiniteGraphSampling

open _root_.OracleComp OracleSpec OracleComp.DeferredSampling

variable {Cell Answer : Type} [DecidableEq Cell] [_root_.Finite Cell] [_root_.Finite Answer] [Nonempty Answer]
  [SampleableType Answer] [SampleableType (Cell → Answer)]

theorem evalDist_table_extract {Result : Type} (cell : Cell)
    (next : (Cell → Answer) → Answer → ProbComp Result) :
    (do let table ← ($ᵗ (Cell → Answer) : ProbComp _); next table (table cell)) =ᵈ (do
        let answer ← ($ᵗ Answer : ProbComp _)
        let table ← ($ᵗ (Cell → Answer) : ProbComp _)
        next (Function.update table cell answer) answer) := by
  let : MeasurableSpace Answer := ⊤
  let : MeasurableSpace Result := ⊤
  exact EvalDistEq.of_evalDist_eq <| evalDist_bind_cell_extract ($ᵗ Answer) ($ᵗ (Cell → Answer))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample cell next

end FORS.FiniteGraphSampling
end

end

-- FORS/Base/Virtual.lean
section

@[expose] public section

section

open OracleComp

/-! The virtual future used by the FORS forecast potentials. A slot is one future signature:
a fresh uniform view, disclosed and kept as an item, and an independent coin of probability `wbar`
for every existing item, disclosing that item's view again. All potentials are expectations of a
monotone supermodular base function of the final multiset of disclosures. -/

open ENNReal

namespace FORS.Base.Domination

variable {V : Type}

/-! ### Coins with a fixed list -/

theorem slotValue_mono (f : Multiset V → ℝ≥0∞) (hmono : Monotone' f) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)), Monotone' fun current => slotValue f current coins
  | [], small, large, hle => hmono small large hle
  | (p, extra) :: rest, small, large, hle => by
      simp only [slotValue]
      gcongr
      · exact slotValue_mono f hmono rest _ _ (add_le_add hle le_rfl)
      · exact slotValue_mono f hmono rest _ _ hle

theorem slotValue_swap (f : Multiset V → ℝ≥0∞) (first second : ℝ≥0∞ × Multiset V)
    (rest : List (ℝ≥0∞ × Multiset V)) (current : Multiset V) :
    slotValue f current (first :: second :: rest) = slotValue f current (second :: first :: rest) := by
  obtain ⟨p, s⟩ := first
  obtain ⟨q, t⟩ := second
  simp only [slotValue]
  have e : current + s + t = current + t + s := by abel
  rw [e]
  ring

theorem slotValue_perm (f : Multiset V → ℝ≥0∞) {coins coins' : List (ℝ≥0∞ × Multiset V)}
    (hperm : coins.Perm coins') : ∀ current, slotValue f current coins = slotValue f current coins' := by
  induction hperm with
  | nil => intro current; rfl
  | cons head _ ih =>
      intro current
      obtain ⟨p, s⟩ := head
      simp only [slotValue, ih]
  | swap first second rest =>
      intro current
      exact slotValue_swap f second first rest current
  | trans _ _ ih1 ih2 => intro current; rw [ih1, ih2]

theorem slotValue_congr {f g : Multiset V → ℝ≥0∞} (hfg : ∀ m, f m = g m) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)) current, slotValue f current coins = slotValue g current coins
  | [], current => hfg current
  | (p, s) :: rest, current => by
      simp only [slotValue, slotValue_congr hfg rest]

theorem slotValue_le_of_le {f g : Multiset V → ℝ≥0∞} (hfg : ∀ m, f m ≤ g m) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)) current, slotValue f current coins ≤ slotValue g current coins
  | [], current => hfg current
  | (p, s) :: rest, current => by
      simp only [slotValue]
      gcongr
      · exact slotValue_le_of_le hfg rest _
      · exact slotValue_le_of_le hfg rest _

/-! ### Closure properties -/

/-- Coins attached to items with a common probability. -/
def itemCoins (wbar : ℝ≥0∞) (items : List V) : List (ℝ≥0∞ × Multiset V) :=
  items.map fun w => (wbar, ({w} : Multiset V))

/-! ### The virtual future -/

section Virtual

variable (U : Finset V) (wbar : ℝ≥0∞) (f : Multiset V → ℝ≥0∞)

/-- Expected base value after `m` virtual slots, from the items and the disclosures. -/
noncomputable def virtual : ℕ → List V → Multiset V → ℝ≥0∞
  | 0, _, d => f d
  | m + 1, items, d => freshAvg U fun u => slotValue (virtual m (u :: items)) (d + {u}) (itemCoins wbar items)

variable {U wbar f}

theorem itemCoins_le (hw : wbar ≤ 1) (items : List V) : ∀ c ∈ itemCoins wbar items, c.1 ≤ 1 := by
  intro c hc
  obtain ⟨w, _, rfl⟩ := List.mem_map.1 hc
  exact hw

theorem freshAvg_ne_top {g : V → ℝ≥0∞} (hU : U.Nonempty) (hg : ∀ u, g u ≠ ⊤) : freshAvg U g ≠ ⊤ := by
  unfold freshAvg
  refine ENNReal.mul_ne_top ?_ (ENNReal.sum_ne_top.2 fun u _ => hg u)
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast hU.card_pos.ne')

end Virtual

/-! ### Items -/

section Items

variable {U : Finset V} {wbar : ℝ≥0∞} {f : Multiset V → ℝ≥0∞}

theorem slotValue_translate (H : Multiset V → ℝ≥0∞) (shift : Multiset V) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)) e,
      slotValue (fun x => H (x + shift)) e coins = slotValue H (e + shift) coins
  | [], e => rfl
  | (p, T) :: rest, e => by
      simp only [slotValue, slotValue_translate H shift rest]
      rw [add_right_comm e T shift]

theorem itemCoins_cons (w : V) (items : List V) :
    itemCoins wbar (w :: items) = (wbar, ({w} : Multiset V)) :: itemCoins wbar items := rfl

end Items

/-! ### Linearity and order in the base function -/

section Linear

variable {U : Finset V} {wbar : ℝ≥0∞}

theorem slotValue_add (f g : Multiset V → ℝ≥0∞) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)) current,
      slotValue (fun m => f m + g m) current coins = slotValue f current coins + slotValue g current coins
  | [], current => rfl
  | (p, s) :: rest, current => by
      simp only [slotValue, slotValue_add f g rest]
      ring

theorem slotValue_const_mul (c : ℝ≥0∞) (f : Multiset V → ℝ≥0∞) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)) current,
      slotValue (fun m => c * f m) current coins = c * slotValue f current coins
  | [], current => rfl
  | (p, s) :: rest, current => by
      simp only [slotValue, slotValue_const_mul c f rest]
      ring

theorem slotValue_const (c : ℝ≥0∞) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)), (∀ x ∈ coins, x.1 ≤ 1) → ∀ current,
      slotValue (fun _ => c) current coins = c
  | [], _, current => rfl
  | (p, s) :: rest, h, current => by
      simp only [slotValue, slotValue_const c rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rw [← add_mul, add_tsub_cancel_of_le (h _ (List.mem_cons_self ..)), one_mul]

theorem virtual_add (hU : U.Nonempty) (f g : Multiset V → ℝ≥0∞) :
    ∀ m items d, virtual U wbar (fun x => f x + g x) m items d =
      virtual U wbar f m items d + virtual U wbar g m items d
  | 0, _, _ => rfl
  | m + 1, items, d => by
      simp only [virtual]
      rw [← freshAvg_add]
      congr 1
      funext u
      rw [← slotValue_add]
      exact slotValue_congr (fun e => virtual_add hU f g m (u :: items) e) _ _

theorem virtual_const_mul (c : ℝ≥0∞) (f : Multiset V → ℝ≥0∞) :
    ∀ m items d, virtual U wbar (fun x => c * f x) m items d = c * virtual U wbar f m items d
  | 0, _, _ => rfl
  | m + 1, items, d => by
      simp only [virtual]
      rw [← freshAvg_mul]
      congr 1
      funext u
      rw [← slotValue_const_mul]
      exact slotValue_congr (fun e => virtual_const_mul c f m (u :: items) e) _ _

theorem virtual_const (hU : U.Nonempty) (hw : wbar ≤ 1) (c : ℝ≥0∞) :
    ∀ m items d, virtual U wbar (fun _ => c) m items d = c
  | 0, _, _ => rfl
  | m + 1, items, d => by
      simp only [virtual]
      have h : ∀ u, slotValue (virtual U wbar (fun _ => c) m (u :: items)) (d + {u}) (itemCoins wbar items) = c := by
        intro u
        rw [slotValue_congr (fun e => virtual_const hU hw c m (u :: items) e)]
        exact slotValue_const c _ (itemCoins_le hw items) _
      simp only [h]
      exact freshAvg_const U hU c

theorem virtual_mono_base {f g : Multiset V → ℝ≥0∞} (hfg : ∀ x, f x ≤ g x) :
    ∀ m items d, virtual U wbar f m items d ≤ virtual U wbar g m items d
  | 0, _, d => hfg d
  | m + 1, items, d => by
      simp only [virtual]
      refine freshAvg_mono U fun u _ => ?_
      exact slotValue_le_of_le (fun e => virtual_mono_base hfg m (u :: items) e) _ _

end Linear

/-! ### Future pairs created by the remaining budget -/

section Creation

variable (U : Finset V) (land : ℝ≥0∞)

/-- Expected value after `k` future pairs, each an item with a uniform view with probability
`land`. -/
noncomputable def creations (G : List V → ℝ≥0∞) : ℕ → List V → ℝ≥0∞
  | 0, items => G items
  | k + 1, items => (1 - land) * creations G k items + land * freshAvg U (fun v => creations G k (v :: items))

variable {U land}

theorem creations_mono {G H : List V → ℝ≥0∞} (hGH : ∀ items, G items ≤ H items) :
    ∀ k items, creations U land G k items ≤ creations U land H k items
  | 0, items => hGH items
  | k + 1, items => by
      simp only [creations]
      gcongr
      · exact creations_mono hGH k items
      · exact freshAvg_mono U fun v _ => creations_mono hGH k (v :: items)

theorem creations_add (G H : List V → ℝ≥0∞) :
    ∀ k items, creations U land (fun I => G I + H I) k items =
      creations U land G k items + creations U land H k items
  | 0, items => rfl
  | k + 1, items => by
      simp only [creations]
      rw [creations_add G H k items]
      have : (fun v => creations U land (fun I => G I + H I) k (v :: items)) =
          fun v => creations U land G k (v :: items) + creations U land H k (v :: items) := by
        funext v; exact creations_add G H k (v :: items)
      rw [this, freshAvg_add]
      ring

theorem creations_const_mul (c : ℝ≥0∞) (G : List V → ℝ≥0∞) :
    ∀ k items, creations U land (fun I => c * G I) k items = c * creations U land G k items
  | 0, items => rfl
  | k + 1, items => by
      simp only [creations]
      rw [creations_const_mul c G k items]
      have : (fun v => creations U land (fun I => c * G I) k (v :: items)) =
          fun v => c * creations U land G k (v :: items) := by
        funext v; exact creations_const_mul c G k (v :: items)
      rw [this, freshAvg_mul]
      ring

theorem creations_const (hU : U.Nonempty) (hland : land ≤ 1) (c : ℝ≥0∞) :
    ∀ k items, creations U land (fun _ => c) k items = c
  | 0, _ => rfl
  | k + 1, items => by
      simp only [creations]
      have : (fun v => creations U land (fun _ => c) k (v :: items)) = fun _ => c := by
        funext v; exact creations_const hU hland c k (v :: items)
      rw [this, freshAvg_const U hU, creations_const hU hland c k items, ← add_mul,
        tsub_add_cancel_of_le hland, one_mul]

/-- If the base value grows with items, so does the number of future pairs. -/
theorem creations_le_succ (hU : U.Nonempty) (hland : land ≤ 1) {G : List V → ℝ≥0∞}
    (hG : ∀ v items, G items ≤ G (v :: items)) (hperm : ∀ items items', items.Perm items' → G items = G items') :
    ∀ k items, creations U land G k items ≤ creations U land G (k + 1) items := by
  -- adding one future pair in front is the same as adding it at the end
  have hmono : ∀ k items v, creations U land G k items ≤ creations U land G k (v :: items) := by
    intro k
    induction k with
    | zero => intro items v; exact hG v items
    | succ k ih =>
        intro items v
        simp only [creations]
        gcongr
        · exact ih items v
        · refine freshAvg_mono U fun w _ => ?_
          calc creations U land G k (w :: items) ≤ creations U land G k (v :: w :: items) := ih _ v
            _ = creations U land G k (w :: v :: items) := by
                have hp : ∀ k' (a b : List V), a.Perm b → creations U land G k' a = creations U land G k' b := by
                  intro k'
                  induction k' with
                  | zero => intro a b hab; exact hperm a b hab
                  | succ k' ih' =>
                      intro a b hab
                      simp only [creations]
                      rw [ih' a b hab, show (fun x => creations U land G k' (x :: a)) =
                        (fun x => creations U land G k' (x :: b)) from funext fun x => ih' _ _ (hab.cons x)]
                exact hp k _ _ (List.Perm.swap w v items)
  intro k items
  simp only [creations]
  calc creations U land G k items = (1 - land) * creations U land G k items + land * creations U land G k items := by
        rw [← add_mul, tsub_add_cancel_of_le hland, one_mul]
    _ ≤ _ := by
        gcongr
        calc creations U land G k items = freshAvg U (fun _ => creations U land G k items) :=
              (freshAvg_const U hU _).symm
          _ ≤ _ := freshAvg_mono U fun v _ => hmono k items v

/-- Expectations over an outcome commute with future pairs. -/
theorem creations_tsum {β : Type} (weights : β → ℝ≥0∞) (G : β → List V → ℝ≥0∞) :
    ∀ k items, ∑' x, weights x * creations U land (G x) k items =
      creations U land (fun I => ∑' x, weights x * G x I) k items
  | 0, items => rfl
  | k + 1, items => by
      simp only [creations]
      rw [← creations_tsum weights G k items]
      have : (fun v => creations U land (fun I => ∑' x, weights x * G x I) k (v :: items)) =
          fun v => ∑' x, weights x * creations U land (G x) k (v :: items) := by
        funext v; exact (creations_tsum weights G k (v :: items)).symm
      rw [this]
      simp only [mul_add, tsum_add, freshAvg, Finset.mul_sum]
      congr 1
      · rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by ring
      · rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by ring

end Creation

/-! ### More on future pairs and slots -/

section More

variable {U : Finset V} {land wbar : ℝ≥0∞} {f : Multiset V → ℝ≥0∞}

theorem creations_mono_count (hU : U.Nonempty) (hland : land ≤ 1) {G : List V → ℝ≥0∞}
    (hG : ∀ v items, G items ≤ G (v :: items)) (hperm : ∀ items items', items.Perm items' → G items = G items')
    {k k' : ℕ} (hk : k ≤ k') (items : List V) : creations U land G k items ≤ creations U land G k' items := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (creations_le_succ hU hland hG hperm _ items)

theorem creations_zero_fun : ∀ k (items : List V), creations U land (fun _ => 0) k items = 0
  | 0, _ => rfl
  | k + 1, items => by
      simp only [creations, creations_zero_fun k]
      simp [freshAvg]

theorem creations_finset_sum {κ : Type} [DecidableEq κ] (S : Finset κ) (G : κ → List V → ℝ≥0∞) (k : ℕ) (items : List V) :
    creations U land (fun I => ∑ i ∈ S, G i I) k items = ∑ i ∈ S, creations U land (G i) k items := by
  induction S using Finset.induction_on with
  | empty => simpa using creations_zero_fun k items
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      rw [creations_add (G a) (fun I => ∑ i ∈ S, G i I), ih]

theorem virtual_zero_fun : ∀ m (items : List V) d, virtual U wbar (fun _ => 0) m items d = 0 := by
  intro m items d
  have h := virtual_const_mul (U := U) (wbar := wbar) 0 (fun _ => (1 : ℝ≥0∞)) m items d
  simpa using h

theorem virtual_finset_sum (hU : U.Nonempty) {κ : Type} [DecidableEq κ] (S : Finset κ) (g : κ → Multiset V → ℝ≥0∞) (m : ℕ)
    (items : List V) (d : Multiset V) :
    virtual U wbar (fun D => ∑ i ∈ S, g i D) m items d = ∑ i ∈ S, virtual U wbar (g i) m items d := by
  induction S using Finset.induction_on generalizing m items d with
  | empty => simpa using virtual_zero_fun m items d
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      rw [virtual_add hU (g a) (fun D => ∑ i ∈ S, g i D), ih]

/-- The virtual future of an average is the average of the virtual futures. -/
theorem virtual_freshAvg (hU : U.Nonempty) {W : Type} [DecidableEq W] (T : Finset W) (g : W → Multiset V → ℝ≥0∞) (m : ℕ)
    (items : List V) (d : Multiset V) :
    virtual U wbar (fun D => freshAvg T fun i => g i D) m items d =
      freshAvg T fun i => virtual U wbar (g i) m items d := by
  unfold freshAvg
  rw [virtual_const_mul, virtual_finset_sum hU]

theorem creations_freshAvg {W : Type} [DecidableEq W] (T : Finset W) (G : W → List V → ℝ≥0∞) (k : ℕ) (items : List V) :
    creations U land (fun I => freshAvg T fun i => G i I) k items =
      freshAvg T fun i => creations U land (G i) k items := by
  unfold freshAvg
  rw [creations_const_mul, creations_finset_sum]

end More

end FORS.Base.Domination

end

section

/-! The count of views per index (`cnt`) and the statement that a fresh view has a uniform index
(`UniformIndex`). Generic in the view type `V` and the index map `idx`. -/

open ENNReal

namespace FORS.Base.H0

open Domination

variable {V ι : Type} [DecidableEq ι] [Fintype ι] (idx : V → ι)

/-- Number of disclosed views at index `l`. -/
def cnt (d : Multiset V) (l : ι) : ℕ := (d.filter fun v => idx v = l).card

theorem cnt_add_single (d : Multiset V) (u : V) (l : ι) :
    cnt idx (d + {u}) l = cnt idx d l + if idx u = l then 1 else 0 := by
  unfold cnt
  rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton]
  split_ifs <;> simp

theorem cnt_zero (l : ι) : cnt idx (0 : Multiset V) l = 0 := by simp [cnt]

theorem prod_split {f : ι → ℝ≥0∞} (j : ι) : ∏ l, f l = f j * ∏ l ∈ Finset.univ.erase j, f l :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

/-- The fresh view has a uniform index. -/
def UniformIndex (U : Finset V) : Prop :=
  ∀ g : ι → ℝ≥0∞, freshAvg U (fun u => g (idx u)) = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ l, g l

end FORS.Base.H0

end
end

end

-- FORS/Base/VirtualOnce.lean
section

@[expose] public section

/-! A virtual future for signers that never sign a message twice. A slot is one future signature:
a fresh uniform view, disclosed. An item (a cached landed pair of a message not yet signed) has one
independent coin of probability `w` over the whole future, since only the single signing call of
its message can select it. -/

open ENNReal OracleComp

namespace FORS.Base.Domination

variable {V : Type}

/-! ### Coins over lists and averages -/

theorem slotValue_append (f : Multiset V → ℝ≥0∞) :
    ∀ (first second : List (ℝ≥0∞ × Multiset V)) current,
      slotValue f current (first ++ second) = slotValue (fun e => slotValue f e second) current first
  | [], _, _ => rfl
  | (p, S) :: rest, second, current => by
      simp only [List.cons_append, slotValue, slotValue_append f rest second]

theorem slotValue_freshAvg {W : Type} (U : Finset W) (h : W → Multiset V → ℝ≥0∞) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)) current,
      slotValue (fun e => freshAvg U fun u => h u e) current coins =
        freshAvg U fun u => slotValue (h u) current coins
  | [], _ => rfl
  | (p, S) :: rest, current => by
      simp only [slotValue, slotValue_freshAvg U h rest]
      rw [← freshAvg_mul, ← freshAvg_mul, ← freshAvg_add]

theorem slotValue_zero_coins (f : Multiset V → ℝ≥0∞) :
    ∀ (items : List V) current, slotValue f current (itemCoins 0 items) = f current
  | [], _ => rfl
  | w :: rest, current => by
      rw [itemCoins_cons]
      simp only [slotValue, slotValue_zero_coins f rest, zero_mul, zero_add, tsub_zero, one_mul]

/-! ### Fresh slots -/

section Fresh

variable (U : Finset V) (f : Multiset V → ℝ≥0∞)

/-- Expected base value after `m` fresh disclosed slots. -/
noncomputable def fresh : ℕ → Multiset V → ℝ≥0∞
  | 0, d => f d
  | m + 1, d => freshAvg U fun u => fresh m (d + {u})

variable {U f}

/-- Fresh slots are the virtual future without coins. -/
theorem fresh_eq_virtual : ∀ (m : ℕ) (items : List V) d, fresh U f m d = virtual U 0 f m items d
  | 0, _, _ => rfl
  | m + 1, items, d => by
      simp only [fresh, virtual, slotValue_zero_coins]
      congr 1
      funext u
      exact fresh_eq_virtual m (u :: items) (d + {u})

end Fresh

/-! ### One coin per item -/

section Once

variable (U : Finset V) (w : ℝ≥0∞) (f : Multiset V → ℝ≥0∞)

/-- One coin of probability `w` for every item, then `m` fresh slots. -/
noncomputable def virtualOnce (m : ℕ) (coins : List V) (d : Multiset V) : ℝ≥0∞ :=
  slotValue (fresh U f m) d (itemCoins w coins)

variable {U w f}

theorem virtualOnce_perm (m : ℕ) {coins coins' : List V} (hperm : coins.Perm coins') (d : Multiset V) :
    virtualOnce U w f m coins d = virtualOnce U w f m coins' d :=
  slotValue_perm _ (hperm.map _) _

theorem virtualOnce_add (hU : U.Nonempty) (f g : Multiset V → ℝ≥0∞) (m : ℕ) (coins : List V) (d : Multiset V) :
    virtualOnce U w (fun x => f x + g x) m coins d = virtualOnce U w f m coins d + virtualOnce U w g m coins d := by
  unfold virtualOnce
  rw [← slotValue_add]
  refine slotValue_congr (fun e => ?_) _ _
  rw [fresh_eq_virtual m [] e, fresh_eq_virtual m [] e, fresh_eq_virtual m [] e]
  exact virtual_add hU f g m [] e

theorem virtualOnce_const_mul (c : ℝ≥0∞) (f : Multiset V → ℝ≥0∞) (m : ℕ) (coins : List V) (d : Multiset V) :
    virtualOnce U w (fun x => c * f x) m coins d = c * virtualOnce U w f m coins d := by
  unfold virtualOnce
  rw [← slotValue_const_mul]
  refine slotValue_congr (fun e => ?_) _ _
  rw [fresh_eq_virtual m [] e, fresh_eq_virtual m [] e]
  exact virtual_const_mul c f m [] e

theorem virtualOnce_const (hU : U.Nonempty) (hw : w ≤ 1) (c : ℝ≥0∞) (m : ℕ) (coins : List V) (d : Multiset V) :
    virtualOnce U w (fun _ => c) m coins d = c := by
  unfold virtualOnce
  rw [slotValue_congr (fun e => (fresh_eq_virtual m [] e).trans (virtual_const hU zero_le_one c m [] e))]
  exact slotValue_const c _ (itemCoins_le hw coins) _

theorem virtualOnce_mono_base {f g : Multiset V → ℝ≥0∞} (hfg : ∀ x, f x ≤ g x) (m : ℕ) (coins : List V)
    (d : Multiset V) : virtualOnce U w f m coins d ≤ virtualOnce U w g m coins d := by
  unfold virtualOnce
  refine slotValue_le_of_le (fun e => ?_) _ _
  rw [fresh_eq_virtual m [] e, fresh_eq_virtual m [] e]
  exact virtual_mono_base hfg m [] e

/-- One fresh slot after the coins of `rest`: the virtual future of one more slot, seen through the
coins of the other items. -/
theorem virtualOnce_succ (m : ℕ) (first rest : List V) (d : Multiset V) :
    virtualOnce U w f (m + 1) (first ++ rest) d =
      slotValue (fun e => freshAvg U fun u => virtualOnce U w f m rest (e + {u})) d (itemCoins w first) := by
  unfold virtualOnce itemCoins
  rw [List.map_append, slotValue_append]
  refine slotValue_congr (fun e => ?_) _ _
  change slotValue (fun e' => freshAvg U fun u => fresh U f m (e' + {u})) e _ = _
  rw [slotValue_freshAvg]
  congr 1
  funext u
  exact slotValue_translate (fresh U f m) {u} _ e

theorem virtualOnce_freshAvg (hU : U.Nonempty) {W : Type} [DecidableEq W] (T : Finset W)
    (g : W → Multiset V → ℝ≥0∞) (m : ℕ) (coins : List V) (d : Multiset V) :
    virtualOnce U w (fun D => freshAvg T fun i => g i D) m coins d =
      freshAvg T fun i => virtualOnce U w (g i) m coins d := by
  unfold virtualOnce
  rw [slotValue_congr (fun e => (fresh_eq_virtual m [] e).trans (virtual_freshAvg hU T g m [] e))]
  rw [slotValue_freshAvg]
  congr 1
  funext i
  exact slotValue_congr (fun e => (fresh_eq_virtual m [] e).symm) _ _

end Once

end FORS.Base.Domination
end

end

-- FORS/Base/VirtualMono.lean
section

@[expose] public section

/-! The one-coin virtual future for monotone base functions. The FORS witness (a cover
indicator) is monotone but not supermodular, so the lemmas that add coins by their gains do
not apply. Instead a list of `ℓ` coins of probability `w` dominates any disclosure of a single item
of the list with probability `e` per item, `e (1 + w ℓ) ≤ w`, together with the base value: a coin
coupling that gives each item the leftover mass of the coins before it. For the grinding signer
`w = 1/R` and `e = 1/(ℓ + R)` with `R = (2^128 - Cmax) landing`. -/

open ENNReal

namespace FORS.Security.Domination

open FORS.Base.Domination

variable {V : Type}

/-! ### Fresh slots and coins for monotone base functions -/

section Mono

variable (U : Finset V) {f : Multiset V → ℝ≥0∞}

theorem fresh_mono (hmono : Monotone' f) : ∀ m, Monotone' (fresh U f m)
  | 0 => hmono
  | m + 1 => fun _ _ hle => freshAvg_mono U fun _ _ =>
      fresh_mono hmono m _ _ (add_le_add hle le_rfl)

theorem fresh_ne_top (hU : U.Nonempty) (hfin : ∀ d, f d ≠ ⊤) : ∀ m d, fresh U f m d ≠ ⊤
  | 0, d => hfin d
  | m + 1, _ => freshAvg_ne_top hU fun _ => fresh_ne_top hU hfin m _

theorem base_le_fresh (hU : U.Nonempty) (hmono : Monotone' f) : ∀ m d, f d ≤ fresh U f m d
  | 0, _ => le_rfl
  | m + 1, d => by
      calc f d = freshAvg U (fun _ => f d) := (freshAvg_const U hU _).symm
        _ ≤ _ := freshAvg_mono U fun u _ =>
            le_trans (hmono _ _ (Multiset.le_add_right _ _)) (base_le_fresh hU hmono m _)

variable {U}

theorem base_le_slotValue {Φ : Multiset V → ℝ≥0∞} (hmono : Monotone' Φ) :
    ∀ (coins : List (ℝ≥0∞ × Multiset V)), (∀ c ∈ coins, c.1 ≤ 1) → ∀ d, Φ d ≤ slotValue Φ d coins
  | [], _, _ => le_rfl
  | (p, extra) :: rest, hp, d => by
      have hp1 : p ≤ 1 := hp _ (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, c.1 ≤ 1 := fun c hc => hp c (List.mem_cons_of_mem _ hc)
      simp only [slotValue]
      calc Φ d = p * Φ d + (1 - p) * Φ d := by rw [← add_mul, add_tsub_cancel_of_le hp1, one_mul]
        _ ≤ _ := by
            gcongr
            · exact le_trans (hmono _ _ (Multiset.le_add_right _ _)) (base_le_slotValue hmono rest hrest _)
            · exact base_le_slotValue hmono rest hrest d

variable {w : ℝ≥0∞}

theorem virtualOnce_mono (hmono : Monotone' f) (m : ℕ) (coins : List V) :
    Monotone' (virtualOnce U w f m coins) :=
  slotValue_mono _ (fresh_mono U hmono m) _

theorem virtualOnce_ne_top (hU : U.Nonempty) (hw : w ≤ 1) (hfin : ∀ d, f d ≠ ⊤) (m : ℕ) (coins : List V)
    (d : Multiset V) : virtualOnce U w f m coins d ≠ ⊤ :=
  slotValue_ne_top _ (fresh_ne_top U hU hfin m) _ _ (itemCoins_le hw coins)

/-- More coins, more virtual disclosures. -/
theorem virtualOnce_le_consM (hw : w ≤ 1) (hmono : Monotone' f) (m : ℕ) (coins : List V) (v : V)
    (d : Multiset V) : virtualOnce U w f m coins d ≤ virtualOnce U w f m (v :: coins) d := by
  unfold virtualOnce
  rw [itemCoins_cons]
  simp only [slotValue]
  change virtualOnce U w f m coins d ≤ w * virtualOnce U w f m coins (d + {v}) + (1 - w) * virtualOnce U w f m coins d
  have hab : virtualOnce U w f m coins d ≤ virtualOnce U w f m coins (d + {v}) :=
    virtualOnce_mono hmono m coins _ _ (Multiset.le_add_right _ _)
  calc virtualOnce U w f m coins d = w * virtualOnce U w f m coins d + (1 - w) * virtualOnce U w f m coins d := by
        rw [← add_mul, add_tsub_cancel_of_le hw, one_mul]
    _ ≤ _ := by gcongr

/-- The virtual future only adds disclosures. -/
theorem base_le_virtualOnceM (hU : U.Nonempty) (hw : w ≤ 1) (hmono : Monotone' f) (m : ℕ) (coins : List V)
    (d : Multiset V) : f d ≤ virtualOnce U w f m coins d :=
  le_trans (base_le_fresh U hU hmono m d)
    (base_le_slotValue (fresh_mono U hmono m) _ (itemCoins_le hw coins) d)

end Mono

/-! ### The coin coupling -/

variable {Φ : Multiset V → ℝ≥0∞}

end FORS.Security.Domination
end

end

-- FORS/ScanSigner/LoopWalk.lean
section

@[expose] public section

/-!
# The value of the scan loop `R = R0 + i δ`

A signer that derives one start `R0` per message and tries `R0, R0 + δ, ...` is, for one message and
one state of the digest cache, a walk over positions: a position is `fresh` (digest not queried: it
lands with probability `p`), a cached `miss` (the walk goes on) or a cached `hit` (the walk stops
there). `walk` is the expected payoff of the walk from a start, with a payoff `item x` at a cached
hit `x`, `fr` at a fresh position that lands and `ex` when the attempts are exhausted.

Main results, for a successor `σ` that does not return to a position within the attempt limit:

* `probe_eq`: one digest query at a fresh position `y`. Averaged over its two outcomes (hit with
  payoff `c`, miss), the walk from any other start changes by `p · reach · (c − fr)`, where `reach`
  is the probability that the start reaches `y`.
* `sum_reach_le`: the fresh starts reach a given position with total weight at most `(1 − p)/p`.
* `creation_le`: with the group value `gv` (fresh payoff `base` for a fresh start, `favg` for a
  cached one: the pending mass of dangling queries), a query raises the value by at most
  `(2 − p) · (favg − base)` in the mean. This is the creation rate of the scan loop: `2 − p` times
  the rate of independent attempts, and it is attained.
* `mass_le`: the starts that do not end at a cached hit weigh at least
  `card − (cached positions) − (cached hits) · (1 − p)/p`.

Nothing here mentions hashing.
-/

open ENNReal

namespace FORS.LoopWalk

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

/-- The walk is additive in its payoffs. -/
theorem walk_add (st : α → St) (item item' : α → ℝ≥0∞) (fr fr' ex ex' : ℝ≥0∞) :
    ∀ (A : ℕ) (r : α), walk σ p st (fun x => item x + item' x) (fr + fr') (ex + ex') A r =
      walk σ p st item fr ex A r + walk σ p st item' fr' ex' A r
  | 0, _ => rfl
  | A + 1, r => by
      cases h : st r with
      | hit => rw [walk_succ_hit _ _ _ _ h, walk_succ_hit _ _ _ _ h, walk_succ_hit _ _ _ _ h]
      | miss =>
          rw [walk_succ_miss _ _ _ _ h, walk_succ_miss _ _ _ _ h, walk_succ_miss _ _ _ _ h]
          exact walk_add st item item' fr fr' ex ex' A (σ r)
      | fresh =>
          rw [walk_succ_fresh _ _ _ _ h, walk_succ_fresh _ _ _ _ h, walk_succ_fresh _ _ _ _ h,
            walk_add st item item' fr fr' ex ex' A (σ r)]
          ring

/-- The walk is homogeneous in its payoffs. -/
theorem walk_const_mul (st : α → St) (item : α → ℝ≥0∞) (fr ex c : ℝ≥0∞) :
    ∀ (A : ℕ) (r : α), walk σ p st (fun x => c * item x) (c * fr) (c * ex) A r =
      c * walk σ p st item fr ex A r
  | 0, _ => rfl
  | A + 1, r => by
      cases h : st r with
      | hit => rw [walk_succ_hit _ _ _ _ h, walk_succ_hit _ _ _ _ h]
      | miss =>
          rw [walk_succ_miss _ _ _ _ h, walk_succ_miss _ _ _ _ h]
          exact walk_const_mul st item fr ex c A (σ r)
      | fresh =>
          rw [walk_succ_fresh _ _ _ _ h, walk_succ_fresh _ _ _ _ h, walk_const_mul st item fr ex c A (σ r)]
          ring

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

/-- Payoffs at least `c`: the walk pays at least `c`. -/
theorem le_walk (hp : p ≤ 1) (st : α → St) {item : α → ℝ≥0∞} {fr ex c : ℝ≥0∞} (hi : ∀ x, c ≤ item x)
    (hf : c ≤ fr) (he : c ≤ ex) (A : ℕ) (r : α) : c ≤ walk σ p st item fr ex A r :=
  (le_of_eq (walk_const hp st c A r).symm).trans (walk_mono st hi hf he A r)

/-- **A stopped walk is below the walk.** Turning a position into a hit that pays no more than any
other outcome can only lower the payoff. -/
theorem walk_stop_le [DecidableEq α] (hp : p ≤ 1) (st : α → St) {item : α → ℝ≥0∞} {fr ex c : ℝ≥0∞}
    (hi : ∀ x, c ≤ item x) (hf : c ≤ fr) (he : c ≤ ex) (y : α) :
    ∀ (A : ℕ) (r : α), walk σ p (Function.update st y .hit) (Function.update item y c) fr ex A r ≤
      walk σ p st item fr ex A r
  | 0, _ => le_rfl
  | A + 1, r => by
      by_cases hr : r = y
      · subst hr
        rw [walk_succ_hit _ _ _ _ (Function.update_self ..), Function.update_self]
        exact le_walk hp st hi hf he (A + 1) r
      · have hst : Function.update st y St.hit r = st r := Function.update_of_ne hr _ _
        have hit : Function.update item y c r = item r := Function.update_of_ne hr _ _
        have ih := walk_stop_le hp st hi hf he y A (σ r)
        cases h : st r with
        | hit => rw [walk_succ_hit _ _ _ _ (hst.trans h), walk_succ_hit _ _ _ _ h, hit]
        | miss => rw [walk_succ_miss _ _ _ _ (hst.trans h), walk_succ_miss _ _ _ _ h]; exact ih
        | fresh =>
            rw [walk_succ_fresh _ _ _ _ (hst.trans h), walk_succ_fresh _ _ _ _ h]
            gcongr

/-- The walk is affine in the fresh payoff. -/
theorem walk_fr_add (st : α → St) (item : α → ℝ≥0∞) (fr δ ex : ℝ≥0∞) (A : ℕ) (r : α) :
    walk σ p st item (fr + δ) ex A r =
      walk σ p st item fr ex A r + δ * walk σ p st (fun _ => 0) 1 0 A r := by
  have h := walk_add (σ := σ) (p := p) st item (fun _ => δ * 0) fr (δ * 1) ex (δ * 0) A r
  rw [walk_const_mul] at h
  simpa only [mul_zero, add_zero, mul_one] using h

/-- Only the payoffs at cached hits matter. -/
theorem walk_congr_item (st : α → St) {item item' : α → ℝ≥0∞} (fr ex : ℝ≥0∞)
    (h : ∀ x, st x = .hit → item x = item' x) :
    ∀ (A : ℕ) (r : α), walk σ p st item fr ex A r = walk σ p st item' fr ex A r
  | 0, _ => rfl
  | A + 1, r => by
      cases h' : st r with
      | hit => rw [walk_succ_hit _ _ _ _ h', walk_succ_hit _ _ _ _ h', h r h']
      | miss => rw [walk_succ_miss _ _ _ _ h', walk_succ_miss _ _ _ _ h', walk_congr_item st fr ex h A (σ r)]
      | fresh => rw [walk_succ_fresh _ _ _ _ h', walk_succ_fresh _ _ _ _ h', walk_congr_item st fr ex h A (σ r)]

/-- A position that the walk does not visit does not matter. -/
theorem walk_update_of_not_visit [DecidableEq α] (st : α → St) (item : α → ℝ≥0∞) (fr ex : ℝ≥0∞) (y : α)
    (s : St) (c : ℝ≥0∞) :
    ∀ (A : ℕ) (r : α), (∀ i, i < A → (σ ^ i) r ≠ y) →
      walk σ p (Function.update st y s) (Function.update item y c) fr ex A r = walk σ p st item fr ex A r
  | 0, _, _ => rfl
  | A + 1, r, h => by
      have hr : r ≠ y := by simpa using h 0 (Nat.succ_pos A)
      have hnext : ∀ i, i < A → (σ ^ i) (σ r) ≠ y := fun i hi => by
        have := h (i + 1) (Nat.succ_lt_succ hi)
        rwa [pow_succ, Equiv.Perm.mul_apply] at this
      have hst : Function.update st y s r = st r := Function.update_of_ne hr _ _
      have hit : Function.update item y c r = item r := Function.update_of_ne hr _ _
      have ih := walk_update_of_not_visit st item fr ex y s c A (σ r) hnext
      cases h' : st r with
      | hit => rw [walk_succ_hit _ _ _ _ (hst.trans h'), walk_succ_hit _ _ _ _ h', hit]
      | miss => rw [walk_succ_miss _ _ _ _ (hst.trans h'), walk_succ_miss _ _ _ _ h', ih]
      | fresh => rw [walk_succ_fresh _ _ _ _ (hst.trans h'), walk_succ_fresh _ _ _ _ h', ih]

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

/-- **One query, one start.** A fresh position `y` is queried: it becomes a hit with payoff `c` with
probability `p` and a miss otherwise. In the mean the walk from any start gains `p · reach · c` and
loses `p · reach · fr`. -/
theorem probe_eq (hp : p ≤ 1) (st : α → St) (item : α → ℝ≥0∞) (fr ex c : ℝ≥0∞) (y : α)
    (hy : st y = .fresh) :
    ∀ (A : ℕ), (∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) → ∀ r : α,
      p * walk σ p (Function.update st y .hit) (Function.update item y c) fr ex A r +
          (1 - p) * walk σ p (Function.update st y .miss) item fr ex A r +
          p * reach σ p st y A r * fr =
        walk σ p st item fr ex A r + p * reach σ p st y A r * c
  | 0, _, r => by
      simp only [walk_zero, reach, mul_zero, zero_mul, add_zero]
      rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
  | A + 1, hA, r => by
      have hA' : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y := fun j h0 hj => hA j h0 (Nat.lt_succ_of_lt hj)
      by_cases hr : r = y
      · subst hr
        have hmiss : walk σ p (Function.update st r .miss) item fr ex A (σ r) = walk σ p st item fr ex A (σ r) := by
          have h := walk_update_of_not_visit (σ := σ) (p := p) st item fr ex r .miss (item r) A (σ r)
            (fun i hi => by
              have := hA (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)
              rwa [pow_succ, Equiv.Perm.mul_apply] at this)
          rwa [Function.update_eq_self] at h
        rw [walk_succ_hit _ _ _ _ (Function.update_self ..), walk_succ_miss _ _ _ _ (Function.update_self ..),
          walk_succ_fresh _ _ _ _ hy, reach_self, Function.update_self, hmiss]
        ring
      · have hsth : Function.update st y St.hit r = st r := Function.update_of_ne hr _ _
        have hstm : Function.update st y St.miss r = st r := Function.update_of_ne hr _ _
        have hitem : Function.update item y c r = item r := Function.update_of_ne hr _ _
        have ih := probe_eq hp st item fr ex c y hy A hA' (σ r)
        cases h : st r with
        | hit =>
            rw [walk_succ_hit _ _ _ _ (hsth.trans h), walk_succ_hit _ _ _ _ (hstm.trans h),
              walk_succ_hit _ _ _ _ h, reach_succ_hit A hr h, hitem]
            simp only [mul_zero, zero_mul, add_zero]
            rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
        | miss =>
            rw [walk_succ_miss _ _ _ _ (hsth.trans h), walk_succ_miss _ _ _ _ (hstm.trans h),
              walk_succ_miss _ _ _ _ h, reach_succ_miss A hr h]
            exact ih
        | fresh =>
            rw [walk_succ_fresh _ _ _ _ (hsth.trans h), walk_succ_fresh _ _ _ _ (hstm.trans h),
              walk_succ_fresh _ _ _ _ h, reach_succ_fresh A hr h]
            set W1 := walk σ p (Function.update st y St.hit) (Function.update item y c) fr ex A (σ r)
            set W2 := walk σ p (Function.update st y St.miss) item fr ex A (σ r)
            set W := walk σ p st item fr ex A (σ r)
            set ρ := reach σ p st y A (σ r)
            have hsplit : p * (p * fr) + (1 - p) * (p * fr) = p * fr := by
              rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
            calc p * (p * fr + (1 - p) * W1) + (1 - p) * (p * fr + (1 - p) * W2) + p * ((1 - p) * ρ) * fr
                = (p * (p * fr) + (1 - p) * (p * fr)) + (1 - p) * (p * W1 + (1 - p) * W2 + p * ρ * fr) := by ring
              _ = p * fr + (1 - p) * (W + p * ρ * c) := by rw [hsplit, ih]
              _ = _ := by ring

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

variable (σ p) in
/-- **The group value** of one message, up to the factor `1 / card`: the sum over the starts of the
walk payoffs, where a fresh position that lands pays `base` to a fresh start (the view of that
signature is fresh: nothing beyond the slot) and `favg` to a cached start (pending mass of a
dangling query). Exhausted attempts pay `base`. -/
noncomputable def gv (st : α → St) (item : α → ℝ≥0∞) (base favg : ℝ≥0∞) (A : ℕ) : ℝ≥0∞ :=
  ∑ r, walk σ p st item (if st r = .fresh then base else favg) base A r

omit [DecidableEq α] in
theorem gv_add (st : α → St) (item item' : α → ℝ≥0∞) (base base' favg favg' : ℝ≥0∞) (A : ℕ) :
    gv σ p st (fun x => item x + item' x) (base + base') (favg + favg') A =
      gv σ p st item base favg A + gv σ p st item' base' favg' A := by
  unfold gv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← walk_add]
  congr 1
  split_ifs <;> rfl

omit [DecidableEq α] in
theorem gv_const_mul (st : α → St) (item : α → ℝ≥0∞) (base favg c : ℝ≥0∞) (A : ℕ) :
    gv σ p st (fun x => c * item x) (c * base) (c * favg) A = c * gv σ p st item base favg A := by
  unfold gv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← walk_const_mul]
  congr 1
  split_ifs <;> rfl

omit [DecidableEq α] in
theorem gv_mono (st : α → St) {item item' : α → ℝ≥0∞} {base base' favg favg' : ℝ≥0∞}
    (hi : ∀ x, item x ≤ item' x) (hb : base ≤ base') (hf : favg ≤ favg') (A : ℕ) :
    gv σ p st item base favg A ≤ gv σ p st item' base' favg' A := by
  unfold gv
  refine Finset.sum_le_sum fun r _ => walk_mono st hi ?_ hb A r
  split_ifs
  · exact hb
  · exact hf

omit [DecidableEq α] in
/-- Constant payoffs: every start pays the constant. -/
theorem gv_const (hp : p ≤ 1) (st : α → St) (c : ℝ≥0∞) (A : ℕ) :
    gv σ p st (fun _ => c) c c A = Fintype.card α * c := by
  unfold gv
  simp only [ite_self, walk_const hp st c A, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq α] in
theorem gv_congr_item (st : α → St) {item item' : α → ℝ≥0∞} (base favg : ℝ≥0∞)
    (h : ∀ x, st x = .hit → item x = item' x) (A : ℕ) :
    gv σ p st item base favg A = gv σ p st item' base favg A := by
  unfold gv
  exact Finset.sum_congr rfl fun r _ => walk_congr_item st _ _ h A r

omit [DecidableEq α] in
theorem gv_zero (st : α → St) (A : ℕ) : gv σ p st (fun _ => 0) 0 0 A = 0 := by
  have h := gv_const_mul (σ := σ) (p := p) st (fun _ => 0) 0 0 0 A
  simpa using h

omit [DecidableEq α] in
/-- The group value is additive over finite sums of payoffs. -/
theorem gv_sum {ι : Type} [DecidableEq ι] (T : Finset ι) (st : α → St) (f : ι → α → ℝ≥0∞) (b fa : ι → ℝ≥0∞)
    (A : ℕ) :
    gv σ p st (fun x => ∑ t ∈ T, f t x) (∑ t ∈ T, b t) (∑ t ∈ T, fa t) A =
      ∑ t ∈ T, gv σ p st (f t) (b t) (fa t) A := by
  induction T using Finset.induction_on with
  | empty => simp [gv_zero]
  | insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      rw [gv_add, ih]

omit [DecidableEq α] in
/-- No cached position: every start pays `base`. -/
theorem gv_fresh (hp : p ≤ 1) (st : α → St) (hst : ∀ r, st r = .fresh) (item : α → ℝ≥0∞) (base favg : ℝ≥0∞)
    (A : ℕ) : gv σ p st item base favg A = Fintype.card α * base := by
  have hw : ∀ (A : ℕ) (r : α), walk σ p st item base base A r = base := by
    intro A
    induction A with
    | zero => intro r; rfl
    | succ A ih =>
        intro r
        rw [walk_succ_fresh _ _ _ _ (hst r), ih, ← add_mul, add_tsub_cancel_of_le hp, one_mul]
  unfold gv
  simp only [hst, ite_true, hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A group value with one more hit that pays the base value is below the group value. -/
theorem gv_stop_le (hp : p ≤ 1) (st : α → St) {item : α → ℝ≥0∞} {base favg : ℝ≥0∞} (hi : ∀ x, base ≤ item x)
    (hf : base ≤ favg) (y : α) (hy : st y = .fresh) (A : ℕ) :
    gv σ p (Function.update st y .hit) (Function.update item y base) base favg A ≤ gv σ p st item base favg A := by
  unfold gv
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : r = y
  · subst hr
    rw [ite_eq_right (by rw [Function.update_self]; simp), ite_eq_left hy]
    rcases A with _ | A
    · exact le_rfl
    · rw [walk_succ_hit _ _ _ _ (Function.update_self ..), Function.update_self]
      exact le_walk hp st hi le_rfl le_rfl (A + 1) r
  · rw [Function.update_of_ne hr]
    refine walk_stop_le hp st hi ?_ le_rfl y A r
    split_ifs
    · exact le_rfl
    · exact hf

/-- The group value as an explicit linear form in its payoffs. -/
theorem gv_decomp (st : α → St) (item : α → ℝ≥0∞) (base favg : ℝ≥0∞) (A : ℕ) :
    gv σ p st item base favg A =
      ∑ z, item z * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A +
        base * gv σ p st (fun _ => 0) 1 0 A + favg * gv σ p st (fun _ => 0) 0 1 A := by
  have hitem : gv σ p st item 0 0 A = ∑ z, item z * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A := by
    have hz : ∀ z, gv σ p st (fun x => item z * (if x = z then 1 else 0)) 0 0 A =
        item z * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A := by
      intro z
      have h := gv_const_mul (σ := σ) (p := p) st (fun x => if x = z then 1 else 0) 0 0 (item z) A
      simpa using h
    have h := gv_sum (σ := σ) (p := p) Finset.univ st (fun z x => item z * (if x = z then 1 else 0))
      (fun _ => 0) (fun _ => 0) A
    simp only [Finset.sum_const_zero, hz] at h
    rw [← h]
    congr 1
    funext x
    simp
  calc gv σ p st item base favg A
      = gv σ p st (fun x => (item x + base * 0) + favg * 0) ((0 + base * 1) + favg * 0) ((0 + base * 0) + favg * 1) A := by
        simp
    _ = _ := by
        rw [gv_add st (fun x => item x + base * 0) (fun _ => favg * 0), gv_add st item (fun _ => base * 0),
          gv_const_mul, gv_const_mul, hitem]

omit [Fintype α] in
/-- One query, one start: the mean payoff after a query at the fresh position `y` (hit with payoff
`favg = base + δ`, or miss). -/
theorem start_le (hp : p ≤ 1) (st : α → St) (item : α → ℝ≥0∞) (base δ : ℝ≥0∞) (hbase : base ≠ ⊤)
    (hδ : δ ≠ ⊤) (y : α) (hy : st y = .fresh) (A : ℕ) (hA : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) (r : α) :
    p * walk σ p (Function.update st y .hit) (Function.update item y (base + δ))
          (if Function.update st y St.hit r = .fresh then base else base + δ) base A r +
        (1 - p) * walk σ p (Function.update st y .miss) item
          (if Function.update st y St.miss r = .fresh then base else base + δ) base A r ≤
      walk σ p st item (if st r = .fresh then base else base + δ) base A r +
        (if r ≠ y ∧ st r = .fresh then p * reach σ p st y A r * δ else 0) + (if r = y then δ else 0) := by
  by_cases hr : r = y
  · subst hr
    rw [Function.update_self, Function.update_self, ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left hy,
      ite_eq_right (by simp), ite_eq_left rfl, add_zero]
    rcases A with _ | A
    · simp only [walk_zero]
      rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
      exact le_self_add
    · have hmiss : walk σ p (Function.update st r .miss) item (base + δ) base A (σ r) =
          walk σ p st item (base + δ) base A (σ r) := by
        have h := walk_update_of_not_visit (σ := σ) (p := p) st item (base + δ) base r .miss (item r) A (σ r)
          (fun i hi => by
            have := hA (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)
            rwa [pow_succ, Equiv.Perm.mul_apply] at this)
        rwa [Function.update_eq_self] at h
      rw [walk_succ_hit _ _ _ _ (Function.update_self ..), walk_succ_miss _ _ _ _ (Function.update_self ..),
        walk_succ_fresh _ _ _ _ hy, Function.update_self, hmiss, walk_fr_add]
      set X := walk σ p st item base base A (σ r)
      set F := walk σ p st (fun _ => 0) 1 0 A (σ r)
      have hF : F ≤ 1 := walk_le hp st (fun _ => zero_le_one) le_rfl zero_le_one A (σ r)
      calc p * (base + δ) + (1 - p) * (X + δ * F)
          ≤ p * (base + δ) + (1 - p) * (X + δ * 1) := by gcongr
        _ = p * base + (1 - p) * X + (p + (1 - p)) * δ := by ring
        _ = p * base + (1 - p) * X + δ := by rw [add_tsub_cancel_of_le hp, one_mul]
  · have hsth : Function.update st y St.hit r = st r := Function.update_of_ne hr _ _
    have hstm : Function.update st y St.miss r = st r := Function.update_of_ne hr _ _
    rw [hsth, hstm, ite_eq_right hr, add_zero]
    have hρ : p * reach σ p st y A r ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top one_ne_top hp) (reach_ne_top st y A r)
    by_cases hfr : st r = .fresh
    · rw [ite_eq_left hfr, ite_eq_left ⟨hr, hfr⟩]
      have h := probe_eq hp st item base base (base + δ) y hy A hA r
      have h2 : p * walk σ p (Function.update st y .hit) (Function.update item y (base + δ)) base base A r +
          (1 - p) * walk σ p (Function.update st y .miss) item base base A r + p * reach σ p st y A r * base =
          (walk σ p st item base base A r + p * reach σ p st y A r * δ) + p * reach σ p st y A r * base := by
        rw [h]; ring
      exact le_of_eq ((ENNReal.add_left_inj (ENNReal.mul_ne_top hρ hbase)).1 h2)
    · rw [ite_eq_right hfr, ite_eq_right (fun h => hfr h.2), add_zero]
      have h := probe_eq hp st item (base + δ) base (base + δ) y hy A hA r
      exact le_of_eq ((ENNReal.add_left_inj (ENNReal.mul_ne_top hρ (ENNReal.add_ne_top.2 ⟨hbase, hδ⟩))).1 h)

/-- **The creation rate of the scan loop.** A query at a fresh position raises the group value by at
most `(2 − p) δ` in the mean, `δ = favg − base` the gain of a fresh uniform view. -/
theorem creation_le (hp : p ≤ 1) (st : α → St) (item : α → ℝ≥0∞) (base δ : ℝ≥0∞) (hbase : base ≠ ⊤)
    (hδ : δ ≠ ⊤) (y : α) (hy : st y = .fresh) (A : ℕ) (hA : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) :
    p * gv σ p (Function.update st y .hit) (Function.update item y (base + δ)) base (base + δ) A +
        (1 - p) * gv σ p (Function.update st y .miss) item base (base + δ) A ≤
      gv σ p st item base (base + δ) A + (1 - p) * δ + δ := by
  unfold gv
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun r _ => start_le hp st item base δ hbase hδ y hy A hA r) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y (fun _ => δ),
    ite_eq_left (Finset.mem_univ y)]
  gcongr
  have h := sum_reach_le hp st y A hA
  calc ∑ r, (if r ≠ y ∧ st r = .fresh then p * reach σ p st y A r * δ else 0)
      = (p * ∑ r, (if r ≠ y ∧ st r = .fresh then reach σ p st y A r else 0)) * δ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
    _ ≤ (1 - p) * δ := mul_le_mul' h le_rfl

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

/-- **The mass on the identity.** The starts whose walk leaves the disclosures unchanged (a fresh
start that ends at a fresh position, or exhausted attempts) weigh at least the number of positions
minus the cached ones and `(1 − p)/p` per cached hit. -/
theorem mass_le (hp : p ≤ 1) (st : α → St) (A : ℕ) (hA : ∀ x j, 0 < j → j < A → (σ ^ j) x ≠ x) :
    p * (Fintype.card α : ℝ≥0∞) ≤
      p * gv σ p st (fun _ => 0) 1 0 A + p * (Finset.univ.filter fun r => st r ≠ .fresh).card +
        (Finset.univ.filter fun x => st x = .hit).card * (1 - p) := by
  have hone : ∀ r, (1 : ℝ≥0∞) = walk σ p st (fun _ => 0) (if st r = .fresh then 1 else 0) 1 A r +
      walk σ p st (fun _ => 1) (if st r = .fresh then 0 else 1) 0 A r := by
    intro r
    rw [← walk_add]
    have h := walk_const (σ := σ) hp st (1 : ℝ≥0∞) A r
    convert h.symm using 2
    · simp
    · split_ifs <;> simp
    · simp
  have hoth : ∀ r, walk σ p st (fun _ => 1) (if st r = .fresh then 0 else 1) 0 A r ≤
      (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) + (if st r ≠ .fresh then 1 else 0) := by
    intro r
    by_cases hr : st r = .fresh
    · simp [hr]
    · rw [ite_eq_right hr, ite_eq_right hr, zero_add, ite_eq_left hr]
      exact walk_le hp st (fun _ => le_rfl) le_rfl zero_le_one A r
  have hcard : (Fintype.card α : ℝ≥0∞) ≤ gv σ p st (fun _ => 0) 1 0 A +
      (∑ r, (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) +
        (Finset.univ.filter fun r => st r ≠ .fresh).card) := by
    calc (Fintype.card α : ℝ≥0∞) = ∑ _r : α, (1 : ℝ≥0∞) := by simp
      _ = ∑ r, (walk σ p st (fun _ => 0) (if st r = .fresh then 1 else 0) 1 A r +
            walk σ p st (fun _ => 1) (if st r = .fresh then 0 else 1) 0 A r) :=
          Finset.sum_congr rfl fun r _ => hone r
      _ ≤ ∑ r, (walk σ p st (fun _ => 0) (if st r = .fresh then 1 else 0) 1 A r +
            ((if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) + (if st r ≠ .fresh then 1 else 0))) :=
          Finset.sum_le_sum fun r _ => add_le_add le_rfl (hoth r)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 2
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc p * (Fintype.card α : ℝ≥0∞) ≤ p * (gv σ p st (fun _ => 0) 1 0 A +
        (∑ r, (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) +
          (Finset.univ.filter fun r => st r ≠ .fresh).card)) := mul_le_mul' le_rfl hcard
    _ = p * gv σ p st (fun _ => 0) 1 0 A + p * (Finset.univ.filter fun r => st r ≠ .fresh).card +
          p * ∑ r, (if st r = .fresh then walk σ p st (fun _ => 1) 0 0 A r else 0) := by ring
    _ ≤ _ := add_le_add le_rfl (sum_fresh_hit_le hp st A hA)

end Group

end FORS.LoopWalk
end

end

-- FORS/ScanSigner/Group.lean
section

@[expose] public section

/-!
# The group of one message in the virtual future

For the scan loop `R = R0 + i δ` the cached digests of one unsigned message act on the potential as
one operator `grp`: the mean, over the start `R0`, of the walk payoffs, where a cached hit `x`
discloses `ext x` (its view), a fresh position that lands discloses nothing for a fresh start (the
fresh view of that signature is the slot's) and a fresh uniform view for a cached start (pending
mass of a dangling query). It is an average of translations of the base function, so it commutes
with the other operators of the virtual future.

* `probe_step`: a digest query at a fresh position is paid by one future coin of probability `w`
  on a uniform view, landing with probability `p`, as soon as
  `(2 − p) / card ≤ p · w · (mass on the identity)`.
-/

open ENNReal

namespace FORS.LoopWalk

open FORS.Base.Domination FORS.Security.Domination

variable {α V : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (p : ℝ≥0∞) (A : ℕ) (U : Finset V)

/-- **The group operator** of one message. -/
noncomputable def grp (st : α → St) (ext : α → Multiset V) (F : Multiset V → ℝ≥0∞) (d : Multiset V) : ℝ≥0∞ :=
  (Fintype.card α : ℝ≥0∞)⁻¹ *
    gv σ p st (fun x => F (d + ext x)) (F d) (freshAvg U fun v => F (d + {v})) A

/-- The mass that the group leaves on the identity. -/
noncomputable def idMass (st : α → St) : ℝ≥0∞ :=
  (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun _ => 0) 1 0 A

variable {σ p A U}

omit [DecidableEq α] in
theorem grp_add (st : α → St) (ext : α → Multiset V) (F G : Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun e => F e + G e) d = grp σ p A U st ext F d + grp σ p A U st ext G d := by
  unfold grp
  rw [freshAvg_add, gv_add, mul_add]

omit [DecidableEq α] in
theorem grp_const_mul (st : α → St) (ext : α → Multiset V) (c : ℝ≥0∞) (F : Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun e => c * F e) d = c * grp σ p A U st ext F d := by
  unfold grp
  rw [freshAvg_mul, gv_const_mul]
  ring

omit [DecidableEq α] in
theorem grp_le_of_le (st : α → St) (ext : α → Multiset V) {F G : Multiset V → ℝ≥0∞} (h : ∀ e, F e ≤ G e)
    (d : Multiset V) : grp σ p A U st ext F d ≤ grp σ p A U st ext G d := by
  unfold grp
  refine mul_le_mul' le_rfl (gv_mono st (fun x => h _) (h d) (freshAvg_mono U fun v _ => h _) A)

omit [DecidableEq α] in
theorem grp_congr (st : α → St) (ext : α → Multiset V) {F G : Multiset V → ℝ≥0∞} (h : ∀ e, F e = G e)
    (d : Multiset V) : grp σ p A U st ext F d = grp σ p A U st ext G d :=
  le_antisymm (grp_le_of_le st ext (fun e => (h e).le) d) (grp_le_of_le st ext (fun e => (h e).ge) d)

omit [DecidableEq α] in
/-- Only the disclosures of cached hits matter. -/
theorem grp_congr_ext (st : α → St) {ext ext' : α → Multiset V} (h : ∀ x, st x = .hit → ext x = ext' x)
    (F : Multiset V → ℝ≥0∞) (d : Multiset V) : grp σ p A U st ext F d = grp σ p A U st ext' F d := by
  unfold grp
  rw [gv_congr_item st _ _ fun x hx => by rw [h x hx]]

omit [DecidableEq α] in
/-- The group commutes with translations. -/
theorem grp_shift (st : α → St) (ext : α → Multiset V) (F : Multiset V → ℝ≥0∞) (m d : Multiset V) :
    grp σ p A U st ext (fun e => F (e + m)) d = grp σ p A U st ext F (d + m) := by
  unfold grp
  simp only [add_right_comm _ _ m]

omit [DecidableEq α] in
theorem grp_mono (st : α → St) (ext : α → Multiset V) {F : Multiset V → ℝ≥0∞} (hF : Monotone' F) :
    Monotone' (grp σ p A U st ext F) := by
  intro small large hle
  unfold grp
  refine mul_le_mul' le_rfl (gv_mono st (fun x => hF _ _ (add_le_add hle le_rfl)) (hF _ _ hle)
    (freshAvg_mono U fun v _ => hF _ _ (add_le_add hle le_rfl)) A)

section Card

variable (hp : p ≤ 1)
include hp

omit [DecidableEq α] in
/-- A constant is kept. -/
theorem grp_const [Nonempty α] (hU : U.Nonempty) (st : α → St) (ext : α → Multiset V) (c : ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun _ => c) d = c := by
  unfold grp
  rw [freshAvg_const U hU, gv_const hp, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

omit [DecidableEq α] in
/-- The group only adds disclosures. -/
theorem le_grp [Nonempty α] (hU : U.Nonempty) (st : α → St) (ext : α → Multiset V) {F : Multiset V → ℝ≥0∞}
    (hF : Monotone' F) (d : Multiset V) : F d ≤ grp σ p A U st ext F d := by
  calc F d = (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun _ => F d) (F d) (F d) A := by
        rw [gv_const hp, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := by
        unfold grp
        refine mul_le_mul' le_rfl (gv_mono st (fun x => hF _ _ (Multiset.le_add_right _ _)) le_rfl ?_ A)
        calc F d = freshAvg U (fun _ => F d) := (freshAvg_const U hU _).symm
          _ ≤ _ := freshAvg_mono U fun v _ => hF _ _ (Multiset.le_add_right _ _)

omit [DecidableEq α] in
/-- A message without cached digest: the identity. -/
theorem grp_fresh [Nonempty α] (st : α → St) (hst : ∀ r, st r = .fresh) (ext : α → Multiset V)
    (F : Multiset V → ℝ≥0∞) (d : Multiset V) : grp σ p A U st ext F d = F d := by
  unfold grp
  rw [gv_fresh hp st hst, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

omit [DecidableEq α] in
theorem grp_ne_top [Nonempty α] (hU : U.Nonempty) (st : α → St) (ext : α → Multiset V) {F : Multiset V → ℝ≥0∞}
    (hF : ∀ e, F e ≠ ⊤) (d : Multiset V) : grp σ p A U st ext F d ≠ ⊤ := by
  set B := (∑ x, F (d + ext x)) + F d + freshAvg U (fun v => F (d + {v})) with hB
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun x _ => hF _, hF d⟩,
    freshAvg_ne_top hU fun _ => hF _⟩
  refine ne_top_of_le_ne_top hBt ?_
  unfold grp
  calc (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun x => F (d + ext x)) (F d) (freshAvg U fun v => F (d + {v})) A
      ≤ (Fintype.card α : ℝ≥0∞)⁻¹ * gv σ p st (fun _ => B) B B A := by
        refine mul_le_mul' le_rfl (gv_mono st (fun x => ?_) ?_ ?_ A)
        · exact le_trans (Finset.single_le_sum (f := fun x => F (d + ext x)) (fun _ _ => bot_le)
            (Finset.mem_univ x)) (le_trans le_self_add le_self_add)
        · exact le_trans le_add_self le_self_add
        · exact le_add_self
    _ = B := by
        rw [gv_const hp, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

end Card

omit [DecidableEq α] in
theorem freshAvg_comm {W : Type} (T : Finset W) (g : V → W → ℝ≥0∞) :
    freshAvg U (fun v => freshAvg T fun t => g v t) = freshAvg T (fun t => freshAvg U fun v => g v t) := by
  simp only [freshAvg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

omit [DecidableEq α] in
/-- The group commutes with averages. -/
theorem grp_freshAvg {W : Type} [DecidableEq W] (T : Finset W) (st : α → St) (ext : α → Multiset V)
    (h : W → Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (fun e => freshAvg T fun t => h t e) d =
      freshAvg T (fun t => grp σ p A U st ext (h t) d) := by
  unfold grp
  rw [freshAvg_comm T (fun v t => h t (d + {v}))]
  simp only [freshAvg]
  rw [gv_const_mul, gv_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **A stopped group is below the group.** A fresh position that becomes a hit disclosing nothing
can only lower the group of a monotone function. -/
theorem grp_stop_le (hp : p ≤ 1) (hU : U.Nonempty) (st : α → St) (ext : α → Multiset V) {F : Multiset V → ℝ≥0∞}
    (hF : Monotone' F) (d : Multiset V) (y : α) (hy : st y = .fresh) :
    grp σ p A U (Function.update st y .hit) (Function.update ext y 0) F d ≤ grp σ p A U st ext F d := by
  unfold grp
  refine mul_le_mul' le_rfl ?_
  have hitem : (fun x => F (d + Function.update ext y 0 x)) = Function.update (fun x => F (d + ext x)) y (F d) := by
    funext x
    by_cases hx : x = y
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  rw [hitem]
  refine gv_stop_le hp st (fun x => hF _ _ (Multiset.le_add_right _ _)) ?_ y hy A
  calc F d = freshAvg U (fun _ => F d) := (freshAvg_const U hU _).symm
    _ ≤ _ := freshAvg_mono U fun v _ => hF _ _ (Multiset.le_add_right _ _)

/-- Disclosing less at the hits can only lower the group of a monotone function. -/
theorem grp_ext_mono (st : α → St) {ext ext' : α → Multiset V} (h : ∀ x, ext x ≤ ext' x) {F : Multiset V → ℝ≥0∞}
    (hF : Monotone' F) (d : Multiset V) : grp σ p A U st ext F d ≤ grp σ p A U st ext' F d := by
  unfold grp
  exact mul_le_mul' le_rfl (gv_mono st (fun x => hF _ _ (add_le_add le_rfl (h x))) le_rfl le_rfl A)

/-- The mass on the identity from the counts of cached positions and cached hits. -/
theorem idMass_ge [Nonempty α] (hp : p ≤ 1) (st : α → St) (hA : ∀ x j, 0 < j → j < A → (σ ^ j) x ≠ x) :
    p ≤ p * idMass σ p A st + p * ((Finset.univ.filter fun r => st r ≠ .fresh).card * (Fintype.card α : ℝ≥0∞)⁻¹) +
      (Finset.univ.filter fun x => st x = .hit).card * (1 - p) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have h := mass_le hp st A hA
  have hc : (Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  have h2 := mul_le_mul_left h (Fintype.card α : ℝ≥0∞)⁻¹
  rw [mul_assoc, hc, mul_one] at h2
  refine le_trans h2 (le_of_eq ?_)
  unfold idMass
  ring

/-! ### The group as a mix of translations -/

/-- A weighted family of translations applied to a base function. -/
noncomputable def mixAp (M : List (ℝ≥0∞ × Multiset V)) (F : Multiset V → ℝ≥0∞) (d : Multiset V) : ℝ≥0∞ :=
  (M.map fun c => c.1 * F (d + c.2)).sum

omit [DecidableEq α] in
/-- The group commutes with every mix of translations. -/
theorem grp_mixAp (st : α → St) (ext : α → Multiset V) (F : Multiset V → ℝ≥0∞) :
    ∀ (M : List (ℝ≥0∞ × Multiset V)) (d : Multiset V),
      grp σ p A U st ext (fun e => mixAp M F e) d = mixAp M (grp σ p A U st ext F) d
  | [], d => by
      have h := grp_const_mul (σ := σ) (p := p) (A := A) (U := U) st ext 0 (fun _ => 0) d
      simpa [mixAp] using h
  | c :: M, d => by
      have ih := grp_mixAp st ext F M d
      simp only [mixAp, List.map_cons, List.sum_cons] at ih ⊢
      rw [grp_add st ext (fun e => c.1 * F (e + c.2)), grp_const_mul, grp_shift, ih]

/-- The group is a mix of translations. -/
theorem grp_eq_mixAp (st : α → St) (ext : α → Multiset V) :
    ∃ M : List (ℝ≥0∞ × Multiset V), ∀ (F : Multiset V → ℝ≥0∞) (d : Multiset V),
      grp σ p A U st ext F d = mixAp M F d := by
  classical
  set c := (Fintype.card α : ℝ≥0∞)⁻¹
  refine ⟨(Finset.univ.toList.map fun z => (c * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A, ext z)) ++
    ((c * gv σ p st (fun _ => 0) 1 0 A, 0) ::
      (U.toList.map fun v => (c * gv σ p st (fun _ => 0) 0 1 A * (U.card : ℝ≥0∞)⁻¹, ({v} : Multiset V)))), ?_⟩
  intro F d
  have h1 : ((Finset.univ : Finset α).toList.map fun z =>
      c * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A * F (d + ext z)).sum =
      ∑ z, c * gv σ p st (fun x => if x = z then 1 else 0) 0 0 A * F (d + ext z) :=
    Finset.sum_map_toList _ _
  have h2 : (U.toList.map fun v => c * gv σ p st (fun _ => 0) 0 1 A * (U.card : ℝ≥0∞)⁻¹ * F (d + {v})).sum =
      ∑ v ∈ U, c * gv σ p st (fun _ => 0) 0 1 A * (U.card : ℝ≥0∞)⁻¹ * F (d + {v}) :=
    Finset.sum_map_toList _ _
  unfold grp mixAp
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rw [h1, h2, gv_decomp, add_zero, ← Finset.mul_sum, mul_add, mul_add, Finset.mul_sum, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun z _ => by ring
  · congr 1
    · ring
    · unfold freshAvg
      ring

/-- Two groups commute. -/
theorem grp_comm {β : Type} [Fintype β] [DecidableEq β] (τ : Equiv.Perm β) (A' : ℕ) (st : α → St)
    (ext : α → Multiset V) (st' : β → St) (ext' : β → Multiset V) (F : Multiset V → ℝ≥0∞) (d : Multiset V) :
    grp σ p A U st ext (grp τ p A' U st' ext' F) d = grp τ p A' U st' ext' (grp σ p A U st ext F) d := by
  obtain ⟨M, hM⟩ := grp_eq_mixAp (σ := σ) (p := p) (A := A) (U := U) st ext
  rw [hM, ← grp_mixAp]
  exact (grp_congr st' ext' (fun e => hM F e) d).symm

/-- **One digest query.** The fresh position `y` of the message is queried: with probability `p` it
becomes a hit with a uniform view, otherwise a miss. In the mean the group is at most the group of
the old state applied to the base function with one more future coin `w` on a uniform view, landing
with probability `p`, provided `(2 − p)/card ≤ p · w · idMass`. -/
theorem probe_step [Nonempty α] (hp : p ≤ 1) (hU : U.Nonempty) (st : α → St) (ext : α → Multiset V)
    {F : Multiset V → ℝ≥0∞} (hF : Monotone' F) (hfin : ∀ e, F e ≠ ⊤) (d : Multiset V) (y : α)
    (hy : st y = .fresh) (hA : ∀ j, 0 < j → j < A → (σ ^ j) y ≠ y) (w : ℝ≥0∞) (hw : w ≤ 1)
    (newExt : V → Multiset V) (hnew : ∀ v, newExt v ≤ {v})
    (hrate : (Fintype.card α : ℝ≥0∞)⁻¹ * ((1 - p) + 1) ≤ p * w * idMass σ p A st) :
    p * freshAvg U (fun v => grp σ p A U (Function.update st y .hit) (Function.update ext y (newExt v)) F d) +
        (1 - p) * grp σ p A U (Function.update st y .miss) ext F d ≤
      grp σ p A U st ext (fun e => (1 - p) * F e + p * freshAvg U fun v => w * F (e + {v}) + (1 - w) * F e) d := by
  set base := F d with hbase
  set favg := freshAvg U (fun v => F (d + {v})) with hfavg
  have hbf : base ≤ favg := by
    calc base = freshAvg U (fun _ => F d) := (freshAvg_const U hU _).symm
      _ ≤ _ := freshAvg_mono U fun v _ => hF _ _ (Multiset.le_add_right _ _)
  set δ := favg - base with hδ
  have hfb : favg = base + δ := (add_tsub_cancel_of_le hbf).symm
  have hbt : base ≠ ⊤ := hfin d
  have hft : favg ≠ ⊤ := freshAvg_ne_top hU fun _ => hfin _
  have hδt : δ ≠ ⊤ := ne_top_of_le_ne_top hft tsub_le_self
  set c := (Fintype.card α : ℝ≥0∞)⁻¹ with hc
  set item : α → ℝ≥0∞ := fun x => F (d + ext x) with hitem
  -- the hit branch, averaged over the view
  have hhit : freshAvg U (fun v => grp σ p A U (Function.update st y .hit) (Function.update ext y (newExt v)) F d) ≤
      c * gv σ p (Function.update st y .hit) (Function.update item y (base + δ)) base (base + δ) A := by
    unfold grp
    rw [freshAvg_mul]
    refine mul_le_mul' le_rfl ?_
    have hpay : ∀ v x, F (d + Function.update ext y (newExt v) x) ≤
        Function.update item y (F (d + {v})) x := by
      intro v x
      by_cases hx : x = y
      · subst hx
        rw [Function.update_self, Function.update_self]
        exact hF _ _ (add_le_add le_rfl (hnew v))
      · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    calc freshAvg U (fun v => gv σ p (Function.update st y .hit)
            (fun x => F (d + Function.update ext y (newExt v) x)) (F d) (freshAvg U fun v' => F (d + {v'})) A)
        ≤ freshAvg U (fun v => gv σ p (Function.update st y .hit)
            (Function.update item y (F (d + {v}))) base favg A) :=
          freshAvg_mono U fun v _ => gv_mono _ (hpay v) le_rfl le_rfl A
      _ = gv σ p (Function.update st y .hit) (fun x => freshAvg U fun v => Function.update item y (F (d + {v})) x)
            (freshAvg U fun _ => base) (freshAvg U fun _ => favg) A := by
          classical
          simp only [freshAvg]
          rw [gv_const_mul, gv_sum]
      _ = _ := by
          rw [freshAvg_const U hU, freshAvg_const U hU, ← hfb]
          congr 1
          funext x
          by_cases hx : x = y
          · subst hx
            simp only [Function.update_self]
            rfl
          · simp only [Function.update_of_ne hx]
            exact freshAvg_const U hU _
  have hmiss : grp σ p A U (Function.update st y .miss) ext F d =
      c * gv σ p (Function.update st y .miss) item base (base + δ) A := by
    unfold grp
    rw [← hfb]
  have hcre := creation_le hp st item base δ hbt hδt y hy A hA
  -- the forecast side
  have hK : ∀ e, freshAvg U (fun v => w * F (e + {v}) + (1 - w) * F e) =
      w * freshAvg U (fun v => F (e + {v})) + (1 - w) * F e := by
    intro e
    rw [freshAvg_add, freshAvg_mul, freshAvg_const U hU]
  have hrhs : grp σ p A U st ext F d + p * w * (idMass σ p A st * δ) ≤
      grp σ p A U st ext (fun e => (1 - p) * F e + p * freshAvg U fun v => w * F (e + {v}) + (1 - w) * F e) d := by
    have hstep : grp σ p A U st ext F d + idMass σ p A st * δ ≤
        grp σ p A U st ext (fun e => freshAvg U fun v => F (e + {v})) d := by
      unfold grp idMass
      rw [mul_assoc, ← mul_add]
      refine mul_le_mul' le_rfl ?_
      calc gv σ p st (fun x => F (d + ext x)) (F d) (freshAvg U fun v => F (d + {v})) A +
            gv σ p st (fun _ => 0) 1 0 A * δ
          = gv σ p st (fun x => F (d + ext x) + δ * 0) (F d + δ * 1) (freshAvg U (fun v => F (d + {v})) + δ * 0) A := by
            rw [gv_add, gv_const_mul, mul_comm]
        _ ≤ _ := by
            refine gv_mono st (fun x => ?_) ?_ ?_ A
            · rw [mul_zero, add_zero]
              calc F (d + ext x) = freshAvg U (fun _ => F (d + ext x)) := (freshAvg_const U hU _).symm
                _ ≤ _ := freshAvg_mono U fun v _ => hF _ _ (Multiset.le_add_right _ _)
            · rw [mul_one]
              exact le_of_eq hfb.symm
            · rw [mul_zero, add_zero]
              refine freshAvg_mono U fun v _ => ?_
              calc F (d + {v}) = freshAvg U (fun _ => F (d + {v})) := (freshAvg_const U hU _).symm
                _ ≤ _ := freshAvg_mono U fun v' _ => hF _ _ (Multiset.le_add_right _ _)
    have hp1 : p ≠ ⊤ := ne_top_of_le_ne_top one_ne_top hp
    have hw1 : w ≠ ⊤ := ne_top_of_le_ne_top one_ne_top hw
    have hlin : grp σ p A U st ext (fun e => (1 - p) * F e + p * freshAvg U fun v => w * F (e + {v}) + (1 - w) * F e) d =
        (1 - p) * grp σ p A U st ext F d + p * (w * grp σ p A U st ext (fun e => freshAvg U fun v => F (e + {v})) d +
          (1 - w) * grp σ p A U st ext F d) := by
      rw [grp_add st ext (fun e => (1 - p) * F e), grp_const_mul, grp_const_mul]
      congr 2
      rw [grp_congr st ext hK, grp_add st ext (fun e => w * freshAvg U fun v => F (e + {v})), grp_const_mul,
        grp_const_mul]
    rw [hlin]
    set X := grp σ p A U st ext F d
    set Y := grp σ p A U st ext (fun e => freshAvg U fun v => F (e + {v})) d
    calc X + p * w * (idMass σ p A st * δ)
        = (1 - p) * X + p * (w * (X + idMass σ p A st * δ) + (1 - w) * X) := by
          have h1 : X = (1 - p) * X + p * X := by rw [← add_mul, tsub_add_cancel_of_le hp, one_mul]
          have h2 : X = w * X + (1 - w) * X := by rw [← add_mul, add_tsub_cancel_of_le hw, one_mul]
          calc X + p * w * (idMass σ p A st * δ) = (1 - p) * X + p * X + p * w * (idMass σ p A st * δ) := by
                rw [← h1]
            _ = (1 - p) * X + p * (w * X + (1 - w) * X) + p * w * (idMass σ p A st * δ) := by rw [← h2]
            _ = _ := by ring
      _ ≤ _ := by gcongr
  calc p * freshAvg U (fun v => grp σ p A U (Function.update st y .hit) (Function.update ext y (newExt v)) F d) +
        (1 - p) * grp σ p A U (Function.update st y .miss) ext F d
      ≤ p * (c * gv σ p (Function.update st y .hit) (Function.update item y (base + δ)) base (base + δ) A) +
        (1 - p) * (c * gv σ p (Function.update st y .miss) item base (base + δ) A) := by
        rw [hmiss]; gcongr
    _ = c * (p * gv σ p (Function.update st y .hit) (Function.update item y (base + δ)) base (base + δ) A +
          (1 - p) * gv σ p (Function.update st y .miss) item base (base + δ) A) := by ring
    _ ≤ c * (gv σ p st item base (base + δ) A + (1 - p) * δ + δ) := mul_le_mul' le_rfl hcre
    _ = grp σ p A U st ext F d + c * ((1 - p) + 1) * δ := by
        unfold grp
        rw [← hfb]
        ring
    _ ≤ grp σ p A U st ext F d + p * w * idMass σ p A st * δ := by gcongr
    _ = grp σ p A U st ext F d + p * w * (idMass σ p A st * δ) := by rw [mul_assoc (p * w)]
    _ ≤ _ := hrhs

end FORS.LoopWalk
end

end

-- FORS/Scheme.lean
section

@[expose] public section

/-!
# leanSPHINCS: SLH-DSA (FIPS 205) on Keccak-256 with WOTS+C

The scheme has a height `h = totalHeight` and a hypertree of `numLayers = d` layers whose layers below
the top have one height (`lowerHeight`, at least 6); key generation builds the whole top layer
(`subtreeHeight = h`, `Params.full`). The few-time signature under every bottom leaf is **FORS** with
`k = forsTrees` trees of height `a = forsHeight`, as FIPS 205 has it:

* a FORS leaf is `F` of a secret, and every secret is one `PRF` call on `SK.seed`;
* a tree is hashed up to its root, and the FORS public key is `T_k` of the `k` roots, the 16-byte
  message the bottom WOTS+C key signs;
* the digest `H_msg` is `⌈m / 32⌉` calls on `R || PK.seed || PK.root || M || BE_32(i)`, the message unframed
  (only `PRF_msg` frames it as `M'`), split as FIPS 205's
  Algorithm 19: the FORS leaves read most significant bit first, then the tree index and the bottom
  leaf as big-endian integers;
* an opening reveals, per tree, the secret of the selected leaf and its `a` auth nodes.

At every layer a WOTS+C key (64 chains of length 4, target sum 128) signs the 16-byte message of the
layer below: the FORS public key at the bottom layer, the root of the tree below at a layer above.
Layers are numbered from the top (`topLayer = 0`), as in leanVM. The secret key is a 32-byte seed
`SK.seed`, which is also FIPS 205's `SK.seed`: `PK.seed = Trunc_16(H(leanSPHINCS || SK.seed || 0))` and
`SK.prf = H(leanSPHINCS || SK.seed || 1)`. An addressed hash input is `PK.seed || ADRS || payload`, ADRS
being FIPS 205's 32-byte address of eight big-endian words: layer, three words of tree, type, key pair,
chain or height, hash or index. The randomizer is `R = Trunc_16(H(SK.prf || PK.seed || M'))`, with
`M' = 0x00 || 11 || leanSPHINCS || M`.

The model is one random oracle on these inputs; only the costs depend on the hash
(`GraphView/Position.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS

/-! ## The instance: parameters, types, and hash-input layout -/

def digestBits : Nat := 128
def hashOutputBits : Nat := 256
def messageBits : Nat := 256
def publicParameterBits : Nat := 128
def counterBits : Nat := 32
def winternitzBits : Nat := 2
def chainLength : Nat := 2 ^ winternitzBits
def numChains : Nat := 64
def targetSum : Nat := 128
/-- Randomizers tried per signature (`ctr` is a `u32`), `A_max`. -/
def digestAttemptLimit : Nat := 2 ^ 32
/-- Encoding counters tried per signature, `C_max`. -/
def encodingAttemptLimit : Nat := 2 ^ 32

/-- The key's shape and lifetime. The index has `totalHeight = h` bits. The key is a hypertree of
`numLayers = d` layers, every layer below the top one of height `lowerHeight ≥ 6` (`d = 1` is one
tree of height `h`). Key generation builds the whole top layer (`full`: `subtreeHeight = h`), so every
index lands and the kept subtree of the model's signer is the whole top tree. The key signs at most
`signatureLimit` messages. -/
class Params where
  totalHeight : Nat
  numLayers : Nat
  /-- `k`, the number of FORS trees. -/
  forsTrees : Nat
  /-- `a`, the height of a FORS tree. -/
  forsHeight : Nat
  /-- The height of every layer below the top one. -/
  lowerHeight : Nat
  subtreeHeight : Nat
  signatureLimit : Nat
  numLayers_pos : 0 < numLayers
  lowerHeight_ge : 6 ≤ lowerHeight
  /-- The top layer is at least as tall as the others. -/
  lower_le : lowerHeight * numLayers ≤ totalHeight
  /-- The index fields fit the digest and the 32-bit address fields. -/
  totalHeight_le : totalHeight ≤ 28
  /-- The kept subtree lies in the top layer. -/
  below_le : lowerHeight * (numLayers - 1) ≤ subtreeHeight
  subtreeHeight_le : subtreeHeight ≤ totalHeight
  forsTrees_pos : 0 < forsTrees
  /-- The trees' node indices fit their address word (`forsTreeIndex`). -/
  forsTrees_le : forsTrees ≤ 64
  /-- A tree has at least two levels. -/
  forsHeight_ge : 2 ≤ forsHeight
  /-- A tree's node indices fit their address word. -/
  forsHeight_le : forsHeight ≤ 12
  /-- Key generation builds the whole top layer: every index lands. -/
  full : subtreeHeight = totalHeight

export Params (totalHeight numLayers forsTrees forsHeight lowerHeight subtreeHeight signatureLimit)

/-- A **layered key**: a hypertree of `d` layers and height `h` whose layers below the top have
height `ℓ` (the top layer has the rest, `h - ℓ (d - 1)`); key generation builds the whole top layer
(`subtreeHeight = h`), with FORS of `k` trees of height `a`. At most `N` signatures. -/
abbrev Params.layered (h d ℓ k a N : Nat) (hd : 0 < d := by decide) (hℓ : 6 ≤ ℓ := by decide)
    (hle : ℓ * d ≤ h := by decide) (hh : h ≤ 28 := by decide) (hk : 0 < k := by decide)
    (hk' : k ≤ 64 := by decide) (ha : 2 ≤ a := by decide) (ha' : a ≤ 12 := by decide) : Params where
  totalHeight := h
  numLayers := d
  forsTrees := k
  forsHeight := a
  lowerHeight := ℓ
  subtreeHeight := h
  signatureLimit := N
  numLayers_pos := hd
  lowerHeight_ge := hℓ
  lower_le := hle
  totalHeight_le := hh
  below_le := Nat.le_trans (Nat.mul_le_mul_left ℓ (Nat.sub_le d 1)) hle
  subtreeHeight_le := Nat.le_refl h
  forsTrees_pos := hk
  forsTrees_le := hk'
  forsHeight_ge := ha
  forsHeight_le := ha'
  full := rfl

variable [Params]

/-- The height of the top layer, the tallest: `h - lowerHeight (d - 1)`. -/
def maxLayerHeight : Nat := totalHeight - lowerHeight * (numLayers - 1)

abbrev MasterSeed := BitVec 256

abbrev Digest := BitVec digestBits
abbrev HashOutput := BitVec hashOutputBits
abbrev Message := BitVec messageBits
abbrev PublicParameter := BitVec publicParameterBits
abbrev Randomness := Digest
abbrev Counter := BitVec counterBits
/-- A layer, `0` being the top one. -/
abbrev Layer := Fin numLayers
/-- `idx`, the bottom leaf and the FORS instance a digest selects. -/
abbrev Index := Fin (2 ^ totalHeight)
/-- `tau`, a tree of a layer. Layer `lay` only uses the values below `2^heightAbove lay`. -/
abbrev TreeIndex := Fin (2 ^ totalHeight)
/-- `e`, a leaf of a tree. Layer `lay` only uses the values below `2^layerHeight lay`. -/
abbrev LeafIndex := Fin (2 ^ maxLayerHeight)
abbrev ChainIndex := Fin numChains
abbrev Digit := Fin chainLength
abbrev ChainStep := Fin (chainLength - 1)
abbrev Encoding := ChainIndex → Digit
abbrev HashInput := List UInt8

/-! ### FORS types -/

/-- `κ`, a FORS tree. -/
abbrev FTree := Fin forsTrees
/-- A leaf, or a node index at any level, of a FORS tree. -/
abbrev FLeaf := Fin (2 ^ forsHeight)
/-- A level of a FORS tree that is hashed, `1 .. a`, as `level - 1`: level `a` is the root. -/
abbrev FLevel := Fin forsHeight

/-- The height of a layer: `maxLayerHeight` at the top, `lowerHeight` below. -/
def layerHeight (lay : Layer) : Nat := if lay.val = 0 then maxLayerHeight else lowerHeight

def topLayer : Layer := ⟨0, Params.numLayers_pos⟩

/-- `sum_{j > lay} h_j`, the index bits below layer `lay`. -/
def heightBelow (lay : Layer) : Nat := lowerHeight * (numLayers - 1 - lay.val)

/-- The first 16 bytes of a hash output (`bytesLE 32` lays it out): its low 128 bits. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- The second 16 bytes of a hash output (bytes 16 to 31): the step of the randomizer walk, which a
full key never takes. -/
def upperHash (output : HashOutput) : Digest :=
  output.extractLsb' digestBits digestBits

/-! ### The message digest: FIPS 205's split of `m` bytes from `⌈m / 32⌉` calls -/

/-- The digest's fields: an index and the `k` leaf indices, `h + k a` bits. -/
def messageDigestBits : Nat := totalHeight + forsTrees * forsHeight

/-- The height of the bottom layer, whose leaf is the digest's last field. -/
def bottomHeight : Nat := layerHeight ⟨numLayers - 1, Nat.sub_lt Params.numLayers_pos Nat.one_pos⟩

/-- FIPS 205's Algorithm 19: the bytes of the FORS leaves, of the tree index and of the bottom leaf,
whose total is `m`. -/
def mdBytes : Nat := (forsTrees * forsHeight + 7) / 8
def treeIndexBytes : Nat := (totalHeight - bottomHeight + 7) / 8
def leafIndexBytes : Nat := (bottomHeight + 7) / 8
def digestBytes : Nat := mdBytes + treeIndexBytes + leafIndexBytes

/-- The number of `H_msg` calls: `⌈m / 32⌉`. -/
def digestCalls : Nat := (digestBytes + 31) / 32

theorem digestCalls_pos : 0 < digestCalls := by
  have hk := Params.forsTrees_pos
  have ha := Params.forsHeight_ge
  have : 2 ≤ forsTrees * forsHeight := le_trans ha (Nat.le_mul_of_pos_left _ hk)
  unfold digestCalls digestBytes mdBytes
  omega

/-- A digest call. -/
abbrev DigestCall := Fin digestCalls

/-- The first digest call. -/
def firstCall : DigestCall := ⟨0, digestCalls_pos⟩

/-- The digest's fields, packed least significant first: the index in the low `h` bits, then the
leaf of tree `κ` at bit `h + a κ`. -/
abbrev MessageDigest := BitVec messageDigestBits

/-- The FORS key of an instance: the roots of its `k` trees, which `T_k` compresses into the FORS
public key (`Concrete.forsPublicKey`). -/
abbrev ForsKey := FTree → Digest

/-- `pk = PK.seed || PK.root`, `parameter` being `PK.seed`. -/
structure PublicKey where
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-- The WOTS+C signature and authentication path. -/
structure LayerSignature (lay : Layer) where
  counter : Counter
  chainValues : ChainIndex → Digest
  path : Fin (layerHeight lay) → Digest
deriving DecidableEq

/-- The opening of one FORS tree: the secret of the selected leaf and its `a` auth nodes. -/
structure TreeOpening where
  secret : Digest
  path : Fin forsHeight → Digest
deriving DecidableEq

/-- The randomizer, the FORS opening, and the WOTS+C signature with its path at every layer:
`16 + 16 k (a + 1) + 1028 d + 16 h` bytes (`Layout.signature_size`). -/
structure Signature where
  randomness : Randomness
  fors : FTree → TreeOpening
  layers : (lay : Layer) → LayerSignature lay
deriving DecidableEq

/-- Serialize a bit vector into a fixed number of bytes, least significant byte first. -/
def bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- Serialize a bit vector into a fixed number of bytes, most significant byte first: FIPS 205's
`toByte`, for the address words and the counters. -/
def bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * (byteCount - 1 - index.val)) 8)

/-! ### Reading the digest (FIPS 205 Algorithm 19) -/

/-- The bytes of the digest calls, call 0 first, each in Keccak's output order. -/
def digestOutputBytes (outputs : DigestCall → HashOutput) : List UInt8 :=
  (List.ofFn fun call => bytesLE 32 (outputs call)).flatten

/-- Bit `p` of a byte string read most significant bit first, as `base_2b` reads it. -/
def msbBit (bytes : List UInt8) (p : Nat) : Nat :=
  (bytes.getD (p / 8) 0).toNat / 2 ^ (7 - p % 8) % 2

/-- The `width` bits from bit `offset`, most significant first: one value of `base_2b`. -/
def msbField (bytes : List UInt8) (offset width : Nat) : Nat :=
  (List.range width).foldl (fun value j => 2 * value + msbBit bytes (offset + j)) 0

/-- `toInt`: a big-endian integer. -/
def beInt (bytes : List UInt8) : Nat :=
  bytes.foldl (fun value byte => 256 * value + byte.toNat) 0

/-- The index of a digest: the tree index of its middle bytes, then the bottom leaf of its last
bytes, each cut to its bits. -/
def digestIndexValue (bytes : List UInt8) : Nat :=
  beInt ((bytes.drop mdBytes).take treeIndexBytes) % 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight +
    beInt ((bytes.drop (mdBytes + treeIndexBytes)).take leafIndexBytes) % 2 ^ bottomHeight

/-- The digest's fields packed as `MessageDigest` lays them out: the index, then each tree's leaf,
`base_2b(md, a, k)`. -/
def digestFieldsValue (bytes : List UInt8) : Nat :=
  digestIndexValue bytes +
    ∑ κ : FTree, msbField bytes (forsHeight * κ.val) forsHeight * 2 ^ (totalHeight + forsHeight * κ.val)

/-- The fields of the digest calls. -/
def truncateMessageDigest (outputs : DigestCall → HashOutput) : MessageDigest :=
  BitVec.ofNat messageDigestBits (digestFieldsValue (digestOutputBytes outputs))

/-- FIPS 205's address `ADRS` (`Adrs` in `crates/lean_sphincs`): the layer, counted from the bottom, the
tree, the type `tag`, the key pair, the chain or height, and the hash address or tree index. -/
structure TweakFields where
  layer : BitVec 32
  tree : BitVec 96
  tag : BitVec 32
  keyPair : BitVec 32
  height : BitVec 32
  index : BitVec 32
deriving DecidableEq

/-- The 32 address bytes: eight big-endian words, the tree taking three. -/
def fieldBytes (fields : TweakFields) : HashInput :=
  bytesBE 4 fields.layer ++ bytesBE 12 fields.tree ++ bytesBE 4 fields.tag ++ bytesBE 4 fields.keyPair ++
    bytesBE 4 fields.height ++ bytesBE 4 fields.index

/-- An address from its integer fields. -/
def tweakFields (tag layer tree keyPair height index : Nat) : TweakFields :=
  ⟨BitVec.ofNat 32 layer, BitVec.ofNat 96 tree, BitVec.ofNat 32 tag, BitVec.ofNat 32 keyPair,
    BitVec.ofNat 32 height, BitVec.ofNat 32 index⟩

/-- The layer word of layer `lay`: the layers are counted from the bottom on the wire. -/
def layerByte (lay : Layer) : Nat := numLayers - 1 - lay.val

/-- An address in tree `tree` of layer `lay`. -/
def treeFields (tag : Nat) (lay : Layer) (tree : TreeIndex) (keyPair height index : Nat) : TweakFields :=
  tweakFields tag (layerByte lay) tree.val keyPair height index

/-! ### FORS addresses -/

/-- The address of instance `idx` of type `tag`: the bottom layer, the bottom key's tree, its leaf as
the key pair (`fors_adrs`). -/
def forsFields (tag : Nat) (index : Index) (height treeIdx : Nat) : TweakFields :=
  tweakFields tag 0 (index.val / 2 ^ bottomHeight) (index.val % 2 ^ bottomHeight) height treeIdx

/-- The tree index of node `node` at height `height` of tree `κ`: FIPS 205's `κ 2^(a - height) + node`,
counting across the trees. A node index past its tree's width, which no algorithm computes, is placed
above `2^31`, so that every position has its own address. -/
def forsTreeIndex (κ : FTree) (height node : Nat) : Nat :=
  if node < 2 ^ (forsHeight - height) then κ.val * 2 ^ (forsHeight - height) + node
  else 2 ^ 31 + κ.val * 2 ^ 12 + node

/-- The verification hash domains. Seed derivation uses `KeygenDomain`. A `forsNode` at `level` is the
node of FORS tree level `level + 1`; at the last level, the tree's root. -/
inductive HashDomain where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (step : ChainStep)
  | leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | node (lay : Layer) (tree : TreeIndex) (level : Nat) (nodeIdx : Nat)
  | encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf)
  | forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
  | forsRoots (index : Index)
deriving DecidableEq

/-- The address of a hash domain, with FIPS 205's types: `WOTS_HASH = 0` (the chain and the position
a step leaves), `WOTS_PK = 1`, `TREE = 2` (the height and the node index), `FORS_TREE = 3` (the height
and the tree index), `FORS_ROOTS = 4`, and WOTS+C's encoding, `7`. -/
def hashDomainFields : HashDomain → TweakFields
  | .chain lay tree leaf chainIdx step => treeFields 0 lay tree leaf chainIdx step
  | .leaf lay tree leaf => treeFields 1 lay tree leaf 0 0
  | .node lay tree level nodeIdx => treeFields 2 lay tree 0 level nodeIdx
  | .encoding lay tree leaf => treeFields 7 lay tree leaf 0 0
  | .forsLeaf index κ leaf => forsFields 3 index 0 (forsTreeIndex κ 0 leaf.val)
  | .forsNode index κ level node =>
      forsFields 3 index (level.val + 1) (forsTreeIndex κ (level.val + 1) node.val)
  | .forsRoots index => forsFields 4 index 0 0

/-- The exact 32 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : HashInput :=
  fieldBytes (hashDomainFields domain)

/-- The random-oracle input `PK.seed || ADRS || payload` of every tweakable hash call. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (message : HashInput) : HashInput :=
  bytesLE 16 parameter ++ tweakBytes domain ++ message

/-- The seed derivations: `ots` gives the start of one chain of the one-time key at a leaf
(`WOTS_PRF = 5`), `fors` the secret of one leaf of tree `κ` of instance `idx` (`FORS_PRF = 6`), and
`surrogate`, a sibling above the kept subtree, which no key of `Params` computes, has a type of its own. -/
inductive KeygenDomain where
  | ots (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
  | fors (index : Index) (κ : FTree) (leaf : FLeaf)
  | surrogate (level : Fin maxLayerHeight)
deriving DecidableEq

def keygenDomainFields : KeygenDomain → TweakFields
  | .ots lay tree leaf chain => treeFields 5 lay tree leaf chain 0
  | .fors index κ leaf => forsFields 6 index 0 (forsTreeIndex κ 0 leaf.val)
  | .surrogate level => tweakFields 8 0 0 0 level 0

/-- `SEED_TAG`, the 11 ASCII bytes of `leanSPHINCS`. -/
def seedTag : HashInput := [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43, 0x53]

/-- `leanSPHINCS || SK.seed || domain`, 44 bytes: domain `0` gives `PK.seed`, its first 16 bytes, and
domain `1` gives `SK.prf`, all 32 (`ExpandedKey::new`). It has no parameter and no address. -/
def keySeedInput (seed : MasterSeed) (domain : Nat) : HashInput :=
  seedTag ++ bytesLE 32 seed ++ [UInt8.ofNat domain]

/-- `PRF(PK.seed, SK.seed, ADRS)`'s input, `PK.seed || ADRS || SK.seed`. -/
def keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : HashInput :=
  bytesLE 16 parameter ++ fieldBytes (keygenDomainFields domain) ++ bytesLE 32 seed

/-- `M' = 0x00 || 11 || leanSPHINCS || M`, pure SLH-DSA's framing of the message under the context
`leanSPHINCS` (FIPS 205 Algorithms 22 and 24), 45 bytes. -/
def framedMessage (message : Message) : HashInput :=
  [0x00, 0x0b] ++ seedTag ++ bytesLE 32 message

/-- `PRF_msg(SK.prf, PK.seed, M')`'s input, `SK.prf || PK.seed || M'`, 93 bytes: the randomizer of a
message. -/
def randomizerHashInput (prf : HashOutput) (parameter : PublicParameter) (message : Message) : HashInput :=
  bytesLE 32 prf ++ bytesLE 16 parameter ++ framedMessage message

/-- Call `call` of `H_msg(R, PK.seed, PK.root, M)`: `R || PK.seed || PK.root || M || BE_32(call)`,
84 bytes, the 32-byte message unframed. -/
def messageDigestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) : HashInput :=
  bytesLE 16 randomness ++ bytesLE 16 parameter ++ bytesLE 16 root ++ bytesLE 32 message ++
    bytesBE 4 (BitVec.ofNat 32 call.val)

/-! ### The target-sum code

`v = 64` chunks of `w = 2` bits covering the 128 digest bits, and the code is the words of digit sum
`T = 128`. -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding) : Nat := ∑ i, (x i).val

/-- Membership in the code `C`: digit sum `T`. -/
def Valid (x : Encoding) : Prop := sum x = targetSum

instance : DecidablePred Valid :=
  fun x => inferInstanceAs (Decidable (sum x = targetSum))

/-- Offset of a two-bit digit: `base_2b` reads each byte's most significant bits first, digit `i` being
bits `6 - 2 (i mod 4)` and up of byte `i / 4`. -/
def digitOffset (i : ChainIndex) : Nat := 8 * (i.val / 4) + 6 - winternitzBits * (i.val % 4)

/-- `x_i`, the two bits of the digest at the digit's offset. -/
def digestEncoding (digest : Digest) : Encoding :=
  fun i => (digest.extractLsb' (digitOffset i) winternitzBits).toFin

/-- A digest decodes exactly when its 64 digits reach the target sum. -/
def decodeDigest (digest : Digest) : Option Encoding :=
  if Valid (digestEncoding digest) then some (digestEncoding digest) else none

end TargetSum

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and
signing. Hashing routines work in any monad with access to `HashSpec`. -/

/-- A hash query takes an arbitrary byte string and returns 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- Private uniform sampling and the shared hash oracle. Only hash calls count toward the query budget. -/
abbrev OracleWorld := unifSpec + HashSpec

namespace Concrete

/-- Run the `n` computations in index order and collect their results. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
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

/-- `Th(PK.seed, ADRS, M) = Trunc_16(H(PK.seed || ADRS || M))`. -/
def tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest := do
  let output ← oracleHash (tweakableHashInput parameter domain payload)
  return truncateHash output

/-! ### The index -/

/-- `tau`, the tree of layer `lay` on the path of `idx`: the bits above the layer. -/
def treeIndexAt (index : Index) (lay : Layer) : TreeIndex :=
  ⟨index.val / 2 ^ (heightBelow lay + layerHeight lay),
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

theorem layerHeight_le (lay : Layer) : layerHeight lay ≤ maxLayerHeight := by
  unfold layerHeight
  split
  · exact le_refl _
  · have h1 := Params.lower_le
    have h2 := Params.numLayers_pos
    unfold maxLayerHeight
    have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

/-- The tree below the leaf `leaf` of tree `tree` of layer `lay` (the tree that leaf's key signs the
root of), or at the bottom layer the FORS instance it signs the key of: `tree · 2^h_lay + leaf`. -/
def childTree (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : TreeIndex :=
  ⟨(tree.val * 2 ^ layerHeight lay + leaf.val) % 2 ^ totalHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `e`, the leaf of that tree on the path of `idx`: the layer's bits of the index. -/
def leafIndexAt (index : Index) (lay : Layer) : LeafIndex :=
  ⟨index.val / 2 ^ heightBelow lay % 2 ^ layerHeight lay,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))⟩

/-! ### The one-time signature -/

/-- A node index at level `0` read as a leaf index. -/
def leafOfNat (value : Nat) : LeafIndex :=
  ⟨value % 2 ^ maxLayerHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `steps` chain steps from position `start`: the step onto position `start + steps + 1` carries
step `start + steps`. -/
def chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) : Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← chainWalk parameter lay tree leaf chainIdx start steps value
      if hstep : start + steps < chainLength - 1 then
        tweakableHash parameter (.chain lay tree leaf chainIdx ⟨start + steps, hstep⟩)
          (bytesLE 16 previous)
      else
        pure 0

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (digit : Digit) (value : Digest) : m Digest :=
  chainWalk parameter lay tree leaf chainIdx digit.val (chainLength - 1 - digit.val) value

/-- `pk_0 || ... || pk_{v-1}`. -/
def leafPayload (endpoints : ChainIndex → Digest) : HashInput :=
  (List.ofFn endpoints).flatMap (bytesLE 16)

/-- The one-time leaf: the hash of the `v` chain ends (`wots_leaf_hash`). -/
def leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.leaf lay tree leaf) (leafPayload endpoints)

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest) : HashInput :=
  bytesLE 16 left ++ bytesLE 16 right

/-- `root_0 || ... || root_{k-1}`, the FORS key as bytes: what `T_k` compresses. -/
def rootsPayload (roots : ForsKey) : HashInput :=
  (List.ofFn roots).flatMap (bytesLE 16)

/-- The message a layer's WOTS+C key signs, as bytes: the 16-byte FORS public key at the bottom layer,
the 16-byte root of the tree below at a layer above. -/
def rootPayload (root : Digest) : HashInput := bytesLE 16 root

/-- `Enc(K, M, c)`: hash the message, then the counter, `BE_32(c)`, under the leaf's encoding address,
and decode: `PK.seed || ADRS || M || BE_32(c)`, 68 bytes. -/
def encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) : m (Option Encoding) := do
  let digest ← tweakableHash parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 counter)
  return TargetSum.decodeDigest digest

/-- `Wots.leaf` (`wots_leaf`): the verifier's leaf, or nothing if the counter does not encode the message. -/
def otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (values : ChainIndex → Digest) : m (Option Digest) := do
  let some encoding ← encode parameter lay tree leaf message counter | return none
  let endpoints ← sequenceFin fun chainIdx =>
    recoverChain parameter lay tree leaf chainIdx (encoding chainIdx) (values chainIdx)
  let value ← leafHash parameter lay tree leaf endpoints
  return some value

/-! ### The tree -/

/-- `Tree.fold` (`tree_fold`): fold a leaf and a path into the root. -/
def treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← treeFold parameter lay tree leaf path levels value
      let sibling := path levels
      let nodeIdx := leaf.val / 2 ^ (levels + 1)
      if leaf.val.testBit levels then
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload sibling current)
      else
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload current sibling)

/-! ### FORS -/

/-- A FORS leaf: the hash of its secret. -/
def forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) : m Digest :=
  tweakableHash parameter (.forsLeaf index κ leaf) (bytesLE 16 secret)

/-- Fold a FORS leaf and a path over `levels` levels. -/
def forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← forsFold parameter index κ leaf path levels value
      if hlevel : levels < forsHeight then
        let sibling := path ⟨levels, hlevel⟩
        let node : FLeaf := ⟨leaf.val / 2 ^ (levels + 1),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩
        if leaf.val.testBit levels then
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload sibling current)
        else
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload current sibling)
      else
        pure 0

/-- The root of a FORS tree that an opening reaches: the leaf folded `a` levels (`fors_pkFromSig`). -/
def treeRecover (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (opening : TreeOpening) : m Digest := do
  let value ← forsLeafHash parameter index κ leaf opening.secret
  forsFold parameter index κ leaf opening.path forsHeight value

/-- The roots an opening reaches. -/
def forsRecover (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) : m ForsKey :=
  sequenceFin fun κ => treeRecover parameter index κ (leaves κ) (opening κ)

/-- `T_k` of the roots: the FORS public key, which the bottom WOTS+C key signs. -/
def forsPublicKey (parameter : PublicParameter) (index : Index) (roots : ForsKey) : m Digest :=
  tweakableHash parameter (.forsRoots index) (rootsPayload roots)

/-! ### The message digest -/

/-- One untruncated digest call. -/
def messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) : m HashOutput :=
  oracleHash (messageDigestInput parameter root message randomness call)

/-- `idx`, the low `h` bits of the digest. -/
def digestIndex (digest : MessageDigest) : Index :=
  (digest.extractLsb' 0 totalHeight).toFin

/-- The low `h` bits of the first digest call, which the grinding loop tests for landing. Under
FIPS 205's digest layout these are FORS leaf bits, not the index (`digestIndex`); a full key
(`Params.full`) lands every index, so the test never decides anything and the signer signs at `R`. -/
def blockIndex (first : HashOutput) : Index :=
  (first.extractLsb' 0 totalHeight).toFin

/-- `H_msg(R, PK.seed, PK.root, M)`: the calls, read as FIPS 205's Algorithm 19 reads them. -/
def messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : m MessageDigest := do
  let outputs ← sequenceFin fun call => messageDigestCall parameter root message randomness call
  return truncateMessageDigest outputs

/-- Bit offset of the leaf index of tree `κ`: `h + a κ`. -/
def leafOffset (κ : FTree) : Nat := totalHeight + forsHeight * κ.val

/-- The leaf indices of a digest. -/
def digestLeaves (digest : MessageDigest) : FTree → FLeaf := fun κ =>
  (digest.extractLsb' (leafOffset κ) forsHeight).toFin

/-! ### Verification -/

/-- Read a layer's path, returning zero outside its height. -/
def signaturePath (signature : Signature) (lay : Layer) (level : Nat) : Digest :=
  if hlevel : level < layerHeight lay then (signature.layers lay).path ⟨level, hlevel⟩ else 0

/-- The walk up the layers: `remaining + 1` enters at layer `remaining`, whose WOTS+C key signs
`message` (the FORS public key at the bottom layer, the root of the tree below above it); the fold of
the top layer is the value compared against the public root. -/
def verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    Nat → HashInput → m (Option Digest)
  | 0, _ => pure none
  | remaining + 1, message => do
      if hlayer : remaining < numLayers then
        let lay : Layer := ⟨remaining, hlayer⟩
        let tree := treeIndexAt index lay
        let leaf := leafIndexAt index lay
        let part := signature.layers lay
        let some value ← otsLeaf parameter lay tree leaf message part.counter part.chainValues
          | return none
        let root ← treeFold parameter lay tree leaf (signaturePath signature lay) (layerHeight lay) value
        if remaining = 0 then
          return some root
        else
          verifyLayers parameter index signature remaining (rootPayload root)
      else
        pure none

/-- `Ver(pk, m, sigma)`: recompute the digest, recover the FORS roots and the FORS public key, walk the
layers (recover the one-time leaf, fold the path) and compare with the root. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool := do
  let digest ← messageDigest publicKey.parameter publicKey.root message signature.randomness
  let index := digestIndex digest
  let roots ← forsRecover publicKey.parameter index (digestLeaves digest) signature.fors
  let forsKey ← forsPublicKey publicKey.parameter index roots
  let some root ← verifyLayers publicKey.parameter index signature numLayers (rootPayload forsKey)
    | return false
  return decide (root = publicKey.root)

/-! ### Signing -/

/-- The top layer holds one tree, at index `0`. -/
def rootTree : TreeIndex := ⟨0, Nat.two_pow_pos _⟩

/-- Run the `n` computations from the last index down, stopping on the first failure. -/
def sequenceDep : {n : Nat} → {α : Fin n → Type} →
    ((i : Fin n) → m (Option (α i))) → m (Option ((i : Fin n) → α i))
  | 0, _, _ => pure (some fun i => Fin.elim0 i)
  | _ + 1, α, computation => do
      let some last ← computation (Fin.last _) | return none
      let some init ← sequenceDep (α := fun i => α i.castSucc) fun i => computation i.castSucc
        | return none
      return some (Fin.lastCases last init)

/-- Run the `n` computations from the last index down, each from the state the one before it
returned, stopping on the first failure. -/
def sequenceThread {σ : Type} : {n : Nat} → {α : Fin n → Type} →
    ((i : Fin n) → σ → m (Option (α i × σ))) → σ → m (Option ((i : Fin n) → α i))
  | 0, _, _, _ => pure (some fun i => Fin.elim0 i)
  | _ + 1, α, computation, state => do
      let some (last, next) ← computation (Fin.last _) state | return none
      let some init ← sequenceThread (α := fun i => α i.castSucc) (fun i => computation i.castSucc)
        next | return none
      return some (Fin.lastCases last init)

/-- A layer signature's path as `treeFold` reads it, zero outside the layer's height. -/
def partPath {lay : Layer} (part : LayerSignature lay) (level : Nat) : Digest :=
  if hlevel : level < layerHeight lay then part.path ⟨level, hlevel⟩ else 0

/-- The root of its tree that a layer signature of `message` reaches, as the verifier computes it:
the one-time leaf, folded up the path. -/
def layerRecover (parameter : PublicParameter) (index : Index) (lay : Layer) (message : HashInput)
    (part : LayerSignature lay) : m (Option Digest) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let some value ← otsLeaf parameter lay tree leaf message part.counter part.chainValues
    | return none
  let root ← treeFold parameter lay tree leaf (partPath part) (layerHeight lay) value
  return some root

attribute [irreducible] verify

end Concrete

/-! ### Pruning -/

section Pruning

/-- `s`, the kept subtree of the top layer: `PK.seed` modulo `2^(h - b)`, `0` as `b = h` (`Params.full`). -/
def subtreePosition (parameter : PublicParameter) : Nat :=
  parameter.toNat % 2 ^ (totalHeight - subtreeHeight)

/-- The kept instances are `s * 2^b .. (s + 1) * 2^b`, read on the top layer's leaf
`idx >> heightBelow topLayer`. -/
def Landed (parameter : PublicParameter) (index : Index) : Prop :=
  index.val / 2 ^ subtreeHeight = subtreePosition parameter

instance (parameter : PublicParameter) (index : Index) : Decidable (Landed parameter index) :=
  inferInstanceAs (Decidable (index.val / 2 ^ subtreeHeight = subtreePosition parameter))

/-- The height of the kept part of a layer's tree: `b - heightBelow topLayer` at the top layer, the
whole tree below it. -/
def keptHeight (lay : Layer) : Nat := if lay.val = 0 then subtreeHeight - heightBelow lay else layerHeight lay

/-- The position of the kept part among the nodes of level `keptHeight`: `s` at the top layer, `0`
below it. -/
def keptPosition (parameter : PublicParameter) (lay : Layer) : Nat :=
  if lay.val = 0 then subtreePosition parameter else 0

end Pruning

/-- `PRF(PK.seed, SK.seed, ADRS)`: one seed derivation, the first 16 bytes of its hash. -/
def deriveKey {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) : m Digest := do
  return truncateHash (← Concrete.oracleHash (keygenHashInput parameter domain seed))

/-- The step of a randomizer walk: its lowest bit is set, so the walk `R0 + i * step` does not come
back before `2^128` attempts. -/
def walkStep (half : Randomness) : Randomness := half ||| 1#digestBits

/-- `PRF_msg(SK.prf, PK.seed, M')`, one hash per message: its first half is the randomizer `R`; its
second half gives the step of a walk, which a full key never takes. -/
def deriveRandomizer {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : m (Randomness × Randomness) := do
  let output ← Concrete.oracleHash (randomizerHashInput prf parameter message)
  return (truncateHash output, walkStep (upperHash output))

/-- `PK.seed`, the first 16 bytes of the hash of `leanSPHINCS || SK.seed || 0`. -/
def derivePublicSeed {m : Type → Type} [Monad m] [HasQuery HashSpec m] (seed : MasterSeed) :
    m PublicParameter := do
  return truncateHash (← Concrete.oracleHash (keySeedInput seed 0))

/-- `SK.prf`, the whole hash of `leanSPHINCS || SK.seed || 1`. -/
def derivePrf {m : Type → Type} [Monad m] [HasQuery HashSpec m] (seed : MasterSeed) : m HashOutput :=
  Concrete.oracleHash (keySeedInput seed 1)

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace Seeded

open Concrete

/-- What the signer reads: `SK.seed`, `SK.prf`, `PK.seed` and `PK.root`. -/
structure SecretKey where
  seed : MasterSeed
  prf : HashOutput
  parameter : PublicParameter
  root : Digest

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- `wots_secrets`: the starts of the 64 chains of the one-time key at a leaf, one `PRF` each. -/
def otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) :=
  sequenceFin fun chainIdx => deriveKey parameter (.ots lay tree leaf chainIdx) seed

def oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) := do
  let secrets ← otsSecrets parameter lay tree leaf seed
  sequenceFin fun chainIdx =>
    chainWalk parameter lay tree leaf chainIdx 0 (chainLength - 1) (secrets chainIdx)

def otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    Nat → Nat → m (Option (Counter × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, counter => do
      match ← encode parameter lay tree leaf message (BitVec.ofNat counterBits counter) with
      | some encoding => do
          let secrets ← otsSecrets parameter lay tree leaf seed
          let values ← sequenceFin fun chainIdx =>
            chainWalk parameter lay tree leaf chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (BitVec.ofNat counterBits counter, values)
      | none => otsSignFrom parameter lay tree leaf seed message attempts (counter + 1)

/-- `wots_sign`: the least admissible counter, then the opened chain values. -/
def otsSign (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    m (Option (Counter × (ChainIndex → Digest))) :=
  otsSignFrom parameter lay tree leaf seed message encodingAttemptLimit 0

/-- A node of the tree, computed from the one-time keys below it. -/
def treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Nat → Nat → m Digest
  | 0, nodeIdx => do
      let leaf := leafOfNat nodeIdx
      let endpoints ← oneTimePublicKey parameter lay tree leaf seed
      leafHash parameter lay tree leaf endpoints
  | level + 1, nodeIdx => do
      let left ← treeNode parameter lay tree seed level (2 * nodeIdx)
      let right ← treeNode parameter lay tree seed level (2 * nodeIdx + 1)
      tweakableHash parameter (.node lay tree (level + 1) nodeIdx) (nodePayload left right)

/-- The surrogate sibling at `level >= b`, derived from the seed (type `8`). Honest calls have
`level < h`. -/
def surrogate (parameter : PublicParameter) (seed : MasterSeed) (level : Nat) : m Digest :=
  if hlevel : level < maxLayerHeight then deriveKey parameter (.surrogate ⟨level, hlevel⟩) seed else pure 0

/-- The node at level `k + steps` above the kept part (`k = keptHeight lay`): its root folded with
the first `steps` surrogates. -/
def spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) :
    Nat → m Digest
  | 0 => treeNode parameter lay tree seed (keptHeight lay) (keptPosition parameter lay)
  | steps + 1 => do
      let below ← spineNode parameter lay tree seed steps
      let sibling ← surrogate parameter seed (keptHeight lay + steps)
      let nodeIdx := keptPosition parameter lay / 2 ^ steps
      if nodeIdx.testBit 0 then
        tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload sibling below)
      else
        tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload below sibling)

/-- The root of a layer's tree: the spine's top (the whole tree's root below the top layer). -/
def treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : m Digest :=
  spineNode parameter lay tree seed (layerHeight lay - keptHeight lay)

/-- The authentication path of a kept leaf: nodes of the kept part below level
`keptHeight`, surrogates from that level on. -/
def treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) : m (Fin (layerHeight lay) → Digest) :=
  sequenceFin fun level =>
    if level.val < keptHeight lay then
      treeNode parameter lay tree seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
    else
      surrogate parameter seed level.val

end Seeded

namespace Seeded

open Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- `fors_skGen`: the secret of one FORS leaf, one `PRF`. -/
def forsSecret (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) : m Digest :=
  deriveKey parameter (.fors index κ leaf) seed

/-- `fors_node`: a node of a FORS tree at tree level `level`, the root at level `a`. -/
def forsNode (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    Nat → Nat → m Digest
  | 0, node => do
      let leaf : FLeaf := ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let secret ← forsSecret parameter index κ leaf seed
      forsLeafHash parameter index κ leaf secret
  | level + 1, node => do
      let left ← forsNode parameter index κ seed level (2 * node)
      let right ← forsNode parameter index κ seed level (2 * node + 1)
      if hlevel : level < forsHeight then
        tweakableHash parameter (.forsNode index κ ⟨level, hlevel⟩
          ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) (nodePayload left right)
      else
        pure 0

/-- The FORS public key of instance `idx`: `T_k` of the roots of its trees. -/
def forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) : m Digest := do
  let roots ← sequenceFin fun κ => forsNode parameter index κ seed forsHeight 0
  forsPublicKey parameter index roots

/-- The opening of one tree at a leaf: its secret and its path, the sibling at every level. -/
def treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) : m TreeOpening := do
  let secret ← forsSecret parameter index κ leaf seed
  let path ← sequenceFin fun level : Fin forsHeight =>
    forsNode parameter index κ seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
  return ⟨secret, path⟩

/-- `Fors.sign`: the opening of every tree. -/
def forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) : m (FTree → TreeOpening) :=
  sequenceFin fun κ => treeOpen parameter index κ (leaves κ) seed

/-- `slh_keygen_internal` from `SK.seed`: derive `PK.seed` and `SK.prf`, and build the root of the top
layer. -/
def keygenFromSeed (seed : MasterSeed) : OracleComp HashSpec (PublicKey × SecretKey) := do
  let parameter ← derivePublicSeed seed
  let prf ← derivePrf seed
  let root ← treeRoot parameter topLayer rootTree seed
  return (⟨root, parameter⟩, ⟨seed, prf, parameter, root⟩)

/-- `Gen` (`key_gen`): the key's seed is `SK.seed`. -/
def keygen (seed : MasterSeed) : OracleComp HashSpec (PublicKey × SecretKey) :=
  keygenFromSeed seed

/-- One grinding attempt: whether the low `h` bits of the first digest call (`blockIndex`) land. They
are FORS leaf bits, not the index, and a full key (`Params.full`) lands every value. -/
def signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    m (Option Index) := do
  let first ← messageDigestCall secretKey.parameter secretKey.root message randomness firstCall
  if Landed secretKey.parameter (blockIndex first) then
    return some (blockIndex first)
  else
    return none

/-- What the WOTS+C key at leaf `leaf` of tree `tree` of layer `lay` signs: the root of the tree
below it, or the FORS public key of its instance at the bottom layer. -/
def keyMessage (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) : m HashInput :=
  if hbelow : lay.val + 1 < numLayers then do
    let root ← treeRoot parameter ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf) seed
    return rootPayload root
  else do
    let key ← forsKey parameter (childTree lay tree leaf) seed
    return rootPayload key

/-- What the WOTS+C key of layer `lay` on the path of `idx` signs. -/
def layerMessage (secretKey : SecretKey) (index : Index) (lay : Layer) : m HashInput :=
  keyMessage secretKey.parameter secretKey.seed lay (treeIndexAt index lay) (leafIndexAt index lay)

/-- Sign `message` with the WOTS+C key of layer `lay` on the path of `index`, and attach the key's
path. -/
def signLayerWith (secretKey : SecretKey) (index : Index) (lay : Layer) (message : HashInput) :
    m (Option (LayerSignature lay)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let some (counter, values) ← otsSign secretKey.parameter lay tree leaf secretKey.seed message
    | return none
  let path ← treePath secretKey.parameter lay tree secretKey.seed leaf
  return some ⟨counter, values, path⟩

/-- A layer's signature of its own message, computed from scratch: what the proof reasons about.
The signer computes the same signature without recomputing the message (`layerStep`). -/
def signLayer (secretKey : SecretKey) (index : Index) (lay : Layer) : m (Option (LayerSignature lay)) := do
  let message ← layerMessage secretKey index lay
  signLayerWith secretKey index lay message

/-- One layer of the signer, given what the layer below computed (the FORS public key at the bottom,
the root of the tree below above it): sign it, then, below the top layer, recover the root the
signature reaches, which the layer above signs. -/
def layerStep (secretKey : SecretKey) (index : Index) (lay : Layer) (below : Digest) :
    m (Option (LayerSignature lay × Digest)) := do
  let some part ← signLayerWith secretKey index lay (rootPayload below) | return none
  if lay.val = 0 then
    return some (part, below)
  else
    let some root ← layerRecover secretKey.parameter index lay (rootPayload below) part | return none
    return some (part, root)

/-- Try `randomness, randomness + step, randomness + 2 step, ...`, stopping at the first that lands
in the kept subtree. -/
def signDigestLoop (secretKey : SecretKey) (message : Message) (step : Randomness) : Nat → Randomness →
    m (Option (Randomness × Index))
  | 0, _ => pure none
  | attempts + 1, randomness => do
      match ← signAttempt secretKey message randomness with
      | some index => return some (randomness, index)
      | none => signDigestLoop secretKey message step attempts (randomness + step)

/-- `Sign` (`slh_sign`, deterministic): derive the randomizer `R` of the message (one hash), which a
full key lands at first, compute the digest, open FORS and recover its public key from the opening,
then from the bottom layer up sign the message of the layer below with WOTS+C, attach the path, and
recover the root the layer above signs. It returns the Rust signer's signature and, on every run,
makes no more hash calls than the Rust signer, which is what carrying the bound over to the crate
needs; the calls themselves differ. -/
def sign (secretKey : SecretKey) (message : Message) : m (Option Signature) := do
  let walk ← deriveRandomizer secretKey.prf secretKey.parameter message
  let some (randomness, _) ← signDigestLoop secretKey message walk.2 digestAttemptLimit walk.1
    | return none
  let digest ← messageDigest secretKey.parameter secretKey.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen secretKey.parameter index (digestLeaves digest) secretKey.seed
  let roots ← forsRecover secretKey.parameter index (digestLeaves digest) opening
  let forsKey ← forsPublicKey secretKey.parameter index roots
  let some layers ← sequenceThread (fun lay below => layerStep secretKey index lay below) forsKey
    | return none
  return some ⟨randomness, opening, layers⟩

end Seeded

end FORS
end

end

-- FORS/Crate.lean
section

@[expose] public section

/-!
# The crate's key generation and signer, in FORS's primitives

`key_gen` and `sign` of `crates/lean_sphincs/src/scheme.rs` (leanVM
`40f877dc`), function for function as `Sphincs/Statement/LeanSphincs.lean` transcribes them
(`KeyGenerationAndSigning`), written with FORS's hash inputs, addresses and types: the key
expansion (`ExpandedKey::new`, `SK.prf` then `PK.seed`), the trees built level by level
(`merkle_levels`), the top tree built at key generation and again at each signature (`keygen`),
the randomizer, the digest, each FORS tree built once (`fors_open`), and the layers from the bottom
up, each a WOTS+C signature followed by its tree's levels (the top layer reusing key generation's).

FORS's own key generation and signer (`Seeded.keygen`, `Seeded.sign`) compute the same
public key and the same signatures on every answer function, with at most the crate's hash calls
(`FORS/LazyRun/PreparedEncodings.lean`).
-/

namespace FORS.Crate

variable [Params]

open Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-! ### The key -/

/-- What `slh_keygen_internal` takes (`ExpandedKey`): `SK.seed`, `SK.prf` and
`PK.seed`. -/
structure ExpandedKey where
  secretSeed : MasterSeed
  secretPrfKey : HashOutput
  publicSeed : PublicParameter

/-- `ExpandedKey::new`: `SK.prf = H(leanSPHINCS ‖ SK.seed ‖ 1)`, then
`PK.seed = Trunc_16(H(leanSPHINCS ‖ SK.seed ‖ 0))`, in the order of the crate's struct literal. -/
def expandKey (seed : MasterSeed) : m ExpandedKey := do
  let secretPrfKey ← oracleHash (keySeedInput seed 1)
  let publicSeedOutput ← oracleHash (keySeedInput seed 0)
  return ⟨seed, secretPrfKey, truncateHash publicSeedOutput⟩

/-- `PRF(PK.seed, SK.seed, ADRS)` at a secret's address. -/
def prf (key : ExpandedKey) (domain : KeygenDomain) : m Digest :=
  deriveKey key.publicSeed domain key.secretSeed

/-- `PRF_msg(SK.prf, PK.seed, M')`: the randomizer. -/
def prfMessage (secretPrfKey : HashOutput) (publicSeed : PublicParameter) (message : Message) :
    m Randomness := do
  return truncateHash (← oracleHash (randomizerHashInput secretPrfKey publicSeed message))

/-! ### Trees, level by level -/

/-- Node `index` of a level, `0` past its end. -/
def levelNode (levels : List (List Digest)) (level index : Nat) : Digest :=
  (levels.getD level []).getD index 0

/-- The levels from `below`, at height `height`, up `remaining` levels: `below` first, then node
`j` of the level above hashing nodes `2j` and `2j + 1` (`node (height + 1) j children`). -/
def merkleLevelsFrom (node : Nat → Nat → HashInput → m Digest) (height : Nat)
    (below : List Digest) : Nat → m (List (List Digest))
  | 0 => pure [below]
  | remaining + 1 => do
      let above ← (List.range (below.length / 2)).mapM fun j =>
        node (height + 1) j (nodePayload (below.getD (2 * j) 0) (below.getD (2 * j + 1) 0))
      return below :: (← merkleLevelsFrom node (height + 1) above remaining)

/-- `merkle_levels`: the levels of a tree `height` levels over `leaves`, the leaves first, each
level hashed left to right before the next. -/
def merkleLevels (node : Nat → Nat → HashInput → m Digest) (leaves : List Digest)
    (height : Nat) : m (List (List Digest)) :=
  merkleLevelsFrom node 0 leaves height

/-! ### One-time keys and the hypertree -/

/-- `wots_public_leaf`: the leaf of a one-time key, its chains walked to their ends and hashed. -/
def otsPublicLeaf (key : ExpandedKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    m Digest := do
  let endpoints ← Seeded.oneTimePublicKey key.publicSeed lay tree leaf key.secretSeed
  leafHash key.publicSeed lay tree leaf endpoints

/-- `wots_sign`: the least admissible counter, then the opened chain values, signing the 16 bytes
of `message`. -/
def otsSign (key : ExpandedKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : Digest) : m (Option (Counter × (ChainIndex → Digest))) :=
  Seeded.otsSign key.publicSeed lay tree leaf key.secretSeed (rootPayload message)

/-- `tree_levels`: the levels of tree `tree` of layer `lay`, its leaves first (each a one-time
key's leaf, in leaf order) and its root last. -/
def treeLevels (key : ExpandedKey) (lay : Layer) (tree : TreeIndex) : m (List (List Digest)) := do
  let leaves ← (List.range (2 ^ layerHeight lay)).mapM fun leaf =>
    otsPublicLeaf key lay tree (leafOfNat leaf)
  merkleLevels (fun height nodeIdx payload => tweakableHash key.publicSeed
    (.node lay tree height nodeIdx) payload) leaves (layerHeight lay)

/-! ### FORS -/

/-- A natural read as a FORS leaf. -/
def forsLeafOfNat (value : Nat) : FLeaf :=
  ⟨value % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Node `node` at height `height`, `1 .. a`, of FORS tree `κ` from its children's bytes. -/
def forsNodeHash (publicSeed : PublicParameter) (index : Index) (κ : FTree) (height node : Nat)
    (payload : HashInput) : m Digest :=
  if hheight : height - 1 < forsHeight then
    tweakableHash publicSeed (.forsNode index κ ⟨height - 1, hheight⟩ (forsLeafOfNat node)) payload
  else pure 0

/-- FORS tree `κ` of instance `index`, built once (the closure of `fors_open`): its secrets, its
leaves, its levels; its root, and its opening at `leaf`. -/
def forsTreeOpen (key : ExpandedKey) (index : Index) (κ : FTree) (leaf : FLeaf) :
    m (Digest × TreeOpening) := do
  let secrets ← (List.range (2 ^ forsHeight)).mapM fun s =>
    prf key (.fors index κ (forsLeafOfNat s))
  let leafHashes ← (List.range (2 ^ forsHeight)).mapM fun s =>
    forsLeafHash key.publicSeed index κ (forsLeafOfNat s) (secrets.getD s 0)
  let levels ← merkleLevels (forsNodeHash key.publicSeed index κ) leafHashes forsHeight
  return (levelNode levels forsHeight 0,
    ⟨secrets.getD leaf.val 0, fun z => levelNode levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩)

/-- `fors_open`: every tree of instance `index` built once, in tree order, then `T_k` of their
roots; the FORS public key and the opening at the digest's leaves. -/
def forsOpen (key : ExpandedKey) (index : Index) (leaves : FTree → FLeaf) :
    m (Digest × (FTree → TreeOpening)) := do
  let trees ← sequenceFin fun κ => forsTreeOpen key index κ (leaves κ)
  let forsKey ← forsPublicKey key.publicSeed index fun κ => (trees κ).1
  return (forsKey, fun κ => (trees κ).2)

/-! ### Key generation and signing -/

/-- `slh_keygen_internal` (`keygen`): the public key, with the top tree's levels, which signing
reuses. -/
def keygenInternal (key : ExpandedKey) : m (PublicKey × List (List Digest)) := do
  let top ← treeLevels key topLayer rootTree
  return (⟨levelNode top (layerHeight topLayer) 0, key.publicSeed⟩, top)

/-- `key_gen`: the secret key is `SK.seed`, the public key that of its expansion. -/
def keygen (seed : MasterSeed) : m (PublicKey × MasterSeed) := do
  let key ← expandKey seed
  let (publicKey, _) ← keygenInternal key
  return (publicKey, seed)

/-- Layer `lay`'s one-time signature of `message` with its key on the path of `index`, then the
key's tree's levels, built here below the top layer and `top` (key generation's) at it: the layer's
signature with the key's path, and the tree's root, which the layer above signs. -/
def signLayer (key : ExpandedKey) (top : List (List Digest)) (index : Index) (lay : Layer)
    (message : Digest) : m (Option (LayerSignature lay × Digest)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let some (counter, values) ← otsSign key lay tree leaf message | return none
  let levels ← if lay = topLayer then pure top else treeLevels key lay tree
  return some (⟨counter, values, fun z => levelNode levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩,
    levelNode levels (layerHeight lay) 0)

/-- The crate's `sign`: key generation's top tree and public key, the randomizer, the digest's index and
leaves, the FORS instance built once (its key and its opening), then the layers from the bottom up
(`sequenceThread` runs the last layer, the bottom one, first), each signing what the layer below
gives: the FORS public key at the bottom, the root of the tree below above it. -/
def signWithExpandedKey (key : ExpandedKey) (message : Message) : m (Option Signature) := do
  let (publicKey, top) ← keygenInternal key
  let randomizer ← prfMessage key.secretPrfKey key.publicSeed message
  let digest ← messageDigest publicKey.parameter publicKey.root message randomizer
  let index := digestIndex digest
  let (forsKey, opening) ← forsOpen key index (digestLeaves digest)
  let some layers ← sequenceThread (fun lay below => signLayer key top index lay below) forsKey
    | return none
  return some ⟨randomizer, opening, layers⟩

/-- The key's expansion (`ExpandedKey::new`), then the crate's `sign`. -/
def sign (seed : MasterSeed) (message : Message) : m (Option Signature) := do
  let key ← expandKey seed
  signWithExpandedKey key message

end FORS.Crate
end

end

-- FORS/Statement.lean
section

@[expose] public section

/-!
# The security statement

The SUF-CMA game of the security target: forgeries, signing transcripts and their tests,
adversaries, and the counted experiment. The secret key is a uniform 32-byte `SK.seed`
(`Seeded.keygen`), from which key generation derives `PK.seed` and `SK.prf` (two hashes of
`leanSPHINCS || SK.seed || d`, for `d = 0, 1`) and every secret (one `PRF` call each). The signer is
the deterministic `Seeded.sign` (`Scheme.lean`; the Rust signer's), whose randomizers are derived
from `SK.prf`, `PK.seed` and the message (a repeated request returns the same signature). Every hash
call counts, including repeated calls and the calls of the honest parties, the two that derive
`PK.seed` and `SK.prf` among them. The module ends with the forgery advantage; the security target,
which charges only the adversary's own hash queries (`Security.AdvCount.AdvHash`), is `Secure127` of
`Main.lean`.
-/

open OracleComp OracleSpec ENNReal

namespace FORS

variable [Params]

/-- A forgery: a message and a signature. -/
structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

/-- The signing oracle: a message, answered by a signature or `none` (the signer failed). -/
abbrev SigningSpec := Message →ₒ Option Signature

namespace SigningTranscript

/-- The adversary asked for at most `signatureLimit` signatures. -/
def Valid (log : QueryLog SigningSpec) : Prop := log.length ≤ signatureLimit

instance (log : QueryLog SigningSpec) : Decidable (Valid log) :=
  inferInstanceAs (Decidable (log.length ≤ signatureLimit))

/-- The transcript holds the forgery: its message, answered with its signature (strong
unforgeability: a new signature of a signed message is a forgery). -/
def Contains (log : QueryLog SigningSpec) (forgery : Forgery) : Prop :=
  ∃ entry ∈ log, entry.1 = forgery.message ∧ entry.2 = some forgery.signature

instance (log : QueryLog SigningSpec) (forgery : Forgery) : Decidable (Contains log forgery) :=
  inferInstanceAs
    (Decidable (∃ entry ∈ log, entry.1 = forgery.message ∧ entry.2 = some forgery.signature))

end SigningTranscript

namespace Security

/-- An adversary: from the public key, a computation with uniform randomness, the hash (random
oracle) and the signing oracle, which outputs a forgery. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningSpec) Forgery

/-- The random oracle, a lazily sampled cache of uniform 32-byte answers, with a cost of one per hash
query (repeated queries included); uniform randomness is free. -/
noncomputable def countedOracle :=
  (unifFwdImpl HashSpec + (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))).withAddCost
    (fun | .inl _ => (0 : Nat) | .inr _ => 1)

/-- The signing oracle: `Seeded.sign` with the secret key, logging every request and answer. -/
noncomputable def signingOracle (sk : Seeded.SecretKey) :
    QueryImpl SigningSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.withLogging fun request =>
    liftM (Seeded.sign sk request : OracleComp HashSpec (Option Signature))

/-- The game: a uniform `SK.seed`, key generation from it, the adversary with the signing oracle, and
the verification of its forgery. It wins when the forgery verifies, the adversary asked for at most
`signatureLimit` signatures, and no signing answer was the forgery. -/
noncomputable def gameCore (adversary : Adversary) : OracleComp OracleWorld Bool := do
  let seed ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygen seed)
  let ((forgery, log) : Forgery × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- The game under the counted random oracle, from an empty cache: whether the adversary won, and
the number of hash queries of the whole run (key generation, signing and verification included). -/
noncomputable def experiment (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (gameCore adversary)).run.run' ∅

/-- The probability that the adversary wins. -/
noncomputable def forgeAdvantage (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let result ← experiment adversary}[result.1 = true]

end Security

end FORS
end

end

-- FORS/CoverBound/Moments.lean
section

@[expose] public section

/-! **One FORS tree.** A target leaf of a tree is covered by a multiset `X` of disclosed leaves of
the same tree (at the same index) when it is one of them. The cover indicator is
`1 - Π_{x ∈ X} [x ≠ t]`, a product over the disclosed leaves, so its average over `n` independent
uniform leaves is a power of the one-leaf miss probability. -/

open ENNReal

namespace FORS.Security.H0

variable [Params]

open Concrete

/-! ### Real averages -/

section Real

variable {α : Type} [Fintype α]

/-- The average of a real function over a finite type. -/
noncomputable def avgR (g : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ x, g x

/-- The average of `φ` over `n` independent uniform elements added to `X`. -/
noncomputable def avgNR (φ : Multiset α → ℝ) : ℕ → Multiset α → ℝ
  | 0, X => φ X
  | n + 1, X => avgR fun x : α => avgNR φ n (X + {x})

theorem avgR_add (g h : α → ℝ) : avgR (fun x => g x + h x) = avgR g + avgR h := by
  simp only [avgR, Finset.sum_add_distrib, mul_add]

theorem avgR_const_mul (c : ℝ) (g : α → ℝ) : avgR (fun x => c * g x) = c * avgR g := by
  simp only [avgR, ← Finset.mul_sum]
  ring

theorem avgR_sum {β : Type} (s : Finset β) (g : β → α → ℝ) :
    avgR (fun x => ∑ b ∈ s, g b x) = ∑ b ∈ s, avgR (g b) := by
  simp only [avgR, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avgNR_sum {β : Type} (s : Finset β) (φ : β → Multiset α → ℝ) :
    ∀ n X, avgNR (fun Y => ∑ b ∈ s, φ b Y) n X = ∑ b ∈ s, avgNR (φ b) n X
  | 0, X => rfl
  | n + 1, X => by
      simp only [avgNR, avgNR_sum s φ n]
      exact avgR_sum s _

theorem avgNR_const_mul (c : ℝ) (φ : Multiset α → ℝ) :
    ∀ n X, avgNR (fun Y => c * φ Y) n X = c * avgNR φ n X
  | 0, X => rfl
  | n + 1, X => by
      simp only [avgNR, avgNR_const_mul c φ n]
      exact avgR_const_mul c _

/-- The average of a product over the elements is a power of the one-element average. -/
theorem avgNR_prod_map (g : α → ℝ) : ∀ n X,
    avgNR (fun Y => (Y.map g).prod) n X = (X.map g).prod * (avgR g) ^ n
  | 0, X => by simp [avgNR]
  | n + 1, X => by
      simp only [avgNR, avgNR_prod_map g n, Multiset.map_add, Multiset.map_singleton, Multiset.prod_add,
        Multiset.prod_singleton]
      rw [show (fun x => (X.map g).prod * g x * avgR g ^ n) = fun x => ((X.map g).prod * avgR g ^ n) * g x from
        funext fun x => by ring, avgR_const_mul, pow_succ]
      ring

theorem avgR_const [Nonempty α] (c : ℝ) : avgR (fun _ : α => c) = c := by
  unfold avgR
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

theorem avgNR_add (φ ψ : Multiset α → ℝ) :
    ∀ n X, avgNR (fun Y => φ Y + ψ Y) n X = avgNR φ n X + avgNR ψ n X
  | 0, X => rfl
  | n + 1, X => by
      simp only [avgNR, avgNR_add φ ψ n]
      exact avgR_add _ _

theorem avgNR_const [Nonempty α] (c : ℝ) : ∀ n X, avgNR (fun _ : Multiset α => c) n X = c
  | 0, X => rfl
  | n + 1, X => by
      simp only [avgNR, avgNR_const c n]
      exact avgR_const c

/-- Averages over the elements commute with an average over another finite type. -/
theorem avgNR_avgR {β : Type} [Fintype β] (f : β → Multiset α → ℝ) (n : ℕ) (X : Multiset α) :
    avgNR (fun Y => avgR fun b => f b Y) n X = avgR fun b => avgNR (f b) n X := by
  unfold avgR
  rw [avgNR_const_mul, avgNR_sum]

end Real

/-! ### One tree -/

/-- The cover indicator of a target leaf by the disclosed leaves `X`. -/
noncomputable def coverR (t : FLeaf) (X : Multiset FLeaf) : ℝ := if t ∈ X then 1 else 0

/-- One disclosed leaf misses the target. -/
noncomputable def missR (t x : FLeaf) : ℝ := if x = t then 0 else 1

theorem coverR_nonneg (t : FLeaf) (X : Multiset FLeaf) : 0 ≤ coverR t X := by
  unfold coverR; split_ifs <;> norm_num

/-- **The cover indicator as a product over the disclosed leaves.** -/
theorem coverR_eq (t : FLeaf) (X : Multiset FLeaf) : coverR t X = 1 - (X.map (missR t)).prod := by
  induction X using Multiset.induction_on with
  | empty => simp [coverR]
  | cons x X ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      by_cases hx : x = t
      · subst hx
        simp [coverR, missR]
      · rw [show missR t x = 1 from ite_eq_right hx, one_mul, ← ih]
        unfold coverR
        by_cases h : t ∈ X
        · rw [ite_eq_left h, ite_eq_left (Multiset.mem_cons_of_mem h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => (Multiset.mem_cons.1 h').elim (fun e => hx e.symm) h)]

/-- The number of leaves of a tree, as a real number. -/
noncomputable def leavesR : ℝ := 2 ^ forsHeight

theorem leavesR_pos : 0 < leavesR := by unfold leavesR; positivity

theorem card_fleaf : (Fintype.card FLeaf : ℝ) = leavesR := by
  rw [Fintype.card_fin, leavesR]; push_cast; rfl

theorem sum_ind (t : FLeaf) : ∑ x : FLeaf, (if x = t then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite_eq' Finset.univ t, ite_eq_left (Finset.mem_univ t)]

/-- A uniform leaf misses a given leaf with probability `1 - 1/A`. -/
theorem avgR_missR (t : FLeaf) : avgR (missR t) = 1 - 1 / leavesR := by
  unfold avgR
  have h : ∀ x, missR t x = 1 - if x = t then 1 else 0 := fun x => by unfold missR; split_ifs <;> norm_num
  simp only [h, Finset.sum_sub_distrib, sum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_fleaf]
  have := leavesR_pos
  field_simp

/-- A uniform leaf misses two distinct leaves with probability `1 - 2/A`. -/
theorem avgR_missR_mul (t t' : FLeaf) :
    avgR (fun x => missR t x * missR t' x) = if t' = t then 1 - 1 / leavesR else 1 - 2 / leavesR := by
  by_cases htt : t' = t
  · subst htt
    rw [ite_eq_left rfl, ← avgR_missR t']
    congr 1
    funext x
    unfold missR; split_ifs <;> norm_num
  · rw [ite_eq_right htt]
    unfold avgR
    have h : ∀ x, missR t x * missR t' x = 1 - (if x = t then 1 else 0) - if x = t' then 1 else 0 := by
      intro x
      unfold missR
      by_cases h1 : x = t
      · subst h1; simp [Ne.symm htt]
      · by_cases h2 : x = t' <;> simp [h1, h2, htt]
    simp only [h, Finset.sum_sub_distrib, sum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_fleaf]
    have := leavesR_pos
    field_simp
    ring

end FORS.Security.H0
end

end

-- FORS/CoverBound/FirstMoment.lean
section

@[expose] public section

/-! **The first per-tree moment.** The cover fraction of one tree, averaged over `n` independent
uniform disclosed leaves, is the probability that a target leaf is among them:
`Ψ1(n) = 1 - (1 - 1/A)^n`, `A = 2^a` the number of leaves. -/

open ENNReal

namespace FORS.Security.H0

variable [Params]

open Concrete

/-- The first moment of the cover fraction of one tree after `n` uniform disclosed leaves. -/
noncomputable def Ψ1R (n : ℕ) : ℝ := avgNR (fun X : Multiset FLeaf => avgR fun t : FLeaf => coverR t X) n 0

/-- A target leaf is disclosed by `n` uniform leaves with probability `1 - (1 - 1/A)^n`. -/
theorem avgNR_coverR (t : FLeaf) (n : ℕ) : avgNR (coverR t) n 0 = 1 - avgR (missR t) ^ n := by
  have h : coverR t = fun Y => 1 + (-1) * (Y.map (missR t)).prod := funext fun Y => by rw [coverR_eq]; ring
  rw [h, avgNR_add, avgNR_const, avgNR_const_mul, avgNR_prod_map]
  simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
  ring

/-- **`Ψ1(n) = 1 - (1 - 1/A)^n`.** -/
theorem Ψ1R_eq (n : ℕ) : Ψ1R n = 1 - (1 - 1 / leavesR) ^ n := by
  unfold Ψ1R
  rw [avgNR_avgR]
  simp only [avgNR_coverR, avgR_missR]
  exact avgR_const _

end FORS.Security.H0
end

end

-- FORS/CoverBound/SecondMoment.lean
section

@[expose] public section

/-! **The second per-tree moment.** The square of the cover fraction is the average over pairs of
target leaves of the product of their cover indicators. Two leaves are both disclosed by `n` uniform
leaves with probability `1 - 2 (1 - 1/A)^n + (1 - |{t, t'}|/A)^n`, so
`Ψ2(n) = 1 - 2 (1 - 1/A)^n + ((1 - 1/A)^n + (A - 1) (1 - 2/A)^n) / A`. -/

open ENNReal

namespace FORS.Security.H0

variable [Params]

open Concrete

/-- The second moment of the cover fraction of one tree after `n` uniform disclosed leaves. -/
noncomputable def Ψ2R (n : ℕ) : ℝ :=
  avgNR (fun X : Multiset FLeaf => (avgR fun t : FLeaf => coverR t X) ^ 2) n 0

theorem avgR_sq {α : Type} [Fintype α] (g : α → ℝ) :
    (avgR g) ^ 2 = avgR fun t => avgR fun t' => g t * g t' := by
  unfold avgR
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Two target leaves are both disclosed with probability `1 - 2 (1 - 1/A)^n + r^n`. -/
theorem avgNR_coverR_mul (t t' : FLeaf) (n : ℕ) :
    avgNR (fun Y => coverR t Y * coverR t' Y) n 0 =
      1 - 2 * (1 - 1 / leavesR) ^ n + avgR (fun x => missR t x * missR t' x) ^ n := by
  have h : (fun Y => coverR t Y * coverR t' Y) = fun Y => ((1 + (-1) * (Y.map (missR t)).prod) +
      (-1) * (Y.map (missR t')).prod) + (Y.map fun x => missR t x * missR t' x).prod := by
    funext Y
    rw [coverR_eq, coverR_eq, Multiset.prod_map_mul]
    ring
  rw [h, avgNR_add, avgNR_add, avgNR_add, avgNR_const, avgNR_const_mul, avgNR_const_mul, avgNR_prod_map,
    avgNR_prod_map, avgNR_prod_map, avgR_missR, avgR_missR]
  simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
  ring

theorem avgR_ite (t : FLeaf) (a b : ℝ) :
    avgR (fun t' : FLeaf => if t' = t then a else b) = (a + (leavesR - 1) * b) / leavesR := by
  unfold avgR
  have h : ∀ t' : FLeaf, (if t' = t then a else b) = b + (a - b) * if t' = t then 1 else 0 := fun t' => by
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_fleaf]
  have := leavesR_pos
  field_simp
  ring

/-- **`Ψ2(n) = 1 - 2 (1 - 1/A)^n + ((1 - 1/A)^n + (A - 1) (1 - 2/A)^n) / A`.** -/
theorem Ψ2R_eq (n : ℕ) : Ψ2R n = 1 - 2 * (1 - 1 / leavesR) ^ n +
    ((1 - 1 / leavesR) ^ n + (leavesR - 1) * (1 - 2 / leavesR) ^ n) / leavesR := by
  unfold Ψ2R
  simp only [avgR_sq]
  rw [avgNR_avgR]
  simp only [avgNR_avgR, avgNR_coverR_mul, avgR_missR_mul]
  have hin : ∀ t : FLeaf, (avgR fun t' : FLeaf => 1 - 2 * (1 - 1 / leavesR) ^ n +
      (if t' = t then 1 - 1 / leavesR else 1 - 2 / leavesR) ^ n) =
      1 - 2 * (1 - 1 / leavesR) ^ n +
        ((1 - 1 / leavesR) ^ n + (leavesR - 1) * (1 - 2 / leavesR) ^ n) / leavesR := by
    intro t
    rw [avgR_add, avgR_const]
    congr 1
    rw [← avgR_ite t]
    congr 1
    funext t'
    split_ifs <;> rfl
  simp only [hin]
  exact avgR_const _

end FORS.Security.H0
end

end

-- FORS/CoverBound/MomentBounds.lean
section

@[expose] public section

/-! **Rational upper bounds of the per-tree moments.** The closed forms of `Ψ1(n)` and `Ψ2(n)`
(`CoverBound/FirstMoment`, `CoverBound/SecondMoment`) are exact fractions over `A^n` and `A^(n+1)`,
`A = 2^a` the number of leaves of a FORS tree. The kernel computes their numerators over `2^128`,
rounded up (`cdiv`): for `Ψ2`, whose numerator is an alternating sum, in `ℕ` and proved equal to the
rounding in `ℤ` (`p2N_eq`). -/

open ENNReal

namespace FORS.Security.H0

/-! ### Lists over a range -/

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) (N i : ℕ) (hi : i < N) :
    ((List.range N).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- A sum over `range` as a list sum. -/
theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
        Finset.sum_range_succ]
      simp

/-! ### Rounding up -/

/-- `⌈a / b⌉`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem self_le_cdiv_mul (a b : ℕ) (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Nat.lt_div_mul_add (a := a + b - 1) hb
  have h2 := Nat.div_mul_le_self (a + b - 1) b
  generalize (a + b - 1) / b = q at *
  omega

theorem le_cdiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast self_le_cdiv_mul a b hb

/-- The quotient of two naturals, below its numerator rounded up over `2^128`. -/
theorem div_le_cdiv_div {x d : ℕ} (hd : 0 < d) :
    (x : ℝ) / d ≤ ((cdiv (2 ^ 128 * x) d : ℕ) : ℝ) / 2 ^ 128 := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 128)]
  calc (x : ℝ) / d * 2 ^ 128 = ((2 ^ 128 * x : ℕ) : ℝ) / d := by push_cast; ring
    _ ≤ _ := le_cdiv hd

/-- `⌈x / y⌉` for `y > 0`. -/
def cdivZ (x y : ℤ) : ℤ := -((-x) / y)

theorem le_cdivZ {x y : ℤ} (hy : 0 < y) : (x : ℚ) / y ≤ cdivZ x y := by
  have h := Int.ediv_mul_le (-x) (ne_of_gt hy)
  have h' : x ≤ cdivZ x y * y := by unfold cdivZ; linarith
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  exact_mod_cast h'

theorem cdivZ_natCast (a b : ℕ) (hb : 0 < b) : cdivZ a b = (cdiv a b : ℤ) := by
  unfold cdivZ cdiv
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : ((a + b - 1 : ℕ) : ℤ) = a + b - 1 := by omega
  have h1' : (b : ℤ) * ((a + b - 1) / b : ℕ) + ((a + b - 1) % b : ℕ) = a + b - 1 := by
    rw [← h3]; exact_mod_cast h1
  have h2' : (((a + b - 1) % b : ℕ) : ℤ) < b := by exact_mod_cast h2
  have h4 : (0 : ℤ) ≤ (((a + b - 1) % b : ℕ) : ℤ) := by positivity
  have key : -(a : ℤ) / b = -(((a + b - 1) / b : ℕ) : ℤ) := by
    rw [Int.ediv_eq_iff_of_pos hb']
    constructor <;> nlinarith
  rw [key, neg_neg]

theorem cdivZ_eq_ceil (n : ℤ) (d : ℕ) : cdivZ n d = ⌈(n / d : ℚ)⌉ := by
  rw [Rat.ceil_intCast_div_natCast]; rfl

/-- `q ≤ ⌈x / y⌉ / 2^P` once `q 2^P = x / y`. -/
theorem le_cdivZ_div {q : ℚ} {x y : ℤ} {P : ℕ} (hy : 0 < y) (h : q * 2 ^ P = x / y) :
    q ≤ (cdivZ x y : ℚ) / 2 ^ P := by
  rw [le_div_iff₀ (by positivity), h]
  exact le_cdivZ hy

/-- The quotient of two integers, below its numerator rounded up over `2^128`. -/
theorem div_le_cdivZ_div {x d : ℤ} (hd : 0 < d) :
    (x : ℝ) / d ≤ (((cdivZ (2 ^ 128 * x) d).toNat : ℕ) : ℝ) / 2 ^ 128 := by
  set y : ℤ := 2 ^ 128 * x with hy
  have h : (y : ℚ) / d ≤ (cdivZ y d : ℚ) := le_cdivZ hd
  have h' : (y : ℝ) / d ≤ ((cdivZ y d : ℤ) : ℝ) := by exact_mod_cast h
  have h'' : ((cdivZ y d : ℤ) : ℝ) ≤ (((cdivZ y d).toNat : ℕ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat (cdivZ y d)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 128)]
  calc (x : ℝ) / d * 2 ^ 128 = (y : ℝ) / d := by rw [hy]; push_cast; ring
    _ ≤ _ := le_trans h' h''

/-! ### The numerators of the moments -/

/-- The numerator over `2^128` of the bound of `Ψ1(n)`, for trees of height `a`. -/
def p1N (a n : ℕ) : ℕ := cdiv (2 ^ 128 * ((2 ^ a) ^ n - (2 ^ a - 1) ^ n)) ((2 ^ a) ^ n)

/-- The exact numerator of `Ψ2(n)` over `A^(n+1)`, `A = 2^a`. -/
def z2N (a n : ℕ) : ℤ :=
  (2 ^ a : ℤ) ^ (n + 1) - 2 * 2 ^ a * (2 ^ a - 1) ^ n + (2 ^ a - 1) ^ n +
    (2 ^ a - 1) * (2 ^ a - 2) ^ n

/-- The numerator over `2^128` of the bound of `Ψ2(n)`, for trees of height `a`: `z2N` rounded up, computed
in `ℕ` (`p2N_eq`). -/
def p2N (a n : ℕ) : ℕ :=
  cdiv (2 ^ 128 * ((2 ^ a) ^ (n + 1) + (2 ^ a - 1) ^ n + (2 ^ a - 1) * (2 ^ a - 2) ^ n - 2 * 2 ^ a * (2 ^ a - 1) ^ n))
    ((2 ^ a) ^ (n + 1))

theorem p2N_eq {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    p2N a n = (cdivZ (2 ^ 128 * z2N a n) ((2 ^ a : ℤ) ^ (n + 1))).toNat := by
  have hA : 2 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
  set X := (2 ^ a) ^ (n + 1) + (2 ^ a - 1) ^ n + (2 ^ a - 1) * (2 ^ a - 2) ^ n
  set Y := 2 * 2 ^ a * (2 ^ a - 1) ^ n
  have hz : z2N a n = (X : ℤ) - Y := by
    simp only [z2N, X, Y]
    push_cast [Nat.cast_sub (show 1 ≤ 2 ^ a by omega), Nat.cast_sub hA]
    ring
  have hD : 0 < (2 ^ a) ^ (n + 1) := by positivity
  have hD' : ((2 ^ a : ℤ) ^ (n + 1)) = (((2 ^ a) ^ (n + 1) : ℕ) : ℤ) := by push_cast; rfl
  unfold p2N
  rw [hz, hD']
  rcases le_total Y X with h | h
  · rw [show (2 : ℤ) ^ 128 * ((X : ℤ) - Y) = ((2 ^ 128 * (X - Y) : ℕ) : ℤ) by push_cast [Nat.cast_sub h]; ring,
      cdivZ_natCast _ _ hD, Int.toNat_natCast]
  · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
    have h0 : cdivZ ((2 : ℤ) ^ 128 * ((X : ℤ) - Y)) (((2 ^ a) ^ (n + 1) : ℕ) : ℤ) ≤ 0 := by
      unfold cdivZ
      have : 0 ≤ -((2 : ℤ) ^ 128 * ((X : ℤ) - Y)) := by
        have : (X : ℤ) ≤ Y := by exact_mod_cast h
        nlinarith
      have := Int.ediv_nonneg this (by positivity : (0 : ℤ) ≤ (((2 ^ a) ^ (n + 1) : ℕ) : ℤ))
      omega
    rw [Int.toNat_of_nonpos h0]
    unfold cdiv
    exact Nat.div_eq_of_lt (by omega)

/-- The bound of `Ψ1(n)`. -/
def P1Q (a n : ℕ) : ℚ := (p1N a n : ℚ) / 2 ^ 128

/-- The bound of `Ψ2(n)`. -/
def P2Q (a n : ℕ) : ℚ := (p2N a n : ℚ) / 2 ^ 128

/-! ### Soundness -/

variable [Params]

open Concrete

/-- `Ψ1(n) = (A^n - (A-1)^n) / A^n`. -/
theorem Ψ1R_frac (n : ℕ) :
    Ψ1R n = (((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n : ℕ) : ℝ) /
      (((2 ^ forsHeight) ^ n : ℕ) : ℝ) := by
  have hL : leavesR ≠ 0 := ne_of_gt leavesR_pos
  have hA : 1 ≤ 2 ^ forsHeight := Nat.one_le_two_pow
  have hnum : (((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n : ℕ) : ℝ) =
      leavesR ^ n - (leavesR - 1) ^ n := by
    simp only [leavesR]
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le (2 ^ forsHeight) 1) n),
      Nat.cast_sub hA]
    ring
  have hden : (((2 ^ forsHeight) ^ n : ℕ) : ℝ) = leavesR ^ n := by
    simp only [leavesR]
    push_cast
    ring
  rw [hnum, hden, Ψ1R_eq, show (1 : ℝ) - 1 / leavesR = (leavesR - 1) / leavesR by field_simp,
    div_pow]
  field_simp

/-- `Ψ2(n) = z2(n) / A^(n+1)`. -/
theorem Ψ2R_frac (n : ℕ) :
    Ψ2R n = ((z2N forsHeight n : ℤ) : ℝ) / (((2 ^ forsHeight : ℤ) ^ (n + 1) : ℤ) : ℝ) := by
  have hL : leavesR ≠ 0 := ne_of_gt leavesR_pos
  have hden : (((2 ^ forsHeight : ℤ) ^ (n + 1) : ℤ) : ℝ) = leavesR ^ (n + 1) := by
    rw [leavesR]; push_cast; ring
  rw [hden, Ψ2R_eq, show (1 : ℝ) - 1 / leavesR = (leavesR - 1) / leavesR by field_simp,
    show (1 : ℝ) - 2 / leavesR = (leavesR - 2) / leavesR by field_simp, div_pow, div_pow, z2N]
  push_cast
  rw [show ((2 : ℝ) ^ forsHeight) = leavesR from rfl]
  field_simp
  ring

/-- **The first moment bound.** -/
theorem Ψ1R_le (n : ℕ) : Ψ1R n ≤ ((P1Q forsHeight n : ℚ) : ℝ) := by
  have hcast : ((P1Q forsHeight n : ℚ) : ℝ) = ((p1N forsHeight n : ℕ) : ℝ) / 2 ^ 128 := by
    rw [P1Q]; push_cast; ring
  rw [hcast, Ψ1R_frac, p1N]
  exact div_le_cdiv_div (by positivity)

/-- **The second moment bound.** -/
theorem Ψ2R_le (n : ℕ) : Ψ2R n ≤ ((P2Q forsHeight n : ℚ) : ℝ) := by
  have hcast : ((P2Q forsHeight n : ℚ) : ℝ) = ((p2N forsHeight n : ℕ) : ℝ) / 2 ^ 128 := by
    rw [P2Q]; push_cast; ring
  rw [hcast, Ψ2R_frac, p2N_eq (by have := Params.forsHeight_ge; omega)]
  exact div_le_cdivZ_div (by positivity)

end FORS.Security.H0
end

end

-- FORS/CoverBound/MomentTable.lean
section

@[expose] public section

/-! **The per-tree moment tables.** Upper bounds of `Ψ1(n)` and `Ψ2(n)` for `n ≤ 150`, as the lists
of their numerators over `2^128` (`P1L`, `P2L`, which `Certificates/Build.lean` reads) and the
rationals they stand for (`P1tab`, `P2tab`). The kernel computes them from the closed forms of
`CoverBound/MomentBounds`; nothing is tabulated. -/

namespace FORS.Security.H0

/-- The numerators over `2^128` of the upper bounds of `Ψ1(n)`, `n ≤ 150`. -/
def P1L (a : ℕ) : List ℕ := (List.range 151).map (p1N a)

/-- Upper bounds of `Ψ1(n)`, `n ≤ 150`. -/
def P1tab (a : ℕ) : List ℚ := (P1L a).map fun x : ℕ => (x : ℚ) / 2 ^ 128

theorem P1L_eq (a : ℕ) : (P1L a).map (fun x : ℕ => (x : ℚ) / 2 ^ 128) = P1tab a := rfl

theorem length_P1L (a : ℕ) : (P1L a).length = 151 := by
  rw [P1L, List.length_map, List.length_range]

/-- The numerators over `2^128` of the upper bounds of `Ψ2(n)`, `n ≤ 150`. -/
def P2L (a : ℕ) : List ℕ := (List.range 151).map (p2N a)

/-- Upper bounds of `Ψ2(n)`, `n ≤ 150`. -/
def P2tab (a : ℕ) : List ℚ := (P2L a).map fun x : ℕ => (x : ℚ) / 2 ^ 128

theorem P2L_eq (a : ℕ) : (P2L a).map (fun x : ℕ => (x : ℚ) / 2 ^ 128) = P2tab a := rfl

theorem length_P2L (a : ℕ) : (P2L a).length = 151 := by
  rw [P2L, List.length_map, List.length_range]

theorem getD_P1tab (a n : ℕ) (hn : n ≤ 150) : (P1tab a).getD n 0 = P1Q a n := by
  rw [P1tab, P1L, List.map_map, getD_map_range _ _ _ _ (by omega)]
  rfl

theorem getD_P2tab (a n : ℕ) (hn : n ≤ 150) : (P2tab a).getD n 0 = P2Q a n := by
  rw [P2tab, P2L, List.map_map, getD_map_range _ _ _ _ (by omega)]
  rfl

variable [Params]

open Concrete

theorem Ψ1R_le_tab (n : ℕ) (hn : n ≤ 150) : Ψ1R n ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) := by
  rw [getD_P1tab forsHeight n hn]
  exact Ψ1R_le n

theorem Ψ2R_le_tab (n : ℕ) (hn : n ≤ 150) : Ψ2R n ≤ (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) := by
  rw [getD_P2tab forsHeight n hn]
  exact Ψ2R_le n

end FORS.Security.H0
end

end

-- FORS/Reduction/NoRepeat.lean
section

@[expose] public section

/-! Programs and adversaries that never request a signature on the same message twice (the
definitions only, so that their users do not depend on the potential modules). -/

open OracleComp OracleSpec

namespace FORS.Security.ForsPotential

variable [Params]


/-- The program never requests a signature on a message of `S`, nor twice on the same message. -/
def NoRepeat {α : Type} (M : OracleComp (OracleWorld + SigningSpec) α) : List Message → Prop :=
  OracleComp.construct (C := fun _ => List Message → Prop) (fun _ _ => True)
    (fun input _ rec S => match input with
      | .inl _ => ∀ v, rec v S
      | .inr m => m ∉ S ∧ ∀ r, rec r (S ++ [m])) M

theorem noRepeat_sign {α : Type} (m : Message)
    (next : Option Signature → OracleComp (OracleWorld + SigningSpec) α) (S : List Message) :
    NoRepeat (liftM ((OracleWorld + SigningSpec).query (.inr m)) >>= next) S ↔
      m ∉ S ∧ ∀ r, NoRepeat (next r) (S ++ [m]) :=
  Iff.rfl

/-- An adversary that never requests a signature on the same message twice. -/
def _root_.FORS.Security.Adversary.NoRepeat (adversary : Adversary) : Prop :=
  ∀ pk, ForsPotential.NoRepeat (adversary.main pk) []

end FORS.Security.ForsPotential
end

end

-- FORS/Scheme/Lemmas.lean
section

@[expose] public section

/-! Facts about the specification (`Scheme.lean`): the definitions that only the proofs use, the
randomizer walk, which does not come back within `2^128` steps (`walk_iterate_ne`), and the bounds
that the parameters (`Params`) give. -/

namespace FORS

variable [Params]

/-! ### Definitions of the proofs

Values that the specification does not use but the proofs name: the bottom layer, the order of the
layers in a signature, the key on the path of an index, the kept leaves, the start of a single
chain, and the end of a signature once a randomizer lands. -/

/-- The bottom layer, whose WOTS+C keys sign the FORS keys. -/
def bottomLayer : Layer := ⟨numLayers - 1, Nat.sub_lt Params.numLayers_pos Nat.one_pos⟩

/-- The layer `k` steps above the bottom one (the top layer from `k = numLayers - 1` on): the
signature lists the layers in that order. -/
def layerUp (k : Nat) : Layer := ⟨numLayers - 1 - k, by have := Params.numLayers_pos; omega⟩

/-- A leaf of a layer's tree that its kept part holds: one of the top layer's kept subtree, any leaf
below the top layer. -/
def Kept (parameter : PublicParameter) (lay : Layer) (leaf : LeafIndex) : Prop :=
  leaf.val / 2 ^ keptHeight lay = keptPosition parameter lay

namespace Concrete

/-- A WOTS+C key of the hypertree: its layer, its tree and its leaf in that tree. -/
abbrev OtsKey := Layer × TreeIndex × LeafIndex

/-- The key of layer `lay` on the path of `idx`. -/
def keyAt (index : Index) (lay : Layer) : OtsKey := (lay, treeIndexAt index lay, leafIndexAt index lay)

end Concrete

namespace Seeded

open Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The start of one chain of a one-time key, by its own derivation. The signer calls `otsSecrets`;
this is the value of each of its entries (`Completeness.eval_otsSecrets`). -/
def otsStart (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (seed : MasterSeed) : m Digest :=
  deriveKey parameter (.ots lay tree leaf chainIdx) seed

/-- Assemble the signature once a randomizer lands: the digest, the FORS opening and the layers. -/
def finishSign (sk : SecretKey) (message : Message) (randomness : Randomness) :
    OracleComp HashSpec (Option Signature) := do
  let digest ← messageDigest sk.parameter sk.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen sk.parameter index (digestLeaves digest) sk.seed
  let roots ← forsRecover sk.parameter index (digestLeaves digest) opening
  let forsKey ← forsPublicKey sk.parameter index roots
  let some layers ← sequenceThread (fun lay below => layerStep sk index lay below) forsKey
    | return none
  return some ⟨randomness, opening, layers⟩

end Seeded

/-! ### The randomizer walk -/

theorem walkStep_toNat_mod_two (half : Randomness) : (walkStep half).toNat % 2 = 1 := by
  unfold walkStep
  rw [BitVec.toNat_or, Nat.or_mod_two_eq_one]
  right
  rfl

/-- `j` steps of the walk from `y`. -/
theorem walk_iterate (step y : Randomness) (j : Nat) :
    (fun x : Randomness => x + step)^[j] y = y + (j : Randomness) * step := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
      ring

/-- A walk with an odd step does not come back within `2^128` steps. -/
theorem walk_iterate_ne (half y : Randomness) (j : Nat) (hj : j + 1 < 2 ^ 128) :
    (fun x : Randomness => x + walkStep half)^[j] (y + walkStep half) ≠ y := by
  rw [walk_iterate]
  intro h
  have hzero : ((j + 1 : Nat) : Randomness) * walkStep half = 0 := by
    rw [Nat.cast_succ]
    linear_combination h
  have h2 := congrArg BitVec.toNat hzero
  have hd : (2 : Nat) ^ digestBits = 2 ^ 128 := rfl
  rw [BitVec.toNat_mul, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, hd, Nat.mod_eq_of_lt hj] at h2
  have hdvd : 2 ^ 128 ∣ (j + 1) * (walkStep half).toNat := Nat.dvd_of_mod_eq_zero h2
  have hcop : Nat.Coprime (2 ^ 128) (walkStep half).toNat :=
    Nat.Coprime.pow_left 128 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (walkStep_toNat_mod_two half)))
  have := Nat.le_of_dvd (Nat.succ_pos j) (hcop.dvd_of_dvd_mul_right hdvd)
  omega

/-! ### Bounds of the parameters -/

/-- A bit vector determines the natural it encodes, below the wrap. -/
theorem ofNat_inj_of_lt' {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have htoNat := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htoNat

theorem totalHeight_le_28 : totalHeight ≤ 28 := Params.totalHeight_le

theorem subtreeHeight_le_total : subtreeHeight ≤ totalHeight := Params.subtreeHeight_le

theorem numLayers_pos : 0 < numLayers := Params.numLayers_pos

theorem two_pow_totalHeight_le : 2 ^ totalHeight ≤ 2 ^ 28 :=
  Nat.pow_le_pow_right (by decide) totalHeight_le_28

theorem index_lt_two_pow_32 (index : Index) : index.val < 2 ^ 32 :=
  lt_of_lt_of_le index.isLt (two_pow_totalHeight_le.trans (by decide))

theorem maxLayerHeight_le : maxLayerHeight ≤ totalHeight := Nat.sub_le _ _

/-- The top layer is at least as tall as a lower one. -/
theorem lowerHeight_le_max : lowerHeight ≤ maxLayerHeight := by
  have h1 := Params.lower_le
  have h2 := Params.numLayers_pos
  unfold maxLayerHeight
  have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

theorem lowerHeight_pos : 0 < lowerHeight := lt_of_lt_of_le (by decide) Params.lowerHeight_ge

theorem maxLayerHeight_pos : 0 < maxLayerHeight :=
  lt_of_lt_of_le lowerHeight_pos lowerHeight_le_max

/-- The bottom layer is no taller than the hypertree. -/
theorem bottomHeight_le : bottomHeight ≤ totalHeight := by
  unfold bottomHeight layerHeight
  split
  · exact maxLayerHeight_le
  · exact lowerHeight_le_max.trans maxLayerHeight_le

/-- The digest's fields lie inside the concatenated calls: `m` bytes round each field up. -/
theorem messageDigestBits_le : messageDigestBits ≤ hashOutputBits * digestCalls := by
  have := bottomHeight_le
  unfold digestCalls digestBytes mdBytes treeIndexBytes leafIndexBytes hashOutputBits messageDigestBits
  omega

theorem forsHeight_pos : 0 < forsHeight := lt_of_lt_of_le (by decide) Params.forsHeight_ge

/-- A leaf index field lies inside the truncated digest. -/
theorem leafOffset_add_le (κ : FTree) : Concrete.leafOffset κ + forsHeight ≤ messageDigestBits := by
  unfold Concrete.leafOffset messageDigestBits
  have h := κ.isLt
  have : forsHeight * κ.val + forsHeight = forsHeight * (κ.val + 1) := by ring
  have : forsHeight * (κ.val + 1) ≤ forsTrees * forsHeight := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ h
  omega

/-- At most 4 layers: the layers below the top have height at least 6 and `h ≤ 28`. -/
theorem numLayers_le : numLayers ≤ 4 := by
  have h1 := Params.lower_le
  have := totalHeight_le_28
  have h2 : 6 * numLayers ≤ lowerHeight * numLayers := Nat.mul_le_mul_right numLayers Params.lowerHeight_ge
  omega

theorem tree_lt_two_pow_32 (tree : TreeIndex) : tree.val < 2 ^ 32 :=
  lt_of_lt_of_le tree.isLt (two_pow_totalHeight_le.trans (by decide))

theorem leaf_lt_two_pow_32 (leaf : LeafIndex) : leaf.val < 2 ^ 32 :=
  lt_of_lt_of_le leaf.isLt ((Nat.pow_le_pow_right (by decide) maxLayerHeight_le).trans
    (two_pow_totalHeight_le.trans (by decide)))

/-- The layer byte names the layer. -/
theorem layerByte_lt (lay : Layer) : layerByte lay < 2 ^ 32 := by
  have := numLayers_le
  unfold layerByte
  omega

theorem layerByte_injective {lay lay' : Layer} (h : layerByte lay = layerByte lay') : lay = lay' := by
  have := lay.isLt; have := lay'.isLt
  unfold layerByte at h
  exact Fin.ext (by omega)

/-- The layer word, as encoded, names the layer. -/
theorem layerByte_ofNat_injective {lay lay' : Layer}
    (h : BitVec.ofNat 32 (layerByte lay) = BitVec.ofNat 32 (layerByte lay')) : lay = lay' :=
  layerByte_injective (ofNat_inj_of_lt' (layerByte_lt lay) (layerByte_lt lay') h)

end FORS
end

end

-- FORS/Scheme/Bytes.lean
section

@[expose] public section

/-! Byte encoding and domain separation. -/
namespace FORS

variable [Params]
theorem bytesLE_injective {n : Nat} {x y : BitVec (8 * n)} (h : bytesLE n x = bytesLE n y) :
    x = y := by
  have hfun := List.ofFn_inj.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have hbyte := congrFun hfun ⟨i / 8, hj⟩
  have hbits : (x.extractLsb' (8 * (i / 8)) 8) = (y.extractLsb' (8 * (i / 8)) 8) := by
    simpa using congrArg UInt8.toBitVec hbyte
  have hlsb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbits
  simp only [BitVec.getLsbD_extractLsb'] at hlsb
  have hmod : i % 8 < 8 := by omega
  have hsum : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hmod, hsum] using hlsb

theorem bytesLE_length (n : Nat) (x : BitVec (8 * n)) : (bytesLE n x).length = n := by
  simp [bytesLE]

/-- A bit vector determines the natural it encodes, below the wrap. -/
theorem ofNat_inj_of_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have htoNat := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htoNat

theorem bytesBE_length (n : Nat) (x : BitVec (8 * n)) : (bytesBE n x).length = n := by
  simp [bytesBE]

theorem bytesBE_injective {n : Nat} {x y : BitVec (8 * n)} (h : bytesBE n x = bytesBE n y) :
    x = y := by
  have hfun := List.ofFn_inj.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : n - 1 - i / 8 < n := by omega
  have hbyte := congrFun hfun ⟨n - 1 - i / 8, hj⟩
  have hidx : n - 1 - (n - 1 - i / 8) = i / 8 := by omega
  simp only [hidx] at hbyte
  have hbits : (x.extractLsb' (8 * (i / 8)) 8) = (y.extractLsb' (8 * (i / 8)) 8) := by
    simpa using congrArg UInt8.toBitVec hbyte
  have hlsb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbits
  simp only [BitVec.getLsbD_extractLsb'] at hlsb
  have hmod : i % 8 < 8 := by omega
  have hsum : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hmod, hsum] using hlsb

theorem bytesLE_digest_length (x : Digest) : (bytesLE 16 x).length = 16 :=
  bytesLE_length 16 x

theorem bytesLE_parameter_length (x : PublicParameter) : (bytesLE 16 x).length = 16 :=
  bytesLE_length 16 x

theorem flatMap_bytesLE_length_of {n : Nat} (values : List (BitVec (8 * n))) :
    (values.flatMap (bytesLE n)).length = n * values.length := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    rw [List.flatMap_cons, List.length_append, bytesLE_length, ih, List.length_cons]
    ring

theorem flatMap_bytesLE_length (values : List Digest) :
    (values.flatMap (bytesLE 16)).length = 16 * values.length :=
  flatMap_bytesLE_length_of (n := 16) values

theorem ofFn_flatMap_bytesLE_length {n : Nat} (values : Fin n → Digest) :
    ((List.ofFn values).flatMap (bytesLE 16)).length = 16 * n := by
  rw [flatMap_bytesLE_length, List.length_ofFn]

theorem nodePayload_length (left right : Digest) : (Concrete.nodePayload left right).length = 32 := by
  simp [Concrete.nodePayload, bytesLE_digest_length]

theorem leafPayload_length (endpoints : ChainIndex → Digest) : (Concrete.leafPayload endpoints).length = 1024 := by
  rw [Concrete.leafPayload, ofFn_flatMap_bytesLE_length]
  rfl

theorem rootsPayload_length (roots : ForsKey) : (Concrete.rootsPayload roots).length = 16 * forsTrees := by
  rw [Concrete.rootsPayload, ofFn_flatMap_bytesLE_length]

theorem rootPayload_length (root : Digest) : (Concrete.rootPayload root).length = 16 :=
  bytesLE_length 16 root

theorem tweakableHashInput_length (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = 48 + payload.length := by
  simp only [tweakableHashInput, tweakBytes, fieldBytes, List.length_append, bytesLE_parameter_length,
    bytesBE_length]

theorem keygenHashInput_length (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    (keygenHashInput parameter domain seed).length = 80 := by
  simp only [keygenHashInput, fieldBytes, List.length_append, bytesLE_parameter_length, bytesBE_length]
  rfl

/-- The 32 address bytes determine every word of the address. -/
theorem fieldBytes_injective {t1 t2 : TweakFields} (h : fieldBytes t1 = fieldBytes t2) : t1 = t2 := by
  obtain ⟨layer1, tree1, tag1, key1, height1, index1⟩ := t1
  obtain ⟨layer2, tree2, tag2, key2, height2, index2⟩ := t2
  simp only [fieldBytes] at h
  obtain ⟨h, hindex⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, hheight⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, hkey⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, htag⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨hlayer, htree⟩ := List.append_inj' h (by simp [bytesBE_length])
  simp only [bytesBE_injective hlayer, bytesBE_injective htree, bytesBE_injective htag,
    bytesBE_injective hkey, bytesBE_injective hheight, bytesBE_injective hindex]

end FORS
end

end

-- FORS/Scheme/Code.lean
section

@[expose] public section

/-!
# How many digests the target-sum code accepts

The signer's counter search succeeds on a digest whose 64 two-bit digits sum to `T = 128` with no padding bits, so the search's failure probability is governed by how many of
the `2^128` digests that is. The count is the coefficient of `z^128` in `(1 + z + z^2 + z^3)^64`.

Counting it is one identity and one division. Packing the polynomial into a single natural number
in base `2^129`, which is above every coefficient, turns the product of the `64` factors into a
`Nat` power and the coefficient into one of its digits, so the kernel evaluates the whole count as
ordinary arithmetic on one large numeral.
-/

open Finset

namespace FORS.Completeness

variable [Params]

open TargetSum

/-- A base above every coefficient, so the coefficients are the digits. -/
def base : Nat := 2 ^ 129

theorem digit_of_sum (B : Nat) (hB : 0 < B) (c : Nat → Nat) (hc : ∀ s, c s < B) :
    ∀ (n k : Nat), k < n → (∑ s ∈ range n, c s * B ^ s) / B ^ k % B = c k := by
  intro n
  induction n generalizing c with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro k hk
      have hsplit : ∑ s ∈ range (n + 1), c s * B ^ s
          = c 0 + B * ∑ s ∈ range n, c (s + 1) * B ^ s := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, mul_one, pow_succ]
        rw [Nat.add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        ring
      cases k with
      | zero =>
          rw [hsplit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hc 0)]
      | succ k =>
          rw [hsplit, pow_succ']
          rw [← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hc 0), Nat.zero_add]
          exact ih (fun s => c (s + 1)) (fun s => hc (s + 1)) k (Nat.lt_of_succ_lt_succ hk)

theorem weight_pow (B : Nat) :
    (∑ d : Digit, B ^ d.val) ^ numChains = ∑ x : Encoding, B ^ (TargetSum.sum x) := by
  have hcard : (Finset.univ : Finset ChainIndex).card = numChains := by
    simp [Finset.card_univ]
  have h1 : (∑ d : Digit, B ^ d.val) ^ numChains
      = ∏ _i : ChainIndex, ∑ d : Digit, B ^ d.val := by
    rw [Finset.prod_const, hcard]
  rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- The number of codewords of digit sum `s`. -/
def codeCount (s : Nat) : Nat := (Finset.univ.filter (fun x : Encoding => TargetSum.sum x = s)).card

theorem sum_lt_193 (x : Encoding) : TargetSum.sum x < 193 := by
  have : TargetSum.sum x ≤ ∑ _i : ChainIndex, 3 :=
    Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (x i).isLt)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ChainIndex = 64 := by simp [numChains]
  rw [hcard] at this
  omega

set_option maxRecDepth 2000 in
theorem sum_encoding_pow (B : Nat) :
    ∑ x : Encoding, B ^ (TargetSum.sum x) = ∑ s ∈ range 193, codeCount s * B ^ s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := TargetSum.sum) (t := range 193)
    (fun x _ => Finset.mem_range.mpr (sum_lt_193 x)) (fun x => B ^ (TargetSum.sum x))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, codeCount, smul_eq_mul]

theorem codeCount_lt_base (s : Nat) : codeCount s < base := by
  have h : codeCount s ≤ Fintype.card Encoding := Finset.card_filter_le _ _
  have hcard : Fintype.card Encoding = 4 ^ 64 := by
    simp [numChains, chainLength, winternitzBits]
  rw [hcard] at h
  exact Nat.lt_of_le_of_lt h (by decide)

theorem weight_eq : (∑ d : Digit, base ^ d.val) = (base ^ 4 - 1) / (base - 1) := by decide

theorem codeCount_target :
    codeCount targetSum = (∑ d : Digit, base ^ d.val) ^ numChains / base ^ targetSum % base := by
  rw [weight_pow, sum_encoding_pow]
  exact (digit_of_sum base (by decide) codeCount codeCount_lt_base 193 targetSum (by decide)).symm

theorem two_pow_le_codeCount : 2 ^ 114 ≤ codeCount targetSum := by
  rw [codeCount_target, weight_eq]
  decide

/-- A bounded-digit sum stays below the next power. -/
theorem sum_digits_lt (B : Nat) (hB : 0 < B) (v : Nat → Nat) (hv : ∀ j, v j < B) :
    ∀ n, ∑ j ∈ range n, v j * B ^ j < B ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hle : v n * B ^ n ≤ (B - 1) * B ^ n :=
        Nat.mul_le_mul_right _ (by have := hv n; omega)
      have : B ^ n * B = (B - 1) * B ^ n + B ^ n := by
        cases B with
        | zero => omega
        | succ b => simp; ring
      omega

def digit (x : Encoding) (j : Nat) : Nat :=
  if h : j < numChains then (x ⟨j, h⟩).val else 0

theorem digit_lt (x : Encoding) (j : Nat) : digit x j < 4 := by
  unfold digit
  split
  · exact (x _).isLt
  · decide

/-- The base-4 position of chain `j`'s digit: `base_2b` reverses the four digits of each byte. -/
def digitSlot (j : Nat) : Nat := 4 * (j / 4) + 3 - j % 4

theorem digitSlot_digitSlot (j : Nat) : digitSlot (digitSlot j) = j := by
  unfold digitSlot
  omega

theorem digitSlot_lt {j : Nat} (h : j < numChains) : digitSlot j < numChains := by
  unfold digitSlot numChains at *
  omega

def packNat (x : Encoding) : Nat := ∑ j ∈ range numChains, digit x (digitSlot j) * 4 ^ j

def pack (x : Encoding) : Digest := BitVec.ofNat digestBits (packNat x)

theorem packNat_lt (x : Encoding) : packNat x < 2 ^ 128 := by
  exact (sum_digits_lt 4 (by decide) (fun j => digit x (digitSlot j)) (fun j => digit_lt x _) numChains)

theorem toNat_pack (x : Encoding) : (pack x).toNat = packNat x := by
  rw [pack, BitVec.toNat_ofNat, digestBits, Nat.mod_eq_of_lt (packNat_lt x)]

theorem encoding_val (d : Digest) (i : ChainIndex) :
    (digestEncoding d i).val = d.toNat / 2 ^ (digitOffset i) % 4 := by
  simp [digestEncoding, BitVec.extractLsb', winternitzBits, Nat.shiftRight_eq_div_pow]

theorem digestEncoding_pack (x : Encoding) : digestEncoding (pack x) = x := by
  funext i
  apply Fin.ext
  rw [encoding_val, toNat_pack]
  have hoff : digitOffset i = 2 * digitSlot i.val := by
    unfold digitOffset digitSlot winternitzBits
    omega
  have hp : (2 : Nat) ^ digitOffset i = 4 ^ digitSlot i.val := by
    rw [hoff, pow_mul]; norm_num
  rw [hp, packNat, digit_of_sum 4 (by decide) (fun j => digit x (digitSlot j)) (fun j => digit_lt x _)
    numChains (digitSlot i.val) (digitSlot_lt i.isLt), digitSlot_digitSlot, digit, dite_eq_left i.isLt]

theorem decodeDigest_pack (x : Encoding) (hx : Valid x) : decodeDigest (pack x) = some x := by
  rw [decodeDigest, digestEncoding_pack, ite_eq_left hx]

set_option maxRecDepth 2000 in
/-- At least one in 16384 uniformly sampled 128-bit digests is an admissible WOTS+C codeword. -/
theorem two_pow_le_card_accepting :
    2 ^ 114 ≤ (Finset.univ.filter fun d : Digest => (decodeDigest d).isSome).card := by
  refine le_trans two_pow_le_codeCount ?_
  rw [codeCount]
  apply Finset.card_le_card_of_injOn pack
  · intro x hx
    have hvalid : Valid x := (Finset.mem_filter.mp hx).2
    simp [decodeDigest_pack x hvalid]
  · intro left _ right _ heq
    have h := congrArg digestEncoding heq
    simpa only [digestEncoding_pack] using h

/-- Forward chain walks cannot turn a disclosed valid encoding into a different valid encoding. -/
theorem encoding_antichain {x y : Encoding} (hx : Valid x) (hy : Valid y)
    (hle : ∀ i, (x i).val ≤ (y i).val) : x = y := by
  have hsum : TargetSum.sum x = TargetSum.sum y := hx.trans hy.symm
  funext i
  refine Fin.ext (le_antisymm (hle i) ?_)
  by_contra hnot
  have hstrict : (x i).val < (y i).val := by omega
  have : TargetSum.sum x < TargetSum.sum y :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hstrict⟩
  omega

/-- Every admissible WOTS+C encoding leaves exactly 64 hash steps for its verifier. -/
theorem verification_chain_steps (word : Encoding) (hword : Valid word) :
    (∑ i : ChainIndex, (chainLength - 1 - (word i).val)) = 64 := by
  have hle : ∀ i ∈ (Finset.univ : Finset ChainIndex), (word i).val ≤ chainLength - 1 :=
    fun i _ => Nat.le_of_lt_succ (word i).isLt
  rw [Finset.sum_tsub_distrib Finset.univ hle,
    show (∑ i : ChainIndex, (word i).val) = targetSum from hword]
  simp [chainLength, winternitzBits, numChains, targetSum]

end FORS.Completeness
end

end

-- FORS/Scheme/Layout.lean
section

@[expose] public section

/-! The signature's byte layout: the randomizer, then per FORS tree the secret and the `a` auth
nodes, then per layer from the bottom up the WOTS+C counter, chain values and authentication path,
as `LeanSphincsSignature::to_bytes` lays it out. -/

namespace FORS

variable [Params]

/-- One tree's opening: the secret, then the path. -/
def serializeTree (opening : TreeOpening) : List UInt8 :=
  bytesLE 16 opening.secret ++ (List.ofFn opening.path).flatMap (bytesLE 16)

/-- One layer: the counter (big-endian), the 64 chain values, the path. -/
def serializeLayer {lay : Layer} (part : LayerSignature lay) : List UInt8 :=
  bytesBE 4 part.counter ++ (List.ofFn part.chainValues).flatMap (bytesLE 16) ++
    (List.ofFn part.path).flatMap (bytesLE 16)

def serializeSignature (signature : Signature) : List UInt8 :=
  bytesLE 16 signature.randomness ++
  (List.ofFn fun κ : FTree => serializeTree (signature.fors κ)).flatten ++
  (List.ofFn fun k : Fin numLayers => serializeLayer (signature.layers (layerUp k.val))).flatten

theorem serializeTree_length (opening : TreeOpening) :
    (serializeTree opening).length = 16 * (forsHeight + 1) := by
  simp only [serializeTree, List.length_append, bytesLE_digest_length, ofFn_flatMap_bytesLE_length]
  ring

theorem serializeLayer_length {lay : Layer} (part : LayerSignature lay) :
    (serializeLayer part).length = 1028 + 16 * layerHeight lay := by
  simp only [serializeLayer, List.length_append, ofFn_flatMap_bytesLE_length]
  change 4 + 16 * 64 + 16 * layerHeight lay = _
  omega

/-- The layer heights add up to the height. -/
theorem sum_layerHeight : ∑ lay : Layer, layerHeight lay = totalHeight := by
  have h1 := Params.lower_le
  have h2 := Params.numLayers_pos
  have hmax : lowerHeight ≤ maxLayerHeight := by
    unfold maxLayerHeight
    have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hsplit : ∀ lay : Layer, layerHeight lay =
      lowerHeight + (if lay = topLayer then maxLayerHeight - lowerHeight else 0) := by
    intro lay
    unfold layerHeight
    by_cases h : lay.val = 0
    · have hl : lay = topLayer := Fin.ext h
      rw [ite_eq_left h, ite_eq_left hl]
      omega
    · have hl : lay ≠ topLayer := fun e => h (congrArg Fin.val e)
      rw [ite_eq_right h, ite_eq_right hl, Nat.add_zero]
  rw [Finset.sum_congr rfl fun lay _ => hsplit lay, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  unfold maxLayerHeight at hmax ⊢
  have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [Nat.mul_comm numLayers lowerHeight]
  omega

/-- The layers listed from the bottom up are every layer once. -/
theorem layerUp_bijective : Function.Bijective fun k : Fin numLayers => layerUp k.val := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, rfl⟩
  have h := congrArg Fin.val h
  simp only [layerUp] at h
  have := a.isLt; have := b.isLt
  exact Fin.ext (by omega)

/-- **Serialized size.** Every signature, malformed or not, serializes to
`16 + 16 k (a + 1) + 1028 d + 16 h` bytes. -/
theorem signature_size (signature : Signature) :
    (serializeSignature signature).length =
      16 + 16 * forsTrees * (forsHeight + 1) + 1028 * numLayers + 16 * totalHeight := by
  simp only [serializeSignature, List.length_append, bytesLE, List.length_ofFn, List.length_flatten,
    List.map_ofFn, Function.comp_def, serializeTree_length, serializeLayer_length, List.sum_ofFn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum,
    Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  ring

end FORS
end

end

-- FORS/Scheme/RandomOracle.lean
section

@[expose] public section

/-! The uncounted shared random-oracle interpreter, and the replay of a lazy random-oracle run by
any answer function that extends its cache. -/

open OracleComp OracleSpec

namespace FORS.Completeness

variable [Params]

noncomputable def romImpl : QueryImpl OracleWorld (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))

theorem simulate_lift_hash {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ romImpl (liftM oa : OracleComp OracleWorld α) = simulateQ randomOracle oa :=
  QueryImpl.simulateQ_add_liftM_right _ _ oa

theorem run_lift_prob {α : Type} (oa : ProbComp α) (cache : QueryCache HashSpec) :
    (simulateQ romImpl (liftM oa : OracleComp OracleWorld α)).run cache =
      (fun x => (x, cache)) <$> oa :=
  roSim.run_liftM _ oa cache

/-- A lazy-oracle query records its answer and preserves all previous answers. -/
theorem query_support_cached (input : HashInput) (cache : QueryCache HashSpec)
    (answer : HashOutput) (cache' : QueryCache HashSpec)
    (hmem : (answer, cache') ∈ support ((randomOracle (spec := HashSpec) input).run cache)) :
    cache ≤ cache' ∧ cache' input = some answer := by
  refine ⟨QueryImpl.withCaching_cache_le uniformSampleImpl input cache (answer, cache') hmem, ?_⟩
  cases hc : cache input with
  | some old =>
      rw [QueryImpl.withCaching_run_some uniformSampleImpl hc, support_pure,
        Set.mem_singleton_iff] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact hc
  | none =>
      rw [QueryImpl.withCaching_run_none uniformSampleImpl hc, support_map] at hmem
      obtain ⟨sample, _, heq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := heq
      exact QueryCache.cacheQuery_self cache input answer

/-- Any answer function extending a lazy-oracle run's cache replays that run. -/
theorem replay_hash_support {α : Type} (oa : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (a : α) (cache' : QueryCache HashSpec)
    (hmem : (a, cache') ∈ support ((simulateQ randomOracle oa).run cache))
    (f : QueryImpl HashSpec Id) (hf : cache'.AgreesWithFn f) :
    cache ≤ cache' ∧ evalWithAnswerFn f oa = a := by
  induction oa using OracleComp.inductionOn generalizing cache a cache' with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨le_rfl, rfl⟩
  | query_bind input next ih =>
      simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨answer, cacheMid⟩, hquery, hrest⟩ := hmem
      obtain ⟨hqueryLe, hcached⟩ := query_support_cached input cache answer cacheMid hquery
      obtain ⟨hrestLe, heval⟩ := ih answer cacheMid a cache' hrest hf
      have hfinput : f input = answer := hf (hrestLe hcached)
      refine ⟨hqueryLe.trans hrestLe, ?_⟩
      rw [evalWithAnswerFn_bind,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from
          simulateQ_spec_query f input, hfinput]
      exact heval

/-- Hash-only runs never delete or overwrite previous oracle answers. -/
theorem hash_support_cache_le {α : Type} (oa : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (a : α) (cache' : QueryCache HashSpec)
    (hmem : (a, cache') ∈ support ((simulateQ randomOracle oa).run cache)) :
    cache ≤ cache' := by
  obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn cache'
  exact (replay_hash_support oa cache a cache' hmem f hf).1

end FORS.Completeness
end

end
