module

public import LeanSphincs.Proof.LazyRun.HiddenOracle
public import LeanSphincs.Proof.LazyRun.UntilHidden

@[expose] public section

/-! Resampling the hidden coordinates: the seed-free experiment averages, over the public and
structural samples, the hidden-row run at a uniform completion of the known coordinates. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open Completeness SeedModel Graph Assembly Reduce HiddenGraph
open UniformTableSplit

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

noncomputable def swapKnown (pair : HiddenGraph.Table × HiddenGraph.Table) :
    HiddenGraph.Table × HiddenGraph.Table :=
  (mix pair.1 pair.2, mix pair.2 pair.1)

theorem swapKnown_involutive :
    Function.Involutive (swapKnown) := by
  intro pair
  apply Prod.ext <;> funext coordinate <;>
    by_cases h : KnownCoordinate coordinate <;> simp [swapKnown, mix, h]

theorem uniform_map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (Cslib.Probability.PMF.uniformOfFintype (α × β)).map Prod.fst = Cslib.Probability.PMF.uniformOfFintype α := by
  rw [uniform_product, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have hconst : ∀ a : α, PMF.map (fun _ : β => a) (Cslib.Probability.PMF.uniformOfFintype β) = PMF.pure a :=
    fun a => PMF.map_const _ a
  simp only [hconst]
  exact PMF.bind_pure _

theorem uniform_mix :
    (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).bind (fun fixed =>
      (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).map (mix fixed)) =
      Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table := by
  have hpair : (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).bind (fun fixed =>
      (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).map (mix fixed)) =
      ((Cslib.Probability.PMF.uniformOfFintype (HiddenGraph.Table × HiddenGraph.Table)).map (swapKnown)).map
        Prod.fst := by
    rw [PMF.map_comp, uniform_product, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, swapKnown]
  rw [hpair, Cslib.Probability.PMF.uniformOfFintype_map_of_bijective _ (swapKnown_involutive).bijective,
    uniform_map_fst]

theorem evalDist_uniform_congr {α : Type} [Fintype α] [Nonempty α] (left right : SampleableType α) :
    (@uniformSample α left : ProbComp α) =ᵈ (@uniformSample α right : ProbComp α) := by
  exact EvalDistEq.of_forall_prEvent_eq fun p => SampleableType.prEvent_uniformSample_inst_irrel left right p

noncomputable local instance sampleCellFintypeInst : Fintype SampleCell := sampleCellFintype
noncomputable local instance sampleCellDecEq : DecidableEq SampleCell := Classical.decEq _
noncomputable local instance hiddenTableSampleable : SampleableType HiddenGraph.Table :=
  SampleableType.ofFintype _
noncomputable local instance highsSampleable : SampleableType CoordinateHighs := SampleableType.ofFintype _
noncomputable local instance remainingSampleable : SampleableType RemainingOutputs :=
  SampleableType.ofFintype _

omit [Params] in
private theorem uniformSample_evalDistEq_pmf (T : Type) [Fintype T] [Nonempty T] [SampleableType T] :
    ($ᵗ T : ProbComp T) =ᵈ Cslib.Probability.PMF.uniformOfFintype T := by
  refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun x => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, PMF.probOutput_eq_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]

theorem evalDist_mix :
    (($ᵗ HiddenGraph.Table) >>= fun fixed => mix fixed <$> ($ᵗ HiddenGraph.Table)) =ᵈ ($ᵗ HiddenGraph.Table : ProbComp HiddenGraph.Table) := by
  have hu := uniformSample_evalDistEq_pmf HiddenGraph.Table
  refine (hu.bind fun fixed => hu.map (mix fixed)).trans ?_
  rw [show ((Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table) >>= fun fixed =>
      mix fixed <$> Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table) =
        Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table from uniform_mix]
  exact hu.symm

theorem evalDist_mix_bind {β : Type} (next : HiddenGraph.Table → ProbComp β) :
    (($ᵗ HiddenGraph.Table) >>= next) =ᵈ (($ᵗ HiddenGraph.Table) >>= fun fixed => ($ᵗ HiddenGraph.Table) >>= fun fresh =>
        next (mix fixed fresh)) := by
  have h := (evalDist_mix).bind_left next
  simp only [bind_assoc, bind_map_left] at h
  exact h.symm

theorem evalDist_completion_bind {β : Type} (known : HiddenReveal.Knowledge Coordinate)
    (next : HiddenGraph.Table → ProbComp β) :
    (HiddenReveal.completion known >>= next) =ᵈ (($ᵗ HiddenGraph.Table) >>= fun fresh => next (tableExtending known fresh)) := by
  unfold HiddenReveal.completion
  refine (Eager.evalDist_map_bind' _ _ _).trans ?_
  exact (evalDist_uniform_congr HiddenReveal.tableSampleable hiddenTableSampleable).bind_left _

/-- One public/structural sample's hidden-row run at coordinate table `table`. -/
noncomputable def hiddenRun (adversary : Adversary) (q : Nat) (keyOutput : HashOutput)
    (fixed : HiddenGraph.Table) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (outsideTable : Eager.Table) (table : HiddenGraph.Table) :
    ProbComp (Option Bool × List (HiddenCost.Entry HashInput)) :=
  Stop.costRun
    (HiddenGraph.answer (truncateHash keyOutput) (candidateActive)
      table (fun address => highs address.outputCoordinate) (pairLabel remaining)
      (outsideFn (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed) outsideTable))
    table
    (HiddenCost.cap (GraphView.costGame (truncateHash keyOutput)
      (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed))) adversary) q)

theorem evalDist_seedFree_completion (adversary : Adversary) (q : Nat) :
    (seedFreeExperiment adversary q) =ᵈ
      (do
        let keyOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let outsideTable ← $ᵗ Eager.Table
        let table ← HiddenReveal.completion (knownOf fixed)
        hiddenRun adversary q keyOutput fixed highs remaining outsideTable table) := by
  unfold seedFreeExperiment
  refine (evalDist_material_graph_continuation _).trans ?_
  refine EvalDistEq.bind_right _ fun keyOutput => ?_
  simp only [sampleSplitPair, bind_assoc, bind_map_left]
  refine (evalDist_mix_bind _).trans ?_
  refine EvalDistEq.bind_right _ fun fixed => ?_
  simp only [joinedPair]
  change ($ᵗ HiddenGraph.Table) >>= (fun fresh => ($ᵗ CoordinateHighs) >>= fun highs =>
      ($ᵗ RemainingOutputs) >>= fun remaining => ($ᵗ Eager.Table) >>= fun outsideTable =>
        seedFreeRun adversary q
          (splitMaterial keyOutput highs remaining (mix fixed fresh))
          (splitAnswers highs remaining (mix fixed fresh)) outsideTable) =ᵈ _
  simp only [seedFreeRun_mix]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun highs => ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun remaining => ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun outsideTable => ?_
  refine EvalDistEq.trans ?_ (evalDist_completion_bind
    (knownOf fixed) _).symm
  exact EvalDistEq.rfl

theorem probEvent_bind_mono_support {α β γ : Type} (p : ProbComp α) (k₁ : α → ProbComp β)
    (k₂ : α → ProbComp γ) (event₁ : β → Prop) (event₂ : γ → Prop)
    (h : ∀ a ∈ support p, Pr{let x ← k₁ a}[event₁ x] ≤ Pr{let x ← k₂ a}[event₂ x]) :
    Pr{let x ← p >>= k₁}[event₁ x] ≤ Pr{let x ← p >>= k₂}[event₂ x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support p
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [(prEvent_eq_zero_of_not_mem_support _) ha]
    simp

/-- The row model of one sample, with the sampled high parts. -/
noncomputable def sampleModel (keyOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    HiddenRows.Model HashInput HashOutput Address Coordinate :=
  rowModel (truncateHash keyOutput) (candidateActive)
    (fun address => highs address.outputCoordinate) (pairLabel remaining)

theorem sampleModel_pair (keyOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    (sampleModel keyOutput highs remaining).pair = pairRow (truncateHash keyOutput) (pairLabel remaining) := rfl

/-- The capped graph-view program of one sample. -/
noncomputable def sampleProgram (adversary : Adversary) (q : Nat) (keyOutput : HashOutput)
    (fixed : HiddenGraph.Table) (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    OracleComp GraphView.CostSpec (Option Bool) :=
  HiddenCost.cap (GraphView.costGame (truncateHash keyOutput)
    (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
      (splitAnswers highs remaining fixed))) adversary) q

theorem hiddenRun_eq (adversary : Adversary) (q : Nat) (keyOutput : HashOutput)
    (fixed : HiddenGraph.Table) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (outsideTable : Eager.Table) (table : HiddenGraph.Table) :
    hiddenRun adversary q keyOutput fixed highs remaining outsideTable table =
      Stop.costRun (HiddenRows.answer (sampleModel keyOutput highs remaining) table
        (outsideFn (splitMaterial keyOutput highs remaining fixed)
          (splitAnswers highs remaining fixed) outsideTable)) table
        (sampleProgram adversary q keyOutput fixed highs remaining) := by
  unfold hiddenRun sampleModel sampleProgram
  rw [rowModel_answer]

end leanSphincs.Security.HiddenBridge
