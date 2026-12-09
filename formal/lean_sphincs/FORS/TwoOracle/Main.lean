module

public import FORS.TwoOracle.Swap
public import FORS.TwoOracle.SeedFree

@[expose] public section

/-!
# Seed elimination for the crate with SHAKE256 secrets

The two-oracle game of `Crate2.scheme` reduces to the seed-free game at the adversary's own count
(`seedFreeReduction_crate2`): the XOF absorbed (`evalDist_absorb_empty`, `absorbed_romGame`), the
seed's Keccak-256 entries programmed from independent material (`evalDist_seeded_prepared`), the
material written into the XOF table (`evalDist_swap`), the graph and the table made eager
(`evalDist_graph_continuation`, `evalDist_romImpl_eq_table`, `evalDist_table_split`), then each
sample bounded (`sample_le`) and the samples summed (`seedFree_of_samples`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TwoOracle

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel _root_.FORS.Security.Graph Assembly Stop
  HiddenCost GraphView Reduce DetValue Det AdvCount Agree Crate2 Common.TwoHash

attribute [local instance] Classical.propDecidable
attribute [local irreducible] encodingAttemptLimit digestAttemptLimit

noncomputable local instance mainLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

/-- One sample's lazy run, its graph and table made eager. -/
theorem evalDist_sample_eager (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery)
    (N material : Material) (seed : MasterSeed) (gs : XT) :
    (simulateQ romImpl (gameNew gs main seed)).run' (programCache ∅ seed N) =ᵈ (do
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      let rnd ← $ᵗ RTable
      simulateQ (fixedRom (extend (preparedCacheN material N seed answers)
        (plant (prf material) (SeedModel.parameter material) table rnd))) (gameNew gs main seed)) := by
  refine (evalDist_graph_continuation (SeedModel.parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) _ (PrunedGraph.active (SeedModel.parameter material))
    (PrunedGraph.initialLabels (SeedModel.parameter material) (GraphCorrectness.materialSurrogates material))
    _ (material_freshStructural (SeedModel.parameter material) seed N)).trans ?_
  refine EvalDistEq.bind_right _ fun answers => ?_
  exact (evalDist_romImpl_eq_table _ (onlyW_gameNew gs main seed) _).trans
    (evalDist_table_split (prf material) (SeedModel.parameter material) _)

/-- **The front chain**: the two-oracle game as an average of fixed-answer samples. -/
theorem evalDist_romGame_samples (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery) :
    (simulateQ (Ro2 XofAnswer).romImpl (romGame xofCut Crate2.scheme main)).run' ∅ =ᵈ (do
      let gs ← ($ᵗ XT : ProbComp XT)
      let N ← sampleMaterial
      let material ← sampleMaterial
      let seed ← sampleMasterSeed
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      let rnd ← $ᵗ RTable
      simulateQ (fixedRom (extend (preparedCacheN material N seed answers)
        (plant (prf material) (SeedModel.parameter material) table rnd)))
        (gameNew (swapIn seed gs material) main seed)) := by
  let lazy : XT → Material → MasterSeed → ProbComp Bool := fun gs N seed =>
    (simulateQ romImpl (gameNew gs main seed)).run' (programCache ∅ seed N)
  let eager : XT → Material → Material → MasterSeed → ProbComp Bool := fun gs N material seed => do
    let answers ← $ᵗ CanonicalGraphLabels
    let table ← $ᵗ Eager.Table
    let rnd ← $ᵗ RTable
    simulateQ (fixedRom (extend (preparedCacheN material N seed answers)
      (plant (prf material) (SeedModel.parameter material) table rnd))) (gameNew gs main seed)
  calc _ =ᵈ (($ᵗ XT : ProbComp XT) >>= fun gs =>
        (simulateQ romImpl ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
          gameNew gs main)).run' ∅) := by
        refine (evalDist_absorb_empty X72 seedDummy _).trans (EvalDistEq.bind_right _ fun gs => ?_)
        rw [runAbsorbed, absorbed_romGame]
        exact EvalDistEq.rfl
    _ =ᵈ (($ᵗ XT : ProbComp XT) >>= fun gs => sampleMaterial >>= fun N => sampleMasterSeed >>= fun seed =>
        lazy gs N seed) := EvalDistEq.bind_right _ fun gs => evalDist_seeded_prepared _
    _ =ᵈ (sampleMaterial >>= fun N => sampleMasterSeed >>= fun seed => ($ᵗ XT : ProbComp XT) >>= fun gs =>
        lazy gs N seed) := by
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun N => ?_)
        exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ (sampleMaterial >>= fun N => sampleMasterSeed >>= fun seed => sampleMaterial >>= fun material =>
        ($ᵗ XT : ProbComp XT) >>= fun gs => lazy (swapIn seed gs material) N seed) :=
        EvalDistEq.bind_right _ fun N => EvalDistEq.bind_right _ fun seed => evalDist_swap seed _
    _ =ᵈ (sampleMaterial >>= fun N => sampleMasterSeed >>= fun seed => sampleMaterial >>= fun material =>
        ($ᵗ XT : ProbComp XT) >>= fun gs => eager (swapIn seed gs material) N material seed) :=
        EvalDistEq.bind_right _ fun N => EvalDistEq.bind_right _ fun seed =>
          EvalDistEq.bind_right _ fun material => EvalDistEq.bind_right _ fun gs =>
            evalDist_sample_eager main N material seed _
    _ =ᵈ (sampleMaterial >>= fun N => ($ᵗ XT : ProbComp XT) >>= fun gs => sampleMaterial >>= fun material =>
        sampleMasterSeed >>= fun seed => eager (swapIn seed gs material) N material seed) := by
        refine EvalDistEq.bind_right _ fun N => ?_
        refine EvalDistEq.trans (EvalDistEq.bind_right _ fun seed =>
          OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun gs => ?_)
        exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ _ := OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- **Seed elimination for the crate with SHAKE256 secrets.** The two-oracle game of an adversary
making at most `q` hash calls of either hash, against a verifier making at most `V` Keccak-256
calls, reduces to the seed-free game at `keygenHashCost + q + V`. -/
theorem seedFreeReduction_crate2 (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery) (q V : ℕ)
    (hq : ∀ pk, Common.QueryCostAtMost (main pk) advHashCalls q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP (fun _ => True) V) :
    SeedFreeReduction (Pr{let r ← romExperiment xofCut Crate2.scheme main}[r.1 = true])
      (Prefix.keygenHashCost + q + V) := by
  intro B hB
  rw [prob_romExperiment, (evalDist_romGame_samples main).prEvent_eq]
  refine probEvent_bind_le_of _ _ _ _ fun gs => probEvent_bind_le_of _ _ _ _ fun N => ?_
  exact seedFree_of_samples (absorb X72 seedDummy gs main) _ B (hB _)
    (fun material seed answers table rnd => simulateQ (fixedRom (extend (preparedCacheN material N seed answers)
      (plant (prf material) (SeedModel.parameter material) table rnd))) (gameNew (swapIn seed gs material) main seed))
    (fun b => b = true)
    fun material seed answers table rnd => sample_le gs (swapIn seed gs material) material N seed answers table rnd
      main q V hq hV (swapIn_agreement seed gs material) (swapIn_other seed gs material)

end FORS.Security.TwoOracle
