module

public import FORS.TwoOracle.Adversary

@[expose] public section

/-!
# One sample of the two-oracle game

At one prepared sample, the deterministic game of the absorbed adversary with the table `gs'`, its
answers on the seed's inputs reprogrammed, wins within the count `q` at most as often as the
seed-free capped run of the absorbed adversary with the table `gs` wins, plus the chance that run
names `SK.seed` or `SK.prf` (`per_sample_absorb`), when `gs'` and `gs` differ only on inputs that
name the seed and every XOF query of such an input starts with a Keccak-256 query that names it.
The marked event is paid once: the program and the answer function change in one step
(`Agree.probEvent_costRunH_le₂`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TwoOracle

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel _root_.FORS.Security.Graph Assembly Stop
  HiddenCost GraphView Reduce DetValue Det AdvCount Agree

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local irreducible] encodingAttemptLimit digestAttemptLimit

noncomputable local instance sampleLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

variable {W : Type} [SampleableType W] [Fintype W] [Nonempty W]
  (xshort : HashInput → Prop) [Finite {x : HashInput // xshort x}] (dummy : HashInput → HashInput)

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
/-- The reprogrammed absorbed adversary with `gs'` agrees with the absorbed adversary with `gs`
until a marked Keccak-256 query. -/
theorem agree_reprog_absorb {marked names region : HashInput → Prop} (value : HashInput → HashOutput)
    (gs gs' : XTable xshort W) (hdummy : ∀ x, names x → marked (dummy x)) (hreg : ∀ x, region x → marked x)
    (hgs : ∀ y : XIn xshort, ¬names y.1 → gs' y = gs y)
    (main : PublicKey → OracleComp (World2 W + SigningSpec) Forgery) (pk : PublicKey) :
    AgreeUntil (AdvMarked marked) ((reprog region value (absorb xshort dummy gs' main)).main pk)
      ((absorb xshort dummy gs main).main pk) := by
  change AgreeUntil _ (simulateQ (reprogImpl region value)
    ((simulateQ (absorbAdv xshort dummy gs') (main pk)).run' (∅, ∅)))
    ((simulateQ (absorbAdv xshort dummy gs) (main pk)).run' (∅, ∅))
  rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map]
  exact (agree_absorb xshort dummy value gs gs' hdummy hreg hgs (main pk) (∅, ∅)).map Prod.fst

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
/-- **One sample.** The capped win of the deterministic game of the reprogrammed absorbed adversary
with `gs'` is at most the seed-free capped win of the absorbed adversary with `gs`, plus naming the
seed or `SK.prf` in that run. -/
theorem per_sample_absorb {names : HashInput → Prop} (value : HashInput → HashOutput)
    (gs gs' : XTable xshort W) (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) (rnd : RTable) (hshort : ∀ x, IsShort (dummy x))
    (hdummy : ∀ x, names x → SeedGuess.SeedHit (dummy x) seed)
    (hgs : ∀ y : XIn xshort, ¬names y.1 → gs' y = gs y)
    (main : PublicKey → OracleComp (World2 W + SigningSpec) Forgery) (q : ℕ) :
    Pr{let result ← (simulateQ (fixedRom (extend (preparedCache material seed answers)
          (plant (prf material) (SeedModel.parameter material) table rnd)))
          (gameAfterSeedAdv (reprog (fun x => SeedGuess.SeedHit x seed) value
            (absorb xshort dummy gs' main)) seed))}[result.1 = true ∧ result.2 ≤ q] ≤
      Pr{let x ← detRun (internalize (absorb xshort dummy gs main)) q material answers table rnd}[Win x] +
        Pr{let result ← detRun (internalize (absorb xshort dummy gs main)) q material answers table rnd}[
          Hits (Marked seed (prf material)) result.2] := by
  set A₁ := reprog (fun x => SeedGuess.SeedHit x seed) value (absorb xshort dummy gs' main)
  set table' := plant (prf material) (SeedModel.parameter material) table rnd
  set data := publicData (labelsOf material answers) (highsOf rnd)
  have hrun := (sample_costGameDet A₁ material seed answers table rnd).trans (evalDist_fixedCostSource _ _ _)
  rw [(hrun).prEvent_eq, prEvent_map]
  refine le_trans (le_of_eq ?_) (le_trans (probEvent_costRunH_le_cap (sampleFn material seed answers table')
    (sampleCoordinates material seed answers table') (costGameDet (SeedModel.parameter material) data rnd A₁)
    q (fun value => value = true)) ?_)
  · rfl
  · rw [sampleCoordinates_eq, internalize_absorb xshort dummy hshort]
    refine probEvent_costRunH_le₂ (sampleFn material seed answers table') (graphFn material answers table)
      (graphCoordinates material answers) (Marked seed (prf material))
      (sampleFn_plant_agree material seed answers table rnd)
      (agree_costGameDet A₁ (absorb xshort dummy gs main)
        (agree_reprog_absorb xshort dummy value gs gs' (fun x hx => Or.inl (hdummy x hx))
          (fun x hx => Or.inl hx) hgs main) (SeedModel.parameter material) data rnd q)
      (honestUnmarked_cap _ _ (honestUnmarked_costGameDetH _ (marked_length seed (prf material)) _ _ _ _) q)
      Win

end FORS.Security.TwoOracle
