module

public import LeanVM.Pcs.Sound.Engine
public import LeanVM.Pcs.Sound.OodBind
public import LeanVM.Protocol.Compile.Rom.EagerIntegral

/-!
# The random-oracle engine's bound for leanPCS

`lintegral_engine_le`: at a rate exponent, for an adversary of at most `QA` queries to the two
random oracles that outputs an opening, the probability that the verifier accepts while the final
log fails (`Fail pcsRefs`) or is not good for the opening (`GoodLog`), plus `pcsEps = 2^-160` times
the expected number of entries of the final log at hash inputs of 55 bytes (`oodEntries`), is at
most `N · pcsEps + N (N + 1) / 2^319`, `N = QA + verifierCallBound`. The engine draws no answer at
an input of 55 bytes, so the share `pcsEps` of such a query is left to the out-of-domain events
(`prEvent_ood_pcsEps_le`), which only those queries pay.

It follows from the same bound with the hash programmed on the inputs of 55 bytes by any table
`O` (`lintegral_engineProg_le`), for an adversary that outputs a statement and a proof: the payoff
does not read `O`, so the bound at every `O` is the bound in the lazy experiment
(`Rom.lintegral_logExperiment_le_of_forall`).

`lintegral_engineProg_le` is the random-oracle engine's theorem with the programmed entries counted
(`romSound_logGen_lintegral`, `LeanVM.Protocol.Compile.Rom.SoundG`) at the seedings `pcsSeeds`,
the program of every shape with its certificate (`pcsAnyProgram`, `pcsAnyCert`), the stock
completion and the event `Fail pcsRefs ℓ ∨ ¬ GoodLog R x ℓ`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-- The cost of a query in the round-by-round analysis is below one. -/
theorem pcsEps_lt_one : pcsEps < 1 :=
  pow_lt_one' (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two) (by decide)

/-- The programmed entries of a log, for leanPCS's seedings, are its out-of-domain entries. -/
theorem progCount_pcsSeeds (R : ℕ) (O : Bytes → Digest320) (ℓ : Rom.Log 5) :
    progCount (pcsSeeds R O).prog ℓ = oodEntries ℓ :=
  progCount_eq_countL _ ℓ

/-- **The engine's bound for leanPCS, the hash programmed on the inputs of 55 bytes.** At a rate
exponent and for every table `O` of answers at those inputs, for an adversary of at most `QA`
queries whose output `f` reads as a statement and a proof: the probability that the verifier
accepts while the final log fails or is not good for the opening, plus `pcsEps` times the expected
number of out-of-domain entries of the final log, is at most `N · pcsEps + N (N + 1) / 2^319`,
`N = QA + verifierCallBound`. -/
theorem lintegral_engineProg_le (R : ℕ) (O : Bytes → Digest320) {α : Type}
    (A : OracleComp PcsCalls α) (f : α → PcsStatement × Proof) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) [MeasurableSpace ((α × Bool) × Rom.Log 5)]
    [DiscreteMeasurableSpace ((α × Bool) × Rom.Log 5)] :
    ∫⁻ z, (ind (z.1.2 = true ∧ (Fail pcsRefs z.2 ∨ ¬ GoodLog R (f z.1.1).1 z.2)) +
          pcsEps * (oodEntries z.2 : ℝ≥0∞))
        ∂𝒟[logExperimentProg (ofLength 55) O A fun a ↦ pcsV (PcsStatement.input R (f a))] ≤
      ((QA + verifierCallBound : ℕ) : ℝ≥0∞) * pcsEps +
        (((QA + verifierCallBound) * (QA + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 := by
  let _ : MeasurableSpace (((PcsStatement × Proof) × Bool) × Rom.Log 5) := ⊤
  have h := romSound_logGen_lintegral (pcsAnyProgram R) (pcsAnyCert R) (pcsSeeds R O)
    Completion.stock (Completion.fits_stock _) (rootOkGen_pcs R O) (rowsFit_pcsAnyProgram R)
    pcsEps pcsEps_lt_one (pcsAnyCert_bound R) O (f <$> A) QA
    ((isTotalQueryBound_map_iff _ _ _).mpr hA)
    (fun z ↦ pcsV (PcsStatement.input R z)) verifierCallBound (fun z ↦ pcsV_queries _)
    (fun z ℓ _ hp hv ↦ acceptsGen_pcs R O (x := z.1) (π := z.2) hp
      ((pcsV_look ℓ _).symm.trans hv))
    (fun z ℓ ↦ Fail pcsRefs ℓ ∨ ¬ GoodLog R z.1 ℓ)
    (fun z ℓ hf hp hv hb ↦ doomedGen_pcs R O (x := z.1) (π := z.2) hp
      ((pcsV_look ℓ _).symm.trans hv) (hb.resolve_left hf))
  simp only [progCount_pcsSeeds] at h
  rw [show failBound (pcsSeeds R O).toHashRefs _ = failBound pcsRefs _ from rfl,
    failBound_pcsRefs, logExperimentProg_map, lintegral_evalDist_map_of_discrete] at h
  exact h

/-- **The engine's bound for leanPCS.** At a rate exponent, for an adversary of at most `QA`
queries to the two random oracles whose output `f` reads as a statement and a proof: the
probability that the verifier accepts while the final log fails (`Fail pcsRefs`) or is not good
for the opening (`GoodLog`), plus `pcsEps` times the expected number of out-of-domain entries of
the final log, is at most `N · pcsEps + N (N + 1) / 2^319`, `N = QA + verifierCallBound`. -/
theorem lintegral_engine_le (R : ℕ) {α : Type} (A : OracleComp PcsCalls α)
    (f : α → PcsStatement × Proof) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    [MeasurableSpace ((α × Bool) × Rom.Log 5)]
    [DiscreteMeasurableSpace ((α × Bool) × Rom.Log 5)] :
    ∫⁻ z, (ind (z.1.2 = true ∧ (Fail pcsRefs z.2 ∨ ¬ GoodLog R (f z.1.1).1 z.2)) +
          pcsEps * (oodEntries z.2 : ℝ≥0∞))
        ∂𝒟[logExperiment A fun a ↦ pcsV (PcsStatement.input R (f a))] ≤
      ((QA + verifierCallBound : ℕ) : ℝ≥0∞) * pcsEps +
        (((QA + verifierCallBound) * (QA + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 :=
  lintegral_logExperiment_le_of_forall (ofLength 55) A _ _
    fun O ↦ lintegral_engineProg_le R O A f QA hA

end LeanPcs

end
