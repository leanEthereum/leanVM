module

public import LeanVM.Pcs.Complete.Potential
public import LeanVM.Pcs.Complete.Experiment
public import LeanVM.Protocol.Rpm.Generic

/-!
# Completeness of leanPCS

`completeness_holds : LeanPcs.Completeness`. The statement's experiment is read in VCVio
(`Rpm.Pr_run_le_iff`) and cut into the adversary's side and the honest side
(`prEvent_experiment_le`); the adversary's coins do not help (`rpmRun_le_det`);
`detRun_le_rom` moves the experiment to the two random oracles at a cost of
`rpmError (Q + 2^40 + 2^60 + 2^77)`; there the honest side says false with probability at most
`(Q + 2^40 + 2^60 + 2^47) (1 - 2^-17)^(2^25)` (`prEvent_romExperiment_le`). Both fit
`completenessBound Q` (`errors_le`).

The honest side calls the permutation alone: the opening's hashes (SHAKE256-320 and Keccak-256
over the same permutation) are made on the adversary's side and handed over (`Hints`), so
leanVM's transfer for Keccak-256 and the duplex applies as it stands.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM.Prover (grindTries)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile.Rom
open LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-- **The errors fit the bound.** -/
theorem errors_le (Q : Nat) :
    ((Q + (2 ^ 40 + 2 ^ 60) + 2 ^ 47 : Nat) : ℝ≥0∞) *
        missProb Whir.queryGrindingBits ^ grindTries +
      rpmError (Q + (2 ^ 40 + 2 ^ 60) + 2 ^ 77) ≤
    ENNReal.ofReal (completenessBound Q : ℝ) := by
  have hb : Whir.queryGrindingBits = 17 := by decide
  have hf : grindTries = 2 ^ 17 * 4 * 64 := by decide
  have hm : missProb Whir.queryGrindingBits ^ grindTries ≤ (2 : ℝ≥0∞)⁻¹ ^ 320 :=
    hb ▸ hf ▸ missProb_pow_four_le 17 64
  have hq : ((Q + (2 ^ 40 + 2 ^ 60) + 2 ^ 47 : Nat) : ℝ≥0∞) ≤ 2 ^ 9 * (Q + 2 ^ 52) := by
    exact_mod_cast (by omega : Q + (2 ^ 40 + 2 ^ 60) + 2 ^ 47 ≤ 2 ^ 9 * (Q + 2 ^ 52))
  have h29 : (2 : ℝ≥0∞) ^ 9 * (2 : ℝ≥0∞)⁻¹ ^ 320 ≤ (2 : ℝ≥0∞)⁻¹ ^ 188 := by
    rw [show 320 = 9 + 311 from rfl, pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    exact pow_le_pow_of_le_one bot_le (ENNReal.inv_le_one.2 one_le_two) (by norm_num)
  have hs : ((Q + (2 ^ 40 + 2 ^ 60) + 2 ^ 47 : Nat) : ℝ≥0∞) *
      missProb Whir.queryGrindingBits ^ grindTries ≤ (Q + 2 ^ 52) * (2 : ℝ≥0∞)⁻¹ ^ 188 := by
    calc _ ≤ (2 ^ 9 * ((Q : ℝ≥0∞) + 2 ^ 52)) * (2 : ℝ≥0∞)⁻¹ ^ 320 := mul_le_mul' hq hm
      _ = ((Q : ℝ≥0∞) + 2 ^ 52) * (2 ^ 9 * (2 : ℝ≥0∞)⁻¹ ^ 320) := by ring
      _ ≤ _ := mul_le_mul' le_rfl h29
  have hp : ((Q + (2 ^ 40 + 2 ^ 60) + 2 ^ 77 : Nat) : ℝ≥0∞) ≤ Q + 2 ^ 82 := by
    exact_mod_cast (by omega : Q + (2 ^ 40 + 2 ^ 60) + 2 ^ 77 ≤ Q + 2 ^ 82)
  rw [completenessBound, Rpm.ofReal_bound Q 52 82 188 508, rpmError, ENNReal.div_eq_inv_mul,
    ENNReal.inv_pow, mul_comm _ (_ ^ 2)]
  refine add_le_add hs ?_
  exact mul_le_mul' (pow_le_pow_left₀ bot_le hp 2) le_rfl

/-- The completeness bound is nonnegative. -/
theorem completenessBound_nonneg (Q : Nat) : 0 ≤ completenessBound Q := by
  unfold completenessBound
  positivity

set_option exponentiation.threshold 600 in
/-- The bound is at least one from `2^254` calls on. -/
theorem one_le_completenessBound {Q : Nat} (hbig : 2 ^ 254 ≤ Q) : (1 : ℚ) ≤ completenessBound Q := by
  have hq : ((2 : ℚ) ^ 254) ≤ Q := by exact_mod_cast hbig
  unfold completenessBound
  have h2 : (1 : ℚ) ≤ ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have h4 : (2 : ℚ) ^ 508 = ((2 : ℚ) ^ 254) ^ 2 := by rw [← pow_mul]
    rw [h4]
    exact pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℚ) ≤ 2 ^ 82 by positivity]) 2
  have h3 : (0 : ℚ) ≤ ((Q : ℚ) + 2 ^ 52) / 2 ^ 188 := by positivity
  linarith

/-- **Completeness of leanPCS** in the random-permutation model. -/
theorem completeness_holds : LeanPcs.Completeness := by
  intro adversary Q hQ
  rw [Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q)]
  by_cases hbig : 2 ^ 254 ≤ Q
  · refine (prEvent_le_one _).trans ?_
    rw [ENNReal.one_le_ofReal]
    exact_mod_cast one_le_completenessBound hbig
  refine (prEvent_experiment_le hQ (by omega)).trans ?_
  let E : Ticket × Bool → Prop := fun z ↦ z.1.shape.Valid ∧ z.2 = false
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det (queryCost_ticketOf hQ) honestV E
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A honestV (fun t ↦ duplexVm_honestV t) hA
    (fun t ↦ hashBlocks_honestV t) E
  have h3 := prEvent_romExperiment_le A' hA'
  rw [romStep_eq, prEvent_map] at h2
  exact h1.trans (h2.trans ((add_le_add h3 le_rfl).trans (errors_le Q)))

end LeanPcs.Complete

end
