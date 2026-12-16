module

public import LeanVM.Pcs.Complete.Potential
public import LeanVM.Pcs.Complete.ExpMain
public import LeanVM.Protocol.Rpm.Generic

/-!
# Completeness of leanPCS

`completeness_holds : LeanPcs.Completeness`. The statement's experiment is read in VCVio
(`Rpm.Pr_run_le_iff`) and cut into the adversary's side and the honest side
(`prEvent_experiment_le`); the adversary's coins do not help (`rpmRun_le_det`);
`detRun_le_rom` moves the experiment to the two random oracles at a cost of
`rpmError (Q + 2^35 + 2^81)`; there the honest side rejects with probability at most
`(Q + 2^35 + 2^51)((1 - 2^-17)^(2^25) + 2^-192)` (`prEvent_romExperiment_le_pot`). Both fit
`completenessBound Q` (`errors_le`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile.Rom
open LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-- **The errors fit the bound.** -/
theorem errors_le (Q : Nat) :
    ((Q + 2 ^ 35 + 2 ^ 51 : Nat) : ℝ≥0∞) *
        (missProb Whir.queryGrindingBits ^ proverFuel + (2 : ℝ≥0∞)⁻¹ ^ 192) +
      rpmError (Q + 2 ^ 35 + 2 ^ 81) ≤
    ENNReal.ofReal (completenessBound Q : ℝ) := by
  have hb : Whir.queryGrindingBits = 17 := by decide
  have hf : proverFuel = 2 ^ 17 * 4 * 64 := by decide
  have hm : missProb Whir.queryGrindingBits ^ proverFuel ≤ (2 : ℝ≥0∞)⁻¹ ^ 192 :=
    (hb ▸ hf ▸ missProb_pow_four_le 17 64).trans
      (pow_le_pow_of_le_one bot_le (ENNReal.inv_le_one.2 one_le_two) (by norm_num))
  have hs : missProb Whir.queryGrindingBits ^ proverFuel + (2 : ℝ≥0∞)⁻¹ ^ 192 ≤
      (2 : ℝ≥0∞)⁻¹ ^ 188 := by
    refine (add_le_add_left hm _).trans ?_
    rw [← two_mul, show 192 = 191 + 1 from rfl, pow_succ', ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact pow_le_pow_of_le_one bot_le (ENNReal.inv_le_one.2 one_le_two) (by norm_num)
  have hq : ((Q + 2 ^ 35 + 2 ^ 51 : Nat) : ℝ≥0∞) ≤ Q + 2 ^ 52 := by
    exact_mod_cast (by omega : Q + 2 ^ 35 + 2 ^ 51 ≤ Q + 2 ^ 52)
  have hp : ((Q + 2 ^ 35 + 2 ^ 81 : Nat) : ℝ≥0∞) ≤ Q + 2 ^ 82 := by
    exact_mod_cast (by omega : Q + 2 ^ 35 + 2 ^ 81 ≤ Q + 2 ^ 82)
  rw [completenessBound, Rpm.ofReal_bound Q 52 82 188 508, rpmError, ENNReal.div_eq_inv_mul,
    ENNReal.inv_pow, mul_comm _ (_ ^ 2)]
  refine add_le_add (mul_le_mul' hq hs) ?_
  exact mul_le_mul' (pow_le_pow_left₀ bot_le hp 2) le_rfl

theorem completenessBound_nonneg (Q : Nat) : 0 ≤ completenessBound Q := by
  unfold completenessBound
  positivity

set_option exponentiation.threshold 600 in
/-- **Completeness of leanPCS** in the random-permutation model. -/
theorem completeness_holds : LeanPcs.Completeness := by
  intro adversary Q hQ
  rw [Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q)]
  by_cases hbig : 2 ^ 254 ≤ Q
  · refine (prEvent_le_one _).trans ?_
    rw [ENNReal.one_le_ofReal]
    have hq : ((2 : ℚ) ^ 254) ≤ Q := by exact_mod_cast hbig
    have h1 : (1 : ℚ) ≤ completenessBound Q := by
      unfold completenessBound
      have h2 : (1 : ℚ) ≤ ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have h4 : (2 : ℚ) ^ 508 = ((2 : ℚ) ^ 254) ^ 2 := by rw [← pow_mul]
        rw [h4]
        exact pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℚ) ≤ 2 ^ 82 by positivity]) 2
      have h3 : (0 : ℚ) ≤ ((Q : ℚ) + 2 ^ 52) / 2 ^ 188 := by positivity
      linarith
    exact_mod_cast h1
  refine (prEvent_experiment_le hQ (by omega)).trans ?_
  let E : Ticket × Bool → Prop := fun z ↦ z.1.shape.Valid ∧ z.2 = false
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det (queryCost_ticketOf hQ) honestV E
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A honestV (fun t ↦ duplexVm_honestV t) hA
    (fun t ↦ hashBlocks_honestV t) E
  have h3 := prEvent_romExperiment_le_pot A' hA' (fun t ↦ isTotalQueryBound_honestV t)
  rw [romStep_eq, prEvent_map] at h2
  refine h1.trans (h2.trans ((add_le_add h3 le_rfl).trans ?_))
  simpa only [Nat.add_assoc] using errors_le Q

end LeanPcs.Complete

end
