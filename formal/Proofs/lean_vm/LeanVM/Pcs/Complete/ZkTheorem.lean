module

public import LeanVM.Pcs.Complete.Theorem
public import LeanVM.Pcs.Complete.ZkUnfold
public import LeanVM.Pcs.Complete.ZkInner
public import LeanVM.Pcs.Complete.ZkRefusal
public import LeanVM.Pcs.Zk.RefusalFit

/-!
# Completeness of leanPCS in the zero-knowledge layout

`zkCompleteness_of_refusal`: if the honest prover's refusals have probability at most `ρ Q`
(`ZkRefusalAtMost ρ`), the event of `LeanPcs.ZkCompleteness` has probability at most
`ρ Q + zkGrindBound Q`. The statement's event is a refusal or a failed proof-of-work search
(`prEvent_zkExperiment_le`); the second is bounded as in `completeness_holds`: the cut
experiment, the transfer to the two random oracles, the proof-of-work potential.

`zkCompleteness_holds : LeanPcs.ZkCompleteness`, from the bound on the refusals
(`LeanPcs.Zk.zkRefusal_le_zk`), which fits the statement's bound (`zk_bounds_le`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM.Prover (grindTries)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile.Rom
open LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The statement's event is a refusal or a failed grind -/

/-- **The event of `LeanPcs.ZkCompleteness`**: the layout admitted and the point hiding the data,
and yet no opening accepted with the data's value. -/
def ZkEvent (o : ZkCompletenessOutcome) : Prop :=
  o.valid = true ∧ o.hides = true ∧ ¬ (o.accepted = true ∧ o.claimsData = true)

/-- **The statement's experiment is bounded by the refusal experiment and the cut one**: the
layout admitted and the point hiding, and yet no opening accepted with the data's value, for an
adversary of fewer than `2^254` calls of `π` and `π⁻¹`. -/
theorem prEvent_zkExperiment_le {adversary : ZkCompletenessAdversary} {Q : ℕ}
    (h : adversary.CallsAtMost Q) (hQ : Q < 2 ^ 254) :
    Pr{let o ← Common.runWithRandomPermutation
        (Rpm.toOracleComp (zkCompletenessExperiment adversary))}[ZkEvent o] ≤
      Pr{let o ← Common.runWithRandomPermutation
            (Rpm.toOracleComp (zkRefusalExperiment adversary))}[
          o.1 = true ∧ o.2.1 = true ∧ o.2.2 = true] +
      Pr{let z ← runAdversaryThen (Rpm.toOracleComp (zkTicketOf adversary)) honestV}[
        z.1.1.shape.Valid ∧ z.1.2 = false] := by
  have hR : Pr{let z ← runAdversaryThen (Rpm.toOracleComp (zkTicketOf adversary)) honestV}[
        z.1.1.shape.Valid ∧ z.1.2 = false] =
      Pr{let a ← Common.runWithRandomPermutation (Rpm.toOracleComp adversary >>= fun choice ↦
        zkInnerC choice)}[a.1.Valid ∧ a.2 = false] := by
    rw [← zkTicket_eq]
    have e1 : (fun z : Ticket × Bool ↦ (z.1.shape, z.2)) <$>
        (Rpm.toOracleComp (zkTicketOf adversary) >>= fun t ↦
          (fun v ↦ (t, v)) <$> honestM t) =
        (Rpm.toOracleComp (zkTicketOf adversary) >>= fun t ↦
          (fun v ↦ (t.shape, v)) <$> honestM t) := by
      simp only [map_bind, Functor.map_map]
    rw [← e1, Common.runWithRandomPermutation_map, prEvent_map]
    rw [← runAdversaryThen_fst, prEvent_map]
  rw [hR, toOracleComp_zkExperiment, toOracleComp_zkRefusal]
  unfold Common.runWithRandomPermutation
  refine lazy_bind_le_add _ _ _ _ _ _ _ [] fun r hr ↦ ?_
  obtain ⟨rest, hnext, hlen, -⟩ := lazy_within _ Q h [] (by simp; omega) r hr
  rw [pr_lazy_map, pr_lazy_map]
  by_cases hV : ZkValid r.1.n r.1.logInvRate
  · simp only [ZkEvent, hV, decide_true, true_and]
    exact zk_inner_le r.1 hV rest hnext r.2 (by simpa using hlen) hQ
  · simp [ZkEvent, hV]

/-! ## The bounds -/

/-- **The bound on a failed grind in the zero-knowledge layout** for `Q` calls of `π` and `π⁻¹`:
`2^-320` for each call of the adversary and each of the at most `2^62` of the honest prover, and
the transfer's `(Q + 2^82)² · 2^-508`. -/
def zkGrindBound (Q : ℕ) : ℚ := ((Q : ℚ) + 2 ^ 62) / 2 ^ 320 + ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508

/-- The grinding bound is nonnegative. -/
theorem zkGrindBound_nonneg (Q : ℕ) : 0 ≤ zkGrindBound Q := by
  unfold zkGrindBound
  positivity

/-- The refusal bound is nonnegative. -/
theorem zkRefusalBound_nonneg (Q : ℕ) : 0 ≤ zkRefusalBound Q := by
  unfold zkRefusalBound
  positivity

/-- **The errors of the cut fit `zkGrindBound`.** -/
theorem zk_errors_le (Q : Nat) :
    ((Q + (zkAttempts * 2 ^ 41 + 2 ^ 60) + 2 ^ 47 : Nat) : ℝ≥0∞) *
        missProb Whir.queryGrindingBits ^ grindTries +
      rpmError (Q + (zkAttempts * 2 ^ 41 + 2 ^ 60) + 2 ^ 77) ≤
    ENNReal.ofReal (zkGrindBound Q : ℝ) := by
  have hb : Whir.queryGrindingBits = 17 := by decide
  have hf : grindTries = 2 ^ 17 * 4 * 64 := by decide
  have hz : zkAttempts = 2 := rfl
  have hm : missProb Whir.queryGrindingBits ^ grindTries ≤ (2 : ℝ≥0∞)⁻¹ ^ 320 :=
    hb ▸ hf ▸ missProb_pow_four_le 17 64
  have hq : ((Q + (zkAttempts * 2 ^ 41 + 2 ^ 60) + 2 ^ 47 : Nat) : ℝ≥0∞) ≤ Q + 2 ^ 62 := by
    exact_mod_cast (by rw [hz]; omega :
      Q + (zkAttempts * 2 ^ 41 + 2 ^ 60) + 2 ^ 47 ≤ Q + 2 ^ 62)
  have hp : ((Q + (zkAttempts * 2 ^ 41 + 2 ^ 60) + 2 ^ 77 : Nat) : ℝ≥0∞) ≤ Q + 2 ^ 82 := by
    exact_mod_cast (by rw [hz]; omega :
      Q + (zkAttempts * 2 ^ 41 + 2 ^ 60) + 2 ^ 77 ≤ Q + 2 ^ 82)
  rw [zkGrindBound, Rpm.ofReal_bound Q 62 82 320 508, rpmError, ENNReal.div_eq_inv_mul,
    ENNReal.inv_pow, mul_comm _ (_ ^ 2)]
  refine add_le_add (mul_le_mul' hq hm) ?_
  exact mul_le_mul' (pow_le_pow_left₀ bot_le hp 2) le_rfl

set_option exponentiation.threshold 600 in
/-- The transfer's term is at least one from `2^254` calls on. -/
theorem one_le_zkGrindBound {Q : Nat} (hbig : 2 ^ 254 ≤ Q) : (1 : ℚ) ≤ zkGrindBound Q := by
  have hq : ((2 : ℚ) ^ 254) ≤ Q := by exact_mod_cast hbig
  unfold zkGrindBound
  have h2 : (1 : ℚ) ≤ ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have h4 : (2 : ℚ) ^ 508 = ((2 : ℚ) ^ 254) ^ 2 := by rw [← pow_mul]
    rw [h4]
    exact pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℚ) ≤ 2 ^ 82 by positivity]) 2
  have h3 : (0 : ℚ) ≤ ((Q : ℚ) + 2 ^ 62) / 2 ^ 320 := by positivity
  linarith

set_option exponentiation.threshold 600 in
/-- **The refusals and a failed grind fit the statement's bound.** -/
theorem zk_bounds_le (Q : ℕ) : zkRefusalBound Q + zkGrindBound Q ≤ zkCompletenessBound Q := by
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg Q
  have e1 : (2 : ℚ) ^ 189 = 2 * 2 ^ 188 := pow_succ' 2 188
  have e2 : (2 : ℚ) ^ 320 = 2 ^ 132 * 2 ^ 188 := pow_add 2 132 188
  have hA : (0 : ℚ) < 2 ^ 188 := by positivity
  have h3 : ((Q : ℚ) + 2 ^ 62) / 2 ^ 132 ≤ ((Q : ℚ) + 2 ^ 62) / 2 ^ 12 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h4 : ((Q : ℚ) + 2 ^ 51) / 2 + ((Q : ℚ) + 2 ^ 62) / 2 ^ 132 ≤ (Q : ℚ) + 2 ^ 52 := by
    have h5 : ((Q : ℚ) + 2 ^ 62) / 2 ^ 12 = (Q : ℚ) / 4096 + 2 ^ 50 := by
      rw [add_div]
      norm_num
    have h6 : ((Q : ℚ) + 2 ^ 51) / 2 = (Q : ℚ) / 2 + 2 ^ 50 := by
      rw [add_div]
      norm_num
    rw [h5] at h3
    rw [h6]
    linarith
  have key : ((Q : ℚ) + 2 ^ 51) / 2 ^ 189 + ((Q : ℚ) + 2 ^ 62) / 2 ^ 320 ≤
      ((Q : ℚ) + 2 ^ 52) / 2 ^ 188 := by
    rw [e1, e2, ← div_div, ← div_div, ← add_div]
    exact div_le_div_of_nonneg_right h4 hA.le
  unfold zkRefusalBound zkGrindBound zkCompletenessBound completenessBound
  linarith

/-! ## The theorems -/

/-- **Completeness in the zero-knowledge layout, from the refusals' bound**: if the honest
prover's refusals have probability at most `ρ Q`, the event of `LeanPcs.ZkCompleteness` has
probability at most `ρ Q + zkGrindBound Q`. -/
theorem zkCompleteness_of_refusal {ρ : ℕ → ℚ} (hρ : ∀ Q, 0 ≤ ρ Q) (href : ZkRefusalAtMost ρ)
    (adversary : ZkCompletenessAdversary) (Q : ℕ) (hQ : adversary.CallsAtMost Q) :
    Rpm.Pr (Rpm.run (zkCompletenessExperiment adversary)) ZkEvent ≤ ρ Q + zkGrindBound Q := by
  rw [Rpm.Pr_run_le_iff _ _ (add_nonneg (hρ Q) (zkGrindBound_nonneg Q))]
  by_cases hbig : 2 ^ 254 ≤ Q
  · refine (prEvent_le_one _).trans ?_
    rw [ENNReal.one_le_ofReal]
    have h1 := one_le_zkGrindBound hbig
    have h2 := hρ Q
    exact_mod_cast (by linarith : (1 : ℚ) ≤ ρ Q + zkGrindBound Q)
  have href' := (Rpm.Pr_run_le_iff _ _ (hρ Q)).1 (href adversary Q hQ)
  refine (prEvent_zkExperiment_le hQ (by omega)).trans ?_
  let E : Ticket × Bool → Prop := fun z ↦ z.1.shape.Valid ∧ z.2 = false
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det (queryCost_zkTicketOf hQ) honestV E
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A honestV (fun t ↦ duplexVm_honestV t) hA
    (fun t ↦ hashBlocks_honestV t) E
  have h3 := prEvent_romExperiment_le A' hA'
  rw [romStep_eq, prEvent_map] at h2
  have hcut := h1.trans (h2.trans ((add_le_add h3 le_rfl).trans (zk_errors_le Q)))
  refine (add_le_add href' hcut).trans (le_of_eq ?_)
  rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast hρ Q)
    (by exact_mod_cast zkGrindBound_nonneg Q)]

/-- **Completeness in the zero-knowledge layout**, from a bound on the refusals that fits. -/
theorem zkCompleteness_of_refusalBound (href : ZkRefusalAtMost zkRefusalBound) :
    LeanPcs.ZkCompleteness := fun adversary Q hQ ↦
  (zkCompleteness_of_refusal zkRefusalBound_nonneg href adversary Q hQ).trans (zk_bounds_le Q)

/-- **Completeness of leanPCS in the zero-knowledge layout** in the random-permutation model. -/
theorem zkCompleteness_holds : LeanPcs.ZkCompleteness :=
  zkCompleteness_of_refusalBound LeanPcs.Zk.zkRefusal_le_zk

end LeanPcs.Complete

end
