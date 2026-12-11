module

public import XmssSecurity.EndRpm
public import XmssSecurity.SigningRequests
public import XmssSecurity.Proof.KeygenWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Direct-query security of the packed leanXMSS scheme

The two random oracles charge guesses of the seed and the signing PRF key at their actual
query budgets. The transfer to the shared permutation charges the sponge comparison once.
-/

public section

open OracleComp OracleSpec ENNReal Common Common.SufCma Common.TwoHash
open LeanXmss LeanXmss.RandomPermutationModel

namespace XmssSecurity

private abbrev Adv := Rpm.SufCma.Adversary LeanXmss.PublicKey SigningRequest
  (Option LeanXmss.Signature) LeanXmss.Forgery

private def totalCalls (q : Nat) := Common.XmssCost.KeyGenerationAndSigning.keygenCost + (q + Common.XmssCost.KeyGenerationAndSigning.signCost * LeanXmss.lifetime) + Common.XmssCost.Verification.verifyCost

private noncomputable def boundTerms (q : Nat) : ℝ≥0∞ :=
  ((2 * q + min 173 (2*q+38) : Nat) : ℝ≥0∞) / 2 ^ 144 + ((Bridge.realGameCalls q - Bridge.keygenQueries : Nat) : ℝ≥0∞) / 2 ^ 256 + (q : ℝ≥0∞) / 2 ^ 256 + (totalCalls q : ℝ≥0∞) ^ 2 / 2 ^ 509

private theorem field_bound (q : Nat) (small : q + 103 ≤ 2 ^ 143)
    (a : PublicKeyFields → OracleComp (RandomPermutationOracles + SigningOracleSpecFields) ForgeryFields)
    (hd : ∀ pk, QueryCostAtMost (a pk) adversaryPermutationCost q)
    (hr : ∀ pk, QueryCostAtMost (a pk) signingRequestCost LeanXmss.lifetime) :
    Pr{let b ← runWithRandomPermutation (forgeryGame schemeOverPermutation a)}[b = true] ≤
      boundTerms q := by
  have cost : QueryCostAtMost (forgeryGame schemeOverPermutation a) permutationCallCost (totalCalls q) :=
    TwoHash.forgeryGame_cost _ a
      (fun seed ↦ by
        rw [overPermutation_generateKeys]
        exact isWeightBound_map _ (Common.XmssCost.KeyGenerationAndSigning.keygenFields_cost seed))
      (fun sk r ↦ by
        rw [overPermutation_sign]
        exact Common.XmssCost.KeyGenerationAndSigning.signFields_cost sk r.leafIndex r.message)
      (fun pk f ↦ by
        rw [overPermutation_verify]
        exact Common.XmssCost.Verification.verifyFields_cost pk f.message f.signature)
      hd hr
  have transfer := (forgeryGame_le_rom digestBytesEquivBitVec xofReading schemeWithHashFromSeed a _ cost).1
  change _ ≤ Pr{let r ← TwoHash.romExperiment cut keptKey.scheme (TwoHash.romAdvOf digestBytesEquivBitVec xofReading a)}[r.1 = true] + _ at transfer
  rw [keptKey.prob_romExperiment_eq cut keptKey_reruns] at transfer
  apply transfer.trans
  apply add_le_add _ le_rfl
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    Bridge.leanXmss_security_of_clean q (2*q + min 173 (2*q+38)) (by omega) (romAdvOf digestBytesEquivBitVec xofReading a)
      (fun pk ↦ isQueryBoundP_of_costAtMost _ Common.TwoHash.advHashCalls
        (by rintro ((_ | _ | _) | _) <;> rfl) (romAdvOf_advHashCalls _ _ a q pk (hd pk)))
      (fun pk ↦ isQueryBoundP_of_costAtMost _ Common.TwoHash.requestCalls
        (by rintro (_ | _) <;> rfl) (romAdvOf_requestCalls _ _ a LeanXmss.lifetime pk (hr pk)))
      (fun budget => Bridge.PackedAccounting.cleanGame_weighted_bound _ q budget small)

private theorem capped_terms (q : Nat) (small : q + 103 ≤ 2 ^ 143) (a : Adv)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost LeanXmss.lifetime) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      ((2 * q + min 173 (2*q+38) : Nat) : Rat) / 2 ^ 144 + ((Bridge.realGameCalls q - Bridge.keygenQueries : Nat) : Rat) / 2 ^ 256 + (q : Rat) / 2 ^ 256 + (totalCalls q : Rat) ^ 2 / 2 ^ 509 := by
  rw [Rpm.Pr_run_le_iff _ _ (by positivity),
    (Rpm.SufCma.run_forgeryGame_evalDistEq sufCmaScheme sufCmaSchemeVcv
      toProbComp_sampleSecretKey toOracleComp_generateKeys toOracleComp_sign toOracleComp_verify
      sufCmaScheme_winningCondition a).prEvent_eq]
  have h := forgery_probability_le_of_fields q (boundTerms q) (field_bound q small)
    (fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk))
    (fun pk ↦ by rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.adversaryPermutationCost_eq]; exact hd pk)
    (fun pk ↦ by rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.signingRequestCost_eq]; exact hr pk)
  convert h using 1
  simp (disch := positivity) only [Rpm.ofReal_ratCast_add, Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_natCast, Rpm.ofReal_ratCast_pow]
  simp only [boundTerms, div_eq_mul_inv, ENNReal.inv_pow]

private theorem bound_one {α : Type} (c : Rpm.Coins α) (event : α → Prop) : Rpm.Pr c event ≤ 1 := by
  classical
  induction c with
  | pure a => simp [Rpm.Pr_pure]; split <;> decide
  | query n k ih =>
    rw [Rpm.Pr_query, List.sum_ofFn, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _ : Fin (n + 1), (1 : Rat) := Finset.sum_le_sum fun i _ ↦ ih i
      _ = _ := by simp

/-- Classical strong unforgeability for the packed byte interface. Only the adversary's
own forward and inverse queries count towards `q`. Failed requests consume their leaf. -/
theorem packed_direct_selected_bound (q : Nat) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      ((2*q + min 173 (2*q+38) : Nat) : Rat) / 2 ^ 144 + (q : Rat) / 2 ^ 255 + 1 / 2 ^ 179 := by
  by_cases small : q + 103 ≤ 2 ^ 143
  · obtain ⟨b, bd, br, wins⟩ := LeanXmss.RequestLimit.exists_capped a q hd
    apply wins.trans ((capped_terms q small b bd br).trans ?_)
    have fixed : LeanXmss.lifetime * Bridge.realSignCalls + Bridge.realVerifyCalls ≤ 6978 * 2 ^ 64 := by decide
    have seed : Bridge.realGameCalls q - Bridge.keygenQueries ≤ q + 6978 * 2 ^ 64 := by
      simp only [Bridge.realGameCalls]; omega
    have paid := Common.XmssCost.total_le
    have full : totalCalls q ≤ 2 ^ 144 := by
      unfold totalCalls
      rw [Nat.mul_comm LeanXmss.lifetime] at paid
      omega
    have squared : ((totalCalls q : Rat) ^ 2) ≤ (2 : Rat) ^ 288 := by
      have t : (totalCalls q : Rat) ≤ 2 ^ 144 := by exact_mod_cast full
      calc
        _ ≤ ((2 : Rat) ^ 144) ^ 2 := pow_le_pow_left₀ (by positivity) t 2
        _ = _ := by rw [← pow_mul]
    have s : ((Bridge.realGameCalls q - Bridge.keygenQueries : Nat) : Rat) ≤ (q : Rat) + 6978 * 2 ^ 64 := by exact_mod_cast seed
    push_cast
    rw [show 288 = 144 + 144 by decide, pow_add] at squared
    rw [show 509 = 254 + 255 by decide, pow_add (2 : Rat)]
    linarith only [squared, s]
  · apply (bound_one ..).trans
    have h : (2 : Rat) ^ 143 ≤ (q : Rat) + 103 := by exact_mod_cast Nat.le_of_not_ge small
    rw [min_eq_left (by omega : 173 ≤ 2*q+38)]
    push_cast
    have z : 0 ≤ (q : Rat) := by positivity
    linarith

/-- The direct-query bound using all chain hashes for the recorded collision allowance. -/
theorem packed_direct_min_bound (q : Nat) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      ((2*q + min 173 (2*q+105) : Nat) : Rat) / 2 ^ 144 + (q : Rat) / 2 ^ 255 + 1 / 2 ^ 179 := by
  apply (packed_direct_selected_bound q a hd).trans
  have le : 2*q + min 173 (2*q+38) ≤ 2*q + min 173 (2*q+105) := by omega
  exact add_le_add_left (add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)) _) _

/-- A uniform verifier allowance of 173 digest units in the direct-query game. -/
theorem packed_direct_weighted_bound (q : Nat) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      (2 * (q : Rat) + 173) / 2 ^ 144 + (q : Rat) / 2 ^ 255 + 1 / 2 ^ 179 := by
  apply (packed_direct_min_bound q a hd).trans
  push_cast
  linarith only [min_le_left (173 : Rat) (2*q+105)]

/-- Direct-query security with the 103-hash verifier allowance. -/
theorem packed_direct_bound_103 (q : Nat) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + 103) / 2 ^ 143 + (q : Rat) / 2 ^ 255 + 1 / 2 ^ 175 := by
  apply (packed_direct_weighted_bound q a hd).trans
  linarith

/-- The packed direct-query estimate with a 139-unit additive allowance. -/
theorem packed_direct_bound (q : Nat) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + 139) / 2 ^ 143 + (q : Rat) / 2 ^ 255 + 1 / 2 ^ 175 := by
  exact (packed_direct_bound_103 q a hd).trans (by linarith)

/-- Classical strong unforgeability for every positive direct permutation-query
budget, with unrestricted signing and the full packed byte interface. -/
theorem packed_direct_bits_138 (q : Nat) (hq : 1 ≤ q) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤ (q : Rat) / 2 ^ 138 := by
  apply (packed_direct_selected_bound q a hd).trans
  have h : (1 : Rat) ≤ q := by exact_mod_cast hq
  push_cast
  have allowance := min_le_right (173 : Rat) (2*(q:Rat)+38)
  linarith only [h,allowance]

/-- Every positive budget of direct forward and inverse calls gives 137 bits of
classical strong unforgeability, with unrestricted signing requests. -/
theorem packed_direct_bits_137 (q : Nat) (hq : 1 ≤ q) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤ (q : Rat) / 2 ^ 137 := by
  exact (packed_direct_bits_138 q hq a hd).trans
    (div_le_div_of_nonneg_left q.cast_nonneg (by norm_num) (by norm_num))

/-- Every positive direct-query budget certifies 136 bits in direct-query counting. -/
theorem packed_direct_bits_136 (q : Nat) (hq : 1 ≤ q) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤ (q : Rat) / 2 ^ 136 := by
  exact (packed_direct_bits_137 q hq a hd).trans
    (div_le_div_of_nonneg_left q.cast_nonneg (by norm_num) (by norm_num))

/-- Every positive direct-query budget certifies 135 bits in direct-query counting. -/
theorem packed_direct_bits (q : Nat) (hq : 1 ≤ q) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤ (q : Rat) / 2 ^ 135 := by
  exact (packed_direct_bits_136 q hq a hd).trans
    (div_le_div_of_nonneg_left q.cast_nonneg (by norm_num) (by norm_num))

/-- Counting the full public-key generation budget together with direct queries gives
143 bits for every budget, with unrestricted signing requests. -/
theorem packed_setup_bound (q setup : Nat) (a : Rpm.SufCma.Adversary LeanXmss.PublicKey
    SigningRequest (Option LeanXmss.Signature) LeanXmss.Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (hk : ∀ sk, (KeyGenerationAndSigning.keygen Rpm.queryPermutation sk).QueryCostAtMost
      Rpm.permutationCallCost setup) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + setup) / 2 ^ 143 := by
  obtain ⟨b, bd, br, wins⟩ := LeanXmss.RequestLimit.exists_capped a q hd
  have fixed := KeyGenerationAndSigning.keygen_permutation_budget_ge _ setup
    (hk ⟨Vector.replicate 32 0⟩)
  have h := leanXmss_rpm_security q b bd br
  apply wins.trans (h.trans ?_)
  change ((q : Rat) + (2 ^ 32 : Nat)) / 2 ^ 143 ≤ _
  have hs : (2 : Rat) ^ 32 ≤ setup := by exact_mod_cast (show 2 ^ 32 ≤ setup by omega)
  push_cast
  linarith

/-- info: 'XmssSecurity.packed_direct_selected_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packed_direct_selected_bound

/-- info: 'XmssSecurity.packed_direct_min_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packed_direct_min_bound

/-- info: 'XmssSecurity.packed_direct_bits_136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packed_direct_bits_136

/-- info: 'XmssSecurity.packed_direct_bits_138' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packed_direct_bits_138

/-- info: 'XmssSecurity.packed_direct_bits_137' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packed_direct_bits_137

/-- info: 'XmssSecurity.packed_direct_weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packed_direct_weighted_bound

/-- info: 'XmssSecurity.packed_direct_bound_103' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packed_direct_bound_103

/-- info: 'XmssSecurity.packed_direct_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packed_direct_bound

/-- info: 'XmssSecurity.packed_direct_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packed_direct_bits

/-- info: 'XmssSecurity.packed_setup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packed_setup_bound

end XmssSecurity
end
