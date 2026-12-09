module

public import XmssSecurity.Proof.TableHashGame
import Common.PermutationProgramming

/-!
# Quantitative reduction from real forgery to the independent-table ROM experiment

At direct-query budgets below `2^143`, all primitive work contributes less than one
unit of `2^-143` to the combined sponge and fixed seed losses.
-/

public section
namespace LeanXmss.DerivationTable
open Rpm

/-- Transport any rational upper bound on the averaged ROM win probability through the
sponge and seed comparisons on the nontrivial budget range. -/
theorem forgery_probability_le_rom_estimate_precise (a : MasterSeed.Adversary) (q : Nat) (u : Rat)
    (hd : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost lifetime)
    (hq : q < 2^143) (hrom : meanHashWin a ≤ (u : ℝ)) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      u + 1/2^181 + q/2^254 := by
  let Q := 235*2^32-1 + (q + lifetime*(236*2^32) + 120)
  have prim : Q ≤ 2^144 := by
    change 235*2^32-1 + (q + 2^32*(236*2^32) + 120) ≤ 2^144
    omega
  have S : (Q : Rat)^2 / 2^509 ≤ 1/2^221 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg Q)
      (show (Q : Rat) ≤ 2^144 by exact_mod_cast prim) 2) (by positivity)).trans (by
        rw [show (2:Rat)^509 = (2^144)^2 * 2^221 by rw [← pow_mul, ← pow_add]]
        exact (by field_simp : ((2:Rat)^144)^2 / ((2^144)^2 * 2^221) = 1/2^221).le)
  have table : independentWin a ≤ u + (Q : Rat)^2/2^509 := by
    have r := (independentWin_le_meanHashWin a q lifetime hd hr).trans (add_le_add_left hrom _)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact r
  have eps (n : Nat) (h : 256 ≤ n) : 1/(2:Rat)^n ≤ 1/2^256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by decide) h)
  have seed : 1/(2:Rat)^255 + 1/2^814 + 1/2^1344 ≤ 1/2^254 := by
    refine (add_le_add (add_le_add_right (eps 814 (by decide)) _) (eps 1344 (by decide))).trans ?_
    norm_num
  have fixed : 1/(2:Rat)^221 + 1/2^182 ≤ 1/2^143 := by norm_num
  calc
    _ ≤ _ := (forgery_probability_le_independent_table_direct_cost a q hd hr).le
    _ ≤ ((u + 1/2^221) + q*(1/2^254)) + 1/2^182 := by
      exact add_le_add_left (add_le_add (table.trans (add_le_add_right S _))
        (mul_le_mul_of_nonneg_left seed (Nat.cast_nonneg q))) _
    _ ≤ _ := by
      rw [mul_one_div]
      linarith only [fixed]

/-- The sponge and fixed seed costs also fit in one full ROM unit. -/
theorem forgery_probability_le_rom_estimate (a : MasterSeed.Adversary) (q : Nat) (u : Rat)
    (hd : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost lifetime)
    (hq : q < 2^143) (hrom : meanHashWin a ≤ (u : ℝ)) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      u + 1/2^143 + q/2^254 := by
  exact (forgery_probability_le_rom_estimate_precise a q u hd hr hq hrom).trans
    (add_le_add (add_le_add le_rfl (by norm_num : (1:Rat)/2^181 ≤ 1/2^143)) le_rfl)

/-- A ROM bound with additive constant `c` gives a real-game bound with `c+1` and an explicit
direct-query seed term. Above the probability-one threshold the ROM premise is unnecessary. -/
theorem forgery_probability_le_of_meanHashWin (a : MasterSeed.Adversary) (q c : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost lifetime)
    (hrom : q < 2^143 → meanHashWin a ≤ ((q : ℝ) + c)/2^143) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + c + 1)/2^143 + q/2^254 := by
  by_cases hq : q < 2^143
  · rw [add_div ((q : Rat) + c)]
    apply forgery_probability_le_rom_estimate a q _ hd hr hq
    push_cast
    exact hrom hq
  · apply (PermutationProgramming.prob_le_one _ _).trans
    have lower : (2:Rat)^143 ≤ q := by exact_mod_cast Nat.le_of_not_gt hq
    have one : (1:Rat) ≤ ((q:Rat)+c+1)/2^143 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := Rat) c])
    exact one.trans (le_add_of_nonneg_right (by positivity))

end LeanXmss.DerivationTable
