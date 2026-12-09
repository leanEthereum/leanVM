module

public import XmssSecurity.Proof.MasterSeed
import Common.PermutationExposure
import Common.SufCmaRpm
import Common.UniformBytes

/-!
# Cost of programming the master-key derivation

The game sees the first 256 bits of the programmed permutation output as the scheme seed.
Conditional on those bits the remaining 1344 bits are uniform. Every edge of the comparison
run, including an edge learned through an inverse query, has one input and one output.
-/

public section
namespace LeanXmss.MasterSeed
open HashSig HashSig.OverPermutation LeanVM.Semantics
open Rpm Rpm.PermutationCompletion Rpm.PermutationProgramming

private abbrev Tail := Common.KRest × Common.KCap

private def splitState : KeccakState ≃ HashOutput × Tail :=
  LeanVM.RpmVcv.stateEquiv.trans ((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr Common.SufCma.digestBytesEquivBitVec (Equiv.refl _)))

private theorem split_fst (y : KeccakState) : (splitState y).1 = stateOutput y :=
  (stateOutput_eq y).symm

private theorem mean_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → Rat) :
    mean f = mean (fun a ↦ mean (fun b ↦ f (a,b))) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_div,
    div_div, mul_comm]

private theorem mean_split (f : KeccakState → Rat) :
    mean f = mean (fun s ↦ mean (fun t ↦ f (splitState.symm (s,t)))) :=
  ((mean_equiv splitState.symm f).symm).trans (mean_prod _)

private theorem masterState_injective : Function.Injective masterState := by
  rintro ⟨xs⟩ ⟨ys⟩ h
  have eq := blockState_injective (data := seedTag ++ xs.toList) (data' := seedTag ++ ys.toList)
    (by simp [seedTag]) (by simp [seedTag]) h
  exact congrArg SecretKey.mk (Vector.toList_inj.mp (List.append_cancel_left eq))

private theorem master_guess (u : KeccakState) :
    expect sampleSecretKey (fun sk ↦ if u = masterState sk then 1 else 0) ≤
      1 / (2 : Rat)^256 := by
  open scoped ENNReal in
  have h : ENNReal.ofReal (Pr sampleSecretKey (fun sk ↦ u = masterState sk)) ≤
      ENNReal.ofReal (((1 / (2 : Rat)^256) : Rat) : ℝ) := by
    rw [← prEvent_toProbComp, sampleSecretKey, Coins.toProbComp_map, prEvent_map,
      (SufCma.uniformBytes_evalDistEq 32).prEvent_eq, ofReal_ratCast_div_two_pow]
    have hh := probEvent_uniformBytes_le 32 (fun v ↦ u = masterState ⟨v⟩)
      (fun _ _ h₁ h₂ ↦ congrArg SecretKey.bytes (masterState_injective (h₁.symm.trans h₂)))
    simpa only [Function.comp_apply, Rat.cast_one, ENNReal.ofReal_one, one_mul, one_div,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow] using hh
  rw [← pr_expect]
  exact_mod_cast (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private theorem mean_singleton {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    mean (fun t ↦ if t = x then (1 : Rat) else 0) = 1 / Fintype.card α := by
  simp only [mean, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem tail_card : Fintype.card Tail = 2^1344 := by
  have bytes (n : Nat) : Nat.card (Vector UInt8 n) = 2^(8*n) :=
    Nat.card_eq_fintype_card.trans (card_bytes n)
  calc
    _ = Nat.card Tail := Nat.card_eq_fintype_card.symm
    _ = Nat.card Common.KRest * Nat.card Common.KCap := Nat.card_prod _ _
    _ = 2^(8*104) * 2^(8*64) := congrArg₂ (· * ·) (bytes 104) (bytes 64)
    _ = 2^1344 := by rw [← pow_add]

private theorem output_guess (s : HashOutput) (v : KeccakState) :
    mean (fun t ↦ if v = splitState.symm (s,t) then 1 else 0) ≤ 1 / (2 : Rat)^1344 := by
  have cmp (t : Tail) : (if v = splitState.symm (s,t) then (1 : Rat) else 0) ≤
      if t = (splitState v).2 then 1 else 0 := by
    split_ifs with h ht ht
    · rfl
    · exact (ht (by rw [h, splitState.apply_symm_apply])).elim
    · decide
    · rfl
  refine (mean_mono cmp).trans ?_
  rw [mean_singleton, tail_card, Nat.cast_pow, Nat.cast_ofNat]

/-- Probability that the actual byte-level SUF-CMA game wins, compared with one independent
uniform scheme seed and an unmodified uniform permutation. Here `Q` bounds the total primitive
permutation calls of the comparison program, including honest work. -/
theorem forgery_probability_le_of_total_calls (a : Adversary) (Q : Nat)
    (budget : ∀ s, (seededGame s a).QueryCostAtMost permutationCallCost Q) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      mean (fun p : Perm ↦ mean (fun s : HashOutput ↦
        Pr ((seededGame s a).interp (withPermutation p)) (· = true))) +
      Q * (1 / (2 : Rat)^256 + 1 / (2 : Rat)^1344) := by
  apply (forgery_probability_le_seeded a).trans
  have proj (s : HashOutput) (t : Tail) : stateOutput (splitState.symm (s,t)) = s := by
    rw [← split_fst, splitState.apply_symm_apply]
  have avg (f : Perm → KeccakState → Rat) :
      mean (fun z : Perm × KeccakState ↦ f z.1 z.2) =
        mean (fun p : Perm ↦ mean (fun s ↦ mean (fun t ↦ f p (splitState.symm (s,t))))) :=
    (mean_prod _).trans (congrArg mean (funext fun p ↦ mean_split (f p)))
  rw [avg (fun p y ↦ Pr ((seededGame (stateOutput y) a).interp (withPermutation p)) (· = true))]
  simp only [proj, mean_const]
  apply add_le_add_right
  have havg (sk : SecretKey) := avg (fun p y ↦
    Pr (touches p (masterState sk) y (seededGame (stateOutput y) a)) (· = true))
  simp only [havg, proj]
  rw [expect_mean]
  refine (mean_mono fun p ↦ ?_).trans_eq (mean_const _)
  rw [expect_mean]
  refine (mean_mono fun s ↦ ?_).trans_eq (mean_const _)
  exact touches_le_of_cost sampleSecretKey p masterState (fun t ↦ splitState.symm (s,t)) _ _
    (by positivity) master_guess (output_guess s) (seededGame s a) Q (budget s)

/-- The comparison under the public game's separate direct-call and signing-request budgets. -/
theorem forgery_probability_le_of_budgets (a : Adversary) (q R : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (requests : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost R) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      mean (fun p : Perm ↦ mean (fun s : HashOutput ↦
        Pr ((seededGame s a).interp (withPermutation p)) (· = true))) +
      ((307*2^32 + (q + R*(308*2^32) + 120) : Nat) : Rat) *
        (1 / (2 : Rat)^256 + 1 / (2 : Rat)^1344) :=
  forgery_probability_le_of_total_calls a _ fun s ↦ seededGame_cost s a q R direct requests

private theorem honest_loss :
    ((307*2^32 + lifetime*(308*2^32) + 120 : Nat) : Rat) *
      (1 / (2 : Rat)^256 + 1 / (2 : Rat)^1344) < 1 / (2 : Rat)^183 := by
  have hd : 1 / (2 : Rat)^1344 ≤ 1 / 2^257 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by decide) (by decide : 257 ≤ 1344))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right hd _) (Nat.cast_nonneg _))
  rw [show (2 : Rat)^257 = 2^256 * 2 from pow_succ _ _]
  norm_num [lifetime, logLifetime]

/-- With the statement's lifetime cap, the master-seed loss from every honest call together
is below one unit of `2^-183`. The adversary still pays for each direct permutation call. -/
theorem forgery_probability_le_lifetime (a : Adversary) (q : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (requests : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost lifetime) :
    Pr (run (SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) <
      mean (fun p : Perm ↦ mean (fun s : HashOutput ↦
        Pr ((seededGame s a).interp (withPermutation p)) (· = true))) +
      (q * (1 / (2 : Rat)^256 + 1 / (2 : Rat)^1344) + 1 / 2^183) := by
  apply lt_of_le_of_lt (forgery_probability_le_of_budgets a q lifetime direct requests)
  apply add_lt_add_right
  rw [show 307*2^32 + (q + lifetime*(308*2^32) + 120) =
      q + (307*2^32 + lifetime*(308*2^32) + 120) by omega, Nat.cast_add, add_mul]
  exact add_lt_add_right honest_loss _

end LeanXmss.MasterSeed
