module

public import Common.PermutationCompletion
public import XmssSecurity.SigningFailure.Window
import XmssSecurity.SigningFailure.Permutation
import XmssSecurity.SigningFailure.Counting
import Common.Message
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutations that admit a failed signing request

A failed request exhibits one of a finite family of windows. The union over that family also
covers requests selected after seeing permutation answers.
-/

public section

open LeanVM.Semantics
open HashSig (Message)
namespace LeanXmss.SigningFailure

open HashSig

private abbrev Search := PublicParameter × Digest × LeafIndex × Message × Randomizer

private theorem card_search : Fintype.card Search = 2 ^ 752 := by
  let m : Message ≃ Vector UInt8 36 := ⟨Message.bytes, Message.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h := Nat.card_congr m
  rw [card_vector_uInt8] at h
  rw [Nat.card_eq_fintype_card] at h
  simp only [Search, Fintype.card_prod, Fintype.card_bitVec, Fintype.card_fin, lifetime,
    logLifetime, h]
  rw [show 256 = 2 ^ 8 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact congrArg (fun n : Nat ↦ 2^n) (show 144+(digestBits+(32+(8*36+digestBits))) = 752 by decide)

open Classical in
private noncomputable def missed (s : Search) : Finset (Equiv.Perm KeccakState) :=
  Finset.univ.filter (fun p ↦ ∀ y ∈ trialStates s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2, ¬IsCodewordState (p y))

open Classical in
/-- Permutations admitting at least one exhausted randomizer window. -/
noncomputable def badPermutations : Finset (Equiv.Perm KeccakState) := Finset.univ.biUnion missed

theorem mem_bad_of_failed {p : Equiv.Perm KeccakState} {sk : SecretKey} {i : LeafIndex} {m : Message}
    (h : KeyGenerationAndSigning.sign (m := Id) p sk i m = none) : p ∈ badPermutations := by
  classical
  have hw := exists_missed_states (fun x ↦ p x) sk i m h
  let pp := hw.choose
  let root := hw.choose_spec.choose
  let r := hw.choose_spec.choose_spec.choose
  have hs := hw.choose_spec.choose_spec.choose_spec
  simp only [badPermutations, missed, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨((pp,root,i,m,r) : Search), hs⟩

private theorem fraction_le {m n total good k : Nat} (hN : 0 < n) (hT : 0 < total) (hG : good ≤ n)
    (h : m * n ^ k ≤ (n - good) ^ k * total) :
    (m : Real) / total ≤ (1 - (good : Real) / n) ^ k := by
  have hc : ((m * n ^ k : Nat) : Real) ≤ (((n - good) ^ k * total : Nat) : Real) := by
    exact_mod_cast h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hG] at hc
  rw [show 1 - (good : Real) / n = (n - good) / n by field_simp, div_pow, div_le_div_iff₀
    (by exact_mod_cast hT) (by positivity)]
  exact hc

private theorem missed_fraction_le (s : Search) :
    ((missed s).card : Real) / Fintype.card (Equiv.Perm KeccakState) ≤
      (1 - (Nat.card {d : Digest // Codeword.Valid d} : Real) / 2 ^ 144) ^ randomizerAttemptLimit := by
  classical
  let l := trialStates s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  have hN : Fintype.card KeccakState = 2 ^ 1600 := by
    rw [← Nat.card_eq_fintype_card, card_keccakState]
  have hK := card_codewordState
  rw [Nat.card_eq_fintype_card (α := {y : KeccakState // IsCodewordState y})] at hK
  have h := card_missed_image_mul_pow_le IsCodewordState l (trialStates_nodup ..)
  unfold missed
  have frac := fraction_le Fintype.card_pos Fintype.card_pos (Fintype.card_subtype_le _) h
  rw [hN, hK, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at frac
  have len : l.length = randomizerAttemptLimit := length_trialStates ..
  rw [len] at frac
  have ratio (v : Real) : (v * 2 ^ 1456) / 2 ^ 1600 = v / 2 ^ 144 := by
    rw [show 1600 = 144 + 1456 by decide, pow_add, mul_div_mul_right _ _ (by positivity)]
  rw [ratio] at frac
  have he : ∀ {α : Type} (P : α → Prop) (d d' : DecidablePred P) (i j : Fintype α),
      @Finset.filter α P d (@Finset.univ _ i) = @Finset.filter α P d' (@Finset.univ _ j) := by
    intro α P d d' i j
    cases Subsingleton.elim d d'
    cases Subsingleton.elim i j
    rfl
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans frac
  exact_mod_cast (congrArg Finset.card (he _ _ _ _ _)).le

/-- The fraction of bad permutations among all permutations of the Keccak state. -/
theorem bad_fraction_le : (badPermutations.card : Rat) / Fintype.card (Equiv.Perm KeccakState) ≤
    1 / (2 : Rat) ^ 46927 := by
  classical
  have hc := Finset.card_biUnion_le (s := (Finset.univ : Finset Search)) (t := missed)
  change badPermutations.card ≤ _ at hc
  have hreal : (badPermutations.card : Real) / Fintype.card (Equiv.Perm KeccakState) ≤ (1 / 2 : Real) ^ 46927 := calc
    _ ≤ ((∑ s, (missed s).card : Nat) : Real) / _ :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = ∑ s, ((missed s).card : Real) / Fintype.card (Equiv.Perm KeccakState) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun s _ ↦ missed_fraction_le s
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_search, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := search_union_factor_le
  rw [one_div, inv_pow, ← one_div] at hreal
  apply (Rat.cast_le (K := Real)).mp
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hreal

end LeanXmss.SigningFailure
