/-
  LeanVM.Guest.B1.KeccakGkr.VkFirst

  `verify_keccak`'s first claim record and the dot products it uses.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkHead
import LeanVM.Guest.B1.KeccakGkr.VkIn
public import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.B1.KeccakGkr.VkT
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The first claim

`vkFirstT_holds`: from the table's point `chis` at `chi`, the output word's coordinates `wp` at
`r_word` and the output words `outs`, the guest writes the record of `keccakFirstClaim`: its
instance weights `eqKernel` of the pack coordinates, its point the rest of the instance
coordinates (`chi·g^4`), its word table `eqKernel wp` (`word_tree·g^62`), its value their dot.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Dot products of loaded words -/

/-- The `k`-th of `consecOffs p q n` is `(p + k, q + k)`. -/
theorem consecOffs_getD {p q n k : ℕ} (hk : k < n) : (consecOffs p q n).getD k (0, 0) = (p + k, q + k) := by
  simp [consecOffs, List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem list_sum_eq_range : ∀ (l : List E), l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, list_sum_eq_range l, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem sumE_eqKernel (pt : List E) : sumE (eqKernel pt) = 1 := by
  rw [sumE_eq_sum, list_sum_eq_range, eqKernel_length, ← sum_eqAt pt]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [eqKernel_getD]
  simp only [Finset.mem_range.1 hw, ↓reduceIte]

theorem word_g62 : word 4611686018427387904 0 = gen ^ 62 := by
  rw [show (4611686018427387904 : ℕ) = 2 ^ 62 from rfl]; exact word_two_pow (by decide)

/-- A point's words at `p` read at `p·g^a` past the first `a`. -/
theorem readsAt_drop {p : E} {xs : List E} (h : ReadsAt rd p xs) (a : ℕ) :
    ReadsAt rd (p * gen ^ a) (xs.drop a) := by
  intro k hk
  rw [loadHolds_mul_gen_pow, List.getElem_drop]
  exact h (a + k) (by simp at hk; omega)

/-- A prefix of the words. -/
theorem readsAt_take {p : E} {xs : List E} (h : ReadsAt rd p xs) (a : ℕ) :
    ReadsAt rd p (xs.take a) := by
  intro k hk
  rw [List.getElem_take]
  exact h k (by simp at hk; omega)

/-- **The first claim's record**, and its word table at `word_tree·g^62`. -/
theorem vkFirstT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) {chis outs wp : List E}
    (hchi : τ ≤ chis.length) (hchiR : ReadsAt rd (σ (.n (val% «verify_keccak» "chi"))) chis)
    (hwp : wp.length = 6) (hwpR : ReadsAt rd (σ (.n (val% «verify_keccak» "r_word"))) wp)
    (houts : outs.length = keccakOutputWords)
    (hol : ReadsAt rd (σ (.n (val% «verify_keccak» "output_words"))) outs)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkFirstT next kret) :
    ClaimRec rd true (σ (.n (val% «verify_keccak» "claims"))) (keccakFirstClaim (chis.take τ) wp outs)
        (τ - 4) ∧
      (∀ w < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + w)
        ((eqKernel wp).getD w 0)) ∧ next := by
  rw [vkFirstT] at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨-, e1, l1, e16, epp, lpp, -, h⟩ := h
  -- the instance weights
  have hmu4 : ((chis.take τ).take 4).length = 4 := by simp; omega
  obtain ⟨hmu, h⟩ := eqtreeT_last (rs := (chis.take τ).take 4) (by omega) hmu4 (fun t ht ↦ by
    have : ((chis.take τ).take 4).getD t 0 = chis.getD t 0 := by
      simp [List.getD_eq_getElem?_getD, show t < 4 from ht, show t < τ by omega]
    rw [this, zero_add, List.getD_eq_getElem _ _ (by omega)]
    exact hchiR t (by omega)) h
  obtain ⟨hcw, h⟩ := copyWordsT_holds h
  obtain ⟨-, h⟩ := h
  -- the word table
  obtain ⟨hword, h⟩ := eqtreeT_last (rs := wp) (by omega) hwp (fun t ht ↦ by
    rw [zero_add, List.getD_eq_getElem _ _ (by omega)]
    exact hwpR t (by omega)) h
  obtain ⟨e62, elp, llp, h⟩ := h
  have hw62 : ∀ w < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + w)
      ((eqKernel wp).getD w 0) := fun w hw ↦ by simpa using hword w (by simpa [hwp] using hw)
  -- the value
  obtain ⟨hdot, h⟩ := pairsDotT_holds (P := fun k ↦ (eqKernel wp).getD k 0)
    (Q := fun k ↦ outs.getD k 0) (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      rw [consecOffs_getD hk] at hv
      exact loadHolds_unique hv (hw62 k (by omega)))
    (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      rw [consecOffs_getD hk, zero_add] at hv
      rw [List.getD_eq_getElem _ _ (by rw [houts]; exact hk)]
      exact loadHolds_unique hv (hol k (by rw [houts]; exact hk)))
    (by simp [consecOffs]) h
  obtain ⟨l0, hn⟩ := h
  simp only [consecOffs, List.length_map, List.length_range] at hdot
  refine ⟨?_, hw62, hn⟩
  have hO : keccakOutputWords = 34 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨σ (.n (val% «verify_keccak» "chi")) * gen ^ 4, ?_, ?_⟩,
    σ (.n (val% «verify_keccak» "word_tree")) * gen ^ 62, (eqKernel wp).take keccakOutputWords, ?_, ?_, ?_⟩
  · simp [keccakFirstClaim, eqKernel_length, hmu4, pack]
  · simp [keccakFirstClaim]; omega
  · suffices hv : (keccakFirstClaim (chis.take τ) wp outs).value =
        σ (.n (pairsDotV (val% «verify_keccak» "output@1~0") 34)) by rw [hv]; exact l0
    rw [hdot]
    simp only [keccakFirstClaim]
    rw [dot_eq _ _ (by simp [eqKernel_length, hwp, houts, hO])]
    simp only [List.length_take, eqKernel_length, hwp, hO, show min 34 (2 ^ 6) = 34 from rfl]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [List.getD_eq_getElem?_getD, Finset.mem_range.1 hk]
  · rw [e1, word_one] at l1
    simp only [keccakFirstClaim, sumE_eqKernel]; exact l1
  · intro i hi
    have h1 := (hcw i hi).1
    have h2 := (hcw i hi).2
    have h3 := hmu i (by simp [pack] at hi; omega)
    simp only [show 2 ^ 4 - 2 = 14 from rfl] at h3
    rw [loadHolds_unique h1 h3] at h2
    simpa [keccakFirstClaim] using h2
  · rw [epp, e16, word_16] at lpp; exact lpp
  · simpa [keccakFirstClaim] using readsAt_drop (readsAt_take hchiR τ) 4
  · rw [elp, e62, word_g62] at llp; exact llp
  · intro k hk
    simp only [List.length_take, eqKernel_length, hwp, hO] at hk
    rw [loadHolds_mul_gen_pow, List.getElem_take]
    have := hw62 k (by omega)
    rwa [List.getElem_eq_getD 0]
  · simp only [↓reduceIte, keccakFirstClaim, firstWeights]
    refine ⟨by simp [eqKernel_length, hwp, hO], List.map_congr_left fun j hj ↦ ?_⟩
    have hj' : j < 1600 := by simpa [keccakBits] using hj
    have hp : keccakPieces = 9 := rfl
    simp only [hp, hO]
    split_ifs with hjp
    · simp [List.getD_eq_getElem?_getD, show j / 64 < 34 by omega, show 25 + j / 16 < 34 by omega]
    · simp [List.getD_eq_getElem?_getD, show j / 64 < 34 by omega]

end
end LeanVM.Guest.B1.VerifySub
