/-
  LeanVM.Guest.B1.KeccakGkr.VkFirst

  `verify_keccak`'s first claim record and the dot products it uses.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkHead
import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B1.KeccakGkr.VkSpec
public import LeanVM.Guest.B1.KeccakGkr.VkT
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Keccak.Multilinear
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Sums -/

theorem list_sum_eq_range : ∀ (l : List E), l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, list_sum_eq_range l, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem vk_sumE_eq_sum (l : List E) : sumE l = l.sum := by
  suffices h : ∀ a, l.foldl (· + ·) a = a + l.sum by simpa [sumE] using h 0
  induction l with
  | nil => simp
  | cons x l ih => intro a; simp [ih, add_assoc]

theorem sumE_eqKernel (pt : List E) : sumE (eqKernel pt) = 1 := by
  rw [vk_sumE_eq_sum, list_sum_eq_range, eqKernel_length, ← sum_eqAt pt]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [eqKernel_getD]
  simp only [Finset.mem_range.1 hw, ↓reduceIte]

/-! ## Equality trees on the heap -/

/-- An `eqtree`'s last level: from the point's words `rs` at `p` (from `po`), the weights
`eqKernel rs` at `o` from `2^n - 2`. -/
theorem eqtreeT_last {p o : V} {po b n : ℕ} (hn : 1 ≤ n) {rs : List E} (hrs : rs.length = n)
    (hpt : ∀ t < n, LoadHolds rd (σ p) (po + t) (rs.getD t 0)) {next : Prop}
    {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (eqtreeT p o po b n) next kret) :
    (∀ i < 2 ^ n, LoadHolds rd (σ o) (2 ^ n - 2 + i) ((eqKernel rs).getD i 0)) ∧ next := by
  obtain ⟨hA, hnx⟩ := (holdsList_atoms (eqtreeT_atoms p o po b n) next kret).1 h
  refine ⟨fun i hi ↦ ?_, hnx⟩
  have := eqtree_sound hn hA hrs hpt n hn le_rfl i hi
  rwa [show rs.take n = rs by rw [← hrs]; exact List.take_length] at this

/-- **The first claim's record**: `keccakFirstClaim` of the instance point `chis.take τ` at
`rho`, the segment `r0` (stored at `rho·g^τ`), the output words' weights `cs` at `weights` and
`out_value` (`6`), the committed outputs' value `66`. -/
theorem vkFirstT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) {chis cs : List E} {r0 : E}
    (hchiL : τ ≤ chis.length) (hchi : ReadsAt rd (σ (.n 3)) chis)
    (hseg : LoadHolds rd (σ (.n 3)) τ r0) (hseg' : LoadHolds rd (σ (.n 59)) 0 r0)
    (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n 4)) cs)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkFirstT next kret) :
    ClaimRec rd ((1 : ℕ) = 1) (σ (.n 69))
        (keccakFirstClaim (chis.take τ) [r0] (keccakOutputWeights cs, σ (.n 6)) (σ (.n 66)))
        (τ - 3) ∧ next := by
  rw [vkFirstT] at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨-, e70, l70, e71, e72, l72, -, h⟩ := h
  -- the instance weights
  have hmu4 : ((chis.take τ).take 4).length = 4 := by simp; omega
  obtain ⟨hmu, h⟩ := eqtreeT_last (rs := (chis.take τ).take 4) (by omega) hmu4 (fun t ht ↦ by
    have : ((chis.take τ).take 4).getD t 0 = chis.getD t 0 := by
      simp [List.getD_eq_getElem?_getD, show t < 4 from ht, show t < τ by omega]
    rw [this, List.getD_eq_getElem _ _ (by omega)]
    simpa using hchi t (by omega)) h
  obtain ⟨hcw, h⟩ := copyWordsT_holds h
  obtain ⟨l4, -, h⟩ := h
  -- the segment
  obtain ⟨hsw, h⟩ := eqtreeT_last (rs := [r0]) (n := 1) le_rfl rfl (fun t ht ↦ by
    obtain rfl : t = 0 := by omega
    simpa using hseg') h
  obtain ⟨l148, e149, e150, l150, hn⟩ := h
  refine ⟨?_, hn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨σ (.n 72), l72, ?_⟩, σ (.n 4), cs, l4, hcs, ?_⟩
  · simp [keccakFirstClaim, eqKernel_length, hmu4, pack]
  · simp [keccakFirstClaim]; omega
  · suffices hv : (keccakFirstClaim (chis.take τ) [r0] (keccakOutputWeights cs, σ (.n 6))
        (σ (.n 66))).value = σ (.n 150) by
      rw [hv]; exact l150
    have s1 := hsw 1 (by norm_num)
    simp only [show 2 ^ 1 - 2 + 1 = 1 from rfl] at s1
    rw [e150, e149, loadHolds_unique l148 s1]
    simp [keccakFirstClaim, keccakSegments_eq]
  · rw [e70, word_one] at l70
    simp only [keccakFirstClaim, sumE_eqKernel]; exact l70
  · intro i hi
    have h1 := (hcw i hi).1
    have h2 := (hcw i hi).2
    have h3 := hmu i (by simp [pack] at hi; omega)
    simp only [show 2 ^ 4 - 2 = 14 from rfl] at h3
    rw [loadHolds_unique h1 h3] at h2
    simpa [keccakFirstClaim] using h2
  · rw [e72, e71, word_16]
    intro k hk
    simp only [keccakFirstClaim, List.length_append, List.length_drop, List.length_take,
      List.length_singleton, Nat.min_eq_left hchiL] at hk
    rw [loadHolds_mul_gen_pow]
    simp only [keccakFirstClaim]
    by_cases hk4 : k < τ - 4
    · rw [List.getElem_append_left (by simp; omega), List.getElem_drop, List.getElem_take]
      exact hchi (4 + k) (by omega)
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_drop, List.length_take, Nat.min_eq_left hchiL,
        show k - (τ - 4) = 0 by omega, List.getElem_singleton]
      rwa [show 4 + k = τ by omega]
  · simpa [keccakFirstClaim, firstWeights] using hcsL

end
end LeanVM.Guest.B1.VerifySub
