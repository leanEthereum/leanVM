/-
  Guest.Functions.KeccakGkr.VkFirst

  `verify_keccak`'s first claim record and the dot products it uses.
-/

module

import Guest.Functions.KeccakGkr.VkHead
import Guest.Functions.KeccakGkr.PackLoop
public import Guest.Functions.KeccakGkr.VkSpec
public import Guest.Functions.KeccakGkr.VkT
import Iop.Verifier.EqKernel
import Zkvm.Piop.Keccak.Multilinear
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters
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
`out_value` (`6`), the committed outputs' value `81`; the segment's weights `1 + r0`, `r0` at
`161`, `162`. -/
theorem vkFirstT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) {chis cs : List E} {r0 : E}
    (hchiL : τ ≤ chis.length) (hchi : ReadsAt rd (σ (.n 3)) chis)
    (hseg : LoadHolds rd (σ (.n 3)) τ r0) (hseg' : LoadHolds rd (σ (.n 57)) 0 r0)
    (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n 4)) cs)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkFirstT next kret) :
    ClaimRec rd ((1 : ℕ) = 1) (σ (.n 84))
        (keccakFirstClaim (chis.take τ) [r0] (keccakOutputWeights cs, σ (.n 6)) (σ (.n 81)))
        (τ - 3) ∧ σ (.n 161) = 1 + r0 ∧ σ (.n 162) = r0 ∧ next := by
  rw [vkFirstT] at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨-, e85, l85, e86, e87, l87, -, h⟩ := h
  -- the instance weights
  have hmu4 : ((chis.take τ).take 4).length = 4 := by simp; omega
  obtain ⟨hmu, h⟩ := eqtreeT_last (rs := (chis.take τ).take 4) (by omega) hmu4 (fun t ht ↦ by
    have : ((chis.take τ).take 4).getD t 0 = chis.getD t 0 := by
      simp [List.getD_eq_getElem?_getD, show t < 4 from ht, show t < τ by omega]
    rw [this, List.getD_eq_getElem _ _ (by omega)]
    simpa using hchi t (by omega)) h
  obtain ⟨hcw, h⟩ := copyWordsT_holds h
  obtain ⟨l4, h⟩ := h
  -- the segment
  obtain ⟨⟨l159, hsw⟩, e163, e164, l164, hn⟩ := eqfLevel0T_holds h
  rw [loadHolds_unique l159 hseg'] at hsw
  have h161 : σ (.n 161) = 1 + r0 := by have := hsw 0 (by norm_num); simpa [eqAt] using this
  have h162 : σ (.n 162) = r0 := by have := hsw 1 (by norm_num); simpa [eqAt] using this
  refine ⟨?_, h161, h162, hn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨σ (.n 87), l87, ?_⟩, σ (.n 4), cs, l4, hcs, ?_⟩
  · simp [keccakFirstClaim, eqKernel_length, hmu4, pack]
  · simp [keccakFirstClaim]; omega
  · suffices hv : (keccakFirstClaim (chis.take τ) [r0] (keccakOutputWeights cs, σ (.n 6))
        (σ (.n 81))).value = σ (.n 164) by
      rw [hv]; exact l164
    have he1 : (eqKernel [r0]).getD 1 0 = r0 := by rw [eqKernel_getD]; simp [eqAt]
    rw [e164, e163, h162]
    simp only [keccakFirstClaim, keccakSegments_eq, Nat.reduceSub, he1]
  · rw [e85, word_one] at l85
    simp only [keccakFirstClaim, sumE_eqKernel]; exact l85
  · intro i hi
    have h1 := (hcw i hi).1
    have h2 := (hcw i hi).2
    have h3 := hmu i (by simp [pack] at hi; omega)
    simp only [show 2 ^ 4 - 2 = 14 from rfl] at h3
    rw [loadHolds_unique h1 h3] at h2
    simpa [keccakFirstClaim] using h2
  · rw [e87, e86, word_16]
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
end LeanVM.Guest.Functions.VerifySub
