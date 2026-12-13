/-
  Guest.Functions.KeccakGkr.VkCF

  `verify_keccak`'s first claim's record, completely.
-/

module

public import Guest.Functions.KeccakGkr.VkCA
public import Guest.Functions.KeccakGkr.EqTreeC
public import Guest.Functions.KeccakGkr.StoreFacts
import Guest.Functions.KeccakGkr.VkHead
import Guest.Functions.KeccakGkr.PackLoop
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The first claim's record, completely

`vkFirst_complete`: on a valuation satisfying the equations of the body, with the instance's first
four coordinates at `rho`, the segment `r0` at `57`, the instance's equality table at `88` and the
record at `84` holding the claim's value, `1`, the pointer `rho·g^4`, the weights' pointer and the
table's last level, the section holds and the segment's weights are `1 + r0`, `r0` (`161`, `162`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Iop
open Common.Parameters

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The first record's reads: the segment, the table's last level, the tree's coordinates. -/
def firstReads : List Atom :=
  .load (.n 159) (.n 57) 0 :: ((List.range 16).map fun i ↦ .load (.n (143 + i)) (.n 88) (14 + i)) ++
    eqtreeReads (.n 3) (.n 88) 0 89 4

theorem first_st : noneIn firstReads vkSt = true := by decide +kernel

/-- **The first claim's record, completely.** -/
theorem vkFirst_complete (hg : ∀ s ∈ vkFirstT, GoodS rd vkSt w σ s) {rs : List E}
    (hrsL : rs.length = 4) (hrs : ∀ t < 4, LoadHolds rd (σ (.n 3)) t (rs.getD t 0)) {r0 : E}
    (hseg : LoadHolds rd (σ (.n 57)) 0 r0)
    (htab : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t,
      LoadHolds rd (σ (.n 88)) (2 ^ t - 2 + i) ((eqKernel (rs.take t)).getD i 0))
    (hr0 : LoadHolds rd (σ (.n 84)) 0 (σ (.n 81) + r0 * σ (.n 6)))
    (hr1 : LoadHolds rd (σ (.n 84)) 1 1) (hr2 : LoadHolds rd (σ (.n 84)) 2 (σ (.n 3) * gen ^ 4))
    (hr3 : LoadHolds rd (σ (.n 84)) 3 (σ (.n 4)))
    (hmu : ∀ i < 16, LoadHolds rd (σ (.n 84)) (6 + i) ((eqKernel rs).getD i 0)) :
    σ (.n 161) = 1 + r0 ∧ σ (.n 162) = r0 ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkFirstT next kret := by
  have gd : ∀ a, Stmt.atom a ∈ vkFirstT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  have kR := not_mem_of_noneIn first_st
  have mE : ∀ s ∈ eqtreeT (.n 3) (.n 88) 0 89 4, s ∈ vkFirstT := fun s hs ↦ by
    unfold vkFirstT
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hs))))
  have mC : ∀ s ∈ copyWordsT (.n 88) (.n 84) 14 6 143 16, s ∈ vkFirstT := fun s hs ↦ by
    unfold vkFirstT
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hs)))
  have mF : ∀ s ∈ eqfLevel0T (.n 57) 0 159, s ∈ vkFirstT := fun s hs ↦ by
    unfold vkFirstT
    exact List.mem_append_left _ (List.mem_append_right _ hs)
  -- the record's head
  have c85 : σ (.n 85) = word 1 0 := gd (.const (.n 85) _) (by simp [vkFirstT])
  have c86 : σ (.n 86) = word 16 0 := gd (.const (.n 86) _) (by simp [vkFirstT])
  have m87 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 87) (.n 3) (.n 86)) (by simp [vkFirstT]))
  -- the segment's weights
  have l159 : σ (.n 159) = r0 :=
    load_val (gd _ (mF _ (by simp [eqfLevel0T]))) (kR _ (by simp [firstReads])) hseg
  have c160 : σ (.n 160) = word 1 0 := gd (.const (.n 160) _) (mF _ (by simp [eqfLevel0T]))
  have a161 : σ (.n 161) = σ (.n 160) + σ (.n 159) := gd (.add (.n 161) (.n 160) (.n 159)) (mF _ (by simp [eqfLevel0T]))
  have p162 : σ (.n 162) = σ (.n 159) := gd (.copy (.n 162) (.n 159)) (mF _ (by simp [eqfLevel0T]))
  have m163 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 163) (.n 162) (.n 6)) (by simp [vkFirstT]))
  have a164 : σ (.n 164) = σ (.n 81) + σ (.n 163) := gd (.add (.n 164) (.n 81) (.n 163)) (by simp [vkFirstT])
  have h161 : σ (.n 161) = 1 + r0 := by rw [a161, c160, l159, word_one]
  have h162 : σ (.n 162) = r0 := by rw [p162, l159]
  -- the table's last level, copied
  have hcp : ∀ i < 16, σ (.n (143 + i)) = (eqKernel rs).getD i 0 := fun i hi ↦ by
    have hl := htab 4 (by norm_num) le_rfl i (by norm_num; omega)
    rw [List.take_of_length_le (by omega)] at hl
    have hm : Stmt.atom (.load (.n (143 + i)) (.n 88) (14 + i)) ∈ copyWordsT (.n 88) (.n 84) 14 6 143 16 := by
      simp only [copyWordsT, List.mem_flatten, List.mem_map, List.mem_range]
      exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩
    have hr : Atom.load (.n (143 + i)) (.n 88) (14 + i) ∈ firstReads := by
      simp only [firstReads, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    exact load_val (gd _ (mC _ hm)) (kR _ hr) (by simpa using hl)
  refine ⟨h161, h162, fun {next kret} hn ↦ ?_⟩
  rw [vkFirstT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨trivial, c85, by rw [c85, word_one]; exact hr1, c86, m87,
    by rw [m87, c86, word_16]; exact hr2, trivial, ?_⟩
  refine eqtree_complete (C := C) (by norm_num) (fun s hs ↦ hg s (mE s hs))
    (fun a ha ↦ kR a (by unfold firstReads; exact List.mem_append_right _ ha)) hrsL
    (fun t ht ↦ by simpa using hrs t ht) htab ?_
  rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hl := htab 4 (by norm_num) le_rfl i (by norm_num; omega)
    rw [List.take_of_length_le (by omega)] at hl
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
    rw [hcp i hi]
    exact ⟨by simpa using hl, hmu i hi⟩
  refine ⟨hr3, ?_⟩
  simp only [eqfLevel0T, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨by rw [l159]; exact hseg, c160, a161, p162, m163, a164, ?_, hn⟩
  rw [a164, m163, h162]
  exact hr0

end
end LeanVM.Guest.Functions.VerifySub
