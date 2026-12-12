/-
  LeanVM.Guest.B1.KeccakGkr.VkCF

  `verify_keccak`'s first claim's record, completely.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCA
public import LeanVM.Guest.B1.KeccakGkr.EqTreeC
public import LeanVM.Guest.B1.KeccakGkr.StoreFacts
import LeanVM.Guest.B1.KeccakGkr.VkHead
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The first claim's record, completely

`vkFirst_complete`: on a valuation satisfying the equations of the body, with the instance's first
four coordinates at `rho`, the segment `r0` at `57`, the instance's equality table at `88` and the
record at `84` holding the claim's value, `1`, the pointer `rho·g^4`, the weights' pointer and the
table's last level, the section holds and the segment's weights are `1 + r0`, `r0` (`161`, `162`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The first record's reads: the segment, the table's last level, the tree's coordinates. -/
def firstReads : List Atom :=
  .load (.n 167) (.n 56) 0 :: ((List.range 16).map fun i ↦ .load (.n (151 + i)) (.n 96) (14 + i)) ++
    eqtreeReads (.n 3) (.n 96) 0 97 4

theorem first_st : noneIn firstReads vkSt = true := by decide +kernel

/-- **The first claim's record, completely.** -/
theorem vkFirst_complete (hg : ∀ s ∈ vkFirstT, GoodS rd vkSt w σ s) {rs : List E}
    (hrsL : rs.length = 4) (hrs : ∀ t < 4, LoadHolds rd (σ (.n 3)) t (rs.getD t 0)) {r0 : E}
    (hseg : LoadHolds rd (σ (.n 56)) 0 r0)
    (htab : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t,
      LoadHolds rd (σ (.n 96)) (2 ^ t - 2 + i) ((eqKernel (rs.take t)).getD i 0))
    (hr0 : LoadHolds rd (σ (.n 92)) 0 (σ (.n 83) + r0 * σ (.n 6)))
    (hr1 : LoadHolds rd (σ (.n 92)) 1 1) (hr2 : LoadHolds rd (σ (.n 92)) 2 (σ (.n 3) * gen ^ 4))
    (hr3 : LoadHolds rd (σ (.n 92)) 3 (σ (.n 4)))
    (hmu : ∀ i < 16, LoadHolds rd (σ (.n 92)) (6 + i) ((eqKernel rs).getD i 0)) :
    σ (.n 169) = 1 + r0 ∧ σ (.n 170) = r0 ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkFirstT next kret := by
  have gd : ∀ a, Stmt.atom a ∈ vkFirstT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  have kR := not_mem_of_noneIn first_st
  have mE : ∀ s ∈ eqtreeT (.n 3) (.n 96) 0 97 4, s ∈ vkFirstT := fun s hs ↦ by
    unfold vkFirstT
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hs))))
  have mC : ∀ s ∈ copyWordsT (.n 96) (.n 92) 14 6 151 16, s ∈ vkFirstT := fun s hs ↦ by
    unfold vkFirstT
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hs)))
  have mF : ∀ s ∈ eqfLevel0T (.n 56) 0 167, s ∈ vkFirstT := fun s hs ↦ by
    unfold vkFirstT
    exact List.mem_append_left _ (List.mem_append_right _ hs)
  -- the record's head
  have c93 : σ (.n 93) = word 1 0 := gd (.const (.n 93) _) (by simp [vkFirstT])
  have c94 : σ (.n 94) = word 16 0 := gd (.const (.n 94) _) (by simp [vkFirstT])
  have m95 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 95) (.n 3) (.n 94)) (by simp [vkFirstT]))
  -- the segment's weights
  have l167 : σ (.n 167) = r0 :=
    load_val (gd _ (mF _ (by simp [eqfLevel0T]))) (kR _ (by simp [firstReads])) hseg
  have c168 : σ (.n 168) = word 1 0 := gd (.const (.n 168) _) (mF _ (by simp [eqfLevel0T]))
  have a169 : σ (.n 169) = σ (.n 168) + σ (.n 167) := gd (.add (.n 169) (.n 168) (.n 167)) (mF _ (by simp [eqfLevel0T]))
  have p170 : σ (.n 170) = σ (.n 167) := gd (.copy (.n 170) (.n 167)) (mF _ (by simp [eqfLevel0T]))
  have m171 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 171) (.n 170) (.n 6)) (by simp [vkFirstT]))
  have a172 : σ (.n 172) = σ (.n 83) + σ (.n 171) := gd (.add (.n 172) (.n 83) (.n 171)) (by simp [vkFirstT])
  have h169 : σ (.n 169) = 1 + r0 := by rw [a169, c168, l167, word_one]
  have h170 : σ (.n 170) = r0 := by rw [p170, l167]
  -- the table's last level, copied
  have hcp : ∀ i < 16, σ (.n (151 + i)) = (eqKernel rs).getD i 0 := fun i hi ↦ by
    have hl := htab 4 (by norm_num) le_rfl i (by norm_num; omega)
    rw [List.take_of_length_le (by omega)] at hl
    have hm : Stmt.atom (.load (.n (151 + i)) (.n 96) (14 + i)) ∈ copyWordsT (.n 96) (.n 92) 14 6 151 16 := by
      simp only [copyWordsT, List.mem_flatten, List.mem_map, List.mem_range]
      exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩
    have hr : Atom.load (.n (151 + i)) (.n 96) (14 + i) ∈ firstReads := by
      simp only [firstReads, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    exact load_val (gd _ (mC _ hm)) (kR _ hr) (by simpa using hl)
  refine ⟨h169, h170, fun {next kret} hn ↦ ?_⟩
  rw [vkFirstT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨trivial, c93, by rw [c93, word_one]; exact hr1, c94, m95,
    by rw [m95, c94, word_16]; exact hr2, trivial, ?_⟩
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
  refine ⟨by rw [l167]; exact hseg, c168, a169, p170, m171, a172, ?_, hn⟩
  rw [a172, m171, h170]
  exact hr0

end
end LeanVM.Guest.B1.VerifySub
