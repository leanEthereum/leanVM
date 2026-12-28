/-
  LeanVM.Guest.B1.Main.Packing

  As many disjoint windows as a line has slots sit on its slots.
-/

module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Packing windows

`w` cells a window, windows at the offsets `q m`, `m < N`, pairwise at least `w` apart, inside a line of `w N`
cells: each offset is a multiple of `w` (`dvd_of_packed`). The windows before one of them, `w` cells each, fit in
the cells before it, and it and those after it in the rest; both bounds are tight only when it starts a slot.
-/

namespace LeanVM.Guest.B1.Main

@[expose] public section

/-- Windows of `w` cells at the offsets `q m`, `m ∈ s`, pairwise disjoint and inside `[a, b)`, fill at most
`b - a` cells. -/
theorem packed_card {w : ℕ} {q : ℕ → ℕ} {s : Finset ℕ} {a b : ℕ}
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i + w ≤ q j ∨ q j + w ≤ q i)
    (hin : ∀ i ∈ s, a ≤ q i ∧ q i + w ≤ b) : w * s.card ≤ b - a := by
  have hdisj : (s : Set ℕ).PairwiseDisjoint fun i => Finset.Ico (q i) (q i + w) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    rw [Finset.mem_Ico] at hx hx'
    rcases hd i hi j hj hij with h | h <;> omega
  have hsub : s.biUnion (fun i => Finset.Ico (q i) (q i + w)) ⊆ Finset.Ico a b := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_Ico] at hx ⊢
    have := hin i hi
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at this
  simpa [Nat.card_Ico, mul_comm] using this

/-- **Windows that pack a line sit on its slots**: `N` pairwise disjoint windows of `w` cells inside `w N` cells
each start at a multiple of `w`. -/
theorem dvd_of_packed {w N : ℕ} (hw : 0 < w) {q : ℕ → ℕ}
    (hd : ∀ i < N, ∀ j < N, i ≠ j → q i + w ≤ q j ∨ q j + w ≤ q i) (hin : ∀ i < N, q i + w ≤ w * N)
    {m : ℕ} (hm : m < N) : w ∣ q m := by
  let A := (Finset.range N).filter fun i => q i < q m
  let B := (Finset.range N).filter fun i => ¬q i < q m
  have hAB : A.card + B.card = N := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hA : w * A.card ≤ q m - 0 := packed_card
    (fun i hi j hj => hd i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
    fun i hi => by
      obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hi
      have := hd i (Finset.mem_range.mp hi) m hm (by rintro rfl; omega)
      omega
  have hB : w * B.card ≤ w * N - q m := packed_card
    (fun i hi j hj => hd i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
    fun i hi => by
      obtain ⟨hi, hge⟩ := Finset.mem_filter.mp hi
      exact ⟨by omega, hin i (Finset.mem_range.mp hi)⟩
  have hN : w * A.card + w * B.card = w * N := by rw [← Nat.mul_add, hAB]
  have := hin m hm
  exact ⟨A.card, by omega⟩

end
end LeanVM.Guest.B1.Main
