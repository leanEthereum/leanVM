/-
  LeanVM.Guest.Memory.PlacedBytes

  A placed write's cells outside its value's bytes: the cells' bytes there are their prior words', zero for a
  cell not written before.
-/

module

public import LeanVM.Core.Value.KeccakLayout
import Mathlib.Tactic.IntervalCases

/-!
# The bytes past a placed value

`PastZero c j w`: cell `j` of a placed write at byte `2c` holds zero outside the value's bytes `2c` to
`2c + keccakValueBytes` of the run, a cell's bytes those of its limbs `0` and `1` (`Value.Keccak.cellBytes`).
`placed_bytes_ok`: when each cell's prior word is its own or zero with its word zero past the value, the run's
bytes before and after the value are the prior words' (`KeccakPlacedOk`'s two equations).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Core.Value.Keccak

@[expose] public section

/-- **Cell `j` of a placed write at byte `2c` is zero past the value**: its bytes outside bytes `2c` to
`2c + keccakValueBytes` of the run are zero. -/
def PastZero (c j : ℕ) (w : E) : Prop :=
  ∀ p < 16, ¬(2 * c ≤ 16 * j + p ∧ 16 * j + p < 2 * c + keccakValueBytes) → (cellBytes w)[p]? = some 0

theorem cellBytes_zero : cellBytes 0 = List.replicate 16 0 := by
  decide

/-- A cell's prior word as the placed write finds it: its own word, or zero with its word zero past
the value. -/
def PriorOk (c j : ℕ) (prior w : E) : Prop := prior = w ∨ (prior = 0 ∧ PastZero c j w)

/-- A byte of a run of `n` cells: that of its cell, none past the run. -/
theorem getElem?_cells (f : ℕ → E) (n p : ℕ) :
    ((List.range n).flatMap fun j ↦ cellBytes (f j))[p]? =
      if p / 16 < n then (cellBytes (f (p / 16)))[p % 16]? else none := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : ∀ m, ((List.range m).flatMap fun j ↦ cellBytes (f j)).length = 16 * m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [List.range_succ, List.flatMap_append, List.length_append, ihm]; simp; omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : p < 16 * n
    · rw [List.getElem?_append_left (by rw [hl]; omega), ih]
      simp [show p / 16 < n by omega, show p / 16 < n + 1 by omega]
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      by_cases h' : p < 16 * (n + 1)
      · have h1 : p / 16 = n := by omega
        have h2 : p % 16 = p - 16 * n := by omega
        simp [h1, h2]
      · rw [List.getElem?_eq_none (by rw [length_cellBytes]; omega)]
        simp [show ¬p / 16 < n + 1 by omega]

/-- A byte of a cell outside the value is the prior word's. -/
theorem byte_prior {c j : ℕ} {prior w : E} (h : PriorOk c j prior w) {p : ℕ} (hp : p < 16)
    (hout : ¬(2 * c ≤ 16 * j + p ∧ 16 * j + p < 2 * c + keccakValueBytes)) :
    (cellBytes w)[p]? = (cellBytes prior)[p]? := by
  rcases h with rfl | ⟨rfl, hz⟩
  · rfl
  · rw [hz p hp hout, cellBytes_zero, List.getElem?_replicate, ite_eq_left hp]

/-- **The bytes past a placed value are the prior words'**, each cell's prior word its own or zero with it zero
past the value. -/
theorem placed_bytes_ok {c n : ℕ} {a a' : ℕ → E} (h : ∀ j < n, PriorOk c j (a' j) (a j)) :
    ((List.range n).flatMap fun j ↦ cellBytes (a j)).take (2 * c) =
        ((List.range n).flatMap fun j ↦ cellBytes (a' j)).take (2 * c) ∧
      ((List.range n).flatMap fun j ↦ cellBytes (a j)).drop (2 * c + keccakValueBytes) =
        ((List.range n).flatMap fun j ↦ cellBytes (a' j)).drop (2 * c + keccakValueBytes) := by
  have hv : keccakValueBytes = 20 := rfl
  have key : ∀ p, (p < 2 * c ∨ 2 * c + keccakValueBytes ≤ p) →
      ((List.range n).flatMap fun j ↦ cellBytes (a j))[p]? =
        ((List.range n).flatMap fun j ↦ cellBytes (a' j))[p]? := by
    intro p hp
    rw [getElem?_cells, getElem?_cells]
    split_ifs with hq
    · exact byte_prior (h _ hq) (Nat.mod_lt _ (by omega)) (by omega)
    · rfl
  refine ⟨List.ext_getElem? fun p ↦ ?_, List.ext_getElem? fun p ↦ ?_⟩
  · rw [List.getElem?_take, List.getElem?_take]
    split_ifs with h
    · exact key p (Or.inl h)
    · rfl
  · rw [List.getElem?_drop, List.getElem?_drop]
    exact key _ (Or.inr (by omega))

end

end LeanVM.Guest.Memory
