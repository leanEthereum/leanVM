/-
  LeanVM.Guest.Memory.PlacedBytes

  A placed write's two cells outside its value's bytes: the cells' bytes there are their prior words', zero for a
  cell not written before.
-/

module

public import LeanVM.Guest.Value.KeccakLayout
import Mathlib.Tactic.IntervalCases

/-!
# The bytes past a placed value

`PastZero c j w`: cell `j` of a placed write at byte `2c` holds zero outside the value's bytes `2c` to `2c + 17` of
the pair, a cell's bytes those of its limbs `0` and `1` (`Value.Keccak.cellBytes`). `placed_bytes_ok`: when each
cell's prior word is its own or zero with its word zero past the value, the pair's bytes before and after the value
are the prior words' (`KeccakPlacedOk`'s two equations).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **Cell `j` of a placed write at byte `2c` is zero past the value**: its bytes outside bytes `2c` to
`2c + 17` of the pair are zero. -/
def PastZero (c j : ℕ) (w : E) : Prop :=
  ∀ p < 16, ¬(2 * c ≤ 16 * j + p ∧ 16 * j + p < 2 * c + 18) → (cellBytes w)[p]? = some 0

theorem cellBytes_zero : cellBytes 0 = List.replicate 16 0 := by
  decide

/-- A cell's prior word as the placed write finds it: its own word, or zero with its word zero past
the value. -/
def PriorOk (c j : ℕ) (prior w : E) : Prop := prior = w ∨ (prior = 0 ∧ PastZero c j w)

theorem getElem?_pair {a b : E} {p : ℕ} :
    (cellBytes a ++ cellBytes b)[p]? = if p < 16 then (cellBytes a)[p]? else (cellBytes b)[p - 16]? := by
  split_ifs with h
  · rw [List.getElem?_append_left (by rw [length_cellBytes]; exact h)]
  · rw [List.getElem?_append_right (by rw [length_cellBytes]; omega), length_cellBytes]

/-- A byte of a cell outside the value is the prior word's. -/
theorem byte_prior {c j : ℕ} {prior w : E} (h : PriorOk c j prior w) {p : ℕ} (hp : p < 16)
    (hout : ¬(2 * c ≤ 16 * j + p ∧ 16 * j + p < 2 * c + 18)) : (cellBytes w)[p]? = (cellBytes prior)[p]? := by
  rcases h with rfl | ⟨rfl, hz⟩
  · rfl
  · rw [hz p hp hout, cellBytes_zero, List.getElem?_replicate, ite_eq_left hp]

/-- **The bytes past a placed value are the prior words'**, each cell's prior word its own or zero with it zero
past the value. -/
theorem placed_bytes_ok {c : ℕ} {a b a' b' : E} (h0 : PriorOk c 0 a' a) (h1 : PriorOk c 1 b' b) :
    (cellBytes a ++ cellBytes b).take (2 * c) = (cellBytes a' ++ cellBytes b').take (2 * c) ∧
      (cellBytes a ++ cellBytes b).drop (2 * c + 18) = (cellBytes a' ++ cellBytes b').drop (2 * c + 18) := by
  have key : ∀ p, (p < 2 * c ∨ 2 * c + 18 ≤ p) →
      (cellBytes a ++ cellBytes b)[p]? = (cellBytes a' ++ cellBytes b')[p]? := by
    intro p hp
    rw [getElem?_pair, getElem?_pair]
    split_ifs with h
    · exact byte_prior h0 h (by omega)
    · by_cases h32 : p - 16 < 16
      · exact byte_prior h1 h32 (by omega)
      · rw [List.getElem?_eq_none (by rw [length_cellBytes]; omega),
          List.getElem?_eq_none (by rw [length_cellBytes]; omega)]
  refine ⟨List.ext_getElem? fun p ↦ ?_, List.ext_getElem? fun p ↦ ?_⟩
  · rw [List.getElem?_take, List.getElem?_take]
    split_ifs with h
    · exact key p (Or.inl h)
    · rfl
  · rw [List.getElem?_drop, List.getElem?_drop]
    exact key _ (Or.inr (by omega))

end

end LeanVM.Guest.Memory
