/-
  Aggregation.Guest.Packed.Cursor

  A cursor over a column's lanes, a chunk of lanes at a time: what a walk of a column reads at
  each lane, shifting the column once per chunk rather than once per lane.
-/

module

public import Aggregation.Guest.Packed.Lanes

/-!
# Cursors

A walk reading lane `i` of a column `X` as `lane X w i` shifts the whole column at every lane. A
**cursor** at lane `i` (`CursorAt`) holds instead the `k` lanes from `i` (`cur`) and the column's
lanes after them (`rest`): the walk reads lane `i` as `cur % 2^w` and moves on with `cur >>> w`
(`CursorAt.next`), and when `cur` is empty takes the next `c` lanes of `rest` (`CursorAt.fill`), so that it shifts the column once per `c` lanes.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- **A cursor at lane `i` of the column `X`** (`w`-bit lanes): `cur` holds the `k` lanes from `i`,
`rest` the lanes from `i + k` on. -/
def CursorAt (w X i cur k rest : ℕ) : Prop := cur = X >>> (w * i) % 2 ^ (w * k) ∧ rest = X >>> (w * (i + k))

end

variable {w X i cur k rest : ℕ}

public theorem cursorAt_zero (w X : ℕ) : CursorAt w X 0 0 0 X := by simp [CursorAt, Nat.mod_one]

/-- **Filling** an empty cursor with the next `c` lanes (stated as a walk computes them). -/
public theorem CursorAt.fill (c : ℕ) (h : CursorAt w X i cur 0 rest) :
    CursorAt w X i (Nat.mod rest (Nat.pow 2 (Nat.mul w c))) c (Nat.shiftRight rest (Nat.mul w c)) := by
  obtain ⟨-, rfl⟩ := h
  show CursorAt w X i (X >>> (w * (i + 0)) % 2 ^ (w * c)) c (X >>> (w * (i + 0)) >>> (w * c))
  refine ⟨by rw [Nat.add_zero], ?_⟩
  rw [Nat.add_zero, ← Nat.shiftRight_add, Nat.mul_add]

/-- **Moving on**: a cursor holding a lane reads lane `i`, and moves to lane `i + 1`. -/
public theorem CursorAt.next (h : CursorAt w X i cur (k + 1) rest) :
    cur % 2 ^ w = lane X w i ∧ CursorAt w X (i + 1) (cur >>> w) k rest := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by rw [Nat.mul_succ]; omega))]; rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    rw [show w * (i + 1) + j = w * i + (w + j) by ring]
    by_cases hj : j < w * k
    · have : w + j < w * (k + 1) := by rw [Nat.mul_succ]; omega
      simp [hj, this]
    · have : ¬ w + j < w * (k + 1) := by rw [Nat.mul_succ]; omega
      simp [hj, this]
  · rw [show i + (k + 1) = i + 1 + k by omega]

end LeanVM.Guest.Packed
