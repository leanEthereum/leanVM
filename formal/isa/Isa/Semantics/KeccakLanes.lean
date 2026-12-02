/-
  Isa.Semantics.KeccakLanes

  Where the thirteen cells of a `KECCAK` hold each lane, in either layout.
-/

module

public import Isa.Statement.LeanIsa
import Isa.Semantics.KeccakCells

/-!
# The lanes of the cells of a Keccak state

A Keccak state sits in thirteen cells in one of two layouts (`cellLanes`, `Isa/Statement/LeanIsa.lean`):
lane `l` is limb `laneLimbIdx odd l` of cell `laneCellIdx odd l`.

* `lane_stateOfCells`, `limb_cellsOfState`: where each lane sits;
* `laneCellIdx_lt_nine`, `nine_le_laneCellIdx`: the rate's seventeen lanes sit in the first nine cells.

The namespace is the guest's, where these were first stated: the cost compiler names its compiled
definitions after it (`Auto.LeanVM.Guest.Value.Keccak.laneCellIdx`).
-/

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics Common Common.Parameters

@[expose] public section

/-- The cell holding lane `l` in the layout `odd` (`cellLanes`). -/
def laneCellIdx (odd : Bool) (l : ℕ) : ℕ := if odd ∨ 17 ≤ l then (l + 1) / 2 else l / 2

/-- The limb of `laneCellIdx odd l` holding lane `l`. -/
def laneLimbIdx (odd : Bool) (l : ℕ) : ℕ := if odd ∨ 17 ≤ l then (l + 1) % 2 else l % 2

theorem laneCellIdx_lt (odd : Bool) {l : ℕ} (hl : l < 25) : laneCellIdx odd l < 13 := by
  unfold laneCellIdx; split <;> omega

theorem laneLimbIdx_lt (odd : Bool) (l : ℕ) : laneLimbIdx odd l < 2 := by
  unfold laneLimbIdx; split <;> omega

/-- The cell holding lane `l < 25`. -/
def laneCell (odd : Bool) (l : Fin 25) : Fin 13 := ⟨laneCellIdx odd l, laneCellIdx_lt odd l.isLt⟩

/-- The limb holding lane `l`. -/
def laneLimb (odd : Bool) (l : ℕ) : Fin 2 := ⟨laneLimbIdx odd l, laneLimbIdx_lt odd l⟩

private theorem lane_stateOfCells_nat (cells : Fin 13 → E) (odd : Bool) (l : ℕ) (hl : l < 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells ⟨laneCellIdx odd l, laneCellIdx_lt odd hl⟩).limb (laneLimb odd l)).lane := by
  cases odd <;>
  · simp only [stateOfCells, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, List.foldl,
      cellLanes]
    interval_cases l <;> simp [Keccak.lane, laneCellIdx, laneLimbIdx, laneLimb]

/-- **Where the cells hold each lane**: lane `l` of the state thirteen cells hold is limb
`laneLimb odd l` of cell `laneCell odd l`. -/
theorem lane_stateOfCells (cells : Fin 13 → E) (odd : Bool) (l : Fin 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells (laneCell odd l)).limb (laneLimb odd l)).lane :=
  lane_stateOfCells_nat cells odd l l.isLt

/-- The cells `KECCAK` writes hold lane `l` where `lane_stateOfCells` reads it. -/
theorem limb_cellsOfState (S : KeccakState) (odd : Bool) (l : Fin 25) :
    (cellsOfState S odd (laneCell odd l)).limb (laneLimb odd l) = K.ofLane (Keccak.lane S l) := by
  cases odd <;> fin_cases l <;> rfl

theorem laneCellIdx_lt_nine (odd : Bool) {l : ℕ} (hl : l < 17) : laneCellIdx odd l < 9 := by
  unfold laneCellIdx; split <;> omega

theorem nine_le_laneCellIdx (odd : Bool) {l : ℕ} (hl : 17 ≤ l) : 9 ≤ laneCellIdx odd l := by
  unfold laneCellIdx; split <;> omega

end
end LeanVM.Guest.Value.Keccak
