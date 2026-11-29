module

/-!
# A place code as a lane of `16` bits

The decoder packs the guest's place codes (`GuestPlaces.lean`: the cell `c` as `c`, the cell `c`
shifted by `g^e` as `c + 2^20 * (e + 1)`) four to a number (`Lanes.lean`), each code a lane of
`16` bits: `laneOfPlace` writes a code as a lane (a cell as itself, a shifted cell `c` as
`c + 2^11 * (e + 16)`, at least `2^15`), `placeOfLane` reads it back. A code is held when its
cell is below `2^13`, it shifts by at most `g^7`, its lane is below `2^16` and reads back to it
(`placeCodeOk`): the generated chunks of `Bounds/Decoder/GuestPlacesOk.lean` check every code of
the table, so `LanesCheck.lean` reads each code back off its lane.
-/

namespace LeanVM.Cost.Decoder

@[expose] public section

/-- **A place code as a lane**: a cell `c < 2^20` as itself, the cell `c` shifted by `g^e` (the
code `c + 2^20 * (e + 1)`) as `c + 2^11 * (e + 16)`. -/
def laneOfPlace (c : Nat) : Nat := if c < 2 ^ 20 then c else c % 2 ^ 20 + 2 ^ 11 * (c / 2 ^ 20 + 15)

/-- **The place code a lane holds**: a lane below `2^15` the cell itself, else the cell
`v % 2^11` shifted by `g^(v / 2^11 - 16)`. -/
def placeOfLane (v : Nat) : Nat := if v < 2 ^ 15 then v else v % 2 ^ 11 + 2 ^ 20 * (v / 2 ^ 11 - 15)

/-- A place code the decoder holds: its cell below `2^13`, its shift at most `g^7`, its lane
below `2^16` and read back to it. -/
def placeCodeOk (c : Nat) : Bool :=
  decide (c % 2 ^ 20 < 2 ^ 13) && decide (c < 9 * 2 ^ 20) && decide (laneOfPlace c < 2 ^ 16) &&
    placeOfLane (laneOfPlace c) == c

theorem placeCodeOk_iff (c : Nat) :
    placeCodeOk c = true ↔ (c % 2 ^ 20 < 2 ^ 13 ∧ c < 9 * 2 ^ 20) ∧ laneOfPlace c < 2 ^ 16 ∧
      placeOfLane (laneOfPlace c) = c := by
  simp only [placeCodeOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem placeOfLane_zero : placeOfLane 0 = 0 := rfl

end

end LeanVM.Cost.Decoder
