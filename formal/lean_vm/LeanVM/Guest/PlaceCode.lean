/-
  LeanVM.Guest.PlaceCode

  A place of the back end written as one natural, and the word it names in a frame: how the
  guest's decoder reads a value of a function from the table of its places.
-/

module

public import LeanVM.Compiler.Place

/-!
# Place codes

The back end puts a value in a frame cell `c` (`Loc.cell c`) or, for a pointer into the frame, in
no cell: the word of cell `c` times `g^e` (`Loc.shifted c e`). A table of the guest's places
writes each as a 16-bit lane, `c` (below `2^15`) and `2^15 + 2^11 * e + c` (`c < 2^11`, `e < 16`)
respectively, and `0` for a value of no place (no place is cell `0`): `codeOf`, none for a place
no lane holds. `placeWith rd fp c` is the word code `c` names in the frame at `fp`, read with `rd`.
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- **The code of a place**, a 16-bit lane: `0` for no place, the cell `n` as `n`, the cell `n`
shifted by `g^e` as `2^15 + 2^11 * e + n`; none for cell `0`, a cell from `2^15` on, or a shifted
cell from `2^11` on or by `g^16` or more. -/
def codeOf : Option Compiler.Loc → Option ℕ
  | none => some 0
  | some (.cell n) => if 0 < n ∧ n < 2 ^ 15 then some n else none
  | some (.shifted n e) => if n < 2 ^ 11 ∧ e < 16 then some (2 ^ 15 + 2 ^ 11 * e + n) else none

/-- **The word place code `c` names** in the frame at `fp`: none for `0`, the cell `c` below `2^15`,
else the cell `c % 2^11` times `g^(c / 2^11 - 16)`. -/
def placeWith (rd : Reader) (fp : K) (c : ℕ) : E :=
  if c = 0 then 0
  else if c < 2 ^ 15 then (rd (fp * addressOfIndex c)).getD 0
  else (rd (fp * addressOfIndex (c % 2 ^ 11))).getD 0 * ofK (addressOfIndex (c / 2 ^ 11 - 16))

end
end LeanVM.Guest
