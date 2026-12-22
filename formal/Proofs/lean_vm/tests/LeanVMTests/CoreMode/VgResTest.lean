import LeanVM.Guest.CoreMode.CoreResG

/-!
# Tests: residuals over ghost words that are body values

`vgRes vs` takes a callee's run over body values in the own run over their ghosts only when the two are the same run
once each ghost `GB + j` is named by its value `vs[j]`. `vgRn vs` is that renaming on a whole residual. Each case the
kernel must reject sits beside the accepted one.
-/

namespace LeanVM.Guest.CoreMode.Test

open LeanVM.Guest LeanVM.Guest.Core

/-- The ghosts' values: ghost `2` is the body value `11`. -/
def vgVs : List ℕ := [5, 9, 11, 12, 13]

/-- The own run `[2]·g^j`, `j` below the exponent of ghost `2`. -/
def vgOwnRun : CRun := ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .val (GB + 2)⟩

example : vgRes vgVs (.subR ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .val 11⟩ vgOwnRun) = true := by decide +kernel

example : vgRes vgVs (.under [.arm 10 3] (.subR ⟨⟨[(5, 1), (12, 8)], 7⟩, 1, .num 0, .val 13⟩
    ⟨⟨[(GB, 1), (GB + 3, 8)], 7⟩, 1, .num 0, .val (GB + 4)⟩)) = true := by decide +kernel

-- Another value as the bound.
example : vgRes vgVs (.subR ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .val 12⟩ vgOwnRun) = false := by decide +kernel

-- Another stride.
example : vgRes vgVs (.subR ⟨⟨[(2, 1)], 0⟩, 2, .num 0, .val 11⟩ vgOwnRun) = false := by decide +kernel

-- Another first cell.
example : vgRes vgVs (.subR ⟨⟨[(2, 1)], 1⟩, 1, .num 0, .val 11⟩ vgOwnRun) = false := by decide +kernel

-- Another lower bound.
example : vgRes vgVs (.subR ⟨⟨[(2, 1)], 0⟩, 1, .num 1, .val 11⟩ vgOwnRun) = false := by decide +kernel

-- A ghost the list does not name stands for itself.
example : vgRes vgVs (.subR ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .val 11⟩ ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .val (GB + 5)⟩) =
    false := by decide +kernel

-- The renaming reaches the cell, the run and its bounds, and keeps the conditions.
example : vgRn vgVs (.under [.arm 10 0] (.sub ⟨[(2, 1)], 0⟩ vgOwnRun)) =
    .under [.arm 10 0] (.sub ⟨[(2, 1)], 0⟩ ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .val 11⟩) := by decide +kernel

example : vgRn vgVs (.lt (.mono ⟨[(GB, 1), (GB + 3, 8)], 2⟩) (.val (GB + 4))) =
    .lt (.mono ⟨[(5, 1), (12, 8)], 2⟩) (.val 13) := by decide +kernel

end LeanVM.Guest.CoreMode.Test
