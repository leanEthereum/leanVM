/-
  LeanVM.Guest.CoreMode.Fam.NzDefs

  The nonzero divisors' check at the reference placement's cells (`B2C.cellJ`): a residual `nz o` at the
  cell of a parameter, a loop counter or a listed value.
-/

module

public import LeanVM.Guest.CoreMode.Fam.SelDefs
public import LeanVM.Guest.B2C.Cells

/-!
# Nonzero divisors at the reference placement's cells

`nzB nzs j o`: residual `nz o` is the cell of a parameter of function `j`, its loop counter (`ctrOf`) or listed in
`nzs`, or of a listed value a top-level atom names (`topUses`), the cells the reference placement's (`B2C.cellJ`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B2C (cellJ fsN)

@[expose] public section

/-- A loop helper's counter, its first parameter. -/
noncomputable def ctrOf (j : ℕ) : Option V := if (coreOf j).loop then (coreOf j).params.head? else none

/-- **A nonzero divisor at a parameter or a named value**: residual `nz o` is the cell, inside the
frame, of a parameter `v` of function `j`, its loop counter or listed with the function's name in
`nzs`, or of a value listed so that a top-level atom names (`topUses`). -/
noncomputable def nzB (nzs : List (FnId × V)) (j o : ℕ) : Bool :=
  decide (2 ≤ o) && decide (o < fsN j) && ((coreOf j).params.any (fun v ↦
    cellJ j v == o && (ctrOf j == some v || decide (((coreOf j).id, v) ∈ nzs))) ||
    nzs.any fun p ↦ p.1 == (coreOf j).id && cellJ j p.2 == o && topUses p.2 (coreOf j).body)

end

end LeanVM.Guest.Res
