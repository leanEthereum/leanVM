module

public import X86.Auto.RowsSpec
public import X86.Pilot.SweepOProgram

/-!
# `PackFold::rows` (`Rows_f717d37b`) in the program

Its contract (`X86.Auto.Rows.Pre`/`Post`) at its address, from `transpose_bytes`' and `map_sums`' program
theorems (`X86.Pilot.transposeBytesL`, `X86.Pilot.mapSums`).
-/

namespace X86.Pilot

open X86.Sym

@[expose] public section

section
variable [XHostV]

/-- `map_sums`' contract at its label in the program. -/
theorem rowsMapSumsL (h : Host.prog = X86.Code.prog) :
    Spec (Labels.label X86.Auto.Rows.msL) MapSums.Pre MapSums.Post :=
  Spec.at_entry (X86.Code.F.Kernels_map_sums_ea3dd269.placed h) X86.Code.F.Kernels_map_sums_ea3dd269.entry_at
    (mapSums h)

/-- **`PackFold::rows`**: its contract at its address in the program. -/
theorem packFoldRows (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Rows_f717d37b.offset) X86.Auto.Rows.Pre X86.Auto.Rows.Post :=
  X86.Auto.Rows.spec (X86.Code.F.Rows_f717d37b.placed h) (transposeBytesL h) (rowsMapSumsL h)

end

end

end X86.Pilot

