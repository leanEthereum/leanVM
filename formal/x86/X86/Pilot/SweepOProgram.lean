module

public import X86.Pilot.Program
public import X86.Pilot.MapSums
public import X86.Code.F.Kernels_map_sums_ea3dd269

/-!
# Sweep O in the program

`stable_keccak_gkr::kernels::map_sums` (`Kernels_map_sums`) by `MapSums.spec`: `memset` and `transpose_bytes`
(`X86_transpose_bytes`) discharged, so the contract takes no hypothesis.
-/

namespace X86.Pilot

@[expose] public section

/-- `transpose_bytes`' contract at its label in the program. -/
theorem transposeBytesL [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post :=
  Spec.at_entry (X86.Code.F.X86_transpose_bytes_83be3869.placed h) X86.Code.F.X86_transpose_bytes_83be3869.entry_at (transposeBytes h)

/-- `kernels::map_sums` (`stable_keccak_gkr`): its contract at its address in the program. -/
theorem mapSums [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Kernels_map_sums_ea3dd269.offset) MapSums.Pre MapSums.Post :=
  MapSums.spec (X86.Code.F.Kernels_map_sums_ea3dd269.placed h) (memset h) (transposeBytesL h)

end

end X86.Pilot
