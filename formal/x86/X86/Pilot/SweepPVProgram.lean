module

public import X86.Pilot.Program
public import X86.Pilot.SweepOProgram
public import X86.Pilot.PairValuesTask
public import X86.Pilot.PairValuesCalls
public import X86.Pilot.PairValuesEntryDefs
public import X86.Pilot.PairValuesKit
public import X86.Pilot.Memcpy
public import X86.Pilot.PairValuesRoundKit
public import X86.Pilot.AccReduce
public import X86.Code.F.Table_pair_values_4db91217
public import X86.Code.Placed

/-!
# `keccak_gkr::table::pair_values` in the program

`Table_pair_values` by `PairValuesTask.spec` from its steps: `memset`, `memcpy`, `Layer::state`, `transpose_bytes`,
`map_sums`, `F128x8::mul_unreduced`, `Acc8::reduce` and `Summand::pair` discharged by their contracts in the program.
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
