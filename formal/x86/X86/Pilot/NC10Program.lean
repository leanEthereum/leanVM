module

public import X86.Pilot.NC10TaskProgram
public import X86.Pilot.NC10Stage2
public import X86.Pilot.NC10RowSteps
public import X86.Pilot.NC10RowDKit
public import X86.Code.Image

/-!
# `FillCtx::fill`'s pool task in the program, row by row

`New_call_10` by `fillTask`, its stage by `NC10Stage2.stageOk`, its row by `NC10Row.rowOk` over the Rust model
`rcv`: `from_elem`, `memcpy`, `F64::inv` and libc's allocator discharged, the switch tables and the row's anonymous
tables from the loaded image (`nc10Tables`).
-/

namespace X86.Pilot

open X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab X86.Pilot.NC10RowSteps

@[expose] public section

end

end X86.Pilot
