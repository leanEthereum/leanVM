module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `SET` arm's walks

Region 0 is the frame from its return slot: `Fr - 8` to the return address's end (1752 bytes, RSP at offset 8, a
frame offset `o` at `o + 8`). `wS1`: the arm (517) to `Mem::put`'s call (back at 528), the cell's bound check's
`OutOfMemory` (734) a cut; `wS2`: from `put`'s return to `bump_access_counts`' call (back at 536), the fault (812) a
cut; `wS3`: from `bump_access_counts`' return to the row (869).
-/

namespace X86.Pilot.ExecScalarsSet

open X86 X86.Sym X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

/-- The frame with its return slot, RSP at the frame. -/
def SF : SState := init [1752] [(.rsp, .ptr 0 8)]

sym_walk wS1 := run code jumps [734] 517 SF
sym_walk wS2 := run code jumps [812] 528 SF
sym_walk wS3 := run code jumps [869] 536 SF

/-- The cell: `fp + o`. -/
def cS : Sym := .bin .add .W64 (.reg .rax) (.reg .rbp)

end

end X86.Pilot.ExecScalarsSet
