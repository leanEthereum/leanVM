module

public import X86.Pilot.LayoutOfIface
public import X86.Code.Placed

/-!
# Sweep LO in the program

`cpu::layout::layout_of` (`Layout_layout_of`) at its address in the program, from the interface's four parts
(`LayoutOf.EntryOk`, `TurnOk`, `KappaOk`, `FinOk`), which are not proved yet: the theorem fixes the final shape, each
part to be discharged with its callees' program theorems (`boundaryBlocks`, `layoutColKappaSources`, `Padding.spec`,
`fromIterCoord`, `table_blocks`'s once proved, `grow_one`, `stack_offsets`, `__rust_alloc`, libc's allocator).
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
