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

/-- `cpu::layout::layout_of`: its contract at its address in the program, given its four parts there. -/
theorem layoutOfOfParts [XHost] [AllocModel]
    (he : LayoutOf.EntryOk X86.Code.F.Layout_layout_of.offset)
    (ht : LayoutOf.TurnOk X86.Code.F.Layout_layout_of.offset)
    (hk : LayoutOf.KappaOk X86.Code.F.Layout_layout_of.offset)
    (hf : LayoutOf.FinOk X86.Code.F.Layout_layout_of.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_layout_of.offset) LayoutOf.Pre LayoutOf.Post :=
  LayoutOf.spec_of he ht hk hf

end

end X86.Pilot
