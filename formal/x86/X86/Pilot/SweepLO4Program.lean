module

public import X86.Pilot.SweepLO3Program
public import X86.Pilot.LayoutOfEntOk
public import X86.Code.F.Layout_boundary_blocks

/-!
# Sweep LO4 in the program

`cpu::layout::layout_of` at its address in the program, the entry (`entryOk`) discharged by `boundary_blocks`'
contract with its result's buffer nonzero (`LayoutOf.BPost`, a hypothesis until `Boundary.PostAp` exports
`G 28 ≠ 0`); the tables' turn (`TurnOk`) still a hypothesis.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::layout::layout_of`: its contract at its address in the program, given `boundary_blocks`' contract with
`BPost` and the tables' turn there. -/
theorem layoutOfOfParts4 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hbb : Spec (Host.addrOf X86.Code.F.Layout_boundary_blocks.offset) X86.Cfg.Boundary.Pre LayoutOf.BPost)
    (ht : LayoutOf.TurnOk X86.Code.F.Layout_layout_of.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_layout_of.offset) LayoutOf.Pre LayoutOf.Post :=
  layoutOfOfParts3 h hlibc (LayoutOf.entryOk (X86.Code.F.Layout_layout_of.placed h)
    (Spec.at_entry (X86.Code.F.Layout_boundary_blocks.placed h) X86.Code.F.Layout_boundary_blocks.entry_at hbb)) ht

end

end X86.Pilot
