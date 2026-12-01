module

public import X86.Pilot.SweepLO4Program
public import X86.Pilot.SimBoundaryAp2Program
public import X86.Cfg.Rec

/-!
# Sweep LO5 in the program

`cpu::layout::layout_of` at its address in the program, `boundary_blocks`' contract discharged
(`layoutBoundaryBlocksAp'`, its result's buffer nonzero); the tables' turn (`TurnOk`) still a hypothesis.
-/

namespace X86.Pilot

@[expose] public section

/-- `boundary_blocks`' contract as `layout_of`'s entry uses it (`LayoutOf.BPost`). -/
theorem layoutBoundaryBlocksB [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layout_boundary_blocks_9b0efd2c.offset) X86.Cfg.Boundary.Pre LayoutOf.BPost :=
  (layoutBoundaryBlocksAp' h hlibc).post fun _ _ _ ⟨G, hG, ha, h28, _⟩ => ⟨G, hG, ha, h28⟩

end

end X86.Pilot
