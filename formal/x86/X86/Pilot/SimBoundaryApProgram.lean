module

public import X86.Pilot.GrowNNProgram
public import X86.Cfg.SimBoundaryApSpec

/-!
# `cpu::layout::boundary_blocks` in the program, its blocks pairwise apart
-/

namespace X86.Pilot

open X86.Sym

@[expose] public section

/-- `cpu::layout::boundary_blocks`: `boundaryBlocks` with its four blocks pairwise apart (`Boundary.PostAp`). -/
theorem layoutBoundaryBlocksAp [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layout_boundary_blocks_9b0efd2c.offset) X86.Cfg.Boundary.Pre X86.Cfg.Boundary.PostAp :=
  X86.Cfg.Boundary.specAp (X86.Code.F.Layout_boundary_blocks_9b0efd2c.placed h)
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h)) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc))

end

end X86.Pilot
