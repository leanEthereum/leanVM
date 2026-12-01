module

public import X86.Pilot.GrowNNProgram
public import X86.Cfg.SimBoundarySpec

/-!
# `cpu::layout::boundary_blocks` in the program
-/

namespace X86.Pilot

open X86.Sym

@[expose] public section

/-- `cpu::layout::boundary_blocks`: its contract at its address in the program, `g_pow`'s and `grow_amortized`'s
discharged, libc's allocator succeeding. -/
theorem boundaryBlocks [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layout_boundary_blocks_9b0efd2c.offset) X86.Cfg.Boundary.Pre X86.Cfg.Boundary.Post :=
  X86.Cfg.Boundary.spec (X86.Code.F.Layout_boundary_blocks_9b0efd2c.placed h)
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h)) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc))

end

end X86.Pilot
