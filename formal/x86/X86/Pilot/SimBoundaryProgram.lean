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
theorem boundaryBlocks [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Layout_boundary_blocks.offset) X86.Cfg.Boundary.Pre X86.Cfg.Boundary.Post :=
  X86.Cfg.Boundary.spec (X86.Code.F.Layout_boundary_blocks.placed h)
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h)) hmal
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

end

end X86.Pilot
