module

public import X86.Pilot.SweepPProgram
public import X86.Pilot.GPowNoteLong
public import X86.Code.F.Note

/-!
# Sweep X in the program

`GPow::note` (`Note`) by `GPowN.spec`: `extend` (`gpowExtend`) and `get_or_insert` with a nonnull table
(`getOrInsertNz`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::hints::GPow::note`: its contract at its address in the program, libc's allocator succeeding. -/
theorem gpowNote [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Note.offset) GPowN.Pre GPowN.Post :=
  GPowN.spec (X86.Code.F.Note.placed h)
    (Spec.at_entry (X86.Code.F.Extend_2.placed h) X86.Code.F.Extend_2.entry_at (gpowExtend h hmal hpm hrl hfree))
    (Spec.at_entry (X86.Code.F.Get_or_insert.placed h) X86.Code.F.Get_or_insert.entry_at
      (getOrInsertNz h hmal hpm hfree))

end

end X86.Pilot
