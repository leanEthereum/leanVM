module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.AddTermPush

/-! # `constraints::add_term` in the program, from allocators that succeed -/

namespace X86.Pilot.GrowNN

@[expose] public section

/-- `constraints::add_term`: its contract at its address in the program, `grow_one`'s copy for 24-byte elements
discharged, libc's allocator succeeding. -/
theorem constraintsAddTerm [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Constraints_add_term.offset) AddTerm.Pre AddTerm.Post :=
  AddTerm.spec (X86.Code.F.Constraints_add_term.placed h)
    (Spec.at_entry (X86.Code.F.Grow_one_18.placed h) X86.Code.F.Grow_one_18.entry_at
      (GrowNN.growOne_18 h hmal hpm hrl hfree))

end

end X86.Pilot.GrowNN
