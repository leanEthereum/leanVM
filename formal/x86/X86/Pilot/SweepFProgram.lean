module

public import X86.Pilot.Program
public import X86.Pilot.NC15Spec

/-!
# Sweep F in the program

`combine_rows`' fold block task (`New_call_15`): its contract at its address, `from_elem`'s (nonnull) and `block`'s
discharged, libc's `malloc` and `posix_memalign` assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `fold_reduce` in `StableProver::combine_rows`: its contract at its address in the program, given
allocators that succeed. -/
theorem combineRowsTask [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.New_call_15.offset) NC15Model.Pre NC15Model.Post :=
  NC15Spec.spec (X86.Code.F.New_call_15.placed h)
    (Spec.at_entry (X86.Code.F.From_elem.placed h) X86.Code.F.From_elem.entry_at (fromElemZ h hmal hpm))
    (Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at (block h))

end

end X86.Pilot
