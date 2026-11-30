module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepHProgram
public import X86.Pilot.TryMap

/-!
# Sweep V in the program

`[&[Block]; 3]::map(layout)` at its address, libc's allocators assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `[&[Block]; 3]::map(layout)` (`Try_map`): its contract at its address in the program, `__rust_alloc`'s and
`stack_offsets`' contracts discharged, libc's allocators succeeding. -/
theorem blocksMapLayout [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hmc : Spec (Labels.label "calloc") Alloc.CallocPre (MallocKit.NonNull Alloc.CallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Try_map.offset) TryMap.Pre TryMap.Post :=
  TryMap.spec (X86.Code.F.Try_map.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (GrowNN.rustAlloc h hmal hpm))
    (Spec.at_entry (X86.Code.F.Multilinear_stack_offsets.placed h) X86.Code.F.Multilinear_stack_offsets.entry_at
      (multilinearStackOffsets h hmc hpm))
    hfree

end

end X86.Pilot
