module

public import X86.Pilot.Program
public import X86.Pilot.MapErr
public import X86.Pilot.PushClaimEnd
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.Map_err
public import X86.Code.F.Cpu_push_claim

/-!
# Sweep T in the program

`Result::map_err` into `AggregateError::ProvingFailed` (`Map_err`) by `MapErr.spec`, libc's `free` assumed;
`cpu::push_claim` (`Cpu_push_claim`) by `PushClaim.spec`, `__rust_alloc`'s, `memcpy`'s and `grow_one`'s contracts
discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `Result::map_err` into `AggregateError::ProvingFailed`: its contract at its address in the program, `free`'s
assumed. -/
theorem mapErr [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Map_err.offset) MapErr.Pre MapErr.Post :=
  MapErr.spec (X86.Code.F.Map_err.placed h) hfree

/-- `cpu::push_claim`: its contract at its address in the program, libc's allocator succeeding. -/
theorem cpuPushClaim [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Cpu_push_claim.offset) PushClaim.Pre PushClaim.Post :=
  PushClaim.spec (X86.Code.F.Cpu_push_claim.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hmal hpm))
    (memcpy h)
    (Spec.at_entry (X86.Code.F.Grow_one_16.placed h) X86.Code.F.Grow_one_16.entry_at
      (GrowNN.growOne_16 h hmal hpm hrl hfree))

end

end X86.Pilot
