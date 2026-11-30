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
theorem mapErr [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Map_err.offset) MapErr.Pre MapErr.Post :=
  MapErr.spec (X86.Code.F.Map_err.placed h) hlibc.free

/-- `cpu::push_claim`: its contract at its address in the program, libc's allocator succeeding. -/
theorem cpuPushClaim [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Cpu_push_claim.offset) PushClaim.Pre PushClaim.Post :=
  PushClaim.spec (X86.Code.F.Cpu_push_claim.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hlibc.mallocOk hlibc.posixMemalignOk))
    (memcpy h)
    (Spec.at_entry (X86.Code.F.Grow_one_15.placed h) X86.Code.F.Grow_one_15.entry_at
      (GrowNN.growOne_16 h hlibc))

end

end X86.Pilot
