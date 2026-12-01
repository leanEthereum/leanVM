module

public import X86.Pilot.Program
public import X86.Pilot.MapErr
public import X86.Pilot.PushClaimEnd
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.Map_err_1de1bc5b
public import X86.Code.F.Cpu_push_claim_48e1f77e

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
theorem mapErr [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Map_err_1de1bc5b.offset) MapErr.Pre MapErr.Post :=
  MapErr.spec (X86.Code.F.Map_err_1de1bc5b.placed h) hlibc.free

/-- `cpu::push_claim`: its contract at its address in the program, libc's allocator succeeding. -/
theorem cpuPushClaim [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Cpu_push_claim_48e1f77e.offset) PushClaim.Pre PushClaim.Post :=
  PushClaim.spec (X86.Code.F.Cpu_push_claim_48e1f77e.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))
    (memcpy h)
    (Spec.at_entry (X86.Code.F.Grow_one_f0b66d40.placed h) X86.Code.F.Grow_one_f0b66d40.entry_at
      (GrowNN.growOne_16 h hlibc))

end

end X86.Pilot
