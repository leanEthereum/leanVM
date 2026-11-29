module

public import X86.Pilot.Program
public import X86.Pilot.MsoBody

/-!
# Sweep H in the program

`verifier::multilinear::stack_offsets` at its address, libc's allocators assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::multilinear::stack_offsets`: its contract at its address in the program, given allocators that succeed,
`vec![0u64; n]`'s contract discharged. -/
theorem multilinearStackOffsets [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmc : Spec (Labels.label "calloc") Alloc.CallocPre (MallocKit.NonNull Alloc.CallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Multilinear_stack_offsets.offset) Mso.Pre Mso.Post :=
  Mso.spec (X86.Code.F.Multilinear_stack_offsets.placed h)
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_4.placed h) X86.Code.F.Vec_from_elem_global_4.entry_at
      (fromElemU64 h hmc hpm))

end

end X86.Pilot
