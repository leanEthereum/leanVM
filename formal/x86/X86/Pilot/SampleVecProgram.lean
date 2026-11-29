module

public import X86.Pilot.Program
public import X86.Pilot.SampleVecSpec

/-!
# `ProverState::sample_vec` in the program

Its contract at its address, `ProverState::sample`'s and `__rust_alloc`'s (nonnull) discharged, libc's `malloc` and
`posix_memalign` assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `ProverState::sample_vec`: its contract at its address in the program, given allocators that succeed. -/
theorem sampleVec [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Sample_vec.offset) SampleVec.Pre SampleVec.Post :=
  SampleVec.spec (X86.Code.F.Sample_vec.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))
    (Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h))

end

end X86.Pilot
