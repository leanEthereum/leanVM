module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.Wsq

/-!
# `verifier::whir::sample_queries` in the program
-/

namespace X86.Pilot

open X86.Sym

@[expose] public section

/-- `verifier::whir::sample_queries`: its contract at its address in the program, `__rust_alloc` (libc's allocator
succeeding) and `Sponge::sample` discharged. -/
theorem whirSampleQueries [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Whir_sample_queries.offset) WsqModel.Pre WsqModel.Post :=
  Wsq.spec (X86.Code.F.Whir_sample_queries.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (GrowNN.rustAlloc h hmal hpm))
    (Spec.at_entry (X86.Code.F.Sample_2.placed h) X86.Code.F.Sample_2.entry_at (spongeSample h))

end

end X86.Pilot
