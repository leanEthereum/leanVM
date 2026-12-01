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
theorem whirSampleQueries [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_sample_queries_4a2092a6.offset) WsqModel.Pre WsqModel.Post :=
  Wsq.spec (X86.Code.F.Whir_sample_queries_4a2092a6.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (GrowNN.rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h))

end

end X86.Pilot
