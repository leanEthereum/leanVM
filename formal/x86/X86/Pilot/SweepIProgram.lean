module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.WdcSpec
public import X86.Code.F.Whir_derive_config

/-!
# Sweep I in the program

`verifier::whir::derive_config` (`Whir_derive_config`) by `WdcSpec.spec`: `grow_one` (`GrowNN.growOne_24`)
discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::whir::derive_config`: its contract at its address in the program, libc's allocator succeeding. -/
theorem whirDeriveConfig [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Whir_derive_config.offset) WdcModel.Pre WdcModel.Post :=
  WdcSpec.spec (X86.Code.F.Whir_derive_config.placed h) hmal hfree
    (Spec.at_entry (X86.Code.F.Grow_one_24.placed h) X86.Code.F.Grow_one_24.entry_at
      (GrowNN.growOne_24 h hmal hpm hrl hfree))

end

end X86.Pilot
