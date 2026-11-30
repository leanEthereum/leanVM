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
theorem whirDeriveConfig [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_derive_config.offset) WdcModel.Pre WdcModel.Post :=
  WdcSpec.spec (X86.Code.F.Whir_derive_config.placed h) hlibc.mallocOk hlibc.free
    (Spec.at_entry (X86.Code.F.Grow_one_23.placed h) X86.Code.F.Grow_one_23.entry_at
      (GrowNN.growOne_24 h hlibc))

end

end X86.Pilot
