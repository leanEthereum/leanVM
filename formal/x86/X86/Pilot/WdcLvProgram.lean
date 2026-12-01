module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.WdcLvSpec
public import X86.Code.F.Whir_derive_config_72b21fcd

/-!
# `derive_config` with the registry kept, in the program

`verifier::whir::derive_config` (`Whir_derive_config`) by `WdcLv.specLv`: `whirDeriveConfig`'s contract with every
entry of the registry at a byte of the entry's data memory kept, which a caller holding live blocks across the call
needs. `grow_one` (`GrowNN.growOne_24`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::whir::derive_config` at its address in the program: `Post`, and every entry of the registry at a byte
of the entry's data memory as it was, libc's allocator succeeding. -/
theorem whirDeriveConfigLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_derive_config_72b21fcd.offset) WdcModel.Pre WdcLv.PostLv :=
  WdcLv.specLv (X86.Code.F.Whir_derive_config_72b21fcd.placed h) hlibc.mallocOk hlibc.free
    (Spec.at_entry (X86.Code.F.Grow_one_ae6c9d96.placed h) X86.Code.F.Grow_one_ae6c9d96.entry_at
      (GrowNN.growOne_24 h hlibc))

end

end X86.Pilot
