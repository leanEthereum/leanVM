module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.WdcRgSpec
public import X86.Code.F.Whir_derive_config_72b21fcd

/-!
# `derive_config` keeping the registry's invariant, in the program

`verifier::whir::derive_config` (`Whir_derive_config`) by `WdcRg.specRg`: `whirDeriveConfigLv`'s contract, and
`Alloc.RegInv` kept (`WdcRg.PostRg`), which a caller carrying `RegInv` or `Reg0` (`RegInv.r0`) across the call needs.
`grow_one` (`GrowNN.growOne_24`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::whir::derive_config` at its address in the program: `Post`, every entry of the registry at a byte of
the entry's data memory as it was, and `RegInv` kept, libc's allocator succeeding. -/
theorem whirDeriveConfigRg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_derive_config_72b21fcd.offset) WdcModel.Pre WdcRg.PostRg :=
  WdcRg.specRg (X86.Code.F.Whir_derive_config_72b21fcd.placed h) hlibc.mallocOk hlibc.free
    (Spec.at_entry (X86.Code.F.Grow_one_ae6c9d96.placed h) X86.Code.F.Grow_one_ae6c9d96.entry_at
      (GrowNN.growOne_24 h hlibc))

end

end X86.Pilot
