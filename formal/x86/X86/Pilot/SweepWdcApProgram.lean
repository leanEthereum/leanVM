module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.WdcApSpec
public import X86.Code.F.Whir_derive_config_72b21fcd

/-!
# `derive_config` with the configuration's blocks apart, in the program

`verifier::whir::derive_config` (`Whir_derive_config`) by `WdcAp.specAp`: `whirDeriveConfigLv`'s contract, and on
`Ok` the rates' block (`out + 8`, capacity at `out`) and the folds' block (`out + 32`, capacity at `out + 24`) apart,
which `replay_whir` needs. `grow_one` (`GrowNN.growOne_24`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::whir::derive_config` at its address in the program: `PostLv`, and on `Ok` the configuration's two
blocks apart, libc's allocator succeeding. -/
theorem whirDeriveConfigAp [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_derive_config_72b21fcd.offset) WdcModel.Pre (fun m m' => WdcLv.PostLv m m' ∧
      (WdcModel.Shape m → (WdcModel.ql m).toNat = WdcModel.rounds (WdcModel.nOf m) + 1 →
        Apart (word m'.dmem (WdcModel.outOf m + BitVec.ofNat 64 8)) ((word m'.dmem (WdcModel.outOf m)).toNat * 8)
          (word m'.dmem (WdcModel.outOf m + BitVec.ofNat 64 32))
          ((word m'.dmem (WdcModel.outOf m + BitVec.ofNat 64 24)).toNat * 8))) :=
  WdcAp.specAp (X86.Code.F.Whir_derive_config_72b21fcd.placed h) hlibc.mallocOk hlibc.free
    (Spec.at_entry (X86.Code.F.Grow_one_ae6c9d96.placed h) X86.Code.F.Grow_one_ae6c9d96.entry_at
      (GrowNN.growOne_24 h hlibc))

end

end X86.Pilot
