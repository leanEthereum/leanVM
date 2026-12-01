module

public import X86.Pilot.LayoutBuildMallocStep
public import X86.Pilot.LayoutBuildQfFam
public import X86.Pilot.LayoutBuildGpOk
public import X86.Pilot.LayoutBuildLanesWin
public import X86.Pilot.LayoutBuildKiPre
public import X86.Pilot.LayoutBuildTailKit
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_8c44fde2
public import X86.Code.F.New_call_b9e235f4
public import X86.Sym
public import X86.Pilot.LayoutBuildWinEntry
public import X86.Cfg.Tac2
public import X86.Pilot.Memcpy
public import X86.Pilot.LayoutBuildTailWin
public import X86.Pilot.LayoutBuildKoPre
public import X86.Pilot.LayoutBuildGenWalks
public import X86.Pilot.LayoutBuildVecHead
public import X86.Pilot.LayoutBuildColDefs
public import X86.Pilot.LayoutBuildFlCols
public import X86.Code.F.New_call_f142c997
public import X86.Pilot.LayoutBuildShIface
public import X86.Pilot.LayoutBuildFreeKit
public import X86.Pilot.LayoutBuildCeFam
public import X86.Pilot.LayoutBuildN7Join
public import X86.Pilot.LayoutBuildN7Pre
public import X86.Pilot.LayoutBuildQAllocOk
public import X86.Pilot.RustAllocNN
public import X86.Pilot.Program
public import X86.Code.Placed
public import X86.Pilot.LayoutBuildWinLoop
public import X86.Pilot.LayoutBuildSplitFe
public import X86.Pilot.FromElemF64LvProgram
public import X86.Pilot.LayoutBuildPadRet
public import X86.Pilot.RegVPad
public import X86.Pilot.LayoutBuildFreeEnd
public import X86.Pilot.LayoutBuildFnIface
public import X86.Pilot.LayoutBuildCnStep
public import X86.Pilot.LayoutBuildFnPre
public import X86.Code.F.Padding_979ccbd7
public import X86.Code.F.Keccak256_keccak_f_eceb2b89

/-!
# Sweep LBuild in the program

`cpu::layout::build` (`Layout_build`) at its address in the program, from the interface's eight parts
(`LayoutBuild.MallocOk`, `GpOk`, `QAllocOk`, `QFillOk`, `MidOk`, `TurnOk`, `SharedOk`, `FinOk`). `MallocOk` is
proved (`LayoutBuild.mallocOk`, libc's nonnull `malloc`), and `QAllocOk` (`LayoutBuild.qAllocOk`, `__rust_alloc`'s
nonnull contract: `layoutBuildOfParts2`), and `GpOk` and `QFillOk` (`LayoutBuild.gpOk`, `LayoutBuild.qFillOk`:
`dispatch`'s contract, `gPowersTask`, `filledTask`, `g_pow`'s tables from `TP` (`LayoutBuild.GpTab`), the two task
labels below `2^32`: `layoutBuildOfParts3`); the others are hypotheses, each to be discharged with
its callees' program theorems
(libc's `malloc` and `free`, `__rust_alloc` (`rustAllocNN`), `memcpy`, `from_elem` (`fromElemF64Lv`),
`Table::padding` (`tablePadding`), `grow_one` (`GrowNN.growOne_12`), `dispatch`'s single-thread contract
`DispatchKit.DispatchSpecI D` (proved, `DispatchKit.dispatchSpecI_of`; its entry condition from an `Amb` in the
precondition), and the tasks `New_call_40` (`gPowersTask`), `New_call_21` (`filledTask`),
`New_call_19` (`keccakInputsTask`), `New_call_9` (`keccakOutputsTask`), `New_call_10` (`fillTask`, conditional),
`New_call_16` (`cellsTask`), `New_call_11` (`fillCounts`), `New_call_7` (`newCall7Img`), `New_call_8`
(`commitStatesTask`)).
-/

namespace X86.Pilot

@[expose] public section

/-- `__rust_alloc` with a nonnull result, at its label. -/
theorem lbRustAlloc [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Labels.label LayoutBuild.raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post) :=
  Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
    (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk)

/-- `Table::padding` at its label, every registry entry at a data byte kept but its buffer's (`Padding.specV` over
`from_elem`'s `PostLv`), libc's allocator succeeding. -/
theorem lbPadding [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Labels.label X86.Code.F.Padding_979ccbd7.sym) Padding.Pre LayoutBuild.PadPost :=
  Spec.at_entry (X86.Code.F.Padding_979ccbd7.placed h) X86.Code.F.Padding_979ccbd7.entry_at
    (Padding.specV (X86.Code.F.Padding_979ccbd7.placed h)
      (Spec.at_entry (X86.Code.F.From_elem_3d89b9f5.placed h) X86.Code.F.From_elem_3d89b9f5.entry_at (fromElemF64Lv h hlibc))
      (Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
        (keccak256KeccakF h))
      (memcpy h))

end

end X86.Pilot
