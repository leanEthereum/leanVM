module

public import X86.Pilot.LayoutBuildMallocDone
public import X86.Code.Placed

/-!
# Sweep LBuild in the program

`cpu::layout::build` (`Layout_build`) at its address in the program, from the interface's eight parts
(`LayoutBuild.MallocOk`, `GpOk`, `QAllocOk`, `QFillOk`, `MidOk`, `TurnOk`, `SharedOk`, `FinOk`). `MallocOk` is
proved (`LayoutBuild.mallocOk`, libc's nonnull `malloc`); the other seven are hypotheses, each to be discharged with
its callees' program theorems
(libc's `malloc` and `free`, `__rust_alloc` (`rustAllocNN`), `memcpy`, `from_elem` (`fromElemF64Lv`),
`Table::padding` (`tablePadding`), `grow_one` (`GrowNN.growOne_12`), `dispatch`'s contract
`DispatchKit.DispatchSpec D`, and the tasks `New_call_40` (`gPowersTask`), `New_call_21` (`filledTask`),
`New_call_19` (`keccakInputsTask`), `New_call_9` (`keccakOutputsTask`), `New_call_10` (`fillTask`, conditional),
`New_call_16` (`cellsTask`), `New_call_11` (`fillCounts`), `New_call_7` (`newCall7Img`), `New_call_8`
(`commitStatesTask`)).
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::layout::build`: its contract at its address in the program, given its seven unproved parts there, libc's
allocator succeeding. -/
theorem layoutBuildOfParts [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals}
    (h2 : LayoutBuild.GpOk D TP X86.Code.F.Layout_build.offset)
    (h3 : LayoutBuild.QAllocOk D TP X86.Code.F.Layout_build.offset)
    (h4 : LayoutBuild.QFillOk D TP X86.Code.F.Layout_build.offset)
    (h5 : LayoutBuild.MidOk D TP V X86.Code.F.Layout_build.offset)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  LayoutBuild.spec_of (LayoutBuild.mallocOk (X86.Code.F.Layout_build.placed h) hlibc.mallocOk) h2 h3 h4 h5 h6 h7 h8

end

end X86.Pilot
