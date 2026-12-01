module

public import X86.Auto.MCCells
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_a8689864` in the program (X86/Auto generic wrapper, no allocation)

`NAW.specI` at its address: `dispatch`'s single-thread contract proved of the code (`dispatchSpecI_of`, `144 ≤ D`); the
family's facts (`NAFam`) the caller's.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCCells in
/-- **`map_collect` (`a8689864`, no allocation) on one thread.** -/
theorem mapCollectCellsI [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D S : Nat}
    (hD : 144 ≤ D) {Out : MachineData → BitVec 64 → Prop} {Rel : MachineData → DataMem → Prop}
    {F : MachineData → DispatchKit.Family} {Pw : MachineData → Prop}
    {rl : MachineData → List (BitVec 64 × Nat)} (hF : NAFam N 32 task D S Out Rel F Pw rl) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_a8689864.offset) Pw
      (NPost N.cap N.ptr N.fsz (D + S) Out Rel) :=
  NAW.specI (X86.Code.F.Stable_parallel_map_collect_a8689864.placed h) hlibc.fsKept ok
    (DispatchKit.dispatchSpecI_of h hlibc hD) hF

end

end X86.Pilot
