module

public import X86.Auto.MCGPowT
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_b9b798d7` in the program (X86/Auto generic wrapper)

`X86.Auto.MCGPowT.specI` at its address: `dispatch`'s single-thread contract proved of the code
(`dispatchSpecI_of`, `144 ≤ D`), the allocator libc's; the family's facts (`MCW.StdFam`) the caller's.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCGPowT in
/-- **`map_collect` (`b9b798d7`) on one thread.** -/
theorem mapCollectGPowTI [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hF : W.StdFam 8 0 task D S ro Rd R) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_b9b798d7.offset)
      (MCPreI W (SlotsFam.std S 8 0 task ro Rd R) D) (MCPostL 8 8 32 (D + S) R) :=
  specI (X86.Code.F.Stable_parallel_map_collect_b9b798d7.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD) hF
    hlibc.mallocOk

end

end X86.Pilot
