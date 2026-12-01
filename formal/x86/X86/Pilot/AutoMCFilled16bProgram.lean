module

public import X86.Auto.MCFilled16b
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_41a76fa9` in the program (X86/Auto generic wrapper)

`X86.Auto.MCFilled16b.specI` at its address: `dispatch`'s single-thread contract proved of the code
(`dispatchSpecI_of`, `144 ≤ D`), the allocator libc's; the family's facts (`MCW.StdFam`) the caller's.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFilled16b in
/-- **`map_collect` (`41a76fa9`) on one thread.** -/
theorem mapCollectFilled16bI [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hF : W.StdFam 16 8 task D S ro Rd R) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_41a76fa9.offset)
      (MCPreI W (SlotsFam.std S 16 8 task ro Rd R true) D) (MCPostL 16 8 48 (D + S) R) :=
  specI (X86.Code.F.Stable_parallel_map_collect_41a76fa9.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD) hF
    hlibc.mallocOk

end

end X86.Pilot
