module

public import X86.Auto.MCFilled32
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_e311b386` in the program (X86/Auto generic wrapper)

`X86.Auto.MCFilled32.specI` at its address: `dispatch`'s single-thread contract proved of the code
(`dispatchSpecI_of`, `144 ≤ D`), the allocator libc's; the family's facts (`MCW.StdFam`) the caller's.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFilled32 in
/-- **`map_collect` (`e311b386`) on one thread.** -/
theorem mapCollectFilled32I [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hF : W.StdFam 32 8 task D S ro Rd R) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_e311b386.offset)
      (MCPreI W (SlotsFam.std S 32 8 task ro Rd R true) D) (MCPostL 32 8 48 (D + S) R) :=
  specI (X86.Code.F.Stable_parallel_map_collect_e311b386.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD) hF
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot
