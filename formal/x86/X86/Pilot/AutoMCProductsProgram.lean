module

public import X86.Auto.MCProducts
public import X86.Pilot.RustAllocNN
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_4b2d4447` in the program (X86/Auto generic wrapper)

`X86.Auto.MCProducts.specI` at its address: `dispatch`'s single-thread contract proved of the code
(`dispatchSpecI_of`, `144 ≤ D`), the allocator libc's; the family's facts (`MCW.StdFam`) the caller's.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCProducts in
/-- **`map_collect` (`4b2d4447`) on one thread.** -/
theorem mapCollectProductsI [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hx : X86.Sym.ExtFs) {D S : Nat} (hD : 144 ≤ D) {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hF : W.StdFam 128 32 task D S ro Rd R) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_4b2d4447.offset)
      (MCPreI W (SlotsFam.std S 128 32 task ro Rd R) D) (MCPost 128 8 80 (D + S) R) :=
  specI (X86.Code.F.Stable_parallel_map_collect_4b2d4447.placed h) hx (DispatchKit.dispatchSpecI_of h hlibc hD) hF
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot
