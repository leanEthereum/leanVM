module

public import X86.Pilot.Program
public import X86.Pilot.GrpOrd
public import X86.Code.F.Child_group_order

/-!
# Sweep LMC2 in the program

`aggregation::child::group_order` (`Child_group_order`) by `GrpOrd.spec`: `__rust_alloc` (nonnull), `g_pow`
(`Field_g_pow`) and libc's `free` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `aggregation::child::group_order`: its contract at its address in the program, libc's allocator succeeding. -/
theorem childGroupOrder [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Child_group_order.offset) GrpOrd.Pre GrpOrd.Post :=
  GrpOrd.spec (X86.Code.F.Child_group_order.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h)) hlibc.free

end

end X86.Pilot
