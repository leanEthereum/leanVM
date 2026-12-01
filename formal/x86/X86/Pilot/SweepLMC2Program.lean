module

public import X86.Pilot.Program
public import X86.Pilot.GrpOrd
public import X86.Code.F.Child_group_order_2b94b1a9

/-!
# Sweep LMC2 in the program

`aggregation::child::group_order` (`Child_group_order`) by `GrpOrd.spec`: `__rust_alloc` (nonnull), `g_pow`
(`Field_g_pow`) and libc's `free` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `aggregation::child::group_order`: its contract at its address in the program, libc's allocator succeeding. -/
theorem childGroupOrder [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Child_group_order_2b94b1a9.offset) GrpOrd.Pre GrpOrd.Post :=
  GrpOrd.spec (X86.Code.F.Child_group_order_2b94b1a9.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h)) hlibc.free

end

end X86.Pilot
