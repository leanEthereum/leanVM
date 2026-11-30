module

public import X86.Pilot.Program
public import X86.Pilot.CovSpec
public import X86.Code.F.Coverage_sorted_firsts
public import X86.Code.F.Vec_from_elem_global_3
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.Placed

/-!
# Sweep W in the program

`aggregation::coverage::sorted_firsts` (`Coverage_sorted_firsts`) by `Cov.spec`: `__rust_alloc`, `vec![0usize; n]`
(`Vec_from_elem_global_3`) and `free` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `aggregation::coverage::sorted_firsts`: its contract at its address in the program, its callees discharged, libc's
allocator succeeding. -/
theorem sortedFirsts [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Coverage_sorted_firsts.offset) Cov.Pre Cov.Post :=
  Cov.spec (X86.Code.F.Coverage_sorted_firsts.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hlibc.mallocOk hlibc.posixMemalignOk))
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_3.placed h) X86.Code.F.Vec_from_elem_global_3.entry_at
      (fromElemUsize h hlibc))
    hlibc.free

end

end X86.Pilot
