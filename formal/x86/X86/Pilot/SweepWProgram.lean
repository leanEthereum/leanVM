module

public import X86.Pilot.Program
public import X86.Pilot.CovSpec
public import X86.Code.F.Vec_from_elem_global_420bc056
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.Placed

/-!
# Sweep W in the program

`aggregation::coverage::sorted_firsts` (`Coverage_sorted_firsts`) by `Cov.spec`: `__rust_alloc`, `vec![0usize; n]`
(`Vec_from_elem_global_3`) and `free` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
