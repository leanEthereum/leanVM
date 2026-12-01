module

public import X86.Pilot.Program
public import X86.Pilot.NC39
public import X86.Code.F.New_call_08289a04
public import X86.Code.Placed

/-!
# Sweep N39 in the program

The pool task of `fold_reduce` in `multilinear::eq_sums` (`New_call_39`) by `NC39.spec`: `malloc` (libc's, succeeding),
`memset`, `stable_parallel::block` and `field::mul` discharged; `eqSumsTaskR` with the registry's effect (`NC39.specR`).
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `stable_primitives::multilinear::eq_sums` (`fold_reduce`'s `map_collect` over blocks): its
contract at its address in the program, its callees' discharged, libc's allocator succeeding. -/
theorem eqSumsTask [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_08289a04.offset) NC39Model.Pre NC39Model.Post :=
  NC39.spec (X86.Code.F.New_call_08289a04.placed h) hlibc.mallocOk (memset h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h))

/-- `eqSumsTask` with the registry's effect: at every address that was data memory at the entry, the registry as at
the entry. -/
theorem eqSumsTaskR [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_08289a04.offset) NC39Model.Pre NC39Iface.PostR :=
  NC39.specR (X86.Code.F.New_call_08289a04.placed h) hlibc.mallocOk (memset h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h))

end

end X86.Pilot
