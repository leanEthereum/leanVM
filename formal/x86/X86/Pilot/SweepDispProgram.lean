module

public import X86.Pilot.Program
public import X86.Pilot.SweepQProgram
public import X86.Pilot.TransposeProgPre
public import X86.Code.F.Transpose_9276c10e

/-!
# The pool's callers in the program

`Folded::transpose` (`Transpose`) by `TransposeProg.spec`: `__rust_alloc` and its task `New_call_32` discharged,
libc's allocator succeeding, `dispatch`'s contract a hypothesis. Retired with the switch to the
verification-stabilized binary: the pool is now the program's code, whose single-thread contract
`DispatchKit.DispatchSpecI D` is proved (`PoolInline`), and the function now calls a `map_collect` that calls
`dispatch`.
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
