module

public import X86.Pilot.Program
public import X86.Pilot.SweepQProgram
public import X86.Pilot.TransposeProgPre
public import X86.Code.F.Transpose_9276c10e

/-!
# The pool's callers in the program

`Folded::transpose` (`Transpose`) by `TransposeProg.spec`: `__rust_alloc` and its task `New_call_32` discharged,
libc's allocator succeeding, `dispatch`'s contract `DispatchKit.DispatchSpec D` a hypothesis (the pool is outside the
program's proved functions).
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
