module

public import X86.Pilot.Program
public import X86.Pilot.FoldReduceSpec
public import X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

/-!
# The pool's callers in the program, continued

`fold_reduce` for `find_first` in `FiatShamirState::grind_from` (`Stable_parallel_fold_reduce`) by `FoldReduce.spec`:
`__rust_alloc` and its task `New_call_29` discharged, libc's allocator succeeding and its `free`, `dispatch`'s
contract `DispatchKit.DispatchSpec D` a hypothesis (the pool is outside the program's proved functions).
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
