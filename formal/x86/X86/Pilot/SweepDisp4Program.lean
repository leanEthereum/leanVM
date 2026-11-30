module

public import X86.Pilot.Program
public import X86.Pilot.FoldReduceSpec
public import X86.Code.F.Stable_parallel_fold_reduce

/-!
# The pool's callers in the program, continued

`fold_reduce` for `find_first` in `FiatShamirState::grind_from` (`Stable_parallel_fold_reduce`) by `FoldReduce.spec`:
`__rust_alloc` and its task `New_call_29` discharged, libc's allocator succeeding and its `free`, `dispatch`'s
contract `DispatchKit.DispatchSpec D` a hypothesis (the pool is outside the program's proved functions).
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_parallel::fold_reduce` for `find_first` (`grind_from`'s search): its contract at its address in the
program, given `dispatch`'s contract for every task family, libc's allocator succeeding. -/
theorem foldReduce [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce.offset) (FoldReduce.Pre D) (FoldReduce.Post D) :=
  FoldReduce.spec (X86.Code.F.Stable_parallel_fold_reduce.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc)) hd
    (Spec.at_entry (X86.Code.F.New_call_29.placed h) X86.Code.F.New_call_29.entry_at (grindTask h)) hlibc.free

end

end X86.Pilot
