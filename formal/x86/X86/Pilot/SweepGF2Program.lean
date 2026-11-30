module

public import X86.Pilot.SweepGFProgram
public import X86.Pilot.SweepDisp4Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.GrindNStore
public import X86.Pilot.FRxSpec
public import X86.Pilot.GFrGrind

/-!
# `grind_from` and `grind` for nonzero bits in the program, `fold_reduce` discharged

`fold_reduce` for `find_first` with an exact frame (`FRx.spec`: `GFr.FRPost`), `__rust_alloc` and its task
`New_call_29` discharged, libc's allocator succeeding and its `free`, `dispatch`'s contract a hypothesis; then
`grind_from` (`grindFromN`) with it, and `grind` (`GrindN.spec'`) with `grind_from` and `grow_one`. The pool task's
label below `2 ^ 32` (its `movl`) stays a hypothesis: the host's layout places code labels anywhere.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_parallel::fold_reduce` for `find_first`, with an exact frame: its contract at its address in the program,
given `dispatch`'s contract for every task family, libc's allocator succeeding. -/
theorem foldReduceX [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce.offset) (FoldReduce.Pre D) (GFr.FRPost D) :=
  FRx.spec (X86.Code.F.Stable_parallel_fold_reduce.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc)) hd
    (Spec.at_entry (X86.Code.F.New_call_29.placed h) X86.Code.F.New_call_29.entry_at (grindTask h)) hlibc.free

/-- `FiatShamirState::grind_from` for `0 < bits < 64`: its contract at its address in the program, `fold_reduce`
discharged, given `dispatch`'s contract and the pool task's label below `2 ^ 32`. -/
theorem grindFromN' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) :
    Spec (Host.addrOf X86.Code.F.Grind_from.offset) (GFr.Pre K D) (GrindN.GFPost K) :=
  grindFromN h hz (Spec.at_entry (X86.Code.F.Stable_parallel_fold_reduce.placed h)
    X86.Code.F.Stable_parallel_fold_reduce.entry_at (foldReduceX h hlibc hd))

/-- `fiat_shamir_prover::transcript::ProverState::grind` for `0 < bits < 64`: its contract at its address in the
program under `GrindN.Pre'`, `grind_from` and `grow_one` discharged, libc's allocator succeeding, given `dispatch`'s
contract and the pool task's label below `2 ^ 32`. -/
theorem proverGrindN' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) :
    Spec (Host.addrOf X86.Code.F.Grind.offset) (GrindN.Pre' K D) (GrindN.Post K) :=
  GrindN.spec' (X86.Code.F.Grind.placed h)
    (Spec.at_entry (X86.Code.F.Grind_from.placed h) X86.Code.F.Grind_from.entry_at (grindFromN' h hlibc hd hz))
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
