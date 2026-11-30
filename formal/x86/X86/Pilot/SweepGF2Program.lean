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

/-- `FiatShamirState::grind_from` for `0 < bits < 64`: its contract at its address in the program, `fold_reduce`
discharged, given `dispatch`'s contract and the pool task's label below `2 ^ 32`. -/
theorem grindFromN' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hFoldReduceX : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpec D), Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.offset) (FoldReduce.Pre D) (GFr.FRPost D)) :
    Spec (Host.addrOf X86.Code.F.Grind_from_2ec41040.offset) (GFr.Pre K D) (GrindN.GFPost K) :=
  grindFromN h hz (Spec.at_entry (X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.placed h)
    X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.entry_at (hFoldReduceX hlibc hd))

/-- `fiat_shamir_prover::transcript::ProverState::grind` for `0 < bits < 64`: its contract at its address in the
program under `GrindN.Pre'`, `grind_from` and `grow_one` discharged, libc's allocator succeeding, given `dispatch`'s
contract and the pool task's label below `2 ^ 32`. -/
theorem proverGrindN' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hFoldReduceX : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpec D), Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.offset) (FoldReduce.Pre D) (GFr.FRPost D)) :
    Spec (Host.addrOf X86.Code.F.Grind_ce796b59.offset) (GrindN.Pre' K D) (GrindN.Post K) :=
  GrindN.spec' (X86.Code.F.Grind_ce796b59.placed h)
    (Spec.at_entry (X86.Code.F.Grind_from_2ec41040.placed h) X86.Code.F.Grind_from_2ec41040.entry_at (grindFromN' (hFoldReduceX := hFoldReduceX) h hlibc hd hz))
    (Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
