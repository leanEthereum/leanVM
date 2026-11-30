module

public import X86.Pilot.SweepGFProgram
public import X86.Pilot.SweepDisp4Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.GrindNStore
public import X86.Pilot.FRxSpec
public import X86.Pilot.GFrGrind
public import X86.Pilot.DispatchInline

/-!
# `grind_from` and `grind` for nonzero bits in the program, `fold_reduce` discharged

`grind_from` (`grindFromN`) and `grind` (`GrindN.spec'`, with `grind_from` and `grow_one`) for nonzero bits, from
`fold_reduce`'s contract for `find_first` with an exact frame (`GFr.FRPost`), a hypothesis (`hFoldReduceX`: the
contract the retired `FRx.spec` proved for the code before the switch to the verification-stabilized binary, over
`FoldReduce.Pre` with its single-thread ambient state, given `dispatch`'s single-thread contract), with `dispatch`'s
single-thread contract discharged for `192 ≤ D` (`DispatchKit.dispatchSpecI_of`; the new `fold_reduce`'s
`map_collect` frame needs 48 more bytes). The pool task's label below `2 ^ 32` (its `movl`) stays a hypothesis: the
host's layout places code labels anywhere.
-/

namespace X86.Pilot

@[expose] public section

/-- `FiatShamirState::grind_from` for `0 < bits < 64`: its contract at its address in the program, given
`fold_reduce`'s contract (`hFoldReduceX`) and the pool task's label below `2 ^ 32`, `dispatch`'s single-thread
contract discharged. -/
theorem grindFromN' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hD : 192 ≤ D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hFoldReduceX : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpecI D), 192 ≤ D →
      Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.offset) (FoldReduce.Pre D) (GFr.FRPost D)) :
    Spec (Host.addrOf X86.Code.F.Grind_from_2ec41040.offset) (GFr.Pre K D) (GrindN.GFPost K) :=
  grindFromN h hlibc hz (Spec.at_entry (X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.placed h)
    X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.entry_at
    (hFoldReduceX hlibc (DispatchKit.dispatchSpecI_of h hlibc (by omega)) hD))

/-- `fiat_shamir_prover::transcript::ProverState::grind` for `0 < bits < 64`: its contract at its address in the
program under `GrindN.Pre'` (with its single-thread ambient state), `grind_from` and `grow_one` discharged, libc's
allocator succeeding, given `fold_reduce`'s contract (`hFoldReduceX`) and the pool task's label below `2 ^ 32`. -/
theorem proverGrindN' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hD : 192 ≤ D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hFoldReduceX : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpecI D), 192 ≤ D →
      Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.offset) (FoldReduce.Pre D) (GFr.FRPost D)) :
    Spec (Host.addrOf X86.Code.F.Grind_ce796b59.offset) (GrindN.Pre' K D) (GrindN.Post K) :=
  GrindN.spec' (X86.Code.F.Grind_ce796b59.placed h) hlibc.fsKept
    (Spec.at_entry (X86.Code.F.Grind_from_2ec41040.placed h) X86.Code.F.Grind_from_2ec41040.entry_at
      (grindFromN' (hFoldReduceX := hFoldReduceX) h hlibc hD hz))
    (Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
