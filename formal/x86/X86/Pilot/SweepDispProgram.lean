module

public import X86.Pilot.Program
public import X86.Pilot.SweepQProgram
public import X86.Pilot.TransposeProgEntry
public import X86.Code.F.Transpose

/-!
# The pool's callers in the program

`Folded::transpose` (`Transpose`) by `TransposeProg.spec`: `__rust_alloc` and its task `New_call_32` discharged,
libc's allocator succeeding, `dispatch`'s contract `DispatchKit.DispatchSpec D` a hypothesis (the pool is outside the
program's proved functions).
-/

namespace X86.Pilot

@[expose] public section

/-- `Folded::transpose` (`stable_pcs::whir_lanes`): its contract at its address in the program, given `dispatch`'s
contract for every task family, libc's allocator succeeding. -/
theorem transposeDisp [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Transpose.offset) (TransposeProg.Pre D) (TransposeProg.Post D) :=
  TransposeProg.spec (X86.Code.F.Transpose.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc)) hd
    (Spec.at_entry (X86.Code.F.New_call_32.placed h) X86.Code.F.New_call_32.entry_at (newCall32 h))

end

end X86.Pilot
