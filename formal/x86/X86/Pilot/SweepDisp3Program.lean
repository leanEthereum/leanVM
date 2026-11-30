module

public import X86.Pilot.Program
public import X86.Pilot.SweepQProgram
public import X86.Pilot.FoldDispJoin
public import X86.Code.F.Fold

/-!
# The pool's callers in the program, continued

`Lanes::fold` (`Fold`) by `FoldDisp.spec`: `Lanes::count`, `__rust_alloc` and its task `New_call_33` discharged,
libc's allocator succeeding, `dispatch`'s contract `DispatchKit.DispatchSpec D` a hypothesis (the pool is outside the
program's proved functions).
-/

namespace X86.Pilot

@[expose] public section

/-- `Lanes::fold` (`stable_pcs::whir_lanes`): its contract at its address in the program, given `dispatch`'s
contract for every task family, libc's allocator succeeding. -/
theorem foldDisp [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchKit.DispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Fold.offset) (FoldDisp.Pre D) (FoldDisp.Post D) :=
  FoldDisp.spec (X86.Code.F.Fold.placed h)
    (Spec.at_entry (X86.Code.F.Count.placed h) X86.Code.F.Count.entry_at (lanesCount h))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc)) hd
    (Spec.at_entry (X86.Code.F.New_call_33.placed h) X86.Code.F.New_call_33.entry_at (foldTask h))

end

end X86.Pilot
