module

public import X86.Pilot.Program
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.ProjSpec
public import X86.Code.F.Project
public import X86.Code.Placed

/-!
# Sweep Proj in the program

`stack_open::basis::Terms::project` (`Project`) by `Proj.spec`: `__rust_alloc`, `from_elem` and libc's `free`
discharged, given `dispatch`'s contract for allocating families and `New_call_35`'s over the per-task semantics `X`
(`Proj.TaskSpec`).
-/

namespace X86.Pilot

@[expose] public section

/-- `Terms::project(&self, n, s, sequences)`: its contract at its address in the program, libc's allocator succeeding,
given `dispatch`'s contract and the task's. -/
theorem termsProject [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {X : Proj.PIx} (hd : DispatchAlloc.ADispatchSpec D) (hT : Proj.TaskSpec D X) :
    Spec (Host.addrOf X86.Code.F.Project.offset) (Proj.Pre D X) (Proj.Post D X) :=
  Proj.spec (X86.Code.F.Project.placed h) hd hT
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    (fromElemF128Lv h hlibc) hlibc.free

end

end X86.Pilot
