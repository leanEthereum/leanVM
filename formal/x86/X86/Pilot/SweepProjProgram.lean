module

public import X86.Pilot.Program
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.ProjSpec
public import X86.Pilot.ProjXAdapt
public import X86.Pilot.SweepNC35Program2
public import X86.Code.F.Project
public import X86.Code.Placed

/-!
# Sweep Proj in the program

`stack_open::basis::Terms::project` (`Project`) by `Proj.spec`: `__rust_alloc`, `from_elem` and libc's `free`
discharged, given `dispatch`'s contract for allocating families and `New_call_35`'s over the per-task semantics `X`
(`Proj.TaskSpec`); `termsProjectX`: the task's contract discharged by `New_call_35`'s (`ProjX.taskSpec`), its semantics
`ProjX.X` (`V35` at the canonical task entry).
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

/-- **`Terms::project(&self, n, s, sequences)`**: its contract at its address in the program, libc's allocator
succeeding, given `dispatch`'s contract; the parts are `New_call_35`'s vectors (`ProjX.X`: `V35` at the canonical task
entry `ProjX.mC`, the task's requirement `ProjX.reqF`). -/
theorem termsProjectX [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hd : DispatchAlloc.ADispatchSpec D) :
    Spec (Host.addrOf X86.Code.F.Project.offset) (Proj.Pre D ProjX.X) (Proj.Post D ProjX.X) :=
  termsProject h hlibc hd (ProjX.taskSpec
    (Spec.at_entry (X86.Code.F.New_call_35.placed h) X86.Code.F.New_call_35.entry_at (newCall35' h hlibc)) D)

end

end X86.Pilot
