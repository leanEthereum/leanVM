module

public import X86.Cfg.SpecWX
public import X86.Pilot.DispatchAlloc

/-!
# A dispatch's tasks with every step's writes confined

The task hypotheses of the multithreaded lifts (`MTBridge`, `MTLift*`): for every range, the task meets its contract
with every step's writes confined to the range's outputs and its stack (`TasksW`, by `SpecW`), or for a family that
allocates to `TaskWA` over the machine's step with the allocator (`TasksWA`, by `SpecWX`). A temporary write to an
input another range reads at the same time would be observable, which `Spec` alone does not exclude.
-/

namespace X86.EndMT

open X86 X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc

@[expose] public section

section

variable [XHostV]

/-- **Each range's task, every step's writes confined** (a family that does not allocate). -/
def TasksW (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m → SpecW (callOf m) (TaskIn F m s e) (TaskW F m s e) (TaskOut F m s e)

variable [AllocModel]

/-- **Each range's task, every step's writes confined** (a family that allocates): `TaskWA`, the registry, and bytes
that were not data memory before each step. -/
def TasksWA (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m →
    SpecWX Alloc.Reg (callOf m) (TaskInA F m s e) (TaskWA F m s e) (TaskOutA F m s e)

end

end

end X86.EndMT
