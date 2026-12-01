module

public import X86.Pilot.Program
public import X86.Pilot.NC18
public import X86.Code.F.New_call_d408634f

/-!
# Sweep R in the program

`build_leaves`' pool task (`New_call_18`) by `NC18.spec`: `Formula::leaves` (`leaves`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `build_leaves`' pool task (`stable_lean_vm_core::leaf`): its contract at its address in the program. -/
theorem buildLeavesTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_d408634f.offset) NC18Model.Pre NC18Model.Post :=
  NC18.spec (X86.Code.F.New_call_d408634f.placed h)
    (Spec.at_entry (X86.Code.F.Leaves_4f5325c5.placed h) X86.Code.F.Leaves_4f5325c5.entry_at (leaves h))

end

end X86.Pilot
