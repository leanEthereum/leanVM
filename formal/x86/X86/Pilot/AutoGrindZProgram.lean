module

public import X86.Auto.GrindZ
public import X86.Pilot.SweepRPProgram
public import X86.Code.Placed

/-!
# `ProverState::grind` at zero bits in the program (X86/Auto)

`Grind_ce796b59` with `bits = 0`, its contract as views (`Auto.GrindZ.PreV`/`PostV`); `grind_from` at its label by its
zero-bit program theorem (`proverGrindFrom0`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`ProverState::grind` at zero bits**, its contract as views. -/
theorem grindZeroV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_ce796b59.offset) Auto.GrindZ.PreV Auto.GrindZ.PostV :=
  Auto.GrindZ.spec (X86.Code.F.Grind_ce796b59.placed h)
    (Spec.at_entry (X86.Code.F.Grind_from_2ec41040.placed h) X86.Code.F.Grind_from_2ec41040.entry_at
      (proverGrindFrom0 h))

end

end X86.Pilot
