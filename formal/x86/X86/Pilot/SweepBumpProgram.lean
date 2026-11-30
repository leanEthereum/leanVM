module

public import X86.Pilot.Program
public import X86.Pilot.ExecProgram
public import X86.Pilot.BumpSpec
public import X86.Code.F.Bump_access_counts
public import X86.Code.F.At
public import X86.Code.Placed

/-!
# Sweep Bump in the program

`cpu::execute::Mem::bump_access_counts` (`Bump_access_counts`) by `Bump.spec`, `Mem::at`'s contract (`execAt`)
discharged, libc's allocator succeeding: `ExecScalarsMemSpec.BumpSpec`, the form `execute_scalars`' steps take.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Mem::bump_access_counts`**: `ExecScalarsMemSpec.BumpSpec` (its contract at its label) in the program, libc's
allocator succeeding. -/
theorem bumpAccessCounts [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ExecScalarsMemSpec.BumpSpec :=
  Spec.at_entry (X86.Code.F.Bump_access_counts.placed h) X86.Code.F.Bump_access_counts.entry_at
    (Bump.spec (X86.Code.F.Bump_access_counts.placed h)
      (Spec.at_entry (X86.Code.F.At.placed h) X86.Code.F.At.entry_at (execAt h hlibc)))

end

end X86.Pilot
