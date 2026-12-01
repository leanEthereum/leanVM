module

public import X86.Auto.BumpV
public import X86.Pilot.SweepBumpProgram
public import X86.Pilot.ExecProgram

/-!
# `Mem::bump_access_counts` in the program, its contract as views (X86/Auto)
-/

namespace X86.Pilot

@[expose] public section

/-- **`Mem::bump_access_counts`**: the counts and the `Mem` as `MemW.bump` says, from the `Mem`, the window, the counts
and the cells as separated cells; libc's allocator succeeding. -/
theorem bumpAccessCountsV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Bump_access_counts_e4dfe3e1.offset) Auto.BumpV.PreV Auto.BumpV.PostV :=
  Auto.BumpV.specV
    (Bump.spec (X86.Code.F.Bump_access_counts_e4dfe3e1.placed h)
      (Spec.at_entry (X86.Code.F.At_69501356.placed h) X86.Code.F.At_69501356.entry_at (execAt h hlibc)))

end

end X86.Pilot
