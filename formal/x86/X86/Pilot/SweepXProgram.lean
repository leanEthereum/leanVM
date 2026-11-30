module

public import X86.Pilot.SweepPProgram
public import X86.Pilot.GPowNoteLong
public import X86.Code.F.Note

/-!
# Sweep X in the program

`GPow::note` (`Note`) by `GPowN.spec`: `extend` (`gpowExtend`) and `get_or_insert` with a nonnull table
(`getOrInsertNz`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::hints::GPow::note`: its contract at its address in the program, libc's allocator succeeding. -/
theorem gpowNote [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Note.offset) GPowN.Pre GPowN.Post :=
  GPowN.spec (X86.Code.F.Note.placed h)
    (Spec.at_entry (X86.Code.F.Extend_2.placed h) X86.Code.F.Extend_2.entry_at (gpowExtend h hlibc))
    (Spec.at_entry (X86.Code.F.Get_or_insert.placed h) X86.Code.F.Get_or_insert.entry_at
      (getOrInsertNz h hlibc))

end

end X86.Pilot
