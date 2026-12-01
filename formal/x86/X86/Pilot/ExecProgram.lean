module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.ExecGrow
public import X86.Pilot.ExecAt

/-!
# The executor's memory helpers in the program

`cpu::execute::Mem`'s `grow` and `at` at their addresses, `grow_one`'s contract discharged and libc's allocator
succeeding (`GrowNN`).
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::Mem::grow`: its contract at its address in the program, libc's allocator succeeding. -/
theorem execGrow [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Grow_f4b3744c.offset) ExecGrow.Pre ExecGrow.Post :=
  ExecGrow.spec (X86.Code.F.Grow_f4b3744c.placed h) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Grow_one_b99442c3.placed h) X86.Code.F.Grow_one_b99442c3.entry_at
      (GrowNN.growOne_18 h hlibc))

/-- `cpu::execute::Mem::at`: its contract at its address in the program, libc's allocator succeeding. -/
theorem execAt [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.At_69501356.offset) ExecAt.Pre ExecAt.Post :=
  ExecAt.spec (X86.Code.F.At_69501356.placed h)
    (Spec.at_entry (X86.Code.F.Grow_f4b3744c.placed h) X86.Code.F.Grow_f4b3744c.entry_at (execGrow h hlibc))

end

end X86.Pilot
