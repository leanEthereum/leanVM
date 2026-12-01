module

public import X86.Pilot.ExecProgram
public import X86.Pilot.ReadOwnD2G

/-!
# `Mem::read` with the stronger postcondition in the program

`cpu::execute::Mem::read` (`Read_2`) by `ReadOwn.specD`: `PostD`, framed also against the memory back from `at`.
`at`'s and `grow_one`'s contracts discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::Mem::read` with `PostD`: its contract at its address in the program, libc's allocator succeeding. -/
theorem memReadD [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Read_e7b57311.offset) ReadOwn.Pre ReadOwn.PostD :=
  ReadOwn.specD (X86.Code.F.Read_e7b57311.placed h)
    (Spec.at_entry (X86.Code.F.At_69501356.placed h) X86.Code.F.At_69501356.entry_at (execAt h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_one_6984a4ee.placed h) X86.Code.F.Grow_one_6984a4ee.entry_at (GrowNN.growOne_10 h hlibc))

end

end X86.Pilot
