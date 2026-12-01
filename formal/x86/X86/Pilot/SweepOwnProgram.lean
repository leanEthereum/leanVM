module

public import X86.Pilot.ExecProgram
public import X86.Pilot.ReadOwn

/-!
# Sweep Own in the program

`cpu::execute::Mem::read` (`Read_2`) by `ReadOwn.spec`, proved under `AtO` (`X86/Cfg/Sim3Own*`): `at` moving the
caller's page array and `grow_one` moving the caller's reads block are frees of caller blocks erased from the entry.
`at`'s and `grow_one`'s contracts discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::Mem::read`: its contract at its address in the program, libc's allocator succeeding. -/
theorem memRead [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Read_e7b57311.offset) ReadOwn.Pre ReadOwn.Post :=
  ReadOwn.spec (X86.Code.F.Read_e7b57311.placed h)
    (Spec.at_entry (X86.Code.F.At_69501356.placed h) X86.Code.F.At_69501356.entry_at (execAt h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_one_6984a4ee.placed h) X86.Code.F.Grow_one_6984a4ee.entry_at (GrowNN.growOne_10 h hlibc))

end

end X86.Pilot
