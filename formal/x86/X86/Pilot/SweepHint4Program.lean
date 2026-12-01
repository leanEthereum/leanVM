module

public import X86.Pilot.ExecProgram
public import X86.Pilot.StoreX

/-!
# Sweep Hint 4 in the program

`cpu::execute::Mem::store` (`Store`) with the cell's access count kept (`Store.specX`), for `Mem::put`'s model:
`at`'s and `fault`'s contracts discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::Mem::store`, the count kept: its contract at its address in the program. -/
theorem memStoreX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Store_57b0a0e0.offset) Store.Pre Store.PostX :=
  Store.specX (X86.Code.F.Store_57b0a0e0.placed h)
    (Spec.at_entry (X86.Code.F.At_69501356.placed h) X86.Code.F.At_69501356.entry_at (execAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

end

end X86.Pilot
