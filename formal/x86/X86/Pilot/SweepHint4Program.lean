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
theorem memStoreX [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Store.offset) Store.Pre Store.PostX :=
  Store.specX (X86.Code.F.Store.placed h)
    (Spec.at_entry (X86.Code.F.At.placed h) X86.Code.F.At.entry_at (execAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))

end

end X86.Pilot
