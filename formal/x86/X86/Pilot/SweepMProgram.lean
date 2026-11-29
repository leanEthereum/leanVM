module

public import X86.Pilot.Program
public import X86.Pilot.ExecProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.Store
public import X86.Pilot.Padding
public import X86.Code.F.Store
public import X86.Code.F.Padding

/-!
# Sweep M in the program

`cpu::execute::Mem::store` (`Store`) by `Store.spec`: `at`'s and `fault`'s contracts discharged, libc's allocator
succeeding. `tables::Table::padding` (`Padding`) by `Padding.spec`: `from_elem`'s, `keccak_f`'s and `memcpy`'s.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::Mem::store`: its contract at its address in the program, libc's allocator succeeding. -/
theorem memStore [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Store.offset) Store.Pre Store.Post :=
  Store.spec (X86.Code.F.Store.placed h)
    (Spec.at_entry (X86.Code.F.At.placed h) X86.Code.F.At.entry_at (execAt h hmal hpm hrl hfree))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hmal))

/-- `tables::Table::padding`: its contract at its address in the program, libc's allocator succeeding. -/
theorem tablePadding [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Padding.offset) Padding.Pre Padding.Post :=
  Padding.spec (X86.Code.F.Padding.placed h)
    (Spec.at_entry (X86.Code.F.From_elem_3.placed h) X86.Code.F.From_elem_3.entry_at
      (fromElemF64 h hmal hpm hrl hfree))
    (Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
      (keccak256KeccakF h))
    (memcpy h)

end

end X86.Pilot
