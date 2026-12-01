module

public import X86.Pilot.Program
public import X86.Pilot.ExecProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.Store
public import X86.Pilot.Padding
public import X86.Code.F.Store_57b0a0e0
public import X86.Code.F.Padding_979ccbd7

/-!
# Sweep M in the program

`cpu::execute::Mem::store` (`Store`) by `Store.spec`: `at`'s and `fault`'s contracts discharged, libc's allocator
succeeding. `tables::Table::padding` (`Padding`) by `Padding.spec`: `from_elem`'s, `keccak_f`'s and `memcpy`'s.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::Mem::store`: its contract at its address in the program, libc's allocator succeeding. -/
theorem memStore [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Store_57b0a0e0.offset) Store.Pre Store.Post :=
  Store.spec (X86.Code.F.Store_57b0a0e0.placed h)
    (Spec.at_entry (X86.Code.F.At_69501356.placed h) X86.Code.F.At_69501356.entry_at (execAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

/-- `tables::Table::padding`: its contract at its address in the program, libc's allocator succeeding. -/
theorem tablePadding [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Padding_979ccbd7.offset) Padding.Pre Padding.Post :=
  Padding.spec (X86.Code.F.Padding_979ccbd7.placed h)
    (Spec.at_entry (X86.Code.F.From_elem_3d89b9f5.placed h) X86.Code.F.From_elem_3d89b9f5.entry_at
      (fromElemF64 h hlibc))
    (Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
      (keccak256KeccakF h))
    (memcpy h)

end

end X86.Pilot
