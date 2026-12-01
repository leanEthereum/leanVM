module

public import X86.Pilot.Program
public import X86.Pilot.SweepLProgram
public import X86.Pilot.SweepDProgram
public import X86.Pilot.NC37Tail
public import X86.Code.F.New_call_ccde8afd
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.F.Whir_induce_tensor_7ea3d1ab
public import X86.Code.F.Spec_extend_with_e5b0e19e
public import X86.Code.F.Try_map_d5110cf3
public import X86.Code.Placed

/-!
# `New_call_37` in the program

The pool task of `induce_basis`' tables (`New_call_37`) by `NC37Model.spec_of_rest`: `__rust_alloc`, `tensor`,
`spec_extend_with`, `try_map(reduce)` and `free` discharged, libc's allocator succeeding (`newCall37OfTail` takes the
query's tail, `NC37Model.TailP`, as a hypothesis; `newCall37` discharges it by `NC37Model.tail_of`).
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `induce_basis`' tables, given the query's tail: its contract at its address in the program. -/
theorem newCall37OfTail [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htail : NC37Model.TailP X86.Code.F.New_call_ccde8afd.offset) :
    Spec (Host.addrOf X86.Code.F.New_call_ccde8afd.offset) NC37Model.Pre NC37Model.Post :=
  have htn := Spec.at_entry (X86.Code.F.Whir_induce_tensor_7ea3d1ab.placed h) X86.Code.F.Whir_induce_tensor_7ea3d1ab.entry_at
    (whirInduceTensor h hlibc)
  NC37Model.spec_of_rest (X86.Code.F.New_call_ccde8afd.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (NC37Model.rest_of (X86.Code.F.New_call_ccde8afd.placed h) htn
      (NC37Model.s125 (X86.Code.F.New_call_ccde8afd.placed h) htn
        (Spec.at_entry (X86.Code.F.Spec_extend_with_e5b0e19e.placed h) X86.Code.F.Spec_extend_with_e5b0e19e.entry_at
          (specExtendWith2 h hlibc))) htail)

/-- The pool task of `induce_basis`' tables: its contract at its address in the program, its callees' contracts
(`__rust_alloc`, `tensor`, `spec_extend_with`, `try_map(reduce)`, `free`) discharged. -/
theorem newCall37 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_ccde8afd.offset) NC37Model.Pre NC37Model.Post :=
  newCall37OfTail h hlibc (NC37Model.tail_of (X86.Code.F.New_call_ccde8afd.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMap h)) hlibc.free)

end

end X86.Pilot
