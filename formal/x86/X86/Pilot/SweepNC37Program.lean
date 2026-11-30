module

public import X86.Pilot.Program
public import X86.Pilot.SweepLProgram
public import X86.Pilot.SweepDProgram
public import X86.Pilot.NC37S125
public import X86.Code.F.New_call_37
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.F.Whir_induce_tensor
public import X86.Code.F.Spec_extend_with_2
public import X86.Code.Placed

/-!
# `New_call_37` in the program

The pool task of `induce_basis`' tables (`New_call_37`) by `NC37Model.spec_of_rest`: `__rust_alloc`, `tensor` and
`spec_extend_with` discharged, libc's allocator succeeding; the query's tail (`NC37Model.TailP`: `high`'s block, its
products, the frees, the slot) still a hypothesis.
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `induce_basis`' tables, given the query's tail: its contract at its address in the program. -/
theorem newCall37OfTail [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htail : NC37Model.TailP X86.Code.F.New_call_37.offset) :
    Spec (Host.addrOf X86.Code.F.New_call_37.offset) NC37Model.Pre NC37Model.Post :=
  have htn := Spec.at_entry (X86.Code.F.Whir_induce_tensor.placed h) X86.Code.F.Whir_induce_tensor.entry_at
    (whirInduceTensor h hlibc)
  NC37Model.spec_of_rest (X86.Code.F.New_call_37.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    (NC37Model.rest_of (X86.Code.F.New_call_37.placed h) htn
      (NC37Model.s125 (X86.Code.F.New_call_37.placed h) htn
        (Spec.at_entry (X86.Code.F.Spec_extend_with_2.placed h) X86.Code.F.Spec_extend_with_2.entry_at
          (specExtendWith2 h hlibc))) htail)

end

end X86.Pilot
