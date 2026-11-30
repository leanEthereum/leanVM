module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.AddTermProgram
public import X86.Pilot.AddProd
public import X86.Code.F.Add_product

/-!
# Sweep Y2 in the program

`constraints::Form::add_product` (`Add_product`) by `AddProd.spec`: `grow_one`'s copy for 32-byte elements
(`Grow_one_15`) and `add_term` (`Constraints_add_term`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `constraints::Form::add_product` (`stable_lean_vm_core`): its contract at its address in the program, `grow_one`'s
and `add_term`'s discharged, libc's allocator succeeding. -/
theorem formAddProduct [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_product.offset) AddProd.Pre AddProd.Post :=
  AddProd.spec (X86.Code.F.Add_product.placed h)
    (Spec.at_entry (X86.Code.F.Grow_one_15.placed h) X86.Code.F.Grow_one_15.entry_at
      (GrowNN.growOne_16 h hlibc))
    (Spec.at_entry (X86.Code.F.Constraints_add_term.placed h) X86.Code.F.Constraints_add_term.entry_at
      (GrowNN.constraintsAddTerm h hlibc))

end

end X86.Pilot
