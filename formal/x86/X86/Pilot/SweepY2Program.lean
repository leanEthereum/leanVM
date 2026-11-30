module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.AddTermProgram
public import X86.Pilot.AddProd
public import X86.Code.F.Add_product

/-!
# Sweep Y2 in the program

`constraints::Form::add_product` (`Add_product`) by `AddProd.spec`: `grow_one`'s copy for 32-byte elements
(`Grow_one_16`) and `add_term` (`Constraints_add_term`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `constraints::Form::add_product` (`stable_lean_vm_core`): its contract at its address in the program, `grow_one`'s
and `add_term`'s discharged, libc's allocator succeeding. -/
theorem formAddProduct [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Add_product.offset) AddProd.Pre AddProd.Post :=
  AddProd.spec (X86.Code.F.Add_product.placed h)
    (Spec.at_entry (X86.Code.F.Grow_one_16.placed h) X86.Code.F.Grow_one_16.entry_at
      (GrowNN.growOne_16 h hmal hpm hrl hfree))
    (Spec.at_entry (X86.Code.F.Constraints_add_term.placed h) X86.Code.F.Constraints_add_term.entry_at
      (GrowNN.constraintsAddTerm h hmal hpm hrl hfree))

end

end X86.Pilot
