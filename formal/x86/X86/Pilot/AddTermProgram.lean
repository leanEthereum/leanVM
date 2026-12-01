module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.AddTermPush

/-! # `constraints::add_term` in the program, from allocators that succeed -/

namespace X86.Pilot.GrowNN

@[expose] public section

/-- `constraints::add_term`: its contract at its address in the program, `grow_one`'s copy for 24-byte elements
discharged, libc's allocator succeeding. -/
theorem constraintsAddTerm [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Constraints_add_term_8066f1a7.offset) AddTerm.Pre AddTerm.Post :=
  AddTerm.spec (X86.Code.F.Constraints_add_term_8066f1a7.placed h)
    (Spec.at_entry (X86.Code.F.Grow_one_b99442c3.placed h) X86.Code.F.Grow_one_b99442c3.entry_at
      (GrowNN.growOne_18 h hlibc))

end

end X86.Pilot.GrowNN
