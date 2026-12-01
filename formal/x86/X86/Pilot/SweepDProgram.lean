module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SpecExtendWith2
public import X86.Pilot.SpecExtendWith
public import X86.Code.F.Spec_extend_with_e5b0e19e
public import X86.Code.F.Spec_extend_with_c4986e68

/-!
# Sweep D in the program

`Vec<F64>::spec_extend_with` (`Spec_extend_with_2`) by `SpecExtendWith2.spec` and `Vec<F128>`'s (`Spec_extend_with`)
by `SpecExtendWith.spec`, both calling `Grow_amortized_2`, the growth path's contract from allocators that succeed
(`GrowNN`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<F64> as SpecExtendWith<F64>>::spec_extend_with` (`stable_pcs`'s copy, zeros): its contract at its address in
the program, libc's allocator succeeding. -/
theorem specExtendWith2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_with_e5b0e19e.offset) SpecExtendWith2.Pre SpecExtendWith2.Post :=
  SpecExtendWith2.spec (X86.Code.F.Spec_extend_with_e5b0e19e.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc))

/-- `<Vec<F128> as SpecExtendWith<F128>>::spec_extend_with` (`stable_pcs`'s copy): its contract at its address in
the program, libc's allocator succeeding. -/
theorem specExtendWith [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_with_c4986e68.offset) SpecExtendWith.Pre SpecExtendWith.Post :=
  SpecExtendWith.spec (X86.Code.F.Spec_extend_with_c4986e68.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc))

end

end X86.Pilot
