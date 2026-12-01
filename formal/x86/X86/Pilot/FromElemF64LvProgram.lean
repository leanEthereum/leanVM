module

public import X86.Pilot.SweepGProgram
public import X86.Pilot.FromElemF64Lv

/-!
# `vec![F64::ZERO; n]` with the registry kept, in the program

`From_elem_3` by `FromElemF64.specLv`, its `spec_extend_with` (`Spec_extend_with_2`) by `SpecExtendWith2.specLv`,
libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<F64> as SpecExtendWith<F64>>::spec_extend_with`: `specExtendWith2` with every entry of the registry kept
for `n = 0`. -/
theorem specExtendWith2Lv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_with_e5b0e19e.offset) SpecExtendWith2.Pre SpecExtendWith2.PostLv :=
  SpecExtendWith2.specLv (X86.Code.F.Spec_extend_with_e5b0e19e.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc))

/-- `<F64 as SpecFromElem>::from_elem` (`stable_pcs`, the zero element) at its address: `fromElemF64` with every
entry of the registry kept but the new buffer's, libc's allocator succeeding. -/
theorem fromElemF64Lv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_elem_3d89b9f5.offset) FromElemF64.Pre FromElemF64.PostLv :=
  FromElemF64.specLv (X86.Code.F.From_elem_3d89b9f5.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_with_e5b0e19e.placed h) X86.Code.F.Spec_extend_with_e5b0e19e.entry_at
      (specExtendWith2Lv h hlibc))

end

end X86.Pilot
