module

public import X86.Pilot.Program
public import X86.Pilot.SweepDProgram
public import X86.Pilot.FromElemF128
public import X86.Pilot.FromElemF64
public import X86.Pilot.FromIter2
public import X86.Code.F.From_elem_7ea7f35c
public import X86.Code.F.From_elem_3d89b9f5
public import X86.Code.F.From_iter_c8371441

/-!
# Sweep G in the program

`vec![F128::ZERO; n]` (`From_elem_2`) by `FromElemF128.spec` and `vec![F64::ZERO; n]` (`From_elem_3`) by
`FromElemF64.spec`: `__rust_alloc` and `spec_extend_with` discharged, libc's allocator succeeding.
`Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter` (`From_iter_2`) by `FromIter2.spec`.
-/

namespace X86.Pilot

@[expose] public section

/-- `<F128 as SpecFromElem>::from_elem` (`stable_pcs`, the zero element): its contract at its address in the program,
libc's allocator succeeding. -/
theorem fromElemF128 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_elem_7ea7f35c.offset) FromElemF128.Pre FromElemF128.Post :=
  FromElemF128.spec (X86.Code.F.From_elem_7ea7f35c.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_with_c4986e68.placed h) X86.Code.F.Spec_extend_with_c4986e68.entry_at
      (specExtendWith h hlibc))

/-- `<F64 as SpecFromElem>::from_elem` (`stable_pcs`, the zero element): its contract at its address in the program,
libc's allocator succeeding. -/
theorem fromElemF64 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_elem_3d89b9f5.offset) FromElemF64.Pre FromElemF64.Post :=
  FromElemF64.spec (X86.Code.F.From_elem_3d89b9f5.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_with_e5b0e19e.placed h) X86.Code.F.Spec_extend_with_e5b0e19e.entry_at
      (specExtendWith2 h hlibc))

/-- `Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter` over 64-byte pairs (`aggregation::node`): its contract at its
address in the program, given a `malloc` and a `posix_memalign` that succeed. -/
theorem fromIter2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_iter_c8371441.offset) FromIter2.Pre FromIter2.Post :=
  FromIter2.spec (X86.Code.F.From_iter_c8371441.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))

end

end X86.Pilot
