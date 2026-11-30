module

public import X86.Pilot.StackOpenBasis530
public import X86.Pilot.StackOpenBasis508
public import X86.Pilot.StackOpenBasis496
public import X86.Pilot.BasisEqRgProgram
public import X86.Pilot.ImageFacts2
public import X86.Pilot.Program
public import X86.Code.F.Stack_open_open

/-!
# The claims' rows' loop in the program

At `Stack_open_open`'s address: `stackOpenB479` (a claim's row, cut 479 to the next claim's, the rings' loop or
cut 733), from `h479` (`eq_part` by `basisEqPartRg`), `h496`, `h508` (`field::mul` by `fieldMul`), `h525` (`free`).
-/

namespace X86.Pilot

@[expose] public section

/-- **A claim's row** (cut 479 to the next claim's, the rings' loop or cut 733) in the program. -/
theorem stackOpenB479 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) :
    StackOpenBasis.B479 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b479
    (StackOpenBasis.h479 (X86.Code.F.Stack_open_open.placed h) hK
      (Spec.at_entry (X86.Code.F.Basis_eq_part.placed h) X86.Code.F.Basis_eq_part.entry_at (basisEqPartRg h hlibc)))
    (StackOpenBasis.h496 (X86.Code.F.Stack_open_open.placed h))
    (StackOpenBasis.h508 (X86.Code.F.Stack_open_open.placed h) hal.fieldMul
      (Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)))
    (StackOpenBasis.h525 (X86.Code.F.Stack_open_open.placed h) hlibc.free)

end

end X86.Pilot
