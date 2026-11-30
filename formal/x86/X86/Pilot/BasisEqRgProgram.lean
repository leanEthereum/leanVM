module

public import X86.Pilot.SweepHP3Program
public import X86.Pilot.BasisEqRgEnd

/-!
# `eq_part` keeping the registry's invariant, in the program

`stack_open::basis::eq_part` by `BasisEq.specRg`: `basisEqPart`'s contract with `Alloc.RegInv` kept.
-/

namespace X86.Pilot

@[expose] public section

/-- `stack_open::basis::eq_part(point, offset, bits)`: `basisEqPart`, and `RegInv` kept. -/
theorem basisEqPartRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Basis_eq_part.offset) BasisEq.Pre BasisEq.PostRg :=
  BasisEq.specRg (X86.Code.F.Basis_eq_part.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial.placed h) X86.Code.F.Multilinear_eq_table_serial.entry_at
      (eqTableSerial h hlibc))
    (fromElemF128Rg h hlibc) (memcpy h) hlibc.free

end

end X86.Pilot
