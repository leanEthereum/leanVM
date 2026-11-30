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
theorem basisEqPartRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hEqTableSerial : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) EqTableSerial.Pre EqTableSerial.Post) :
    Spec (Host.addrOf X86.Code.F.Basis_eq_part_396ddf76.offset) BasisEq.Pre BasisEq.PostRg :=
  BasisEq.specRg (X86.Code.F.Basis_eq_part_396ddf76.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.placed h) X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.entry_at
      (hEqTableSerial hlibc))
    (fromElemF128Rg h hlibc) (memcpy h) hlibc.free

end

end X86.Pilot
