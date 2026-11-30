module

public import X86.Pilot.NC36RgSpec

/-!
# The claim blocks task keeping the registry's invariant, in the program

`New_call_36` by `NC36Model.specRg` over `eq_part`'s `basisEqPartRg`.
-/

namespace X86.Pilot

@[expose] public section

/-- `initial_basis`' claim blocks pool task: `newCall36`, and `RegInv` kept. -/
theorem newCall36Rg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hEqTableSerial : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) EqTableSerial.Pre EqTableSerial.Post) :
    Spec (Host.addrOf X86.Code.F.New_call_260288c3.offset) NC36Model.Pre NC36Model.PostRg :=
  NC36Model.specRg (X86.Code.F.New_call_260288c3.placed h)
    (Spec.at_entry (X86.Code.F.Basis_eq_part_396ddf76.placed h) X86.Code.F.Basis_eq_part_396ddf76.entry_at (basisEqPartRg (hEqTableSerial := hEqTableSerial) h hlibc))

end

end X86.Pilot
