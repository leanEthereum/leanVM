module

public import X86.Pilot.SweepHP2Program
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.BasisEqEnd
public import X86.Pilot.NC36Spec

/-!
# Sweep HP, part 3, in the program

`stack_open::basis::eq_part` (`Basis_eq_part`) by `BasisEq.spec`, its callees `eq_table_serial` (`eqTableSerial`),
`<F128 as SpecFromElem>::from_elem` (`fromElemF128Lv`), `memcpy` and libc's `free`; `initial_basis`' claim blocks
pool task (`New_call_36`) by `NC36Model.spec`, its callee `eq_part`.
-/

namespace X86.Pilot

@[expose] public section

/-- `stack_open::basis::eq_part(point, offset, bits)`: its contract at its address in the program. -/
theorem basisEqPart [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hEqTableSerial : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) EqTableSerial.Pre EqTableSerial.Post) :
    Spec (Host.addrOf X86.Code.F.Basis_eq_part_396ddf76.offset) BasisEq.Pre BasisEq.Post :=
  BasisEq.spec (X86.Code.F.Basis_eq_part_396ddf76.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.placed h) X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.entry_at
      (hEqTableSerial hlibc))
    (fromElemF128Lv h hlibc) (memcpy h) hlibc.free

/-- `initial_basis`' claim blocks pool task (`parallel::map_collect` of `ClaimBlocks`): its contract at its address in
the program. -/
theorem newCall36 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hEqTableSerial : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) EqTableSerial.Pre EqTableSerial.Post) :
    Spec (Host.addrOf X86.Code.F.New_call_260288c3.offset) NC36Model.Pre NC36Model.Post :=
  NC36Model.spec (X86.Code.F.New_call_260288c3.placed h)
    (Spec.at_entry (X86.Code.F.Basis_eq_part_396ddf76.placed h) X86.Code.F.Basis_eq_part_396ddf76.entry_at (basisEqPart (hEqTableSerial := hEqTableSerial) h hlibc))

end

end X86.Pilot
