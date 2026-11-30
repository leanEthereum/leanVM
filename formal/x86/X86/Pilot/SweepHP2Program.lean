module

public import X86.Pilot.SweepHPProgram
public import X86.Pilot.FromSumsFree

/-!
# Sweep HP, part 2, in the program

`DeferredBytecodeClaim::from_sums` (`From_sums`) by `FromSums.spec`, its callees `eq_table_serial`
(`eqTableSerial`), `field::dot` (`fieldDot`) and libc's `free`.
-/

namespace X86.Pilot

@[expose] public section

/-- `DeferredBytecodeClaim::from_sums(point, sums)`: its contract at its address in the program. -/
theorem fromSums [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_sums.offset) FromSums.Pre FromSums.Post :=
  FromSums.spec (X86.Code.F.From_sums.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial.placed h) X86.Code.F.Multilinear_eq_table_serial.entry_at
      (eqTableSerial h hlibc))
    (Spec.at_entry (X86.Code.F.Field_dot.placed h) X86.Code.F.Field_dot.entry_at (fieldDot h)) hlibc.free

end

end X86.Pilot
