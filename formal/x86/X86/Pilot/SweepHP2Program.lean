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
theorem fromSums [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hEqTableSerial : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) EqTableSerial.Pre EqTableSerial.Post) :
    Spec (Host.addrOf X86.Code.F.From_sums_9778c5b9.offset) FromSums.Pre FromSums.Post :=
  FromSums.spec (X86.Code.F.From_sums_9778c5b9.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.placed h) X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.entry_at
      (hEqTableSerial hlibc))
    (Spec.at_entry (X86.Code.F.Field_dot_132b9ce2.placed h) X86.Code.F.Field_dot_132b9ce2.entry_at (fieldDot h)) hlibc.free

end

end X86.Pilot
