module

public import X86.Pilot.Program
public import X86.Pilot.EqTabSpec
public import X86.Pilot.SweepHPProgram
public import X86.Pilot.SweepUProgram
public import X86.Code.F.Multilinear_eq_table_522dbc3e
public import X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
public import X86.Code.F.New_call_4da59e2b
public import X86.Pilot.EqSumsSpec
public import X86.Pilot.SweepN39Program
public import X86.Code.F.Multilinear_eq_sums_30834eaa
public import X86.Code.F.New_call_08289a04
public import X86.Code.Placed

/-!
# Sweep EQ in the program

`multilinear::eq_table` (`Multilinear_eq_table`) by `EqTab.spec`: `eq_table_serial`'s contract (`eqTableSerial`),
libc's allocator (`calloc` and `malloc` succeeding, `free`), `New_call_38`'s (`newCall38`) discharged, given
`dispatch`'s. `multilinear::eq_sums` (`Multilinear_eq_sums`) by `EqSums.spec`: `eq_table`'s (`eqTable`), libc's
`malloc` and `free`, `memset`, and its pool task's with the registry's effect (`eqSumsTaskR`) discharged, given
`dispatch`'s for allocating families.
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
