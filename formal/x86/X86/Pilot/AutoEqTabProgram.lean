module

public import X86.Auto.ETab
public import X86.Pilot.AutoEqTableSerialProgram
public import X86.Code.Placed

/-!
# `multilinear::eq_table` in the program (X86/Auto)

`Multilinear_eq_table_522dbc3e` by `Auto.ETab.spec`: `eq_table_serial` by its program theorem
(`eqTableSerialAuto`), libc's allocator, `map_collect`'s contract (`Auto.ETab.MCSpec`, over `Auto.ETW`) a hypothesis.
The precondition is `EqTab.Pre` with `mul`'s table and `dispatch`'s statics apart from the output (`Auto.ETab.Pre`),
the postcondition `EqTab.Post` (`eqTableAuto`) or with the registry's exact change (`eqTableAutoS`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`multilinear::eq_table`** with the registry's change (`PostS`), given `map_collect`'s contract. -/
theorem eqTableAutoS [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hmc : Auto.ETab.MCSpec D) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_522dbc3e.offset)
      (fun m => Auto.ETab.Pre D m ∧ Amb (EqTab.Z D (EqTableSerial.nOf m)) m) (Auto.ETab.PostS D) :=
  Auto.ETab.spec (X86.Code.F.Multilinear_eq_table_522dbc3e.placed h) hlibc.fsKept hlibc
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.placed h)
      X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.entry_at (eqTableSerialAuto h hlibc)) hmc

/-- **`multilinear::eq_table`**: `EqTab.Post` from `Auto.ETab.Pre` with `Amb`, given `map_collect`'s contract. -/
theorem eqTableAuto [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hmc : Auto.ETab.MCSpec D) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_522dbc3e.offset)
      (fun m => Auto.ETab.Pre D m ∧ Amb (EqTab.Z D (EqTableSerial.nOf m)) m) (EqTab.Post D) :=
  (eqTableAutoS h hlibc hmc).post fun _ _ _ hq => hq.1

end

end X86.Pilot
