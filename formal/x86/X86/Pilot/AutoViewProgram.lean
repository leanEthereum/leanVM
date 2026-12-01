module

public import X86.Auto.ViewETabV
public import X86.Auto.ViewKOf
public import X86.Pilot.AutoEqTableSerialProgram
public import X86.Code.Placed

/-!
# View-native contracts in the program (X86/Auto)

`eq_table_serial` (`Auto.ETS.specV` of `eqTableSerialAuto`), `eq_table` (`Auto.ETab.specV`, `map_collect`'s contract
`Auto.ETab.MCSpec` a hypothesis, bridged by `Auto.ETW.specV`) and `KeccakOp::of` (`Auto.KOf.specV`) with their
contracts stated as views. The contracts of `eqTableSerialAuto`, `eqTableAuto(S)` and `keccakOpOf` are kept for their
users.
-/

namespace X86.Pilot

@[expose] public section

/-- **`multilinear::eq_table_serial`**, its contract as views. -/
theorem eqTableSerialAutoV [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.offset) Auto.ETS.PreV Auto.ETS.PostV :=
  Auto.ETS.specV (eqTableSerialAuto h hlibc)

/-- **`multilinear::eq_table`**, its contract as views, given `map_collect`'s. -/
theorem eqTableAutoV [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hmc : Auto.ETab.MCSpec D) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_522dbc3e.offset)
      (fun m => Auto.ETab.PreV D m ∧ Amb (EqTab.Z D (EqTableSerial.nOf m)) m) (Auto.ETab.PostV D) :=
  Auto.ETab.specV (X86.Code.F.Multilinear_eq_table_522dbc3e.placed h) hlibc.fsKept hlibc
    (Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.placed h)
      X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.entry_at (eqTableSerialAutoV h hlibc)) (Auto.ETW.specV hmc)

/-- **`KeccakOp::of(&op)`**, its contract as views. -/
theorem keccakOpOfV [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Of_6f595a76.offset) X86.Auto.KOf.PreV X86.Auto.KOf.PostV :=
  X86.Auto.KOf.specV (X86.Code.F.Of_6f595a76.placed h)

end

end X86.Pilot
