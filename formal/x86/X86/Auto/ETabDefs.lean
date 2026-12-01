module

public import X86.Pilot.EqTabModel
public import X86.Pilot.FieldMul
public import X86.Cfg.EndStatement

/-!
# `multilinear::eq_table`'s contract for the verification-stabilized binary

The meaning and the frame are `EqTab`'s (`EqTab.Post D`: `eqTab r n` in a fresh live block, `EqTab.Z D n` bytes of
stack). The new code no longer multiplies inline: `eq_table_serial` and `map_collect`'s task call `lanes::x86::mul`,
which reads its own copy of `G_SPILL` (`FieldMul.tableAddr`). So the precondition is `EqTab.Pre D` with that table
too (`EqTab.Tbl`, as the three it already names), and `dispatch`'s statics apart from the output's header and that
table.
-/

namespace X86.Auto.ETab

open X86 X86.Pilot

@[expose] public section

variable [XHostV] [AllocModel]

open X86.End (numThreadsAddr inTaskAddr) in
/-- **The precondition**: `EqTab.Pre D`, `mul`'s table, and the statics `map_collect`'s `dispatch` reads apart from
the output's header and the table (the window and the blocks are apart from them by `Amb`). -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  old : EqTab.Pre D m
  tm : EqTab.Tbl D m FieldMul.tableAddr
  no : Apart numThreadsAddr 8 (EqTableSerial.outOf m) 24
  io : ¬ InRange (EqTableSerial.outOf m) 24 (inTaskAddr m)
  ti : ¬ InRange FieldMul.tableAddr 16 (inTaskAddr m)

/-- **The postcondition**: `EqTab.Post D`, and the registry gains the result's block alone (`Adds`: every other
entry kept, the block had none), which the recursion needs of its call. -/
def PostS (D : Nat) (m m' : MachineData) : Prop :=
  EqTab.Post D m m' ∧ Alloc.Adds m.dmem m'.dmem (EqTableSerial.blk m m') (EqTableSerial.szOf m)

/-- The return with `PostS`. -/
def RetS (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostS D m st.data

end

end X86.Auto.ETab
