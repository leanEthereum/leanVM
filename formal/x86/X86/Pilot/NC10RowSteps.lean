module

public import X86.Pilot.NC10Row
public import X86.Pilot.NC10RowCnt
public import X86.Pilot.NC10RowHead
public import X86.Pilot.NC10RowOp

/-!
# `New_call_10`'s row: the steps proved

`Tail393` (any row model, given `BPc`); `Cnt208`, `Pad116`, `Row116` and `Op170` (the Rust model `rcv`, given `BP`, the
row's precondition: `BPc`, `BPr`, the switch tables `BPt`, the stack's alignment for `memcpy`).
-/

namespace X86.Pilot.NC10RowSteps

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The row's precondition**: the stage's, the row's, the switch tables, the stack's alignment at the entry. -/
def BP (m : MachineData) : Prop := BPc m ∧ BPr m ∧ BPt m ∧ (rspOf m).toNat % 16 = 8

end

end X86.Pilot.NC10RowSteps
