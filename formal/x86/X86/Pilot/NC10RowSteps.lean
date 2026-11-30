module

public import X86.Pilot.NC10Row
public import X86.Pilot.NC10RowCnt
public import X86.Pilot.NC10RowPad
public import X86.Pilot.NC10RowOp

/-!
# `New_call_10`'s row: the steps proved

`Tail393` (any row model, given `BPc`); `Cnt208`, `Pad116`, `Row116` and `Op170` (the Rust model `rcv`, given `BP`, the
row's precondition: `BPc`, `BPr`, the switch tables `BPt`, the stack's alignment for `memcpy`).
-/

namespace X86.Pilot.NC10RowSteps

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab

@[expose] public section

variable [AllocModel] [XHost]

/-- **The row's precondition**: the stage's, the row's, the switch tables, the stack's alignment at the entry. -/
def BP (m : MachineData) : Prop := BPc m ∧ BPr m ∧ BPt m ∧ (rspOf m).toNat % 16 = 8

theorem tail393 {k : Nat} (hp : Placed code k) {cv : Cv} {BP : MachineData → Prop} (hc : ∀ m, BP m → BPc m) :
    Tail393 k cv BP := fun m hpre hbp _ _ _ _ _ _ h => NC10RowTail.s393 hp hpre (hc m hbp) h

theorem cnt208 {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} (hc : ∀ m, BP m → BPc m)
    (hr : ∀ m, BP m → BPr m) : Cnt208 k rcv BP := fun m hpre hbp _ _ _ _ _ _ _ h =>
  NC10RowCnt.s208 hp hpre (hc m hbp) (hr m hbp) h

theorem pad116 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Pad116 k rcv BP := fun _ hpre hbp _ _ _ _ _ _ h hR =>
  Eventually.bind (NC10RowHead.s116 hp hpre hbp.1 hbp.2.1 h) fun _ h1 => h1.elim
    (fun h1 => NC10RowPad.s283 hp hmc hpre hbp.1 hbp.2.1 hbp.2.2.2 h1.1 hR) fun h1 => absurd hR (Nat.not_le.mpr h1.2)

theorem row116 {k : Nat} (hp : Placed code k) : Row116 k rcv BP := fun _ hpre hbp _ _ _ _ _ _ h hR =>
  Eventually.bind (NC10RowHead.s116 hp hpre hbp.1 hbp.2.1 h) fun _ h1 => h1.elim
    (fun h1 => absurd h1.2 (Nat.not_le.mpr hR)) fun h1 =>
      Eventually.bind (NC10RowTrace.s129 hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h1.1 h1.2) fun _ h2 =>
        NC10RowTrace.s157 hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h2

theorem op170 {k : Nat} (hp : Placed code k) : Op170 k rcv BP := fun _ hpre hbp _ _ _ _ _ _ _ h =>
  NC10RowOp.s170 hp hpre hbp.1 hbp.2.1 hbp.2.2.1 h

end

end X86.Pilot.NC10RowSteps
