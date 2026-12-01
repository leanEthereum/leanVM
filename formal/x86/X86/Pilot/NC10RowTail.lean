module

public import X86.Pilot.NC10Stage2
public import X86.Pilot.NC10RowCuts
public import X86.Pilot.NC10RowWalks

/-!
# `New_call_10`'s row: the tail (`w393`)

R12 down by one, R13 a row on, RCX `staged`'s words left, R9 `i + 1`, four times the row up by four; to the next row's
head or the rows' end.
-/

namespace X86.Pilot.NC10RowTail

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowWalks

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A row's `Fix` and RBP give the stage's `Base`. -/
theorem _root_.X86.Pilot.NC10RowCuts.Fix.base {cv : Cv} {m : MachineData} {t j : Nat} {c p : BitVec 64} {i : Nat}
    {st : MachineState}
    (h : Fix cv m t j c p i st) (hbp : reg st.data .rbp = chE m t) : Base cv m t j c p st :=
  ⟨h.lo, h.hi, h.jlt, h.rsp, hbp, h.stg, h.frame, h.done, h.cur⟩

end

end X86.Pilot.NC10RowTail
