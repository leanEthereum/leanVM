module

public import X86.Pilot.NC10StageKit
public import X86.Pilot.NC10StageWalks
public import X86.Cfg.Tac2

/-!
# `New_call_10`'s stage: the rows' end to the column loop (`w404`)
-/

namespace X86.Pilot.NC10StageCols

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks

@[expose] public section

/-- A register a walk keeps. -/
theorem kreg [Labels] {d0 : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {d : MachineData} (hm : Match (Env.ofMachine d0 R vars ret) S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = d0.regs.get64 q := by
  rw [reg_of hm (beq_iff_eq.mp (List.all_eq_true.mp h q hq))]
  rfl

variable [AllocModel] [XHostV]

/-- The environment of a walk over the frame alone. -/
abbrev EG (d : MachineData) (m : MachineData) : Env := Env.ofMachine d [(G m, 392)] (fun _ => 0) 0

end

end X86.Pilot.NC10StageCols
