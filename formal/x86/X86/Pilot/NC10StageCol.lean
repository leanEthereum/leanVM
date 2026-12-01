module

public import X86.Pilot.NC10StageCols

/-!
# `New_call_10`'s stage: a column's head through the division to its rows loop (`w414`, `DIV`, `w428`)

The division is `staged`'s length by the width (`chunks(width)`'s count, 64): its count is the stage's rows.
-/

namespace X86.Pilot.NC10StageCol

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols

@[expose] public section

variable [AllocModel] [XHostV]

/-- The column walk's environment: the frame, column `q`'s chunk entry, the width. -/
abbrev EC (d m : MachineData) (t q : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (chP m t + BitVec.ofNat 64 (16 * q), 16), (widthP m, 8)] (fun _ => 0) 0

/-- The rows `w428` copies: the stage's rows, capped by the chunk count. -/
def ax428 : Sym := .ite (.cmp .ult .W64 (.load 0 56 8) qS) (.load 0 56 8) qS

end

end X86.Pilot.NC10StageCol
