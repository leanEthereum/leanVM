module

public import X86.Pilot.NC10Stage2Col

/-!
# `New_call_10`'s stage: the stage head to the rows loop (`w86`)

The stage's row count `min 64 (len - 64 j)` and the rows loop's words; the first row's head.
-/

namespace X86.Pilot.NC10Stage2Head

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols
open X86.Pilot.NC10Stage2Kit X86.Pilot.NC10Stage2Col

@[expose] public section

theorem shl6 (j : Nat) (h : 64 * j < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * j) := by
  rw [X86.Pilot.HashMany.shlN _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  congr 1
  simp only [Nat.reducePow]
  omega

/-- The stage's row count as `w86` computes it. -/
def slS : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))
  (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))

variable [AllocModel] [XHostV]

/-- The stage head's environment: the frame, column 0's chunk entry, the width. -/
abbrev E86 (d m : MachineData) (t : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (chP m t, 16), (widthP m, 8)] (fun _ => 0) 0

end

end X86.Pilot.NC10Stage2Head
