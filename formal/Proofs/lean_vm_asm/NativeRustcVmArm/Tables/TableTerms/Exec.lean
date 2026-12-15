module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.TableTerms
public meta import Bridge.NativeRustcVmArm.Code.Vm.TableTerms

/-!
# `table_terms`'s blocks, run by the symbolic executor

Region 0 is the 384-byte frame. The saved arguments occupy `16` to `56`, the saved
low and middle sum limbs are at `72` and `64`, and the weight and height pointers
are at `80` and `88`. The constraint, form, and scratch results begin at `96`,
`168`, and `264`; saved registers begin at `288`.

The entry includes the stack arguments at `384` and `392`. The other regions
are the current `TABLES` entry (`b1`, `b4`, `b5`), the current evaluation
(`b2`, `b11`), the three form buffers (`b6`–`b8`), the height (`b11`), and the
32-byte option result (`b14`, `b15`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableTerms

@[expose] public section

/-- At the entry: the frame and the stack arguments. -/
def entryS : SState := init [(400, true)] (.ptr 0 384)
/-- At the loop head. -/
def tabS : SState := init [(384, true), (40, false)] (.ptr 0 0) [] [] [] [(.reg .X26, (1, 8))]
/-- At `b2`. -/
def evS : SState := init [(384, true), (4024, false)] (.ptr 0 0) [] [] [] [(.reg .X27, (1, 0))]
/-- At `b4`, `b5`. -/
def tab19S : SState := init [(384, true), (40, false)] (.ptr 0 0) [] [] [] [(.reg .X19, (1, 8))]
/-- At `b6` to `b8`. -/
def formS : SState :=
  init [(384, true), (23736, false)] (.ptr 0 0) [] [] [] [(.reg .X20, (1, 0))]
/-- At `b9`, where X22 points to the form results in the frame. -/
def dotFormsS : SState :=
  init [(384, true)] (.ptr 0 0) [] [] [] [(.reg .X22, (0, 168))]
/-- At `b11`. -/
def ptS : SState := init [(384, true), (4024, false), (8, false)] (.ptr 0 0) [] [] []
  [(.reg .X27, (1, 0)), (.load 0 88 8, (2, 0))]
/-- At `b14`, `b15`. -/
def outS : SState := init [(384, true), (32, false)] (.ptr 0 0) [] [] [] [(.load 0 16 8, (1, 0))]
/-- In the frame. -/
def sF : SState := init [(384, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 tabS
sym_block run_b2 := exec b2 evS
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 tab19S
sym_block run_b5 := exec b5 tab19S
sym_block run_b6 := exec b6 formS
sym_block run_b7 := exec b7 formS
sym_block run_b8 := exec b8 formS
sym_block run_b9 := exec b9 dotFormsS
sym_block run_b10 := exec b10 sF
sym_block run_b11 := exec b11 ptS
sym_block run_b12 := exec b12 sF
sym_block run_b13 := exec b13 sF
sym_block run_b14 := exec b14 outS
sym_block run_b15 := exec b15 outS
sym_block run_b16 := exec b16 sF

end NativeRustcVmArm.Tables.TableTerms
