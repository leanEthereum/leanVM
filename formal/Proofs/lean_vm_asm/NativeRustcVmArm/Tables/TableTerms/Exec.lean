module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TableTerms
import NativeRustcVm.Tables.Rep
public meta import Bridge.NativeRustcVmArm.Code.Vm.TableTerms

/-!
# `table_terms`'s blocks, run by the symbolic executor

Region 0 is the 272-byte frame. The saved arguments occupy `16` to `56` (`out`, the form powers,
the point and its length, the `TState`), the three form values `56` to `128`, the weighted sum
`128`, the scratch result of `evaluate` and `dot` `152`; saved registers begin at `176`.

The entry includes the stack argument at `272`. The other regions are the current `TABLES` entry
(`b1`, at `TABLES` plus X26, `tabAddr`), the current evaluation (`b2`, `b9`), the three form
buffers (`b4` to `b6`), the height (`b9`), and the 32-byte option result (`b12`, `b13`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm.Layout (formBufBytes)
open NativeRustcVm.Tables (tableEvalBytes)

@[expose] public section

/-- `TABLES`' label. -/
abbrev tablesL : Label := NativeRustcVmArm.Vm.Symbols.rodata10Label

/-- The address `b1` loads the width from: `TABLES` plus X26. -/
def tabAddr : Sym := .bin .add .W64 (.label tablesL) (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X26))

/-- At the entry: the frame and the stack argument. -/
def entryS : SState := init [(280, true)] (.ptr 0 272)
/-- At the loop head (`b1`): the table's entry, its width at byte `8`. -/
def tabS : SState := init [(272, true), (32, false)] (.ptr 0 0) [] [] [] [(tabAddr, (1, 8))]
/-- At `b2`: the table's evaluations' entry at X27. -/
def evS : SState := init [(272, true), (lit% tableEvalBytes, false)] (.ptr 0 0) [] [] [] [(.reg .X27, (1, 0))]
/-- At `b4` to `b6`: the table's three forms at X21. -/
def formS : SState :=
  init [(272, true), (lit% (3 * formBufBytes), false)] (.ptr 0 0) [] [] [] [(.reg .X21, (1, 0))]
/-- At `b7`, where X23 points to the form values in the frame. -/
def dotFormsS : SState := init [(272, true)] (.ptr 0 0) [] [] [] [(.reg .X23, (0, 56))]
/-- At `b9`: the evaluations' entry at X27, the height at X22. -/
def ptS : SState := init [(272, true), (lit% tableEvalBytes, false), (8, false)] (.ptr 0 0) [] [] []
  [(.reg .X27, (1, 0)), (.reg .X22, (2, 0))]
/-- At `b12`, `b13`: `out`, the word at `16`. -/
def outS : SState := init [(272, true), (32, false)] (.ptr 0 0) [] [] [] [(.load 0 16 8, (1, 0))]
/-- In the frame. -/
def sF : SState := init [(272, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 tabS
sym_block run_b2 := exec b2 evS
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 formS
sym_block run_b5 := exec b5 formS
sym_block run_b6 := exec b6 formS
sym_block run_b7 := exec b7 dotFormsS
sym_block run_b8 := exec b8 sF
sym_block run_b9 := exec b9 ptS
sym_block run_b10 := exec b10 sF
sym_block run_b11 := exec b11 sF
sym_block run_b12 := exec b12 outS
sym_block run_b13 := exec b13 outS
sym_block run_b14 := exec b14 sF

end NativeRustcVmArm.Tables.TableTerms
