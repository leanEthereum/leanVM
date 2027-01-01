module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.TableSumcheck
import NativeRustcVm.Bus.Rep
public meta import Bridge.NativeRustcVmArm.Code.Vm.TableSumcheck

/-!
# `table_sumcheck`'s blocks, run by the symbolic executor

Region 0 the 1008-byte frame (the 912 bytes below the 96-byte save area): the stack argument of
`table_terms` (`0`), the challenges (`16`, thirty cubic slots), the sumcheck's `Option<EW>` and
then the weights (`736`), `table_terms`' `Option<EW>` (`880`), the saved registers (`912` on).

- `entryS` at the entry (`b0`: the prologue, heights' maximum, `bl memset`): region 1 the six
  heights (X1).
- `sF` in the frame (`b1`: the height bound; `b2`: `bl sumcheck`; `b3`: its result; `b4`, `b5`: the reverse's start;
  `b8`: `bl table_terms`; `b9`, `b10`: the final comparison; `b11`, `b12`: the exits).
- `revS` (`b6`, one swap): region 0 at X10-16 (left), region 1 at X9-16 (right).
- `busS` (`b7`: `bl table_weights`): region 1 the bus's result (X21).
-/

namespace NativeRustcVmArm.Tables.TableSumcheck

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableSumcheck
open NativeRustcVm.Bus (busBytes)

@[expose] public section

/-- At the entry: the frame (region 0) below SP, the heights (region 1) at X1. -/
def entryS : SState := init [(1008, true), (48, false)] (.ptr 0 1008) [(.X1, .ptr 1 0)]
/-- In the frame, SP at its base. -/
def sF : SState := init [(1008, true)] (.ptr 0 0)
/-- The two elements of the reverse loop; X10 and X9 point at their last limbs. -/
def revS : SState := init [(24, false), (24, false)] .sp [(.X10, .ptr 0 16), (.X9, .ptr 1 16)]
/-- In the frame, the bus's result (region 1) at X21. -/
def busS : SState := init [(1008, true), (lit% busBytes, false)] (.ptr 0 0) [(.X21, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 sF
sym_block run_b2 := exec b2 sF
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 sF
sym_block run_b5 := exec b5 sF
sym_block run_b6 := exec b6 revS
sym_block run_b7 := exec b7 busS
sym_block run_b8 := exec b8 sF
sym_block run_b9 := exec b9 sF
sym_block run_b10 := exec b10 sF
sym_block run_b11 := exec b11 sF
sym_block run_b12 := exec b12 sF

end NativeRustcVmArm.Tables.TableSumcheck
