module

public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import NativeRustcVmArm.Layout.Common
public import Bridge.NativeRustcVmArm.Code.Vm.Ladder
public meta import Bridge.NativeRustcVmArm.Code.Vm.Ladder
public meta import NativeRustcVmArm.Layout.Common

/-!
# `ladder`'s blocks, run by the symbolic executor

`b0` checks the window (else `b13` stores the `None` tag), `b1` to `b9` pick the level count `n`
(`3` to `7`) from `μ` and the registers of the levels past the third, `b10` compares `n` with
`QUERY_LEVELS`' entry. `b11` saves X20 and X19 below SP and loads the first three query counts
from `QUERY_TABLE`'s entry, `b12` to `b21` the others the count asks for (zero for the rest), and
`b19` stores the result, restores X20 and X19, and returns.

Three environments, each from the machine state its first block starts in:
- `entryS` (at the entry, inside the window): region 0 the result (X0), region 1 the row
  `r - 1` of `QUERY_LEVELS` (`lvRow`, the address `b10` computes), `μ - 16` below `17`;
- `midS` (at `b11`): region 0 the result, region 1 the row of `QUERY_TABLE` (`qtRow`), region 2
  the 16 bytes below SP, X17 below `17`.
Outside the window, `outS`: region 0 the result.
-/

namespace NativeRustcVmArm.Layout.Ladder

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Ladder

@[expose] public section


/-- `r - 1`. -/
def rm1 : Sym := .bin .sub .W64 (.reg .X2) (.lit 1)
/-- `μ - 16`. -/
def mu16 : Sym := .bin .sub .W64 (.reg .X1) (.lit 16)
/-- Row `r - 1` of `QUERY_LEVELS`, as `b10` computes it. -/
def lvRow : Sym := .bin .add .W64 (.bin .mul .W64 rm1 (.lit 136)) (.label (itemLabel .queryLevels))
/-- Row X18 of `QUERY_TABLE`, as `b11` computes it. -/
def qtRow : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.reg .X18) (.lit 952)) (.label (itemLabel .queryTable))

/-- Outside the window: the result (region 0, X0). -/
def outS : SState := init [(184, false)] .sp [(.X0, .ptr 0 0)]

/-- At the entry, inside the window. -/
def entryS : SState :=
  init [(184, false), (136, false)] .sp [(.X0, .ptr 0 0)] [] [(mu16, 17)] [(lvRow, (1, 0))]

/-- At `b11`. -/
def midS : SState :=
  init [(184, false), (952, false), (16, true)] (.ptr 2 16) [(.X0, .ptr 0 0)] [] [(.reg .X17, 17)]
    [(qtRow, (1, 0))]

/-- The states the blocks of the window's paths start in, from `entryS`. -/
def s1 : SState := after b0 entryS
def s3 : SState := after b1 s1
def s5 : SState := after b3 s3
def s7 : SState := after b5 s5
def s10a : SState := after b2 s3
def s10b : SState := after b4 s5
def s10c : SState := after b6 s7
def s10d : SState := after b8 (after b7 s7)
def s10e : SState := after b9 (after b7 s7)

/-- The states of `b12` to `b21`, from `midS`. -/
def t11 : SState := after b11 midS
def t14 : SState := after b14 t11
def t16 : SState := after b16 t14
def t20 : SState := after b20 t16
/-- The states at `b19`, for `n = 3` to `7`. -/
def u3 : SState := after b18 (after b17 (after b12 t11))
def u4 : SState := after b18 (after b17 (after b15 t14))
def u5 : SState := after b18 (after b17 t16)
def u6 : SState := after b18 t20
def u7 : SState := after b21 t20

end

set_option Elab.async false

sym_block run_out := exec b0 outS
sym_block run_b13 := exec b13 (after b0 outS)
sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 s1
sym_block run_b2 := exec b2 s3
sym_block run_b3 := exec b3 s3
sym_block run_b4 := exec b4 s5
sym_block run_b5 := exec b5 s5
sym_block run_b6 := exec b6 s7
sym_block run_b7 := exec b7 s7
sym_block run_b8 := exec b8 (after b7 s7)
sym_block run_b9 := exec b9 (after b7 s7)
sym_block run_b10a := exec b10 s10a
sym_block run_b10b := exec b10 s10b
sym_block run_b10c := exec b10 s10c
sym_block run_b10d := exec b10 s10d
sym_block run_b10e := exec b10 s10e
sym_block run_b11 := exec b11 midS
sym_block run_b12 := exec b12 t11
sym_block run_b14 := exec b14 t11
sym_block run_b15 := exec b15 t14
sym_block run_b16 := exec b16 t14
sym_block run_b17a := exec b17 (after b12 t11)
sym_block run_b17b := exec b17 (after b15 t14)
sym_block run_b17c := exec b17 t16
sym_block run_b20 := exec b20 t16
sym_block run_b18a := exec b18 (after b17 (after b12 t11))
sym_block run_b18b := exec b18 (after b17 (after b15 t14))
sym_block run_b18c := exec b18 (after b17 t16)
sym_block run_b18d := exec b18 t20
sym_block run_b21 := exec b21 t20
sym_block run_b19a := exec b19 u3
sym_block run_b19b := exec b19 u4
sym_block run_b19c := exec b19 u5
sym_block run_b19d := exec b19 u6
sym_block run_b19e := exec b19 u7

end NativeRustcVmArm.Layout.Ladder
