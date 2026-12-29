module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.WhirLevels
public meta import Bridge.NativeRustcVmArm.Code.Vm.WhirLevels
public meta import NativeRustcVmArm.Whir.Common

/-!
# `whir_levels`'s blocks, run by the symbolic executor

Region 0 at entry and exit is the 112-byte frame. A fold call reads the ladder and the alpha count
(`foldS`); a next or final call reads the ladder and writes its stack argument (`argS`). The
dispatch branches read the new alpha count (`wS`). The eighth rung cannot be reached.
-/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.WhirLevels

@[expose] public section

/-- At the entry: the frame below SP. -/
def entryS : SState := init [(112, true)] (.ptr 0 112)
/-- The epilogues: the frame at SP. -/
def epiS : SState := init [(112, true)] (.ptr 0 0)
/-- Registers only. -/
def regsS : SState := init [] .sp
/-- The `α`s' count at X19 + 24. -/
def wS : SState := init [(32, false)] .sp [(.X19, .ptr 0 0)]
/-- Ladder and alpha-count loads before a fold call. -/
def foldS (n : Nat) (lv w : XReg) : SState :=
  init [(n, false), (32, false)] .sp [(lv, .ptr 0 0), (w, .ptr 1 0)]
/-- Outgoing stack slot and ladder reads before a next or final call. -/
def argS (n : Nat) : SState := init [(112, true), (n, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (foldS 24 .X4 .X6)
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 wS
sym_block run_b4 := exec b4 (argS 24)
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 (argS 48)
sym_block run_b8 := exec b8 (foldS 32 .X23 .X19)
sym_block run_b10 := exec b10 wS
sym_block run_b12 := exec b12 (argS 72)
sym_block run_b13 := exec b13 regsS
sym_block run_b15 := exec b15 (foldS 56 .X23 .X19)
sym_block run_b17 := exec b17 wS
sym_block run_b18 := exec b18 regsS
sym_block run_b19 := exec b19 (argS 96)
sym_block run_b20 := exec b20 regsS
sym_block run_b22 := exec b22 (foldS 80 .X23 .X19)
sym_block run_b24 := exec b24 wS
sym_block run_b25 := exec b25 regsS
sym_block run_b26 := exec b26 (argS 120)
sym_block run_b27 := exec b27 regsS
sym_block run_b29 := exec b29 (foldS 104 .X23 .X19)
sym_block run_b31 := exec b31 wS
sym_block run_b32 := exec b32 regsS
sym_block run_b33 := exec b33 (argS 144)
sym_block run_b34 := exec b34 regsS
sym_block run_b36 := exec b36 (foldS 128 .X23 .X19)
sym_block run_b38 := exec b38 wS
sym_block run_b39 := exec b39 regsS
sym_block run_b40 := exec b40 (argS 168)
sym_block run_b41 := exec b41 regsS
sym_block run_b43 := exec b43 (foldS 152 .X23 .X19)
sym_block run_b45 := exec b45 wS
sym_block run_b46 := exec b46 regsS
sym_block run_b48 := exec b48 regsS
sym_block run_b49 := exec b49 epiS

end NativeRustcVmArm.Whir.WhirLevels
