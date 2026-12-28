module

public import NativeRustcVmArm.Top.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.TStateQueryOpenings
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateQueryOpenings
public meta import NativeRustcVmArm.Top.Frame

/-!
# The AArch64 `TState::query_openings` blocks

The 208-byte frame saves the callee-saved registers and X30 and holds the root's hash,
the result's `Rows` descriptor and the current leaf digest. Each symbolic block starts
with regions for just the bytes it reads or writes.
-/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings

@[expose] public section

abbrev frameBytes : Nat := 208

def regsS : SState := init [] .sp

def frameS : SState := init [(frameBytes, true)] (.ptr 0 0)

/-- The prologue's saved slots, in increasing order. -/
def slots : List (Nat × XReg) :=
  [(112, .X29), (120, .X30), (128, .X28), (136, .X27), (144, .X26), (152, .X25),
    (160, .X24), (168, .X23), (176, .X22), (184, .X21), (192, .X20), (200, .X19)]

/-- The selected root's offset from the transcript is `56 * X2`. -/
def rootSym : Sym := mkBin .add .W64 (mkBin .mul .W64 (.reg .X2) (.lit 56)) (.reg .X1)

def checkRootS : SState := init [(728, false)] .sp [(.X1, .ptr 0 0)]

def enterS : SState := init [(frameBytes, true), (440, false)] (.ptr 0 frameBytes)
  (aliases := [(rootSym, (1, 0))])

def readRootS : SState := init [(frameBytes, true), (440, false)] (.ptr 0 0) [(.X8, .ptr 1 0)]

def sortS : SState := init [(8, false)] .sp [(.X22, .ptr 0 0)]

def rejectS : SState := init [(8, false)] .sp [(.X0, .ptr 0 0)]

def checkRowsS : SState := init [(728, false)] .sp [(.X29, .ptr 0 0)]

def readRowsS : SState := init [(728, false)] .sp [(.X9, .ptr 0 0)]

/-- The current position slot read by the leaf loop. -/
def leafPos : Sym :=
  mkBin .sub .W64 (mkBin .add .W64 (.reg .X23) (mkUn (.shift .LSL 3) .W64 (.reg .X4))) (.lit 1808)

def leafReadS : SState := init [(frameBytes, true), (8, false)] (.ptr 0 0)
  (aliases := [(leafPos, (1, 0))])

def leafStoreS : SState := init [(frameBytes, true), (40, false)] (.ptr 0 0) [(.X24, .ptr 1 8)]

def digestS : SState := init [(frameBytes, true), (32, false)] (.ptr 0 0) [(.X9, .ptr 1 24)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 checkRootS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 enterS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 readRootS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 sortS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 rejectS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 checkRowsS
sym_block run_b13 := exec b13 readRowsS
sym_block run_b14 := exec b14 frameS
sym_block run_b15 := exec b15 regsS
sym_block run_b16 := exec b16 leafReadS
sym_block run_b17 := exec b17 leafStoreS
sym_block run_b18 := exec b18 regsS
sym_block run_b19 := exec b19 frameS
sym_block run_b20 := exec b20 regsS
sym_block run_b21 := exec b21 regsS
sym_block run_b22 := exec b22 regsS
sym_block run_b23 := exec b23 regsS
sym_block run_b24 := exec b24 regsS
sym_block run_b25 := exec b25 rejectS
sym_block run_b26 := exec b26 frameS
sym_block run_b27 := exec b27 frameS
sym_block run_b28 := exec b28 regsS
sym_block run_b29 := exec b29 regsS
sym_block run_b30 := exec b30 digestS
sym_block run_b31 := exec b31 digestS
sym_block run_b32 := exec b32 digestS
sym_block run_b33 := exec b33 digestS
sym_block run_b34 := exec b34 regsS
sym_block run_b35 := exec b35 frameS
sym_block run_b36 := exec b36 regsS

end NativeRustcVmArm.Sumcheck.QueryOpenings
