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

/-- The selected root's offset from the transcript is `48 * X2`. -/
def rootSym : Sym := mkBin .add .W64 (mkBin .mul .W64 (.reg .X2) (.lit 48)) (.reg .X1)

def enterS : SState := init [(frameBytes, true), (728, false)] (.ptr 0 frameBytes) [(.X1, .ptr 1 0)]

def rootS : SState := init [(432, false)] .sp (aliases := [(rootSym, (0, 0))])

def readRootS : SState := init [(frameBytes, true), (432, false)] (.ptr 0 0) [(.X8, .ptr 1 0)]

def sortS : SState := init [(8, false)] .sp [(.X24, .ptr 0 0)]

def rejectS : SState := init [(8, false)] .sp [(.X19, .ptr 0 0)]

def rowsS : SState := init [(728, false)] .sp [(.X21, .ptr 0 0)]

/-- The current position slot read by the leaf loop. -/
def leafPos : Sym :=
  mkBin .sub .W64 (mkBin .add .W64 (.reg .X25) (mkUn (.shift .LSL 3) .W64 (.reg .X4))) (.lit 1784)

def leafReadS : SState := init [(frameBytes, true), (8, false)] (.ptr 0 0)
  (aliases := [(leafPos, (1, 0))])

def leafStoreS : SState := init [(frameBytes, true), (40, false)] (.ptr 0 0) [(.X26, .ptr 1 8)]

def digestS : SState := init [(32, false)] .sp [(.X9, .ptr 0 24)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 enterS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 rootS
sym_block run_b3 := exec b3 readRootS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 sortS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 rowsS
sym_block run_b11 := exec b11 rowsS
sym_block run_b12 := exec b12 frameS
sym_block run_b13 := exec b13 regsS
sym_block run_b14 := exec b14 leafReadS
sym_block run_b15 := exec b15 leafStoreS
sym_block run_b16 := exec b16 regsS
sym_block run_b17 := exec b17 frameS
sym_block run_b18 := exec b18 regsS
sym_block run_b19 := exec b19 regsS
sym_block run_b20 := exec b20 regsS
sym_block run_b21 := exec b21 regsS
sym_block run_b22 := exec b22 regsS
sym_block run_b23 := exec b23 rejectS
sym_block run_b24 := exec b24 frameS
sym_block run_b25 := exec b25 frameS
sym_block run_b26 := exec b26 regsS
sym_block run_b27 := exec b27 frameS
sym_block run_b28 := exec b28 digestS
sym_block run_b29 := exec b29 digestS
sym_block run_b30 := exec b30 digestS
sym_block run_b31 := exec b31 digestS
sym_block run_b32 := exec b32 regsS
sym_block run_b33 := exec b33 frameS
sym_block run_b34 := exec b34 regsS

end NativeRustcVmArm.Sumcheck.QueryOpenings
