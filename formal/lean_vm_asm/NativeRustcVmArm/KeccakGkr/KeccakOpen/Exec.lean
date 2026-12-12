module

public import Elf.Arm.Sym
public import NativeRustcVmArm.Code.Vm.KeccakOpen
public meta import NativeRustcVmArm.Code.Vm.KeccakOpen

/-! Symbolic blocks for the batched `keccak_open`, including window updates of the second row. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakOpen

@[expose] public section

/-- The prologue's frame before and after the stack adjustment. -/
def entryS : SState := init [(272, true)] (.ptr 0 272)
def epiS : SState := init [(272, true)] (.ptr 0 0)
def bodyS : SState := init [(296, true)] (.ptr 0 0)
def regsS : SState := init [] .sp

def shl4 (s : Sym) : Sym := .un (.shift .LSL 4) .W64 s

def claimValueS : SState := init [(272, true), (16, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]

def outS : SState := init [(272, true), (8, false)] (.ptr 0 0) [(.X28, .ptr 1 0)]

def claimS (o : Nat) : SState :=
  init [(272, true), (768, false)] (.ptr 0 0) [] [] [] [(.load 0 o 8, (1, 0))]

def inputWeightS : SState :=
  init [(272, true), (16, false)] (.ptr 0 0) [] [] []
    [(.bin .add .W64 (.load 0 56 8) (shl4 (.reg .X9)), (1, 0))]

def recordS : SState := init [(64, false)] .sp [(.X20, .ptr 0 0)]

def firstSlotS : SState :=
  init [(272, true), (64, false), (16, false)] (.ptr 0 0) [(.X20, .ptr 1 0)] [] []
    [(.bin .add .W64 (.reg .X28) (shl4 (.load 1 0 8)), (2, 0))]

def secondSlotS : SState :=
  init [(272, true), (64, false), (16, false)] (.ptr 0 0) [] [] []
    [(.load 0 80 8, (1, 0)), (.bin .add .W64 (.load 0 88 8) (shl4 (.load 1 32 8)), (2, 0))]

def bitS (r : XReg) : SState := init [(16, false)] .sp [(r, .ptr 0 0)]

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 regsS
sym_block e2 := exec b2 regsS
sym_block e3 := exec b3 bodyS
sym_block e4 := exec b4 claimValueS
sym_block e5 := exec b5 bodyS
sym_block e6 := exec b6 outS
sym_block e7 := exec b7 bodyS
sym_block e8 := exec b8 bodyS
sym_block e9 := exec b9 regsS
sym_block e10 := exec b10 regsS
sym_block e11 := exec b11 (claimS 144)
sym_block e12 := exec b12 (claimS 120)
sym_block e13 := exec b13 bodyS
sym_block e14 := exec b14 regsS
sym_block e15 := exec b15 bodyS
sym_block e16 := exec b16 regsS
sym_block e17 := exec b17 bodyS
sym_block e18 := exec b18 regsS
sym_block e19 := exec b19 bodyS
sym_block e20 := exec b20 regsS
sym_block e21 := exec b21 epiS
sym_block e22 := exec b22 bodyS
sym_block e23 := exec b23 inputWeightS
sym_block e24 := exec b24 recordS
sym_block e25 := exec b25 regsS
sym_block e26 := exec b26 firstSlotS
sym_block e27 := exec b27 regsS
sym_block e28 := exec b28 (bitS .X25)
sym_block e29 := exec b29 (bitS .X25)
sym_block e30 := exec b30 regsS
sym_block e31 := exec b31 secondSlotS
sym_block e32 := exec b32 bodyS
sym_block e33 := exec b33 (bitS .X21)
sym_block e34 := exec b34 (bitS .X21)
sym_block e35 := exec b35 regsS
sym_block e36 := exec b36 (claimS 144)
sym_block e37 := exec b37 bodyS
sym_block e38 := exec b38 regsS
sym_block e39 := exec b39 bodyS
sym_block e40 := exec b40 bodyS
sym_block e41 := exec b41 regsS
sym_block e42 := exec b42 bodyS
sym_block e43 := exec b43 bodyS
sym_block e44 := exec b44 regsS
sym_block e45 := exec b45 bodyS

end NativeRustcVmArm.KeccakGkr.KeccakOpen
