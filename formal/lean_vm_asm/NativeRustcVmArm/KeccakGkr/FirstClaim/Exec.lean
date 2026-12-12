module

public import Elf.Arm.Sym
public import NativeRustcVmArm.Code.Vm.FirstClaim
public import NativeRustcVmArm.Code.Vm.Names
public meta import NativeRustcVmArm.Code.Vm.FirstClaim

/-! Symbolic blocks for `first_claim`, with one word-window record or one bit weight per loop block. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FirstClaim

@[expose] public section

/-- The frame and the two incoming stack arguments. -/
def entryS : SState := init [(960, true)] (.ptr 0 944)
def bodyS : SState := init [(960, true)] (.ptr 0 0)
def frameS : SState := init [(944, true)] (.ptr 0 0)
def regsS : SState := init [] .sp

def zeroS : SState := init [(64, false)] .sp [(.X8, .ptr 0 32)]

def shl (n : Nat) (r : XReg) : Sym := .un (.shift .LSL n) .W64 (.reg r)

def windowS : SState :=
  init [(64, false)] .sp [] [] []
    [(.bin .add .W64 (.label NativeRustcVmArm.Vm.Symbols.rodata0Label) (shl 6 .X22), (0, 0))]

def recordS : SState := init [(64, false)] .sp [(.X24, .ptr 0 0)]

def scalarS : SState :=
  init [(16, false)] .sp [] [] []
    [(.bin .add .W64 (.reg .X10) (shl 4 .X22), (0, 0))]

def secondS : SState := init [(944, true), (64, false)] (.ptr 0 0) [(.X24, .ptr 1 0)]

def bitS : SState := init [(16, false)] .sp [(.X19, .ptr 0 0)]

def segS : SState := init [(944, true), (16, false)] (.ptr 0 0) [] [] [] [(.load 0 48 8, (1, 0))]

def outS : SState := init [(24, false)] .sp [(.X21, .ptr 0 0)]

def noneS : SState := init [(960, true), (8, false)] (.ptr 0 0) [] [] [] [(.load 0 72 8, (1, 0))]

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 zeroS
sym_block e2 := exec b2 regsS
sym_block e3 := exec b3 regsS
sym_block e4 := exec b4 windowS
sym_block e5 := exec b5 regsS
sym_block e6a := exec (b6.take 3) secondS
sym_block e6b := exec (b6.drop 3) scalarS
sym_block e7 := exec b7 bitS
sym_block e8 := exec b8 bitS
sym_block e9 := exec b9 recordS
sym_block e10 := exec b10 regsS
sym_block e11 := exec b11 regsS
sym_block e12 := exec b12 secondS
sym_block e13 := exec b13 bitS
sym_block e14 := exec b14 bitS
sym_block e15 := exec b15 regsS
sym_block e16 := exec b16 bodyS
sym_block e17 := exec b17 bodyS
sym_block e18 := exec b18 regsS
sym_block e19 := exec b19 bodyS
sym_block e20 := exec b20 regsS
sym_block e21 := exec b21 bodyS
sym_block e22 := exec b22 regsS
sym_block e23 := exec b23 segS
sym_block e24 := exec b24 bodyS
sym_block e25 := exec b25 bodyS
sym_block e26 := exec b26 outS
sym_block e27 := exec b27 noneS
sym_block e28 := exec b28 frameS

end NativeRustcVmArm.KeccakGkr.FirstClaim
