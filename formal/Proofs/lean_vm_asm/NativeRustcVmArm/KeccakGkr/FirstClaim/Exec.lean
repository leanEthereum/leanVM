module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.FirstClaim
public import Bridge.NativeRustcVmArm.Code.Vm.Names
public meta import Bridge.NativeRustcVmArm.Code.Vm.FirstClaim

/-! Symbolic blocks for `first_claim`, with one word-window record or one bit weight per loop block. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FirstClaim

@[expose] public section

/-- The first claim has no incoming stack arguments. -/
def entryS : SState := init [(1344, true)] (.ptr 0 1344)
def bodyS : SState := init [(1344, true)] (.ptr 0 0)
abbrev frameS : SState := bodyS
def regsS : SState := init [] .sp

def zeroS : SState := init [(24, false)] .sp [(.X9, .ptr 0 0)]

def shl (n : Nat) (r : XReg) : Sym := .un (.shift .LSL n) .W64 (.reg r)

def windowS : SState :=
  init [(64, false)] .sp [] [] []
    [(.bin .add .W64 (.label NativeRustcVmArm.Vm.Symbols.rodata2Label) (shl 6 .X8), (0, 0))]

def firstSetupS : SState := init [(1344, true), (64, false)] (.ptr 0 0) [(.X11, .ptr 1 0)]

def firstScalarS : SState := init [(1344, true), (24, false)] (.ptr 0 0) [(.X9, .ptr 1 0)]

def secondSetupS : SState := init [(1344, true), (64, false)] (.ptr 0 0) [(.X12, .ptr 1 0)]

/-- A block of a bit loop: the bit's weight at `p`. -/
def bitS (p : XReg) : SState := init [(1344, true), (24, false)] (.ptr 0 0) [(p, .ptr 1 0)]

def secondRecordS : SState :=
  init [(1344, true), (64, false)] (.ptr 0 0) [] [] [] [(.load 0 64 8, (1, 0))]

def noneS : SState :=
  init [(1344, true), (8, false)] (.ptr 0 0) [] [] [] [(.load 0 48 8, (1, 0))]

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 zeroS
sym_block e2 := exec b2 regsS
sym_block e3 := exec b3 bodyS
sym_block e4 := exec b4 windowS
sym_block e5 := exec b5 regsS
sym_block e6a := exec (b6.take 8) firstSetupS
sym_block e6b := exec (b6.drop 8) firstScalarS
sym_block e7 := exec b7 (bitS .X25)
sym_block e8 := exec b8 (bitS .X25)
sym_block e9 := exec b9 (bitS .X25)
sym_block e10 := exec b10 (bitS .X25)
sym_block e11 := exec b11 bodyS
sym_block e12 := exec b12 secondRecordS
sym_block e13 := exec b13 regsS
sym_block e15 := exec b15 (bitS .X23)
sym_block e14 := exec b14 secondSetupS
sym_block e16 := exec b16 (bitS .X23)
sym_block e17 := exec b17 (bitS .X23)
sym_block e18 := exec b18 (bitS .X23)
sym_block e19 := exec b19 regsS
sym_block e20 := exec b20 bodyS
sym_block e21 := exec b21 bodyS
sym_block e22 := exec b22 bodyS
sym_block e23 := exec b23 regsS
sym_block e24 := exec b24 bodyS
sym_block e25 := exec b25 bodyS
sym_block e26 := exec b26 regsS
sym_block e27 := exec b27 bodyS
sym_block e28 := exec b28 regsS
sym_block e30 := exec b30 bodyS
sym_block e31 := exec b31 regsS
sym_block e33 := exec b33 noneS
sym_block e34 := exec b34 frameS

end NativeRustcVmArm.KeccakGkr.FirstClaim
