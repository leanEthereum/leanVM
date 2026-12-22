module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.LinearTranspose
public meta import Bridge.NativeRustcVmArm.Code.Vm.LinearTranspose

/-! Symbolic blocks of `linear_transpose`. A lane spans 1536 bytes, and each column
step reads five elements at stride 7680. The output reads one `g` and two column elements. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LinearTranspose

@[expose] public section

def and63 (r : XReg) : Sym := .bin .and .W64 (.reg r) (.lit 63)
def wrappedAddr (idx base : XReg) : Sym :=
  .bin .add .W64 (.bin .mul .W64 (truncTo .W32 (and63 idx)) (.lit 24)) (.reg base)
def addRegs (r t : XReg) : Sym := .bin .add .W64 (.reg r) (.reg t)
def entryS : SState := init [(80, true)] (.ptr 0 80)
def regsS : SState := init [] .sp
def rhoS : SState := init [(100, false)] .sp [(.X24, .ptr 0 0)] [] [(.reg .X23, 25)]
def copyS : SState := init [(24, false), (24, false)] .sp
  [(.X26, .lit 24)] [] [] [(wrappedAddr .X9 .X8, (0, 0)), (addRegs .X27 .X10, (1, 0))]
def col0S : SState := init [(30744, false), (24, false)] .sp [(.X10, .ptr 0 0), (.X8, .ptr 1 16)]
def col1S : SState := init [(30744, false), (24, false)] .sp [] [] []
  [(addRegs .X21 .X9, (0, -3072)), (addRegs .X8 .X9, (0, 13824)), (addRegs .X19 .X9, (1, -3072))]
def colS (c : Nat) : SState := init [(30744, false), (24, false)] .sp [] [] []
  [(addRegs .X21 .X10, (0, -1536 * (c + 1))), (addRegs .X9 .X10, (0, 13824)),
    (addRegs .X8 .X10, (1, -1536))]
def outS : SState := init [(24, false), (24, false), (24, false), (24, false)] .sp
  [(.X1, .ptr 0 16), (.X17, .ptr 1 16), (.X0, .ptr 3 16), (.X16, .lit 24)]
  [] [] [(wrappedAddr .X2 .X18, (2, 0))]
def exitS : SState := init [(80, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 regsS
sym_block e2 := exec b2 rhoS
sym_block e3 := exec b3 copyS
sym_block e4 := exec b4 regsS
sym_block e5 := exec b5 regsS
sym_block e6 := exec b6 col0S
sym_block e7 := exec b7 regsS
sym_block e8 := exec b8 col1S
sym_block e9 := exec b9 regsS
sym_block e10 := exec b10 (colS 2)
sym_block e11 := exec b11 regsS
sym_block e12 := exec b12 (colS 3)
sym_block e13 := exec b13 regsS
sym_block e14 := exec b14 (colS 4)
sym_block e15 := exec b15 regsS
sym_block e16 := exec b16 regsS
sym_block e17 := exec b17 outS
sym_block e18 := exec b18 regsS
sym_block e19 := exec b19 exitS

end NativeRustcVmArm.KeccakGkr.LinearTranspose
