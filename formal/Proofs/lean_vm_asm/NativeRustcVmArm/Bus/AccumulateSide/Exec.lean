module

public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.AccumulateSide
import NativeRustcVm.Bus.Rep
public meta import Bridge.NativeRustcVmArm.Code.Vm.AccumulateSide

/-! Symbolic block certificates for the pinned cubic `accumulate_side`. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeRustcVm.Bus (busLayoutBytes)

@[expose] public section

abbrev frameBytes : Nat := 368
abbrev argsBytes : Nat := 64

def s0 : SState := init [(432, true), (lit% busLayoutBytes, false)] (.ptr 0 368) [(.X7, .ptr 1 0)]
def sF : SState := init [(368, true)] (.ptr 0 0)
def sA : SState := init [(432, true)] (.ptr 0 0)
def sW : SState := init [(368, true), (64, false)] (.ptr 0 0) [(.X26, .ptr 1 0)]

-- Framework fingerprints and beta can alias other inputs; the regions here are read-only.
def s1 : SState :=
  init [(432, true), (16, false), (24, false), (24, false)] (.ptr 0 0)
    [(.X26, .ptr 1 0), (.X19, .ptr 2 0)] [] [] [(.load 0 368 8, 3, 0)]
def s4 : SState :=
  init [(368, true), (32, false), (48, false)] (.ptr 0 0)
    [(.X26, .ptr 1 0), (.X27, .ptr 2 0)]
def s7 : SState :=
  init [(368, true), (48, false), (72, false)] (.ptr 0 0)
    [(.X26, .ptr 1 0), (.X27, .ptr 2 0)]
def s40 : SState :=
  init [(368, true), (64, false), (96, false)] (.ptr 0 0)
    [(.X26, .ptr 1 0), (.X27, .ptr 2 0)]

def sL : SState := init [(368, true), (lit% busLayoutBytes, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def sP : SState := init [(368, true), (16, false)] (.ptr 0 0) [(.X25, .ptr 1 8)]
def sB : SState := init [(368, true), (16, false)] (.ptr 0 0) [(.X23, .ptr 1 8)]

def sT : SState :=
  init [(368, true), (192, false), (8, false)] (.ptr 0 0) [(.X24, .ptr 2 0)]
    [(NativeRustcVmArm.Vm.Symbols.rodata10Label, 1)] [(.reg .X21, 6)]

def sQ : SState :=
  init [(368, true), (128, false)] (.ptr 0 0) [] [] [(.reg .X21, 6)]
    [(.load 0 56 8, 1, 32), (.load 0 48 8, 1, 80)]

-- A block that reads two potentially overlapping inputs is cut at the read.
-- Each fragment needs disjoint regions only for the inputs it actually reads.
def b0a := b0.take 9
def b0b := b0.drop 9
def b1a := b1.take 1
def b1b := (b1.drop 1).take 7
def b1c := (b1.drop 8).take 1
def b1d := (b1.drop 9).take 4
def b1e := b1.drop 13
def b4a := b4.take 1
def b4b := b4.drop 1
def b7a := b7.take 1
def b7b := b7.drop 1
def b40a := b40.take 2
def b40b := b40.drop 2
def b37a := b37.take 8
def b37b := (b37.drop 8).take 3
def b37c := b37.drop 11

theorem b0_split : b0 = b0a ++ b0b := by decide +kernel
theorem b1_split : b1 = b1a ++ b1b ++ b1c ++ b1d ++ b1e := by decide +kernel
theorem b4_split : b4 = b4a ++ b4b := by decide +kernel
theorem b7_split : b7 = b7a ++ b7b := by decide +kernel
theorem b40_split : b40 = b40a ++ b40b := by decide +kernel
theorem b37_split : b37 = b37a ++ b37b ++ b37c := by decide +kernel

def s0a : SState := init [(368, true), (lit% busLayoutBytes, false)] (.ptr 0 368) [(.X7, .ptr 1 0)]
def sBeta : SState := init [(368, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
def sFp : SState := init [(368, true), (24, false)] (.ptr 0 0) [(.X27, .ptr 1 0)]
def s4b : SState := init [(368, true), (48, false)] (.ptr 0 0) [(.X27, .ptr 1 0)]
def s7b : SState := init [(368, true), (72, false)] (.ptr 0 0) [(.X27, .ptr 1 0)]
def s40b : SState := init [(368, true), (96, false)] (.ptr 0 0) [(.X27, .ptr 1 0)]
def s37b : SState := init [(24, false)] (.var 0) [(.X8, .ptr 0 0)]
def s37c : SState :=
  init [(368, true), (32, false)] (.ptr 0 0) [] [] [] [(.load 0 40 8, 1, 0)]

def sO : SState :=
  init [(432, true), (24, false), (32, false)] (.ptr 0 0) [] [] []
    [(.load 0 424 8, 1, 0), (.load 0 40 8, 2, 0)]
def sE : SState := init [(368, true), (32, false)] (.ptr 0 0) [(.X12, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 s0
sym_block run_b1 := exec b1 s1
sym_block run_b2 := exec b2 sF
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 s4
sym_block run_b5 := exec b5 sF
sym_block run_b6 := exec b6 sF
sym_block run_b7 := exec b7 s7
sym_block run_b8 := exec b8 sF
sym_block run_b9 := exec b9 sF
sym_block run_b10 := exec b10 sF
sym_block run_b11 := exec b11 sF
sym_block run_b12 := exec b12 sW
sym_block run_b13 := exec b13 sF
sym_block run_b14 := exec b14 sW
sym_block run_b15 := exec b15 sF
sym_block run_b16 := exec b16 sW
sym_block run_b17 := exec b17 sF
sym_block run_b18 := exec b18 sF
sym_block run_b19 := exec b19 sF
sym_block run_b20 := exec b20 sF
sym_block run_b21 := exec b21 sF
sym_block run_b22 := exec b22 sL
sym_block run_b23 := exec b23 sA
sym_block run_b24 := exec b24 sP
sym_block run_b25 := exec b25 sB
sym_block run_b26 := exec b26 sF
sym_block run_b27 := exec b27 sB
sym_block run_b28 := exec b28 sT
sym_block run_b29 := exec b29 sF
sym_block run_b30 := exec b30 sQ
sym_block run_b31 := exec b31 sF
sym_block run_b32 := exec b32 sF
sym_block run_b33 := exec b33 sF
sym_block run_b34 := exec b34 sF
sym_block run_b35 := exec b35 sF
sym_block run_b36 := exec b36 sF
sym_block run_b37 := exec b37 sO
sym_block run_b38 := exec b38 sF
sym_block run_b39 := exec b39 sE
sym_block run_b40 := exec b40 s40
sym_block run_b41 := exec b41 sF
sym_block run_b42 := exec b42 sF
sym_block run_b43 := exec b43 sW
sym_block run_b44 := exec b44 sF

sym_block run_b0a := exec b0a s0a
sym_block run_b0b := exec b0b sA
sym_block run_b1a := exec b1a sW
sym_block run_b1b := exec b1b sBeta
sym_block run_b1c := exec b1c sA
sym_block run_b1d := exec b1d sF
sym_block run_b1e := exec b1e sFp
sym_block run_b4a := exec b4a sW
sym_block run_b4b := exec b4b s4b
sym_block run_b7a := exec b7a sW
sym_block run_b7b := exec b7b s7b
sym_block run_b40a := exec b40a sW
sym_block run_b40b := exec b40b s40b
sym_block run_b37a := exec b37a sA
sym_block run_b37b := exec b37b s37b
sym_block run_b37c := exec b37c s37c

end NativeRustcVmArm.Bus.AccumulateSide
