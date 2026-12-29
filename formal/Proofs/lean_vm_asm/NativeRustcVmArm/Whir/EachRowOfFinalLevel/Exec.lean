module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel
public meta import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel
public meta import NativeRustcVmArm.Whir.Common

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfFinalLevel

@[expose] public section

abbrev frameBytes : Nat := 2512

def entryS : SState := init [(frameBytes, true)] (.ptr 0 frameBytes)
def setupS : SState := init [(frameBytes, true), (24, false)] (.ptr 0 0) [(.X25, .ptr 1 0)]
def frameS : SState := init [(frameBytes, true)] (.ptr 0 0)
def regsS : SState := init [] .sp
def queryS : SState := init [(frameBytes, true), (8, false)] (.ptr 0 0) [(.X22, .ptr 1 0)]
def tableS : SState := init [(frameBytes, true), (536, false)] (.ptr 0 0) [(.X27, .ptr 1 0)]

def slots : List (Nat × XReg) :=
  [(2416, .X29), (2424, .X30), (2432, .X28), (2440, .X27), (2448, .X26), (2456, .X25),
    (2464, .X24), (2472, .X23), (2480, .X22), (2488, .X21), (2496, .X20), (2504, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 setupS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 queryS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 frameS
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 tableS
sym_block run_b8 := exec b8 frameS
sym_block run_b9 := exec b9 frameS
sym_block run_b10 := exec b10 frameS
sym_block run_b11 := exec b11 frameS
sym_block run_b12 := exec b12 frameS
sym_block run_b13 := exec b13 frameS

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
