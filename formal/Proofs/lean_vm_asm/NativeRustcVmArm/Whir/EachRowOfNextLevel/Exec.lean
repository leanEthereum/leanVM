module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfNextLevel
public meta import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfNextLevel
public meta import NativeRustcVmArm.Whir.Common

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfNextLevel

@[expose] public section

abbrev frameBytes : Nat := 2240

def entryS : SState := init [(frameBytes, true)] (.ptr 0 frameBytes)
def setupS : SState := init [(frameBytes, true), (24, false)] (.ptr 0 0) [(.X24, .ptr 1 0)]
def frameS : SState := init [(frameBytes, true)] (.ptr 0 0)
def regsS : SState := init [] .sp
def queryS : SState := init [(frameBytes, true), (8, false)] (.ptr 0 0) [(.X22, .ptr 1 0)]
def batchS : SState := init [(frameBytes, true), (24, false)] (.ptr 0 0) [(.X28, .ptr 1 0)]
def powerS : SState := init [(frameBytes, true), (24, false)] (.ptr 0 0) [(.X25, .ptr 1 0)]

def slots : List (Nat × XReg) :=
  [(2144, .X29), (2152, .X30), (2160, .X28), (2168, .X27), (2176, .X26), (2184, .X25),
    (2192, .X24), (2200, .X23), (2208, .X22), (2216, .X21), (2224, .X20), (2232, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frameS
sym_block run_b2 := exec b2 setupS
sym_block run_b3 := exec b3 queryS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 frameS
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 batchS
sym_block run_b8 := exec b8 batchS
sym_block run_b9 := exec b9 powerS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 frameS

end NativeRustcVmArm.Whir.EachRowOfNextLevel
