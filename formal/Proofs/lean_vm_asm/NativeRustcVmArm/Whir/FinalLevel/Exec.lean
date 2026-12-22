module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.FinalLevel
public meta import Bridge.NativeRustcVmArm.Code.Vm.FinalLevel
public meta import NativeRustcVmArm.Whir.Common

/-! Symbolic blocks of `final_level`. The local frame is 2256 bytes; the incoming
workspace argument at its end is read before any write to the workspace. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FinalLevel

@[expose] public section

abbrev frameBytes : Nat := 2256
abbrev savedOff : Nat := 2160

def entryS : SState := init [(frameBytes, true)] (.ptr 0 frameBytes)
def fS : SState := init [(frameBytes, true)] (.ptr 0 0)
def argS : SState := init [(frameBytes + 8, true)] (.ptr 0 0)
def wS (n : Nat) (write : Bool := false) : SState :=
  init [(frameBytes, true), (n, write)] (.ptr 0 0) [(.X29, .ptr 1 0)]
def gS : SState := init [(frameBytes, true), (32, false)] (.ptr 0 0) [(.X21, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 fS
sym_block run_b2 := exec b2 fS
sym_block run_b3 := exec b3 fS
sym_block run_b4 := exec b4 fS
sym_block run_b5 := exec b5 fS
sym_block run_b6 := exec b6 fS
sym_block run_b7 := exec b7 argS
sym_block run_b8 := exec b8 fS
sym_block run_b9 := exec b9 (wS 13648)
sym_block run_b10 := exec b10 fS
sym_block run_b11 := exec b11 fS
sym_block run_b12 := exec b12 (wS 32)
sym_block run_b13 := exec b13 fS
sym_block run_b14 := exec b14 fS
sym_block run_b15 := exec b15 fS
sym_block run_b16 := exec b16 fS
sym_block run_b17 := exec b17 fS
sym_block run_b18 := exec b18 (wS 32)
sym_block run_b19 := exec b19 (wS 32)
sym_block run_b20 := exec b20 fS
sym_block run_b21 := exec b21 fS
sym_block run_b22 := exec b22 fS
sym_block run_b23 := exec b23 fS
sym_block run_b24 := exec b24 fS
sym_block run_b25 := exec b25 fS
sym_block run_b26 := exec b26 fS
sym_block run_b27 := exec b27 fS
sym_block run_b28 := exec b28 fS
sym_block run_b29 := exec b29 fS
sym_block run_b30 := exec b30 (wS 760)
sym_block run_b31 := exec b31 fS
sym_block run_b32 := exec b32 gS
sym_block run_b33 := exec b33 fS
sym_block run_b34 := exec b34 fS
sym_block run_b35 := exec b35 fS
sym_block run_b36 := exec b36 fS
sym_block run_b37 := exec b37 fS
sym_block run_b38 := exec b38 fS
sym_block run_b39 := exec b39 fS
sym_block run_b40 := exec b40 fS
sym_block run_b41 := exec b41 fS
sym_block run_b42 := exec b42 fS
sym_block run_b43 := exec b43 fS
sym_block run_b43z := exec b43 (after b42 fS)

end NativeRustcVmArm.Whir.FinalLevel
