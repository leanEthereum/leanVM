module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.GkrStep
public meta import Bridge.NativeRustcVmArm.Code.Vm.GkrStep

/-! Symbolic blocks of the exact ARM GKR step. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep

@[expose] public section

/-- The prologue's frame is below the entry SP. -/
def entryS : SState := init [(2096, true)] (.ptr 0 2096)

/-- The frame after SP has reached its base. -/
def frS : SState := init [(2096, true)] (.ptr 0 0)

/-- The setup reads the point length through X20. -/
def frG : SState := init [(2096, true), (1592, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

/-- The state buffer is at X20; X24 is its point payload after the sumcheck setup. -/
def frP : SState := init [(2096, true), (1592, false)] (.ptr 0 0) [(.X20, .ptr 1 0), (.X24, .ptr 1 80)]

/-- The copy loop reads and writes one cubic value. -/
def copyS : SState := init [(24, false), (24, false)] .sp [(.X9, .ptr 0 0), (.X8, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 frG
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 frS
sym_block run_b12 := exec b12 frS
sym_block run_b13 := exec b13 frS
sym_block run_b14 := exec b14 frS
sym_block run_b15 := exec b15 frS
sym_block run_b16 := exec b16 frS
sym_block run_b17 := exec b17 frS
sym_block run_b18 := exec b18 frS
sym_block run_b19 := exec b19 frS
sym_block run_b20 := exec b20 frP
sym_block run_b21 := exec b21 frP
sym_block run_b22 := exec b22 frP
sym_block run_b23 := exec b23 frP
sym_block run_b24 := exec b24 frP
sym_block run_b25 := exec b25 frS
sym_block run_b26 := exec b26 frS
sym_block run_b27 := exec b27 copyS
sym_block run_b28 := exec b28 frS
sym_block run_b29 := exec b29 frS
sym_block run_b30 := exec b30 frS

end NativeRustcVmArm.Bus.GkrStep
