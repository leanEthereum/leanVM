module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfVerifyLayer
public meta import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfVerifyLayer

/-! Symbolic block certificates for sumcheck with the layer's closure. -/

namespace NativeRustcVmArm.Sumcheck.Layer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfVerifyLayer

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

/-- Entry SP is at the top of the frame. -/
def entryS : SState := init [(256, true)] (.ptr 0 256)

/-- Inside the frame, SP is at its base. -/
def frS : SState := init [(256, true)] (.ptr 0 0)

/-- At the coordinate copy, X27 points to the local option and X22 to the point word. -/
def ptS : SState := init [(256, true), (24, false)] (.ptr 0 0)
  [(.X22, .ptr 1 0), (.X27, .ptr 0 128)]

/-- At the challenge store, X24 is the current slot. -/
def slotS : SState := init [(256, true), (24, false)] (.ptr 0 0) [(.X24, .ptr 1 0)]

/-- The success path reads the claim and writes the result option. -/
def outS : SState := init [(256, true), (32, false), (24, false)] (.ptr 0 0)
  [(.X19, .ptr 1 0), (.X20, .ptr 2 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 frS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 ptS
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 slotS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 outS
sym_block run_b12 := exec b12 outS
sym_block run_b13a := exec b13 (after b11 outS)
sym_block run_b13b := exec b13 (after b12 outS)

end NativeRustcVmArm.Sumcheck.Layer
