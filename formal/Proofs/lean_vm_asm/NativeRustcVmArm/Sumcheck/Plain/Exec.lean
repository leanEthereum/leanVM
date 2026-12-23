module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain
public meta import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain

/-! Symbolic blocks of the plain sumcheck loop. -/
namespace NativeRustcVmArm.Sumcheck.Plain

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain

@[expose] public section

def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by rw [after, h]

def entryS : SState := init [(224, true)] (.ptr 0 224)
def frS : SState := init [(224, true)] (.ptr 0 0)
def slotS : SState := init [(224, true), (24, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]
def outS : SState := init [(224, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
def doneS : SState := init [(224, true), (32, false), (24, false)] (.ptr 0 0)
  [(.X19, .ptr 1 0), (.X20, .ptr 2 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 (after b1 frS)
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 (after b4 frS)
sym_block run_b6 := exec b6 slotS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 doneS
sym_block run_b9 := exec b9 outS
sym_block run_b10 := exec b10 (after b8 doneS)
sym_block run_b10_fail := exec b10 (after b9 outS)

end NativeRustcVmArm.Sumcheck.Plain
