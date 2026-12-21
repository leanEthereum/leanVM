module

public import NativeRustcVmArm.Arrays.MultilinearEvalBy.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval
public meta import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval
public meta import NativeRustcVmArm.Arrays.MultilinearEvalBy.Frame

/-! Symbolic execution certificates for the exact ARM evaluator. Each unrolled carry clears
its flag, forms `1 + point[j]` in the frame and calls `EW::mul` twice. -/

namespace NativeRustcVmArm.Arrays.MleOfMultilinearEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval
open NativeRustcVmArm.Arrays.MleFrame

set_option linter.concreteInstances false

public theorem finCases5 (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
  rcases this with h | h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (.inl (Fin.ext h))))
  · exact .inr (.inr (.inr (.inr (Fin.ext h))))

public theorem finCases4 (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases this with h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (Fin.ext h)))

local macro "fin_cases " j:ident : tactic =>
  `(tactic| first
    | (rcases finCases5 $j with h | h | h | h | h <;> subst $j)
    | (rcases finCases4 $j with h | h | h | h <;> subst $j))

@[expose] public section

abbrev mulLabel := NativeRustcVmArm.Vm.EWMul.entryLabel

def entryS : SState := init [(F, true)] (.ptr 0 F)
def frameS : SState := init [(F, true)] (.ptr 0 0)
def regsS : SState := init [] .sp
def outS : SState := init [(F, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
def copyS : SState :=
  init [(F, true), (24, false), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0), (.X21, .ptr 2 0)]
def pushS (j : Nat) : SState :=
  init [(F, true), (24, false)] (.ptr 0 0)
    [(.X19, .ptr 1 0), (.X8, .ptr 0 (pendingAt j)), (.X9, .ptr 0 (flagAt j))]
def prepS (j : Nat) : SState :=
  init [(F, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 (- (24 * (j : Int)))), (.X29, .ptr 0 24)]
def secondS : SState := init [(F, true)] (.ptr 0 0)

def prepCode (j : Fin 5) : List Directive := ![b9, b13, b17, b21, b33] j
def prepOff (j : Fin 5) : Nat := ![b9Offset, b13Offset, b17Offset, b21Offset, b33Offset] j
def secondCode (j : Fin 5) : List Directive := ![b10, b14, b18, b22, b34] j
def secondOff (j : Fin 5) : Nat := ![b10Offset, b14Offset, b18Offset, b22Offset, b34Offset] j
def sumCode (j : Fin 5) : List Directive := ![b11, b15, b19, b23, b35] j
def sumOff (j : Fin 5) : Nat := ![b11Offset, b15Offset, b19Offset, b23Offset, b35Offset] j
def testCode (j : Fin 4) : List Directive := ![b12, b16, b20, b24] j
def testOff (j : Fin 4) : Nat := ![b12Offset, b16Offset, b20Offset, b24Offset] j
def pushPrepCode (j : Fin 5) : List Directive := ![b3, b26, b27, b28, b25] j
def pushPrepOff (j : Fin 5) : Nat := ![b3Offset, b26Offset, b27Offset, b28Offset, b25Offset] j

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 frameS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 copyS
sym_block run_b7 := exec b7 regsS
sym_block run_b29 := exec b29 regsS
sym_block run_b30 := exec b30 copyS
sym_block run_b31 := exec b31 outS
sym_block run_b32 := exec b32 frameS

public section

-- The state and the exit separate the data path from the choice of branch.
@[expose] def exitOf (ds : List Directive) (s : SState) : Exit :=
  ((exec ds s).map Prod.snd).getD .fall

theorem jumpEntry [Host] {k : Nat} (hp : Placed code k) :
    Kraken.Labels.label! NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel =
      Host.addrOf (k + b0Offset) := hp.label (j := entryOffset) entry_at

theorem prepIn (j : Fin 5) : (prepCode j).IsInfixAt code (prepOff j) := by
  fin_cases j
  · exact b9_in_code
  · exact b13_in_code
  · exact b17_in_code
  · exact b21_in_code
  · exact b33_in_code

theorem secondIn (j : Fin 5) : (secondCode j).IsInfixAt code (secondOff j) := by
  fin_cases j
  · exact b10_in_code
  · exact b14_in_code
  · exact b18_in_code
  · exact b22_in_code
  · exact b34_in_code

theorem sumIn (j : Fin 5) : (sumCode j).IsInfixAt code (sumOff j) := by
  fin_cases j
  · exact b11_in_code
  · exact b15_in_code
  · exact b19_in_code
  · exact b23_in_code
  · exact b35_in_code

theorem testIn (j : Fin 4) : (testCode j).IsInfixAt code (testOff j) := by
  fin_cases j
  · exact b12_in_code
  · exact b16_in_code
  · exact b20_in_code
  · exact b24_in_code

theorem pushPrepIn (j : Fin 5) : (pushPrepCode j).IsInfixAt code (pushPrepOff j) := by
  fin_cases j
  · exact b3_in_code
  · exact b26_in_code
  · exact b27_in_code
  · exact b28_in_code
  · exact b25_in_code

theorem runPrep (j : Fin 5) : exec (prepCode j) (prepS j) = some (after (prepCode j) (prepS j), .call mulLabel) := by
  fin_cases j <;> decide +kernel

theorem runSecond (j : Fin 5) :
    exec (secondCode j) secondS = some (after (secondCode j) secondS, .call mulLabel) := by
  fin_cases j <;> decide +kernel

theorem runSum (j : Fin 5) : exec (sumCode j) outS = some (after (sumCode j) outS, exitOf (sumCode j) outS) := by
  fin_cases j <;> decide +kernel

theorem runTest (j : Fin 4) : exec (testCode j) frameS = some (after (testCode j) frameS, exitOf (testCode j) frameS) := by
  fin_cases j <;> decide +kernel

theorem runPushPrep (j : Fin 5) :
    exec (pushPrepCode j) frameS = some (after (pushPrepCode j) frameS, exitOf (pushPrepCode j) frameS) := by
  fin_cases j <;> decide +kernel

theorem runPush (j : Fin 5) : exec b4 (pushS j) = some (after b4 (pushS j), exitOf b4 (pushS j)) := by
  fin_cases j <;> decide +kernel

theorem prepNext (j : Fin 5) : prepOff j + (prepCode j).length = secondOff j := by
  fin_cases j <;> decide +kernel

theorem secondNext (j : Fin 5) : secondOff j + (secondCode j).length = sumOff j := by
  fin_cases j <;> decide +kernel

end

end NativeRustcVmArm.Arrays.MleOfMultilinearEval
