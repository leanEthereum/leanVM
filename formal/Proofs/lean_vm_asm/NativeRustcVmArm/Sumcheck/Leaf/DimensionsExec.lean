module

public import NativeRustcVmArm.Sumcheck.Leaf.Exec
public meta import NativeRustcVmArm.Sumcheck.Leaf.Exec
public meta import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings
public meta import NativeRustcVmArm.Transcript.FrameRun

/-! Read the `Rows` dimensions and select the whole-block or last-block path. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings

@[expose] public section

abbrev q136 (x : Sym) : Sym := .un (.ubfm 32 63) .W64 (.bin .mul .W64
  (.un .trunc .W32 (.bin .and .W64 x (.lit 65535))) (.lit 31580642))
abbrev firstIndex (x : Sym) : Sym := .bin .add .W64 (q136 x) (.un (.shift .LSL 4) .W64 (q136 x))
abbrev longer : SBool :=
  (SBool.cmp .ult .W64 (.reg .X29) (.lit 135)).not.and (SBool.cmp .eq .W64 (.reg .X29) (.lit 135)).not

abbrev rowSize : Sym := .un (.ubfm 61 60) .W64 (.reg .X8)
abbrev skipped : Sym := .bin .mul .W64 (.reg .X22) rowSize
abbrev endOff : Sym := .bin .sub .W64 (.reg .X27) skipped
abbrev startOff : Sym := .bin .sub .W64 endOff rowSize
abbrev hasHigh : Sym := .ite (.cmp .eq .W64 (.lit 0) (.bin .umulh .W64 (.reg .X22) rowSize)) (.lit 0) (.lit 1)
abbrev noBorrow : SBool := (SBool.cmp .ult .W64 (.reg .X27) skipped).not
abbrev noShort : SBool := (SBool.cmp .ult .W64 endOff rowSize).not
abbrev shortFlag : Sym := .ite noBorrow (.un .trunc .W32 hasHigh) (.lit 1)
abbrev fullFlag : Sym := .bin .bic .W32
  (.ite (.cmp .ult .W64 (.reg .X27) skipped) (.lit 0) (.lit 1)) (.un .trunc .W32 hasHigh)

/-- The state keeps the specified registers equal to their entry atoms. -/
def Keep (S : SState) (rs : List XReg) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)
instance (S : SState) (rs : List XReg) : Decidable (Keep S rs) := by unfold Keep; infer_instance

end

set_option Elab.async false

sym_block run_b1 := exec b1 rowsS
sym_block run_b2 := exec b2 rowsS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 rowsS
sym_block run_b5 := exec b5 (after b4 rowsS)
sym_block run_b12 := exec b12 frameS

public theorem exit_b1 : exec b1 rowsS = some (after b1 rowsS,
    .cond longer NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_2) :=
  run_b1.trans (by rw [after_eq run_b1])

public theorem ok_b1 : MidOk slots (after b1 rowsS) = true ∧ (after b1 rowsS).mem = [] ∧
    (after b1 rowsS).reg .X8 = some (.load 1 32 8) ∧
    (after b1 rowsS).reg .X24 = some (.load 1 40 8) ∧
    (after b1 rowsS).reg .X25 = some (firstIndex (.reg .X29)) ∧
    (after b1 rowsS).reg .X27 = some (.load 1 8 8) ∧
    (after b1 rowsS).reg .X23 = some (.ptr 1 0) ∧
    Keep (after b1 rowsS) [.X20, .X21, .X22, .X29] := by decide +kernel

public theorem exit_b2 : exec b2 rowsS = some (after b2 rowsS,
    .cond (.bit .W32 shortFlag 0) NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_148) :=
  run_b2.trans (by rw [after_eq run_b2])

public theorem ok_b2 : MidOk slots (after b2 rowsS) = true ∧ (after b2 rowsS).mem = [] ∧
    (after b2 rowsS).reg .X9 = some startOff ∧ (after b2 rowsS).reg .X10 = some endOff ∧
    (after b2 rowsS).reg .X23 = some (.load 1 0 8) ∧ (after b2 rowsS).reg .X26 = some rowSize ∧
    Keep (after b2 rowsS) [.X20, .X21, .X24, .X25, .X29] := by decide +kernel

public theorem exit_b3 : exec b3 frameS = some (after b3 frameS,
    .jump NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_8) :=
  run_b3.trans (by rw [after_eq run_b3])

public theorem ok_b3 : after b3 frameS = frameS := by decide +kernel

public theorem exit_b4 : exec b4 rowsS = some (after b4 rowsS,
    .cond (SBool.bit .W32 fullFlag 0).not NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_4) :=
  run_b4.trans (by rw [after_eq run_b4])

public theorem exit_b5 : exec b5 (after b4 rowsS) = some (after b5 (after b4 rowsS),
    .cond noShort NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_78) :=
  run_b5.trans (by rw [after_eq run_b5])

public theorem ok_b5 : MidOk slots (after b5 (after b4 rowsS)) = true ∧
    (∀ w ∈ (after b5 (after b4 rowsS)).mem, w.r = 0 ∧ 36 ≤ w.off ∧ w.off + w.n ≤ 56) ∧
    (∀ i < 4, findWrite 0 (36 + i) (after b5 (after b4 rowsS)).mem = some (hasHigh, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) (after b5 (after b4 rowsS)).mem = some (endOff, i)) ∧
    (∀ i < 8, findWrite 0 (48 + i) (after b5 (after b4 rowsS)).mem = some (startOff, i)) ∧
    (after b5 (after b4 rowsS)).reg .X23 = some (.load 1 0 8) ∧
    (after b5 (after b4 rowsS)).reg .X26 = some rowSize ∧
    (after b5 (after b4 rowsS)).reg .X28 = some skipped ∧
    Keep (after b5 (after b4 rowsS)) [.X8, .X20, .X21, .X22, .X24, .X25, .X27, .X29] := by
  decide +kernel

public theorem exit_b12 : exec b12 frameS = some (after b12 frameS,
    .cond (.cmp .ult .W64 (.reg .X10) (.reg .X26)) NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_148) :=
  run_b12.trans (by rw [after_eq run_b12])

public theorem ok_b12 : MidOk slots (after b12 frameS) = true ∧ (after b12 frameS).mem = [] ∧
    Keep (after b12 frameS) [.X9, .X10, .X20, .X21, .X23, .X24, .X25, .X26, .X29] := by decide +kernel

end NativeRustcVmArm.Sumcheck.Leaf
