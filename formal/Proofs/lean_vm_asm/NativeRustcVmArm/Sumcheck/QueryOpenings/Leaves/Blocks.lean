module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings.Names
public meta import NativeRustcVmArm.Transcript.Glue
public meta import NativeRustcVmArm.Transcript.FrameRun

/-! Register and write certificates for the three blocks of the leaf loop. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript

@[expose] public section

abbrev leafKeep : List XReg := [.X19, .X20, .X21, .X23, .X27, .X28, .X29]

abbrev keeps (S : SState) (rs : List XReg) : Prop :=
  rs.all (fun r ↦ S.reg r == some (.reg r)) = true

end

public section

theorem exit_b15 : exec b15 regsS = some (after b15 regsS, .fall) :=
  run_b15.trans (by rw [after_eq run_b15])

theorem ok_b15 : (after b15 regsS).mem = [] ∧ (after b15 regsS).sp = .sp ∧
    keeps (after b15 regsS) leafKeep ∧
    (after b15 regsS).reg .X4 = some (.lit 0) ∧
    (after b15 regsS).reg .X22 = some (.un (.ubfm 61 60) .W64 (.reg .X21)) ∧
    (after b15 regsS).reg .X24 = some (.bin .add .W64 (.reg .X19) (.lit 1816)) := by
  native_decide

theorem exit_b16 : exec b16 leafReadS = some (after b16 leafReadS,
    .call NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel) :=
  run_b16.trans (by rw [after_eq run_b16])

theorem ok_b16 : (after b16 leafReadS).mem = [] ∧ MidOk slots (after b16 leafReadS) = true ∧
    keeps (after b16 leafReadS) (leafKeep ++ [.X4, .X22, .X24]) ∧
    (after b16 leafReadS).reg .X0 = some (.ptr 0 80) ∧
    (after b16 leafReadS).reg .X1 = some (.reg .X21) ∧
    (after b16 leafReadS).reg .X2 = some (.reg .X22) ∧
    (after b16 leafReadS).reg .X3 = some (.ptr 0 32) ∧
    (after b16 leafReadS).reg .X25 = some (.bin .add .W64 (.reg .X4) (.lit 1)) ∧
    (after b16 leafReadS).reg .X26 = some (.load 1 0 8) := by
  native_decide

theorem exit_b17 : exec b17 leafStoreS = some (after b17 leafStoreS,
    .cond (SBool.cmp .eq .W64 (.reg .X20) (.reg .X25)).not label_14) :=
  run_b17.trans (by rw [after_eq run_b17])

theorem ok_b17 : MidOk slots (after b17 leafStoreS) = true ∧
    (∀ w ∈ (after b17 leafStoreS).mem, w.r = 1 ∧ w.off + w.n ≤ 40) ∧
    keeps (after b17 leafStoreS) (leafKeep ++ [.X22]) ∧
    (after b17 leafStoreS).reg .X4 = some (.reg .X25) ∧
    (after b17 leafStoreS).reg .X24 = some (.ptr 1 48) := by
  native_decide

/-- The stores write the key, then the four hash words. -/
theorem writes_b17 : (∀ j < 8, findWrite 1 (0 + j) (after b17 leafStoreS).mem = some (.reg .X26, j)) ∧
    (∀ j < 8, findWrite 1 (8 + j) (after b17 leafStoreS).mem = some (.load 0 80 8, j)) ∧
    (∀ j < 8, findWrite 1 (16 + j) (after b17 leafStoreS).mem = some (.load 0 88 8, j)) ∧
    (∀ j < 8, findWrite 1 (24 + j) (after b17 leafStoreS).mem = some (.load 0 96 8, j)) ∧
    (∀ j < 8, findWrite 1 (32 + j) (after b17 leafStoreS).mem = some (.load 0 104 8, j)) := by
  native_decide

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
