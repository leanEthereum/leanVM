module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings.Names

/-! Register and write certificates for the three blocks of the leaf loop. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript

@[expose] public section

abbrev leafKeep : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X29]

abbrev keeps (S : SState) (rs : List XReg) : Prop :=
  rs.all (fun r ↦ S.reg r == some (.reg r)) = true

end

public section

theorem exit_b13 : exec b13 regsS = some (after b13 regsS, .fall) :=
  run_b13.trans (by rw [after_eq run_b13])

theorem ok_b13 : (after b13 regsS).mem = [] ∧ (after b13 regsS).sp = .sp ∧
    keeps (after b13 regsS) leafKeep ∧
    (after b13 regsS).reg .X4 = some (.lit 0) ∧
    (after b13 regsS).reg .X26 = some (.bin .add .W64 (.reg .X20) (.lit 1792)) := by
  decide +kernel

theorem exit_b14 : exec b14 leafReadS = some (after b14 leafReadS,
    .call NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel) :=
  run_b14.trans (by rw [after_eq run_b14])

theorem ok_b14 : (after b14 leafReadS).mem = [] ∧ MidOk slots (after b14 leafReadS) = true ∧
    keeps (after b14 leafReadS) (leafKeep ++ [.X4, .X26]) ∧
    (after b14 leafReadS).reg .X0 = some (.ptr 0 80) ∧
    (after b14 leafReadS).reg .X1 = some (.reg .X23) ∧
    (after b14 leafReadS).reg .X2 = some (.reg .X24) ∧
    (after b14 leafReadS).reg .X3 = some (.ptr 0 40) ∧
    (after b14 leafReadS).reg .X27 = some (.bin .add .W64 (.reg .X4) (.lit 1)) ∧
    (after b14 leafReadS).reg .X28 = some (.load 1 0 8) := by
  decide +kernel

theorem exit_b15 : exec b15 leafStoreS = some (after b15 leafStoreS,
    .cond (SBool.cmp .eq .W64 (.reg .X22) (.reg .X27)).not label_12) :=
  run_b15.trans (by rw [after_eq run_b15])

theorem ok_b15 : MidOk slots (after b15 leafStoreS) = true ∧
    (∀ w ∈ (after b15 leafStoreS).mem, w.r = 1 ∧ w.off + w.n ≤ 40) ∧
    keeps (after b15 leafStoreS) leafKeep ∧
    (after b15 leafStoreS).reg .X4 = some (.reg .X27) ∧
    (after b15 leafStoreS).reg .X26 = some (.ptr 1 48) := by
  decide +kernel

/-- The stores write the key, then the four hash words. -/
theorem writes_b15 : (∀ j < 8, findWrite 1 (0 + j) (after b15 leafStoreS).mem = some (.reg .X28, j)) ∧
    (∀ j < 8, findWrite 1 (8 + j) (after b15 leafStoreS).mem = some (.load 0 80 8, j)) ∧
    (∀ j < 8, findWrite 1 (16 + j) (after b15 leafStoreS).mem = some (.load 0 88 8, j)) ∧
    (∀ j < 8, findWrite 1 (24 + j) (after b15 leafStoreS).mem = some (.load 0 96 8, j)) ∧
    (∀ j < 8, findWrite 1 (32 + j) (after b15 leafStoreS).mem = some (.load 0 104 8, j)) := by
  decide +kernel

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
