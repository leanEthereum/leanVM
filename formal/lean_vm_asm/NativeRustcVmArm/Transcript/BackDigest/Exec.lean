module

public import NativeRustcVmArm.Transcript.LeWord
public import NativeRustcVmArm.Code.Vm.TStateBackDigest
public meta import NativeRustcVmArm.Code.Vm.TStateBackDigest
public meta import NativeRustcVmArm.Transcript.LeWord

/-!
# `TState::back_digest`'s blocks, run by the symbolic executor (AArch64)

`tsS` at `b0` (the bytes' count, into X8, against `31`): region 0 the `TState` (X1). `noneS` at
`b1`: region 0 the output (X0), the tag `0` stored, the `ret`. `bodyS` at `b2`: region 0 the
48-byte frame (X23 to X19 saved and restored), region 1 the `TState` (X1), region 2 the output
(X0), region 3 the last 32 bytes (the cursor at offset `328` plus the count X8, less `32`); the
count less `32`, the tag `1` and the four words, read byte by byte (`le8`), stored; the `ret`.
-/

namespace NativeRustcVmArm.Transcript.BackDigest

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateBackDigest

@[expose] public section

/-- At `b0`: the `TState` (region 0, X1). -/
def tsS : SState := init [(688, false)] .sp [(.X1, .ptr 0 0)]

/-- At `b1`: the output (region 0, X0). -/
def noneS : SState := init [(40, false)] .sp [(.X0, .ptr 0 0)]

/-- The last 32 bytes' address: the cursor plus the count X8, less `32`. -/
def lastAddr : Sym := .bin .add .W64 (.load 1 328 8) (.bin .sub .W64 (.reg .X8) (.lit 32))

/-- At `b2`: the frame (region 0, below SP), the `TState` (region 1, X1), the output (region 2,
X0), the last 32 bytes (region 3, at `lastAddr`). -/
def bodyS : SState := init [(48, true), (688, false), (40, false), (32, false)] (.ptr 0 48)
  [(.X1, .ptr 1 0), (.X0, .ptr 2 0)] (aliases := [(lastAddr, (3, 0))])

/-- What `b2` leaves: the count less `32`, the tag `1`, the four words. -/
def BodyOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 1 (336 + t) S.mem = some (.bin .sub .W64 (.reg .X8) (.lit 32), t)) ∧
    (∀ t < 8, findWrite 2 t S.mem = some (.lit 1, t)) ∧
    (∀ i < 4, ∀ t < 8, findWrite 2 (8 + 8 * i + t) S.mem = some (Transcript.le8 3 (8 * i), t)) ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 48) ∨
      (w.r = 1 ∧ 336 ≤ w.off ∧ w.off + w.n ≤ 344) ∨ (w.r = 2 ∧ w.off + w.n ≤ 40)) ∧
    keeps bodyS S = true ∧ S.reg .X30 = some (.reg .X30)

instance (S : SState) : Decidable (BodyOk S) := by unfold BodyOk; infer_instance

/-- What `b1` leaves: the tag `0`. -/
def NoneOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 0 t S.mem = some (.lit 0, t)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 40) ∧ keeps noneS S = true ∧
    S.reg .X30 = some (.reg .X30)

instance (S : SState) : Decidable (NoneOk S) := by unfold NoneOk; infer_instance

/-- `b0`'s exit condition: the count above `31`. -/
def condB0 : SBool :=
  ((SBool.cmp .ult .W64 (.load 0 336 8) (.lit 31)).not).and
    ((SBool.cmp .eq .W64 (.load 0 336 8) (.lit 31)).not)

end

set_option Elab.async false

sym_block run_b0 := exec b0 tsS
sym_block run_b1 := exec b1 noneS
sym_block run_b2 := exec b2 bodyS

public theorem exit_b0 : exec b0 tsS = some (after b0 tsS,
    .cond condB0 NativeRustcVmArm.Vm.TStateBackDigest.label_2) :=
  run_b0.trans (by rw [after_eq run_b0]; rfl)
public theorem exit_b1 : exec b1 noneS = some (after b1 noneS, .ret) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem exit_b2 : exec b2 bodyS = some (after b2 bodyS, .ret) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b0 : keeps tsS (after b0 tsS) = true ∧ (after b0 tsS).mem = [] ∧
    (after b0 tsS).reg .X8 = some (.load 0 336 8) ∧
    (∀ r ∈ allXRegs, r ≠ .X8 → (after b0 tsS).reg r = tsS.reg r) := by
  decide +kernel
public theorem body_b2 : BodyOk (after b2 bodyS) := by decide +kernel
public theorem none_b1 : NoneOk (after b1 noneS) := by decide +kernel

end NativeRustcVmArm.Transcript.BackDigest
