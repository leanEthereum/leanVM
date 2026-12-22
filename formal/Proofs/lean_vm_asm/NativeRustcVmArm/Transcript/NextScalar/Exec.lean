module

public import NativeRustcVmArm.Transcript.LeWord
public import Bridge.NativeRustcVmArm.Code.Vm.TStateNextScalar
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateNextScalar
public meta import NativeRustcVmArm.Transcript.LeWord

/-!
# `TState::next_scalar`'s blocks, run by the symbolic executor (AArch64)

A leaf with no frame. `tsS` at `b0` (the ground challenge's tag word) and `b1` (the bytes' count
less `24`, into X8): region 0 the `TState` (X1). `bodyS` at `b2`: region 0 the `TState`, region 1
the output (X0), region 2 the scalar's 24 bytes at the front cursor (the address the `TState` holds
at `368`); the cursor advanced, the count X8 stored, the tag `1` and the scalar's words, read byte
by byte (`le8`), stored; then the `ret`. `noneS` at `b3`: region 0 the output, the tag `0` stored,
the `ret`.
-/

namespace NativeRustcVmArm.Transcript.NextScalar

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateNextScalar

@[expose] public section

/-- At `b0`, `b1`: the `TState` (region 0, X1). -/
def tsS : SState := init [(728, false)] .sp [(.X1, .ptr 0 0)]

/-- At `b2`: the `TState` (region 0, X1), the output (region 1, X0), the scalar's bytes (region 2,
at the address the `TState` holds at `368`). -/
def bodyS : SState := init [(728, false), (32, false), (24, false)] .sp
  [(.X1, .ptr 0 0), (.X0, .ptr 1 0)] (aliases := [(.load 0 368 8, (2, 0))])

/-- At `b3`: the output (region 0, X0). -/
def noneS : SState := init [(32, false)] .sp [(.X0, .ptr 0 0)]

/-- What `b2` leaves: the cursor advanced, the count X8, the tag `1`, the scalar's words. -/
def BodyOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 0 (368 + t) S.mem =
      some (.bin .add .W64 (.load 0 368 8) (.lit 24), t)) ∧
    (∀ t < 8, findWrite 0 (376 + t) S.mem = some (.reg .X8, t)) ∧
    (∀ t < 8, findWrite 1 t S.mem = some (.lit 1, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) S.mem = some (Transcript.le8 2 0, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) S.mem = some (Transcript.le8 2 8, t)) ∧
    (∀ t < 8, findWrite 1 (24 + t) S.mem = some (Transcript.le8 2 16, t)) ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ 368 ≤ w.off ∧ w.off + w.n ≤ 384) ∨ (w.r = 1 ∧ w.off + w.n ≤ 32)) ∧
    keeps bodyS S = true ∧ S.reg .X30 = some (.reg .X30)

instance (S : SState) : Decidable (BodyOk S) := by unfold BodyOk; infer_instance

/-- What `b3` leaves: the tag `0`. -/
def NoneOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 0 t S.mem = some (.lit 0, t)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 32) ∧ keeps noneS S = true ∧
    S.reg .X30 = some (.reg .X30)

instance (S : SState) : Decidable (NoneOk S) := by unfold NoneOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 tsS
sym_block run_b1 := exec b1 tsS
sym_block run_b2 := exec b2 bodyS
sym_block run_b3 := exec b3 noneS

public theorem exit_b0 : exec b0 tsS = some (after b0 tsS,
    .cond (SBool.cmp .eq .W64 (.load 0 336 8) (.lit 0)).not
      NativeRustcVmArm.Vm.TStateNextScalar.label_3) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 : exec b1 tsS = some (after b1 tsS,
    .cond (SBool.cmp .ult .W64 (.load 0 376 8) (.lit 24))
      NativeRustcVmArm.Vm.TStateNextScalar.label_3) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem exit_b2 : exec b2 bodyS = some (after b2 bodyS, .ret) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem exit_b3 : exec b3 noneS = some (after b3 noneS, .ret) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b0 : keeps tsS (after b0 tsS) = true ∧ (after b0 tsS).mem = [] ∧
    (∀ r ∈ allXRegs, r ≠ .X8 → (after b0 tsS).reg r = tsS.reg r) := by
  decide +kernel
public theorem ok_b1 : keeps tsS (after b1 tsS) = true ∧ (after b1 tsS).mem = [] ∧
    (after b1 tsS).reg .X8 = some (.bin .sub .W64 (.load 0 376 8) (.lit 24)) ∧
    (∀ r ∈ allXRegs, r ≠ .X8 → (after b1 tsS).reg r = tsS.reg r) := by
  decide +kernel
public theorem body_b2 : BodyOk (after b2 bodyS) := by decide +kernel
public theorem none_b3 : NoneOk (after b3 noneS) := by decide +kernel

end NativeRustcVmArm.Transcript.NextScalar
