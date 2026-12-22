module

public import NativeRustcVmX64.Transcript.Leaf
public import Bridge.NativeRustcVmX64.Code.Vm.TStateNextScalar
public import Bridge.NativeRustcVmX64.Code.Vm.TStateNextScalar.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateNextScalar
public meta import NativeRustcVmX64.Transcript.Leaf

/-!
# `TState::next_scalar`'s blocks, run by the symbolic executor (x86-64)

`tsS` at `b0` (the ground challenge's tag byte) and `b1` (the bytes' count against `24`): region 0
the `TState` (RSI). `bodyS` at `b2` but its `ret`: region 0 the `TState`, region 1 the output
(RDI), region 2 the scalar's 24 bytes at the front cursor (offset `368`); the cursor advances,
the count decreases by `24`, and the tag `1` and the scalar's three words are stored. `noneS` at `b3` but its
`ret`: region 0 the output, the tag `0` stored. The `ret`s from `retS`.
-/

namespace NativeRustcVmX64.Transcript.NextScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateNextScalar

@[expose] public section

/-- At `b0`, `b1`: the `TState` (region 0, RSI). -/
def tsS : SState := init [728] [(.rsi, .ptr 0 0)]

/-- At `b2`: the `TState` (region 0, RSI), the output (region 1, RDI), the scalar's bytes (region
2, at the address the `TState` holds at `368`). -/
def bodyS : SState := init [728, 32, 24] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0)]
  (aliases := [(.load 0 368 8, (2, 0))])

/-- At `b3`: the output (region 0, RDI). -/
def noneS : SState := init [32] [(.rdi, .ptr 0 0)]

/-- What `b2` leaves: the cursor advanced, the count less `24`, the tag `1`, the scalar's words. -/
def BodyOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 0 (368 + t) S.mem =
      some (.bin .add .W64 (.load 0 368 8) (.lit 24), t)) ∧
    (∀ t < 8, findWrite 0 (376 + t) S.mem =
      some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rax), t)) ∧
    (∀ t < 8, findWrite 1 t S.mem = some (.lit 1, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) S.mem = some (.load 2 0 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) S.mem = some (.load 2 8 8, t)) ∧
    (∀ t < 8, findWrite 1 (24 + t) S.mem = some (.load 2 16 8, t)) ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ 368 ≤ w.off ∧ w.off + w.n ≤ 384) ∨ (w.r = 1 ∧ w.off + w.n ≤ 32)) ∧
    keeps bodyS S = true ∧ S.reg .rsp = some (.reg .rsp)

instance (S : SState) : Decidable (BodyOk S) := by unfold BodyOk; infer_instance

/-- What `b3` leaves: the tag `0`. -/
def NoneOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 0 t S.mem = some (.lit 0, t)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 32) ∧ keeps noneS S = true ∧
    S.reg .rsp = some (.reg .rsp)

instance (S : SState) : Decidable (NoneOk S) := by unfold NoneOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 tsS
sym_block run_b1 := exec b1 tsS
sym_block run_b2 := exec (b2.take 13) bodyS
sym_block run_b2r := exec (b2.drop 13) retS
sym_block run_b3 := exec (b3.take 3) noneS
sym_block run_b3r := exec (b3.drop 3) retS

public theorem exit_b0 : exec b0 tsS = some (after b0 tsS,
    .cond (SBool.cmp .eq .W8 (.load 0 336 1) (.lit 0)).not NativeRustcVmX64.Vm.TStateNextScalar.label_2) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 : exec b1 tsS = some (after b1 tsS,
    .cond (SBool.cmp .ult .W64 (.load 0 376 8) (.lit 24)) NativeRustcVmX64.Vm.TStateNextScalar.label_2) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b0 : keeps tsS (after b0 tsS) = true ∧ (after b0 tsS).mem = [] ∧
    (∀ r ∈ allRegs, (after b0 tsS).reg r = tsS.reg r) := by
  decide +kernel
public theorem ok_b1 : keeps tsS (after b1 tsS) = true ∧ (after b1 tsS).mem = [] ∧
    (after b1 tsS).reg .rax = some (.load 0 376 8) ∧
    (∀ r ∈ allRegs, r ≠ .rax → (after b1 tsS).reg r = tsS.reg r) := by
  decide +kernel
public theorem body_b2 : BodyOk (after (b2.take 13) bodyS) := by decide +kernel
public theorem none_b3 : NoneOk (after (b3.take 3) noneS) := by decide +kernel
public theorem ok_ret : exec (b2.drop 13) retS =
      some (after (b2.drop 13) retS, .ret (.load 0 0 8)) ∧
    exec (b3.drop 3) retS = some (after (b3.drop 3) retS, .ret (.load 0 0 8)) ∧
    EpiOk 0 [] (after (b2.drop 13) retS) = true ∧ (after (b2.drop 13) retS).mem = [] ∧
    EpiOk 0 [] (after (b3.drop 3) retS) = true ∧ (after (b3.drop 3) retS).mem = [] :=
  ⟨run_b2r.trans (by rw [after_eq run_b2r]), run_b3r.trans (by rw [after_eq run_b3r]),
    by decide +kernel⟩

end NativeRustcVmX64.Transcript.NextScalar
