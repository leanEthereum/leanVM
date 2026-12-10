module

public import NativeRustcVmX64.Transcript.Leaf
public import NativeRustcVmX64.Code.Vm.TStateBackDigest
public import NativeRustcVmX64.Code.Vm.TStateBackDigest.Names
public meta import NativeRustcVmX64.Code.Vm.TStateBackDigest
public meta import NativeRustcVmX64.Transcript.Leaf

/-!
# `TState::back_digest`'s blocks, run by the symbolic executor (x86-64)

`tsS` at `b0` (the bytes' count against `31`): region 0 the `TState` (RSI). `bodyS` at `b2` but
its `ret`: region 0 the `TState`, region 1 the output (RDI), region 2 the last 32 bytes (the
address and the count at offsets `328`, `336` summed, less `32`); the count less `32`, the tag `1`
and the four words stored. `noneS` at `b1` but its `ret`: region 0 the output, the tag `0`.
-/

namespace NativeRustcVmX64.Transcript.BackDigest

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateBackDigest

@[expose] public section

/-- At `b0`: the `TState` (region 0, RSI). -/
def tsS : SState := init [688] [(.rsi, .ptr 0 0)]

/-- At `b2`: the `TState` (region 0, RSI), the output (region 1, RDI), the last 32 bytes (region
2, `32` below the cursors' sum). -/
def bodyS : SState := init [688, 40, 32] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0)]
  (aliases := [(.bin .add .W64 (.load 0 328 8) (.reg .rax), (2, 32))])

/-- At `b1`: the output (region 0, RDI). -/
def noneS : SState := init [40] [(.rdi, .ptr 0 0)]

/-- What `b2` leaves: the count less `32`, the tag `1`, the four words. -/
def BodyOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 0 (336 + t) S.mem =
      some (.bin .add .W64 (.reg .rax) (.lit 18446744073709551584), t)) ∧
    (∀ t < 8, findWrite 1 t S.mem = some (.lit 1, t)) ∧
    (∀ i < 4, ∀ t < 8, findWrite 1 (8 + 8 * i + t) S.mem = some (.load 2 (8 * i) 8, t)) ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ 336 ≤ w.off ∧ w.off + w.n ≤ 344) ∨ (w.r = 1 ∧ w.off + w.n ≤ 40)) ∧
    keeps bodyS S = true ∧ S.reg .rsp = some (.reg .rsp)

instance (S : SState) : Decidable (BodyOk S) := by unfold BodyOk; infer_instance

/-- What `b1` leaves: the tag `0`. -/
def NoneOk (S : SState) : Prop :=
  (∀ t < 8, findWrite 0 t S.mem = some (.lit 0, t)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 40) ∧ keeps noneS S = true ∧
    S.reg .rsp = some (.reg .rsp)

instance (S : SState) : Decidable (NoneOk S) := by unfold NoneOk; infer_instance

/-- `b0`'s exit condition: the count above `31`. -/
def condB0 : SBool :=
  ((SBool.cmp .ult .W64 (.load 0 336 8) (.lit 31)).not).and
    ((SBool.cmp .eq .W64 (.load 0 336 8) (.lit 31)).not)

end

set_option Elab.async false

sym_block run_b0 := exec b0 tsS
sym_block run_b1 := exec (b1.take 2) noneS
sym_block run_b1r := exec (b1.drop 2) retS
sym_block run_b2 := exec (b2.take 14) bodyS
sym_block run_b2r := exec (b2.drop 14) retS

public theorem exit_b0 : exec b0 tsS = some (after b0 tsS,
    .cond condB0 NativeRustcVmX64.Vm.TStateBackDigest.label_3) :=
  run_b0.trans (by rw [after_eq run_b0]; rfl)
public theorem ok_b0 : keeps tsS (after b0 tsS) = true ∧ (after b0 tsS).mem = [] ∧
    (after b0 tsS).reg .rax = some (.load 0 336 8) ∧
    (∀ r ∈ allRegs, r ≠ .rax → (after b0 tsS).reg r = tsS.reg r) := by
  decide +kernel
public theorem body_b2 : BodyOk (after (b2.take 14) bodyS) := by decide +kernel
public theorem none_b1 : NoneOk (after (b1.take 2) noneS) := by decide +kernel
public theorem ok_ret : exec (b2.drop 14) retS =
      some (after (b2.drop 14) retS, .ret (.load 0 0 8)) ∧
    exec (b1.drop 2) retS = some (after (b1.drop 2) retS, .ret (.load 0 0 8)) ∧
    EpiOk 0 [] (after (b2.drop 14) retS) = true ∧ (after (b2.drop 14) retS).mem = [] ∧
    EpiOk 0 [] (after (b1.drop 2) retS) = true ∧ (after (b1.drop 2) retS).mem = [] :=
  ⟨run_b2r.trans (by rw [after_eq run_b2r]), run_b1r.trans (by rw [after_eq run_b1r]),
    by decide +kernel⟩

end NativeRustcVmX64.Transcript.BackDigest
