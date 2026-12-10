module

public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVmArm.Code.Vm.TStateReadCommitment
public meta import NativeRustcVmArm.Code.Vm.TStateReadCommitment
public meta import NativeRustcVmArm.Transcript.FrameRun

/-!
# `TState::read_commitment`'s blocks, run by the symbolic executor

Region 0 the 96-byte frame (X30 at `32`, X24, X23, X22, X21, X20, X19 at `48` to `96`;
`read_scalar`'s output at `8`). `entryS` at the entry (`b0`: the prologue, `bl read_scalar`);
`tagS` at `b1` and `b3` (the tag tested); `callS` at `b2` (the first element into X24, X23,
`bl read_scalar`); `countS` at `b4` (region 1 the `TState`: the roots' count against `6`); `pushS`
at `b5` (region 1 the new root's 56 bytes at `X20 + 344 + 56 X8`, region 2 the count at
`X20 + 680`, both through aliases: the root stored, the count advanced, the epilogue); `failS` at
`b6` (`0`, the epilogue).
-/

namespace NativeRustcVmArm.Transcript.ReadCommitment

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateReadCommitment

@[expose] public section

/-- The frame's slots. -/
def slots : Slots :=
  [(32, .X30), (48, .X24), (56, .X23), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]

/-- The root's address minus `344`, as `b5` computes it. -/
def rootSym : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .X8) (.lit 56)) (.reg .X20)

def entryS : SState := init [(96, true)] (.ptr 0 96)
def tagS : SState := init [(96, true)] (.ptr 0 0)
def callS : SState := init [(96, true)] (.ptr 0 0)
def countS : SState := init [(96, true), (688, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def pushS : SState := init [(96, true), (56, false), (8, false)] (.ptr 0 0)
  (aliases := [(rootSym, (1, -344)), (.reg .X20, (2, -680))])
def failS : SState := init [(96, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 tagS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 tagS
sym_block run_b4 := exec b4 countS
sym_block run_b5 := exec b5 pushS
sym_block run_b6 := exec b6 failS

public theorem ok_b0 : ProOk slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 96) ∧
    (after b0 entryS).reg .X0 = some (.ptr 0 8) ∧ (after b0 entryS).reg .X1 = some (.reg .X0) ∧
    (after b0 entryS).reg .X20 = some (.reg .X0) ∧ (after b0 entryS).reg .X22 = some (.reg .X1) ∧
    (after b0 entryS).reg .X21 = some (.reg .X2) ∧ (after b0 entryS).reg .X19 = some (.reg .X3) := by
  decide +kernel
public theorem ok_b1 : MidOk slots (after b1 tagS) = true ∧ (after b1 tagS).mem = [] ∧
    (∀ r, calleeSaved r = true → (after b1 tagS).reg r = some (.reg r)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | decide +kernel
public theorem ok_b2 : MidOk slots (after b2 callS) = true ∧ (after b2 callS).mem = [] ∧
    (after b2 callS).reg .X0 = some (.ptr 0 8) ∧ (after b2 callS).reg .X1 = some (.reg .X20) ∧
    (after b2 callS).reg .X24 = some (.load 0 16 8) ∧
    (after b2 callS).reg .X23 = some (.load 0 24 8) ∧
    (∀ r, calleeSaved r = true → r ≠ .X24 → r ≠ .X23 → (after b2 callS).reg r = some (.reg r)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro r hr h24 h23
  cases r <;> first | exact absurd hr (by decide) | exact absurd rfl h24 | exact absurd rfl h23 |
    decide +kernel
public theorem ok_b3 : MidOk slots (after b3 tagS) = true ∧ (after b3 tagS).mem = [] ∧
    (∀ r, calleeSaved r = true → (after b3 tagS).reg r = some (.reg r)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | decide +kernel
public theorem ok_b4 : MidOk slots (after b4 countS) = true ∧ (after b4 countS).mem = [] ∧
    (after b4 countS).reg .X8 = some (.load 1 680 8) ∧ (after b4 countS).reg .X20 = some (.ptr 1 0) ∧
    (∀ r, calleeSaved r = true → (after b4 countS).reg r = some (.reg r) ∨ r = .X20) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | exact Or.inr rfl | exact Or.inl (by decide +kernel)
public theorem ok_b5 : EpiOk 96 slots (after b5 pushS) = true ∧ (after b5 pushS).reg .X0 = some (.lit 1) ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b5 pushS).mem = some (.reg .X24, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b5 pushS).mem = some (.reg .X23, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b5 pushS).mem = some (.load 0 16 8, t)) ∧
    (∀ t < 8, findWrite 1 (24 + t) (after b5 pushS).mem = some (.load 0 24 8, t)) ∧
    (∀ t < 8, findWrite 1 (32 + t) (after b5 pushS).mem = some (.reg .X22, t)) ∧
    (∀ t < 8, findWrite 1 (40 + t) (after b5 pushS).mem = some (.reg .X21, t)) ∧
    (∀ t < 8, findWrite 1 (48 + t) (after b5 pushS).mem = some (.reg .X19, t)) ∧
    (∀ t < 8, findWrite 2 (0 + t) (after b5 pushS).mem =
      some (.bin .add .W64 (.load 2 0 8) (.lit 1), t)) ∧
    (∀ w ∈ (after b5 pushS).mem, (w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 56) ∨
      (w.r = 2 ∧ w.off + w.n ≤ 8)) := by
  decide +kernel
public theorem ok_b6 : EpiOk 96 slots (after b6 failS) = true ∧ (after b6 failS).mem = [] ∧
    (after b6 failS).reg .X0 = some (.lit 0) := by
  decide +kernel

end NativeRustcVmArm.Transcript.ReadCommitment
