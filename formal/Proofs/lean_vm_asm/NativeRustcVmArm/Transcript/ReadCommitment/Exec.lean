module

public import NativeRustcVmArm.Transcript.FrameRun
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadCommitment
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateReadCommitment
public meta import NativeRustcVmArm.Transcript.FrameRun

/-!
# `TState::read_commitment`'s blocks, run by the symbolic executor

Region 0 the 128-byte frame, with the `read_digest` option at byte 8. `b0` calls the digest
reader; `b1` tests its tag, `b2` saves the four words and checks the roots count, and `b3`
stores the root (through aliases for the slot and the count). `b4` returns failure.
-/

namespace NativeRustcVmArm.Transcript.ReadCommitment

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateReadCommitment

@[expose] public section

/-- The frame's slots. -/
def slots : Slots :=
  [(80, .X30), (96, .X22), (104, .X21), (112, .X20), (120, .X19)]

/-- The root's address minus `384`, as `b3` computes it. -/
def rootSym : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .X8) (.lit 56)) (.reg .X20)

def entryS : SState := init [(128, true)] (.ptr 0 128)
def tagS : SState := init [(128, true)] (.ptr 0 0)
def countS : SState := init [(128, true), (728, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def pushS : SState := init [(128, true), (56, false), (8, false)] (.ptr 0 0)
  (aliases := [(rootSym, (1, -384)), (.reg .X20, (2, -720))])
def failS : SState := init [(128, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 tagS
sym_block run_b2 := exec b2 countS
sym_block run_b3 := exec b3 pushS
sym_block run_b4 := exec b4 failS

public theorem ok_b0 : ProOk slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 128) ∧
    (after b0 entryS).reg .X0 = some (.ptr 0 8) ∧ (after b0 entryS).reg .X1 = some (.reg .X0) ∧
    (after b0 entryS).reg .X20 = some (.reg .X0) ∧ (after b0 entryS).reg .X22 = some (.reg .X1) ∧
    (after b0 entryS).reg .X21 = some (.reg .X2) ∧ (after b0 entryS).reg .X19 = some (.reg .X3) := by
  decide +kernel
public theorem ok_b1 : MidOk slots (after b1 tagS) = true ∧ (after b1 tagS).mem = [] ∧
    (∀ r, calleeSaved r = true → (after b1 tagS).reg r = some (.reg r)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | decide +kernel
public theorem ok_b2 : MidOk slots (after b2 countS) = true ∧
    (after b2 countS).reg .X8 = some (.load 1 720 8) ∧
    (after b2 countS).reg .X20 = some (.ptr 1 0) ∧
    (∀ i < 8, findWrite 0 (48 + i) (after b2 countS).mem = some (.load 0 16 8, i)) ∧
    (∀ i < 8, findWrite 0 (56 + i) (after b2 countS).mem = some (.load 0 24 8, i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) (after b2 countS).mem = some (.load 0 32 8, i)) ∧
    (∀ i < 8, findWrite 0 (72 + i) (after b2 countS).mem = some (.load 0 40 8, i)) ∧
    (∀ w ∈ (after b2 countS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 128) ∧
    (∀ r ∈ [.X19, .X21, .X22], (after b2 countS).reg r = some (.reg r)) := by
  decide +kernel

public theorem ok_b3 : EpiOk 128 slots (after b3 pushS) = true ∧ (after b3 pushS).reg .X0 = some (.lit 1) ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b3 pushS).mem = some (.load 0 48 8, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b3 pushS).mem = some (.load 0 56 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b3 pushS).mem = some (.load 0 64 8, t)) ∧
    (∀ t < 8, findWrite 1 (24 + t) (after b3 pushS).mem = some (.load 0 72 8, t)) ∧
    (∀ t < 8, findWrite 1 (32 + t) (after b3 pushS).mem = some (.reg .X22, t)) ∧
    (∀ t < 8, findWrite 1 (40 + t) (after b3 pushS).mem = some (.reg .X21, t)) ∧
    (∀ t < 8, findWrite 1 (48 + t) (after b3 pushS).mem = some (.reg .X19, t)) ∧
    (∀ t < 8, findWrite 2 (0 + t) (after b3 pushS).mem =
      some (.bin .add .W64 (.load 2 0 8) (.lit 1), t)) ∧
    (∀ w ∈ (after b3 pushS).mem,
      (w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 56) ∨
      (w.r = 2 ∧ w.off + w.n ≤ 8)) := by
  decide +kernel
public theorem ok_b4 : EpiOk 128 slots (after b4 failS) = true ∧ (after b4 failS).mem = [] ∧
    (after b4 failS).reg .X0 = some (.lit 0) := by
  decide +kernel

end NativeRustcVmArm.Transcript.ReadCommitment
