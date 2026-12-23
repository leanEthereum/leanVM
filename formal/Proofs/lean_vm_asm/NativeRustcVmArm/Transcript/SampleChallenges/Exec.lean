module

public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVmArm.Transcript.ReadScalars.Count
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges
public meta import NativeRustcVmArm.Transcript.FrameRun
public meta import NativeRustcVmArm.Transcript.ReadScalars.Count

/-!
# `TState::sample_challenges`'s blocks, run by the symbolic executor

The 80-byte frame holds the squeezed EW at offset 8. X19 holds the transcript, X20 the
next output address, X21 the remaining bytes, and X22 the current output address across
the call. The store block copies the three squeezed limbs out and decrements the count.
-/

namespace NativeRustcVmArm.Transcript.SampleChallenges

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateSampleChallenges

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(32, .X30), (48, .X22), (56, .X21), (64, .X20), (72, .X19)]

def entryS : SState := init [] .sp
def retS : SState := init [] .sp
def proS : SState := init [(80, true)] (.ptr 0 80)
def callS : SState := init [(80, true)] (.ptr 0 0)
def storeS : SState := init [(80, true), (24, false)] (.ptr 0 0) [(.X22, .ptr 1 0)]
def epiS : SState := init [(80, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 proS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 storeS
sym_block run_b4 := exec b4 epiS
sym_block run_b5 := exec b5 retS

public theorem ok_b0 : (after b0 entryS).mem = [] ∧ keeps entryS (after b0 entryS) = true := by
  native_decide
public theorem ok_b5 : (after b5 retS).mem = [] ∧ keeps retS (after b5 retS) = true ∧
    (after b5 retS).reg .X30 = some (.reg .X30) := by
  native_decide
public theorem ok_b1 : ProOk slots (after b1 proS) = true ∧
    (∀ w ∈ (after b1 proS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 80) ∧
    (after b1 proS).reg .X19 = some (.reg .X0) ∧ (after b1 proS).reg .X20 = some (.reg .X1) ∧
    (after b1 proS).reg .X21 = some BulkCount.initial := by
  native_decide
public theorem ok_b2 : MidOk slots (after b2 callS) = true ∧ (after b2 callS).mem = [] ∧
    (after b2 callS).reg .X0 = some (.ptr 0 8) ∧ (after b2 callS).reg .X1 = some (.reg .X19) ∧
    (after b2 callS).reg .X19 = some (.reg .X19) ∧
    (after b2 callS).reg .X20 = some (.bin .add .W64 (.reg .X20) (.lit 24)) ∧
    (after b2 callS).reg .X21 = some (.reg .X21) ∧ (after b2 callS).reg .X22 = some (.reg .X20) := by
  native_decide
public theorem ok_b3 : MidOk slots (after b3 storeS) = true ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b3 storeS).mem = some (.load 0 8 8, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b3 storeS).mem = some (.load 0 16 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b3 storeS).mem = some (.load 0 24 8, t)) ∧
    (∀ w ∈ (after b3 storeS).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 24) ∧
    (after b3 storeS).reg .X19 = some (.reg .X19) ∧ (after b3 storeS).reg .X20 = some (.reg .X20) ∧
    (after b3 storeS).reg .X21 = some (.bin .sub .W64 (.reg .X21) (.lit 24)) := by
  native_decide
public theorem ok_b4 : EpiOk 80 slots (after b4 epiS) = true ∧ (after b4 epiS).mem = [] := by
  native_decide

end NativeRustcVmArm.Transcript.SampleChallenges
