module

public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVmArm.Layout.Common
public import Bridge.NativeRustcVmArm.Code.Vm.ReadOod
public meta import Bridge.NativeRustcVmArm.Code.Vm.ReadOod
public meta import NativeRustcVmArm.Transcript.FrameRun
public meta import NativeRustcVmArm.Layout.Common

/-!
# `read_ood`'s blocks, run by the symbolic executor

Region 0 is the 96-byte frame, with the scalar result at `8`. Region 1 is the 752-byte claim.
`b0` checks the log-size; `b1` builds the frame, stores the length and calls `sample_challenges`.
`b2` calls `read_scalar`; `b3` tests the tag. `b4` copies the value and returns `1`, and `b6` returns
`0` on a failed scalar read.
-/

namespace NativeRustcVmArm.Layout.ReadOod

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ReadOod NativeRustcVmArm.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(64, .X30), (80, .X20), (88, .X19)]

def entryS : SState := init [(96, true), (752, false)] (.ptr 0 96) [(.X2, .ptr 1 0)]
def retS : SState := init [(96, true), (752, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
def callS : SState := init [(96, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 retS
sym_block run_b4 := exec b4 (after b3 retS)
sym_block run_b6 := exec b6 (after b3 retS)

public theorem ok_b1 : ProOk slots (after b1 (after b0 entryS)) = true ∧
    (after b1 (after b0 entryS)).reg .X0 = some (.reg .X0) ∧
    (after b1 (after b0 entryS)).reg .X1 = some (.ptr 1 8) ∧
    (after b1 (after b0 entryS)).reg .X2 = some (.reg .X1) ∧
    (after b1 (after b0 entryS)).reg .X19 = some (.ptr 1 0) ∧
    (after b1 (after b0 entryS)).reg .X20 = some (.reg .X0) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b1 (after b0 entryS)).mem = some (.reg .X1, i)) ∧
    Layout.WritesIn (after b1 (after b0 entryS)) = true := by
  decide +kernel

public theorem ok_b2 : MidOk slots (after b2 callS) = true ∧ (after b2 callS).mem = [] ∧
    (after b2 callS).reg .X0 = some (.ptr 0 8) ∧ (after b2 callS).reg .X1 = some (.reg .X20) := by
  decide +kernel

public theorem ok_b4 : EpiOk 96 slots (after b4 (after b3 retS)) = true ∧
    (after b4 (after b3 retS)).reg .X0 = some (.lit 1) ∧
    (∀ i < 8, findWrite 1 (728 + i) (after b4 (after b3 retS)).mem = some (.load 0 16 8, i)) ∧
    (∀ i < 8, findWrite 1 (736 + i) (after b4 (after b3 retS)).mem = some (.load 0 24 8, i)) ∧
    (∀ i < 8, findWrite 1 (744 + i) (after b4 (after b3 retS)).mem = some (.load 0 32 8, i)) ∧
    Layout.WritesIn (after b4 (after b3 retS)) = true := by
  decide +kernel

public theorem ok_b6 : EpiOk 96 slots (after b6 (after b3 retS)) = true ∧
    (after b6 (after b3 retS)).mem = [] ∧ (after b6 (after b3 retS)).reg .X0 = some (.lit 0) := by
  decide +kernel

end NativeRustcVmArm.Layout.ReadOod
