module

public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVmArm.Transcript.ReadScalars.Count
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars
public meta import NativeRustcVmArm.Transcript.FrameRun
public meta import NativeRustcVmArm.Transcript.ReadScalars.Count

/-!
# `TState::read_scalars`'s blocks, run by the symbolic executor

The 112-byte frame holds an `Option<EW>` at offset 8 and a scratch EW at offset 40.
X19 holds the transcript, X20 the output cursor, X21 the remaining byte count, and X22
the address of the option. The store block writes the three limbs to both destinations.
-/

namespace NativeRustcVmArm.Transcript.ReadScalars

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateReadScalars

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(64, .X30), (80, .X22), (88, .X21), (96, .X20), (104, .X19)]

def entryS : SState := init [] .sp
def oneS : SState := init [] .sp
def proS : SState := init [(112, true)] (.ptr 0 112)
def callS : SState := init [(112, true)] (.ptr 0 0)
def tagS : SState := init [(112, true)] (.ptr 0 0)
def storeS : SState := init [(112, true), (24, false)] (.ptr 0 0)
  [(.X22, .ptr 0 8), (.X20, .ptr 1 0)]
def doneS : SState := init [(112, true)] (.ptr 0 0)
def failS : SState := init [(112, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 proS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 tagS
sym_block run_b4 := exec b4 storeS
sym_block run_b5 := exec b5 doneS
sym_block run_b6 := exec b6 oneS
sym_block run_b7 := exec b7 failS

public theorem ok_b0 : (after b0 entryS).mem = [] ∧ keeps entryS (after b0 entryS) = true := by
  native_decide
public theorem ok_b6 : (after b6 oneS).mem = [] ∧ keeps oneS (after b6 oneS) = true ∧
    (after b6 oneS).reg .X30 = some (.reg .X30) ∧ (after b6 oneS).reg .X0 = some (.lit 1) := by
  native_decide
public theorem ok_b1 : ProOk slots (after b1 proS) = true ∧
    (∀ w ∈ (after b1 proS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 112) ∧
    (after b1 proS).reg .X19 = some (.reg .X0) ∧ (after b1 proS).reg .X20 = some (.reg .X1) ∧
    (after b1 proS).reg .X21 = some BulkCount.initial ∧ (after b1 proS).reg .X22 = some (.ptr 0 8) := by
  native_decide
public theorem ok_b2 : MidOk slots (after b2 callS) = true ∧ (after b2 callS).mem = [] ∧
    (after b2 callS).reg .X0 = some (.ptr 0 8) ∧ (after b2 callS).reg .X1 = some (.reg .X19) ∧
    (after b2 callS).reg .X19 = some (.reg .X19) ∧ (after b2 callS).reg .X20 = some (.reg .X20) ∧
    (after b2 callS).reg .X21 = some (.reg .X21) ∧ (after b2 callS).reg .X22 = some (.reg .X22) := by
  native_decide
public theorem ok_b3 : MidOk slots (after b3 tagS) = true ∧ (after b3 tagS).mem = [] ∧
    (after b3 tagS).reg .X19 = some (.reg .X19) ∧ (after b3 tagS).reg .X20 = some (.reg .X20) ∧
    (after b3 tagS).reg .X21 = some (.reg .X21) ∧ (after b3 tagS).reg .X22 = some (.reg .X22) := by
  native_decide
public theorem ok_b4 : MidOk slots (after b4 storeS) = true ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b4 storeS).mem = some (.load 0 16 8, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b4 storeS).mem = some (.load 0 24 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b4 storeS).mem = some (.load 0 32 8, t)) ∧
    (∀ w ∈ (after b4 storeS).mem,
      (w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 24) ∨ (w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 64)) ∧
    (after b4 storeS).reg .X19 = some (.reg .X19) ∧ (after b4 storeS).reg .X20 = some (.ptr 1 24) ∧
    (after b4 storeS).reg .X21 = some (.bin .sub .W64 (.reg .X21) (.lit 24)) ∧
    (after b4 storeS).reg .X22 = some (.ptr 0 8) := by
  native_decide
public theorem ok_b5 : EpiOk 112 slots (after b5 doneS) = true ∧ (after b5 doneS).mem = [] ∧
    (after b5 doneS).reg .X0 = some (.lit 1) := by
  native_decide
public theorem ok_b7 : EpiOk 112 slots (after b7 failS) = true ∧ (after b7 failS).mem = [] ∧
    (after b7 failS).reg .X0 = some (.lit 0) := by
  native_decide

end NativeRustcVmArm.Transcript.ReadScalars
