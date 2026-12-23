module

public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVmArm.Transcript.LeWord
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadDigest
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateReadDigest
public meta import NativeRustcVmArm.Transcript.FrameRun
public meta import NativeRustcVmArm.Transcript.LeWord

namespace NativeRustcVmArm.Transcript.ReadDigest

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateReadDigest

@[expose] public section

/-- The nonvolatile slots and return address. -/
def slots : Slots := [(32, .X30), (40, .X25), (48, .X24), (56, .X23), (64, .X22),
  (72, .X21), (80, .X20), (88, .X19)]

/-- The entry prologue and the ground test. -/
def entryS : SState := init [(96, true), (728, false)] (.ptr 0 96) [(.X1, .ptr 1 0)]

/-- The slice length test. -/
def lenS : SState := init [(96, true), (728, false)] (.ptr 0 0) [(.X1, .ptr 1 0)]

/-- The front token is a separate, read-only region at the loaded cursor. -/
def firstS : SState := init [(96, true), (728, false), (32, false)] (.ptr 0 0)
  [(.X1, .ptr 1 0)] (aliases := [(.load 1 368 8, (2, 0))])

/-- The second absorb reuses the 24 bytes at SP + 8. -/
def secondS : SState := init [(96, true)] (.ptr 0 0)

/-- The digest's words and tag are written to the result. -/
def outS : SState := init [(96, true), (40, false)] (.ptr 0 0) [(.X21, .ptr 1 0)]

/-- At rejection X0 is still the result pointer. -/
def noneS : SState := init [(96, true), (40, false)] (.ptr 0 0) [(.X0, .ptr 1 0)]

/-- All four input words, available in the callee-saved registers after the first block. -/
def digestReg (i : Fin 4) : XReg := (#v[.X22, .X23, .X24, .X25])[i]

/-- The first call holds the low half, advances the cursor, and preserves all four words. -/
def FirstOk (S : SState) : Prop :=
  MidOk slots S = true ∧ S.reg .X0 = some (.ptr 1 0) ∧ S.reg .X1 = some (.ptr 0 8) ∧
  S.reg .X2 = some (.lit 1) ∧ S.reg .X19 = some (.ptr 1 0) ∧ S.reg .X20 = some (.lit 1) ∧
  S.reg .X21 = some (.reg .X0) ∧
  (∀ i : Fin 4, S.reg (digestReg i) = some (Transcript.le8 2 (8 * i.val))) ∧
  (∀ j < 8, findWrite 0 (8 + j) S.mem = some (Transcript.le8 2 0, j)) ∧
  (∀ j < 8, findWrite 0 (16 + j) S.mem = some (Transcript.le8 2 8, j)) ∧
  (∀ j < 8, findWrite 0 (24 + j) S.mem = some (.lit 0, j)) ∧
  (∀ j < 8, findWrite 1 (368 + j) S.mem = some (.bin .add .W64 (.load 1 368 8) (.lit 32), j)) ∧
  (∀ j < 8, findWrite 1 (376 + j) S.mem = some (.bin .sub .W64 (.reg .X8) (.lit 32), j)) ∧
  (∀ w ∈ S.mem, (w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 96) ∨
    (w.r = 1 ∧ 368 ≤ w.off ∧ w.off + w.n ≤ 384))

instance (S : SState) : Decidable (FirstOk S) := by unfold FirstOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 lenS
sym_block run_b2 := exec b2 firstS
sym_block run_b3 := exec b3 secondS
sym_block run_b4 := exec b4 outS
sym_block run_b5 := exec b5 noneS
sym_block run_b6_some := exec b6 (after b4 outS)
sym_block run_b6_none := exec b6 (after b5 noneS)

public theorem ok_b0 : ProOk slots (after b0 entryS) = true ∧
    (after b0 entryS).reg .X0 = some (.reg .X0) ∧ (after b0 entryS).reg .X1 = some (.ptr 1 0) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 96) := by
  native_decide

public theorem ok_b1 : MidOk slots (after b1 lenS) = true ∧ (after b1 lenS).mem = [] ∧
    (after b1 lenS).reg .X0 = some (.reg .X0) ∧ (after b1 lenS).reg .X1 = some (.ptr 1 0) ∧
    (after b1 lenS).reg .X8 = some (.load 1 376 8) := by
  native_decide

public theorem ok_b2 : FirstOk (after b2 firstS) := by native_decide

public theorem ok_b3 : MidOk slots (after b3 secondS) = true ∧
    (after b3 secondS).reg .X0 = some (.reg .X19) ∧ (after b3 secondS).reg .X1 = some (.ptr 0 8) ∧
    (after b3 secondS).reg .X2 = some (.lit 1) ∧
    (∀ r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25],
      (after b3 secondS).reg r = some (.reg r)) ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b3 secondS).mem = some (.reg .X24, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) (after b3 secondS).mem = some (.reg .X25, j)) ∧
    (∀ j < 8, findWrite 0 (24 + j) (after b3 secondS).mem = some (.lit 0, j)) ∧
    (∀ w ∈ (after b3 secondS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 96) := by
  native_decide

public theorem ok_some : let S := after b6 (after b4 outS)
    EpiOk 96 slots S = true ∧ (∀ j < 8, findWrite 1 j S.mem = some (.reg .X20, j)) ∧
    (∀ i : Fin 4, ∀ j < 8, findWrite 1 (8 + 8 * i.val + j) S.mem =
      some (.reg (digestReg i), j)) ∧
    (∀ w ∈ S.mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 40) := by
  native_decide

public theorem ok_none : let S := after b6 (after b5 noneS)
    EpiOk 96 slots S = true ∧ (∀ j < 8, findWrite 1 j S.mem = some (.lit 0, j)) ∧
    (∀ w ∈ S.mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 40) := by
  native_decide

end NativeRustcVmArm.Transcript.ReadDigest
