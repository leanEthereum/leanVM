module

public import NativeRustcVmArm.Transcript.FrameRun
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze
public meta import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze
public meta import NativeRustcVmArm.Transcript.FrameRun

namespace NativeRustcVmArm.Transcript.Squeeze

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SpongeWSqueeze

@[expose] public section

/-- The saved registers in the 32-byte frame. -/
def slots : Slots := [(0, .X30), (16, .X20), (24, .X19)]

/-- At entry the sponge is in X1; X0 holds the result pointer. -/
def entryS : SState := init [(32, true), (368, false)] (.ptr 0 32) [(.X1, .ptr 1 0)]

/-- The branch consuming a ground challenge, with its source and destination. -/
def groundS : SState := init [(32, true), (368, false), (24, false)] (.ptr 0 0)
  [(.X1, .ptr 1 0), (.X19, .ptr 2 0)]

/-- The call to `duplex` uses no local memory. -/
def callS : SState := init [(32, true)] (.ptr 0 0)

/-- After `duplex`, the sponge address is saved in X20. -/
def freshS : SState := init [(32, true), (368, false), (24, false)] (.ptr 0 0)
  [(.X20, .ptr 1 0), (.X19, .ptr 2 0)]

def WriteResult (S : SState) (x y z : Sym) : Prop :=
  EpiOk 32 slots S = true ∧
  (∀ i < 8, findWrite 2 i S.mem = some (x, i)) ∧
  (∀ i < 8, findWrite 2 (8 + i) S.mem = some (y, i)) ∧
  (∀ i < 8, findWrite 2 (16 + i) S.mem = some (z, i)) ∧
  (∀ w ∈ S.mem, w.r = 2 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 24)

instance (S : SState) (x y z : Sym) : Decidable (WriteResult S x y z) := by
  unfold WriteResult; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 groundS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 freshS

public theorem ok_b0 : ProOk slots (after b0 entryS) = true ∧
    (after b0 entryS).reg .X1 = some (.ptr 1 0) ∧
    (after b0 entryS).reg .X19 = some (.reg .X0) ∧
    (∀ i < 8, findWrite 1 (336 + i) (after b0 entryS).mem = some (.lit 0, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, (w.r = 1 ∧ 336 ≤ w.off ∧ w.off + w.n ≤ 344) ∨
      (w.r = 0 ∧ w.off + w.n ≤ 32)) := by
  decide +kernel

public theorem ok_b1 : WriteResult (after b1 groundS) (.load 1 344 8) (.load 1 352 8)
    (.load 1 360 8) := by
  decide +kernel

public theorem ok_b2 : MidOk slots (after b2 callS) = true ∧ (after b2 callS).mem = [] ∧
    (after b2 callS).reg .X0 = some (.reg .X1) ∧ (after b2 callS).reg .X20 = some (.reg .X1) ∧
    (after b2 callS).reg .X19 = some (.reg .X19) := by
  decide +kernel

public theorem ok_b3 : WriteResult (after b3 freshS)
    (.bin .eor .W64 (.load 1 24 8) (.load 1 0 8))
    (.bin .eor .W64 (.load 1 8 8) (.load 1 24 8)) (.load 1 16 8) := by
  decide +kernel

end NativeRustcVmArm.Transcript.Squeeze
