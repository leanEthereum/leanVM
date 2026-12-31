module

public import Bridge.NativeVm.Entry.Data
public import NativeRustcVm.Transcript.Rep

/-!
# The working area's layout

`verify.rs`'s `Work` (`#[repr(C)]`) lays its fields end to end in declaration order, the words of
each `NativeVm.Entry.workRegionWords`'s: `layout`, `ood`, `bus`, `evals`, `claims`, `keccak`,
`ring`, `scales`, `whir`, `scratch`, `low`, `scaled`. Field `i` starts at byte `workOff i`, the
named offsets below. They are literals so local instruction proofs need not evaluate the full
layout; `workOffs_match` checks all of them against the field sizes. `low` holds the equality
weights of the bytecode point's low coordinates (`Program::evaluate`, `LowAt`); `scaled` a `Scaled`
(`NativeRustcVm.Field.ScaledAt`).
-/

namespace NativeRustcVm.Top

open NativeVm NativeVm.Entry NativeVm.Model
open NativeRustcVm.Transcript (off)

@[expose] public section

/-- The byte offset of `Work`'s field `i`: the bytes of the fields before it. -/
def workOff (i : Nat) : Nat := 8 * (workRegionWords.take i).sum

/-- `Work.layout`. -/
abbrev workLayoutOff : Nat := 0
/-- `Work.ood`. -/
abbrev workOodOff : Nat := 6416
/-- `Work.bus`. -/
abbrev workBusOff : Nat := 7216
/-- `Work.evals`. -/
abbrev workEvalsOff : Nat := 422216
/-- `Work.claims`. -/
abbrev workClaimsOff : Nat := 454136
/-- `Work.keccak`. -/
abbrev workKeccakOff : Nat := 598784
/-- `Work.ring`. -/
abbrev workRingOff : Nat := 601192
/-- `Work.scales`. -/
abbrev workScalesOff : Nat := 602752
/-- `Work.whir`. -/
abbrev workWhirOff : Nat := 606648
/-- `Work.scratch`. -/
abbrev workScratchOff : Nat := 644472
/-- `Work.low`. -/
abbrev workLowOff : Nat := 814296
/-- `Work.scaled`. -/
abbrev workScaledOff : Nat := 1010904

/-- The literal offsets are the starts computed from the exact layout. -/
theorem workOffs_match :
    (List.range 12).map workOff =
      [workLayoutOff, workOodOff, workBusOff, workEvalsOff, workClaimsOff, workKeccakOff,
        workRingOff, workScalesOff, workWhirOff, workScratchOff, workLowOff, workScaledOff] := by
  decide +kernel

/-- `Work.low` (`[EW; 2^BLOCK_LOG]`) at `w` holds `low` from its start. -/
def LowAt (d : Mem 64) (w : BitVec 64) (low : List EW) : Prop :=
  low.length ≤ 2 ^ blockLog ∧ EWsAt d (off w workLowOff) low

end

end NativeRustcVm.Top
