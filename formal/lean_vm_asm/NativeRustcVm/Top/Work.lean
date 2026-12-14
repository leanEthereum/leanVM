module

public import NativeVm.Entry.Data
public import NativeRustcVm.Transcript.Rep

/-!
# The working area's layout

`verify.rs`'s `Work` (`#[repr(C)]`) lays its fields end to end in declaration order, the words of
each `NativeVm.Entry.workRegionWords`'s: `layout`, `ood`, `bus`, `evals`, `claims`, `keccak`,
`ring`, `scales`, `whir`, `scratch`, `low`, `scaled`. Field `i` starts at byte `workOff i`, the
named offsets below. They are literals so local instruction proofs need not evaluate the full
layout; `workOffs_match` checks all of them against the field sizes and `workOff_end` checks the
area size. `low` holds the equality weights of the bytecode point's low coordinates
(`Program::evaluate`, `LowAt`); `scaled` a `Scaled` (`NativeRustcVm.Field.ScaledAt`).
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
abbrev workOodOff : Nat := 4952
/-- `Work.bus`. -/
abbrev workBusOff : Nat := 5704
/-- `Work.evals`. -/
abbrev workEvalsOff : Nat := 155616
/-- `Work.claims`. -/
abbrev workClaimsOff : Nat := 178464
/-- `Work.keccak`. -/
abbrev workKeccakOff : Nat := 323112
/-- `Work.ring`. -/
abbrev workRingOff : Nat := 325520
/-- `Work.scales`. -/
abbrev workScalesOff : Nat := 327080
/-- `Work.whir`. -/
abbrev workWhirOff : Nat := 330976
/-- `Work.scratch`. -/
abbrev workScratchOff : Nat := 366320
/-- `Work.low`. -/
abbrev workLowOff : Nat := 535280
/-- `Work.scaled`. -/
abbrev workScaledOff : Nat := 731888

/-- The literal offsets are the starts computed from the exact layout. -/
theorem workOffs_match :
    (List.range 12).map workOff =
      [workLayoutOff, workOodOff, workBusOff, workEvalsOff, workClaimsOff, workKeccakOff,
        workRingOff, workScalesOff, workWhirOff, workScratchOff, workLowOff, workScaledOff] := by
  decide +kernel

/-- The offsets as the assembly reads them. -/
theorem workOffs_val :
    [workLayoutOff, workOodOff, workBusOff, workEvalsOff, workClaimsOff, workKeccakOff, workRingOff,
      workScalesOff, workWhirOff, workScratchOff, workLowOff, workScaledOff] =
    [0, 4952, 5704, 155616, 178464, 323112, 325520, 327080, 330976, 366320, 535280, 731888] := rfl

/-- The fields and the reserved words fill the working area. -/
theorem workOff_end : workOff workRegionWords.length = 8 * workWords := by
  rw [workOff, List.take_length]
  rfl

/-- `Work.low` (`[EW; 2^BLOCK_LOG]`) at `w` holds `low` from its start. -/
def LowAt (d : Mem 64) (w : BitVec 64) (low : List EW) : Prop :=
  low.length ≤ 2 ^ blockLog ∧ EWsAt d (off w workLowOff) low

end

end NativeRustcVm.Top
