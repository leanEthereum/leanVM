module

public import NativeVm.Entry.Data
public import NativeRustcVm.Transcript.Rep

/-!
# The working area's layout

`verify.rs`'s `Work` (`#[repr(C)]`) lays its fields end to end in declaration order, the words of
each `NativeVm.Entry.workRegionWords`'s: `layout`, `ood`, `bus`, `evals`, `claims`, `keccak`,
`ring`, `scales`, `whir`, `scratch`, `low`, `scaled`. Field `i` starts at byte `workOff i`, the
named offsets below; the area is `8 · workWords` bytes (`workOff_end`). `low` holds the equality
weights of the bytecode point's low coordinates (`Program::evaluate`, `LowAt`); `scaled` a
`Scaled` (`NativeRustcVm.Field.ScaledAt`).
-/

namespace NativeRustcVm.Top

open NativeVm NativeVm.Entry NativeVm.Model
open NativeRustcVm.Transcript (off)

@[expose] public section

/-- The byte offset of `Work`'s field `i`: the bytes of the fields before it. -/
def workOff (i : Nat) : Nat := 8 * (workRegionWords.take i).sum

/-- `Work.layout`. -/
abbrev workLayoutOff : Nat := workOff 0
/-- `Work.ood`. -/
abbrev workOodOff : Nat := workOff 1
/-- `Work.bus`. -/
abbrev workBusOff : Nat := workOff 2
/-- `Work.evals`. -/
abbrev workEvalsOff : Nat := workOff 3
/-- `Work.claims`. -/
abbrev workClaimsOff : Nat := workOff 4
/-- `Work.keccak`. -/
abbrev workKeccakOff : Nat := workOff 5
/-- `Work.ring`. -/
abbrev workRingOff : Nat := workOff 6
/-- `Work.scales`. -/
abbrev workScalesOff : Nat := workOff 7
/-- `Work.whir`. -/
abbrev workWhirOff : Nat := workOff 8
/-- `Work.scratch`. -/
abbrev workScratchOff : Nat := workOff 9
/-- `Work.low`. -/
abbrev workLowOff : Nat := workOff 10
/-- `Work.scaled`. -/
abbrev workScaledOff : Nat := workOff 11

/-- The offsets as the assembly reads them. -/
theorem workOffs_val :
    [workLayoutOff, workOodOff, workBusOff, workEvalsOff, workClaimsOff, workKeccakOff, workRingOff,
      workScalesOff, workWhirOff, workScratchOff, workLowOff, workScaledOff] =
    [0, 4784, 5288, 111704, 126968, 224256, 225864, 226904, 229504, 312944, 457328, 719472] := by
  decide

/-- The fields and the reserved words fill the working area. -/
theorem workOff_end : workOff workRegionWords.length = 8 * workWords := by
  rw [workOff, List.take_length]
  rfl

/-- `Work.low` (`[EW; 2^BLOCK_LOG]`) at `w` holds `low` from its start. -/
def LowAt (d : Mem 64) (w : BitVec 64) (low : List EW) : Prop :=
  low.length ≤ 2 ^ blockLog ∧ EWsAt d (off w workLowOff) low

end

end NativeRustcVm.Top
