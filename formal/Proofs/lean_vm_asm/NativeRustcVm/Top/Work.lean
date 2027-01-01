module

public import Bridge.NativeVm.Entry.Data
public import NativeRustcVm.Bus.Rep

/-!
# The working area's layout

`verify.rs`'s `Work` (`#[repr(C)]`) lays its fields end to end in declaration order, the words of
each `NativeVm.Entry.workRegionWords`'s: `layout`, `ood`, `bus`, `evals`, `claims`, `keccak`,
`ring`, `scales`, `whir`, `scratch`, `low`, `scaled`. Field `i` starts at byte `workOff i`, the
named offsets below, numerals (`lit%`) so that local instruction proofs need not evaluate the full
layout. `low` holds the equality
weights of the bytecode point's low coordinates (`Program::evaluate`, `LowAt`); `scaled` a `Scaled`
(`NativeRustcVm.Field.ScaledAt`).
-/

namespace NativeRustcVm.Top

open NativeVm NativeVm.Entry NativeVm.Model
open NativeRustcVm.Bus (busBytecodePointOff busBytecodeValueOff)
open NativeRustcVm.Transcript (off)

@[expose] public section

/-- The byte offset of `Work`'s field `i`: the bytes of the fields before it. -/
def workOff (i : Nat) : Nat := 8 * (workRegionWords.take i).sum

/-- `Work.layout`. -/
abbrev workLayoutOff : Nat := lit% (workOff 0)
/-- `Work.ood`. -/
abbrev workOodOff : Nat := lit% (workOff 1)
/-- `Work.bus`. -/
abbrev workBusOff : Nat := lit% (workOff 2)
/-- `Work.evals`. -/
abbrev workEvalsOff : Nat := lit% (workOff 3)
/-- `Work.claims`. -/
abbrev workClaimsOff : Nat := lit% (workOff 4)
/-- `Work.keccak`. -/
abbrev workKeccakOff : Nat := lit% (workOff 5)
/-- `Work.ring`. -/
abbrev workRingOff : Nat := lit% (workOff 6)
/-- `Work.scales`. -/
abbrev workScalesOff : Nat := lit% (workOff 7)
/-- `Work.whir`. -/
abbrev workWhirOff : Nat := lit% (workOff 8)
/-- `Work.scratch`. -/
abbrev workScratchOff : Nat := lit% (workOff 9)
/-- `Work.low`. -/
abbrev workLowOff : Nat := lit% (workOff 10)
/-- `Work.scaled`. -/
abbrev workScaledOff : Nat := lit% (workOff 11)
/-- `Work.bus.bytecode_point`. -/
abbrev workBytecodePointOff : Nat := lit% (workBusOff + busBytecodePointOff)
/-- `Work.bus.bytecode_value`. -/
abbrev workBytecodeValueOff : Nat := lit% (workBusOff + busBytecodeValueOff)

/-- `Work.low` (`[EW; 2^BLOCK_LOG]`) at `w` holds `low` from its start. -/
def LowAt (d : Mem 64) (w : BitVec 64) (low : List EW) : Prop :=
  low.length ≤ 2 ^ blockLog ∧ EWsAt d (off w workLowOff) low

end

end NativeRustcVm.Top
