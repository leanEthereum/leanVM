module

public import Bridge.ProverAsm.Statement.Transcript.Spec

/-!
# The prover's transcript state in memory

`StateBytes bytes sponge`: the 240 bytes of a `FiatShamirState` are a state of `sponge`, in the
layout the pinned compiler gives the structure on both architectures. Words are little-endian.

| bytes | field | holds |
| --- | --- | --- |
| `0..8` | the tag of `ground` | `1` when a grind's challenge waits, else `0` |
| `8..32` | the challenge of `ground` | its three limbs when one waits, else any bytes |
| `32..232` | `state` | the next permutation's input, `duplexInput sponge` |
| `232..240` | `n_pending` | the number of waiting scalars, at most `rateScalars` |

The state holds the next permutation's input, not the sponge's state: the waiting scalars are
written into the rate as they arrive. The rate of the sponge's state is not held, since a
challenge is read from it before the next scalar overwrites it.
-/

@[expose] public section

namespace ProverAsm.Statement.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- Byte length of a `FiatShamirState`. -/
abbrev stateSize : Nat := 240

/-- Byte length of a scalar: three words. -/
abbrev scalarSize : Nat := 24

/-- Byte length of a digest: four words. -/
abbrev digestSize : Nat := 32

/-- Byte offset of the lanes in a `FiatShamirState`. -/
abbrev lanesOffset : Nat := 32

/-- Byte length of the lanes. -/
abbrev lanesSize : Nat := 200

/-- The 200 bytes of 25 lanes. -/
def lanesBytes (lanes : KeccakState) : List UInt8 := lanes.toList.flatMap wordBytes

/-- The 32 bytes of `ground`: its tag, then the challenge's limbs, or `spare` when none waits. -/
def groundBytes (ground : Option E) (spare : List UInt8) : List UInt8 :=
  match ground with
  | some c => wordBytes 1 ++ c.toBytes
  | none => wordBytes 0 ++ spare

/-- **The 240 bytes `bytes` are a state of `sponge`**, with at most `rateScalars` scalars
waiting. -/
def StateBytes (bytes : List UInt8) (sponge : Sponge) : Prop :=
  sponge.pending.length ≤ rateScalars ∧
    ∃ spare : List UInt8, spare.length = scalarSize ∧
      bytes = groundBytes sponge.ground spare ++ lanesBytes (duplexInput sponge) ++
        wordBytes sponge.pending.length.toUInt64

end ProverAsm.Statement.Transcript

end
