module

public import ProverAsm.Model.KeccakGkr.Stage.Weights

/-!
# The verifier crate's Keccak helpers the prover calls

Models of `crates/verifier/src/keccak.rs`'s `along`, `layer_point`, `output_weights` and
`input_slice_weights`, as the Rust writes them. `weights_of` and `input_weights` are
`ProverAsm.Model.KeccakGkr.Stage`'s `weightsOf` and `inputWeights`. The output and input words'
windows are the statement's `outputWordWindows` and `inputWordWindows`, which the Rust's tables
(`OUTPUT_WINDOWS`, `INPUT_WINDOWS`) follow. `E`'s arithmetic (`square`, `*`, `+`) is the
statement's.
-/

namespace ProverAsm.Model.KeccakGkr.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Stage (weightsOf inputWeights)

@[expose] public section

/-- `along` (`keccak.rs:304`): the position `k` columns along from `j`, in the same row and
slice. -/
def along (j k : Nat) : Nat :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z

/-- `POINT_OFFSET` (`keccak.rs:343`): `E::new(1 << 61, 0, 0)`. -/
def pointOffset : E := ⟨K.ofLane ((1 : UInt64) <<< 61), K.ofLane 0, K.ofLane 0⟩

/-- `Y_INV` (`keccak.rs:345`): `E::new(1, 0, 1)`. -/
def yInvR : E := ⟨K.ofLane 1, K.ofLane 0, K.ofLane 1⟩

/-- `layer_point` (`keccak.rs:350`): `(t.square() + t + POINT_OFFSET) * Y_INV`. -/
def layerPoint (t : E) : E := (t * t + t + pointOffset) * yInvR

/-- `output_weights` (`keccak.rs:466`): `weights_of` over the output words' windows, of the first
`OUTPUT_WORDS` words, into `BITS` zeros. -/
def outputWeights (words : List E) : Array E :=
  weightsOf outputWordWindows (words.take keccakOutputWords) keccakBits

/-- `input_slice_weights`'s array: slice `z` the sum over the slots of `slots[o] · weights[64 o + z]`. -/
def sliceSums (weights : Array E) (slots : List E) : Array E :=
  Array.ofFn (n := 64) fun z ↦
    sumE ((List.range (min (qkeccakSlots + qkeccakSpare) slots.length)).map fun o ↦
      slots.getD o 0 * weights.getD (64 * o + z.val) 0)


/-- `input_slice_weights` (`keccak.rs:481`): `input_weights(rho)` cut into its `64` slots of `64`
bits, slice `z` the sum over the slots zipped with `slots` of `slots[o] · weights[64 o + z]`. -/
def inputSliceWeights (rho slots : List E) : Array E :=
  sliceSums (inputWeights rho) slots

end

end ProverAsm.Model.KeccakGkr.Verifier
