module

public import ProverAsm.Model.KeccakGkr.Stage.Spec
public import ProverAsm.Model.KeccakGkr.Stage.Weights

/-!
# The verifier crate's `input_weights` is the statement's `inputSlotWeights`

`inputWeights_spec`: `input_weights` (`Stage.Weights`'s `inputWeights`) meets `InputWeightsSpec`,
entry `64·slot + z` against slot `slot`, bit `z` (`inputWeights_getD`).
-/

namespace ProverAsm.Model.KeccakGkr.Stage

@[expose] public section

/-- **`input_weights` is `inputSlotWeights`**, entry `64·o + z` against slot `o`, bit `z`. -/
theorem inputWeights_spec : InputWeightsSpec inputWeights :=
  fun rho _ _ ho hz ↦ inputWeights_getD rho ho hz

end

end ProverAsm.Model.KeccakGkr.Stage
