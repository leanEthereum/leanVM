module

public import ProverAsm.Model.KeccakGkr.Open.Model
public import ProverAsm.Model.KeccakGkr.Witness.Model

/-!
# The reduction: `Witness::prove`

A model of `Witness::prove` (`crates/prover/keccak_gkr/src/lib.rs`), in the conventions of
`ProverAsm.Model.KeccakGkr.Open.Model`, on the witness of B1.6's model (`Witness.WitnessM`).
`prover::prove_layer` is a parameter.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier
open LeanVM.Semantics LeanVM

@[expose] public section

/-! ## The reduction -/

/-- `OutputClaim`: the claim on the permutation's output at `instance` (bit weights `weights`,
value `value`) and the caller's weights on the committed block (`64·slot + z`). -/
structure OutputClaim where
  «instance» : List E
  weights : List E
  value : E
  blockWeights : Array E

/-- `protocol::first_claim`, valued at zero. -/
def firstClaim (rLow point weights : List E) : KeccakClaim := ⟨0, (eqTable rLow).toList, point, weights⟩

/-- `prove`'s loop over the layers `steps`. -/
def layersM (proveLayer : Nat → KeccakClaim → Script KeccakClaim) :
    List Nat → KeccakClaim → Script KeccakClaim
  | [], claim => .ret claim
  | step :: steps, claim => (proveLayer step claim).bind fun c ↦ layersM proveLayer steps c

/-- **`Witness::prove`**: the segment, the first claim and the committed outputs' part of its value,
sent; `depth` layers (`proveLayer`, `prover::prove_layer`); the opening. -/
def Witness.WitnessM.prove (w : Witness.WitnessM)
    (proveLayer : Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim)
    (committed : Array K) (output : OutputClaim) : Script Opening :=
  let sh : ProverAsm.Model.KeccakGkr.Shape := ⟨w.shape.nLog, w.shape.depth⟩
  let inst := output.instance
  (Ps.sampleVec sh.segLog).bind fun segment ↦
  let first := firstClaim (inst.take 4) (inst.drop 4 ++ segment) output.weights
  let eq := eqTable inst
  let atInstance := AtInstance.new sh committed first output.blockWeights
  let committedValue := atInstance.value eq
  (Ps.addScalar committedValue).bind fun _ ↦
  let first := { first with
    value := committedValue + (eqTable segment).getD (sh.segments - 1) 0 * output.value }
  (layersM (proveLayer w) (List.range sh.depth) first).bind fun claim ↦
  «open» sh committed claim eq atInstance

end

end ProverAsm.Model.KeccakGkr
