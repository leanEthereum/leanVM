module

public import ProverAsm.Model.KeccakGkr.Stage.Adapter
public import ProverAsm.Model.Orch.KeccakStage
public import ProverAsm.Model.KeccakGkr.Open.Commit

/-!
# The Keccak GKR stage's end statement, from its models'

`keccakStageSpec_of`: the orchestration's `KeccakStageSpec` for the Keccak GKR stage on `steps`
steps whose committed column is `col`, at the `KECCAK` table's point `point` and claims `claims`,
from three statements about the stage's models, each a named structure until its owner proves it:

* `LayerEnds` (the layer's model, `ProverAsmModelKeccakGkrLayer`): `prove_layer` on the witness
  rebuilt from `col` makes the moves of the statement's `layerProve`, whatever padding rows it
  finds; its `proveLayer_eq` gives it from `BlocksHold` (`layerEnds_of`);
* `OpenEnds` (the opening's model, `ProverAsmModelKeccakGkrOpen`): `Witness::prove`, given a layer
  prover that makes `layerProve`'s moves, makes `keccakProve`'s (its `prove_eq`);
* `OpenFollowsUpTo`: the stage's run follows `verifyKeccak` until it fails, ending in its opening
  (`ProverAsm.Model.KeccakGkr.Stage.Follows`);
* `InputWeightsSpec` (the verifier crate's `input_weights`): the weights on the committed block are
  the statement's `inputSlotWeights`, which `OpenEnds` reads.

The callees are the models (`CalleesAreModels`): `Callees.witnessProve` after
`Callees.fromCommitted` is `Witness::prove` over `Witness::from_committed`, with `prove_layer` per
layer (`stageLayer`).
-/

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Orch (Callees Types KeccakStageSpec KeccakStageUpTo shape openingOf)

@[expose] public section

/-- The witness `Witness::from_committed` rebuilds from the column `col` of `steps` steps, in the
fresh memory `fresh` its extents take (`Witness.fromCommitted`). -/
def stageWitness (steps : Nat) (col : Array K) (fresh : Witness.Buf) :
    ProverAsm.Model.KeccakGkr.Witness.WitnessM :=
  Witness.fromCommitted (toGkrShape (shape steps)) steps (Witness.colBuf col) fresh

/-- The log-size of the steps' packs, `P`: `2^(P + 4)` steps. -/
def packLog (steps : Nat) : Nat := (shape steps).nLog - 4

/-- **What the layer's model owes**: on the witness rebuilt from `col`, `prove_layer` at layer
`d < 12` makes the moves of `layerProve` and returns its claim, from a claim at a point of
`P + 1` coordinates, whatever padding rows it finds. -/
structure LayerEnds (steps : Nat) (col : Array K) (fresh : Witness.Buf) : Prop where
  layer_eq : ∀ d < keccakDepth, ∀ claim : KeccakClaim, claim.point.length = packLog steps + 1 →
    ∀ pads : Array Layer.Row,
      Layer.proveLayer (layerView (stageWitness steps col fresh)) pads d claim =
        layerProve (fun n ↦ col.getD n 0) (packLog steps) d claim

/-- **What the verifier crate's `input_weights` owes**: weight `64·o + z` of the input words'
weights `rho` is the statement's weight on slot `o`, bit `z`. -/
def InputWeightsSpec (inputWeights : List E → Array E) : Prop :=
  ∀ rho o z, o < 64 → z < 64 →
    (inputWeights rho).getD (64 * o + z) 0 = ((inputSlotWeights rho).getD o #[]).getD z 0

/-- The opening the verifier's reduction returns, as the stage's `Opening`. -/
def gkrOpeningOf (r : List E × List E) : ProverAsm.Model.KeccakGkr.Opening := ⟨r.1, r.2⟩

/-- **What the opening's model owes** at the point `point` and the claims `claims`, the block's
weights `blockWeights` the statement's (`InputWeightsSpec`): `Witness::prove` over the witness
rebuilt from `col`, with a layer prover `pl` that makes `layerProve`'s moves, makes
`keccakProve`'s. -/
structure OpenEnds (steps : Nat) (col : Array K) (fresh : Witness.Buf) (point : List E)
    (claims : (List E × E) × (List E × E)) (blockWeights : Array E) : Prop where
  prove_eq : ∀ pl : Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim,
    (∀ d < keccakDepth, ∀ claim : KeccakClaim, claim.point.length = packLog steps + 1 →
      pl (stageWitness steps col fresh) d claim = layerProve (fun n ↦ col.getD n 0) (packLog steps) d claim) →
    ((stageWitness steps col fresh).prove pl col ⟨point, claims.1.1, claims.1.2, blockWeights⟩).map
        (fun _ ↦ ()) =
      keccakProve (fun n ↦ col.getD n 0) (packLog steps) point claims.1 claims.2

/-- **The stage's run follows the verifier's reduction until it fails**: `Witness::prove` with
`stageLayer` makes the moves `verifyKeccak` reads and ends in the opening it returns, wherever
`verifyKeccak` has not failed. No check of the verifier need pass. -/
def OpenFollowsUpTo (steps : Nat) (col : Array K) (fresh : Witness.Buf) (point : List E)
    (claims : (List E × E) × (List E × E)) (blockWeights : Array E) : Prop :=
  Script.FollowsUpTo (fun r o ↦ o = gkrOpeningOf r)
    (verifyKeccak (shape steps).nLog point claims.1 claims.2)
    ((stageWitness steps col fresh).prove stageLayer col ⟨point, claims.1.1, claims.1.2, blockWeights⟩)

variable {T : Types}

/-- A script that follows `P` ending in the stage's opening, its result converted, ends in the
orchestration's. -/
theorem map_followsUpTo {P : LeanVM.Protocol.Compile.VerifierProgram (List E × List E)}
    {M : Script ProverAsm.Model.KeccakGkr.Opening}
    (h : Script.FollowsUpTo (fun r o ↦ o = gkrOpeningOf r) P M) :
    Script.FollowsUpTo (fun r o ↦ o = openingOf r) P (M.map ofGkrOpening) := by
  induction h with
  | ret h => subst h; exact .ret rfl
  | fail M => exact .fail _
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

/-- **A claim the reduction can start from**: its instance point has the steps' `P + 4`
coordinates and its output weights the `1600` bit positions. The words-level `prove_layer` is
`layerProve` only on claims whose weights it reads in range. -/
def ValidOC (steps : Nat) (oc : ProverAsm.Model.Orch.OutputClaim) : Prop :=
  oc.inst.length = packLog steps + 4 ∧ oc.weights.length = 1600

/-- **The orchestration's Keccak callees are the stage's models**: `Callees.fromCommitted` then
`Callees.witnessProve` on `col` is `Witness::prove` over `Witness::from_committed`, `prove_layer`
per layer. -/
def CalleesAreModels (C : Callees T) (steps : Nat) (col : Array K) (fresh : Witness.Buf) :
    Prop :=
  ∀ oc, ValidOC steps oc → C.witnessProve (C.fromCommitted (shape steps) steps col) col oc =
    ((stageWitness steps col fresh).prove stageLayer col (toGkrOutputClaim oc)).map ofGkrOpening

/-- `stageLayer` makes `layerProve`'s moves, from the layer's model's end statement. -/
theorem stageLayer_eq {steps : Nat} {col : Array K} {fresh : Witness.Buf}
    (hL : LayerEnds steps col fresh) :
    ∀ d < keccakDepth, ∀ claim : KeccakClaim, claim.point.length = packLog steps + 1 →
      stageLayer (stageWitness steps col fresh) d claim =
        layerProve (fun n ↦ col.getD n 0) (packLog steps) d claim :=
  fun d hd claim hc ↦ hL.layer_eq d hd claim hc _

/-- **The Keccak GKR stage's end statement up to the verifier's failure, from its models'**: with
the orchestration's callees the models, the layer's and the opening's end statements give
`KeccakStageUpTo`. -/
theorem keccakStageUpTo_of (C : Callees T) {steps : Nat} {col : Array K} {point : List E}
    {claims : (List E × E) × (List E × E)} {fresh : Witness.Buf}
    (hC : CalleesAreModels C steps col fresh) (hL : LayerEnds steps col fresh)
    (hv : ValidOC steps ⟨point, claims.1.1, claims.1.2, C.inputWeights claims.2.1⟩)
    (hO : OpenEnds steps col fresh point claims (C.inputWeights claims.2.1))
    (hF : OpenFollowsUpTo steps col fresh point claims (C.inputWeights claims.2.1)) :
    KeccakStageUpTo C steps col point claims := by
  unfold KeccakStageUpTo
  dsimp only
  rw [hC _ hv]
  have hprove := hO.prove_eq stageLayer (stageLayer_eq hL)
  unfold packLog at hprove
  refine ⟨?_, ?_⟩
  · rw [Script.map_map, ← hprove]; rfl
  · have := hF
    unfold OpenFollowsUpTo at this
    exact map_followsUpTo this

/-- **The Keccak GKR stage's end statement, from its models'**, when the stage's run follows the
verifier's reduction to the end (`Script.Follows`: no check fails), as the reduction's
completeness gives. -/
theorem keccakStageSpec_of (C : Callees T) {steps : Nat} {col : Array K} {point : List E}
    {claims : (List E × E) × (List E × E)} {fresh : Witness.Buf}
    (hC : CalleesAreModels C steps col fresh) (hL : LayerEnds steps col fresh)
    (hv : ValidOC steps ⟨point, claims.1.1, claims.1.2, C.inputWeights claims.2.1⟩)
    (hO : OpenEnds steps col fresh point claims (C.inputWeights claims.2.1))
    (hF : Script.Follows gkrOpeningOf (verifyKeccak (shape steps).nLog point claims.1 claims.2)
      ((stageWitness steps col fresh).prove stageLayer col
        ⟨point, claims.1.1, claims.1.2, C.inputWeights claims.2.1⟩)) :
    KeccakStageSpec C steps col point claims := by
  unfold KeccakStageSpec
  dsimp only
  rw [hC _ hv]
  have hprove := hO.prove_eq stageLayer (stageLayer_eq hL)
  unfold packLog at hprove
  rw [← hprove, show (openingOf : List E × List E → ProverAsm.Model.Orch.Opening) =
      ofGkrOpening ∘ gkrOpeningOf from rfl, ← Script.map_map,
    Script.map_alongside_of_follows hF]
  rfl

end

end ProverAsm.Model.KeccakGkr.Stage
