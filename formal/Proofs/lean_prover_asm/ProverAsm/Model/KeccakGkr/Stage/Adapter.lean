module

public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverAsm.Model.KeccakGkr.Open.Witness
public import ProverAsm.Model.Orch.Model

/-!
# The Keccak GKR stage's models, joined

The Keccak GKR's models come in two parts: `Witness::from_committed`, `Witness::prove` and
`open::open` (`ProverAsm.Model.KeccakGkr`, the opening's library), which take the layer's prover as
a parameter, and `prove_layer` (`ProverAsm.Model.KeccakGkr.Layer`), which reads the witness
through a view (`LayerWitness`) and the scratch's padding rows. This module joins them as the Rust
does:

* `layerView`: what `prove_layer` reads of a `Witness` (its shape, its written blocks,
  `Witness::layer`);
* the scratch (`prover::Scratch`): its padding rows start zero (`initialPads`) and each layer
  finds the rows the layer before left (`layersThreaded`); a layer whose blocks are all written
  never reads them (`proveLayer_pads_of_lt` for a layer with a padding block, which rebuilds them);
  `layersThreaded_eq` runs the threaded layers as layers that each start from any rows, when no
  layer depends on them;
* `stageLayer`: the layer's prover `Witness::prove` takes, on the view, from the zero rows;
* the orchestration's boundary types as the stage's (`toGkrShape`, `toGkrOutputClaim`,
  `ofGkrOpening`).
-/

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## The boundary types -/

/-- The orchestration's `keccak_gkr::Shape` as the stage's. -/
def toGkrShape (sh : ProverAsm.Model.Orch.Shape) : ProverAsm.Model.KeccakGkr.Shape :=
  ⟨sh.nLog, sh.depth⟩

/-- The orchestration's `keccak_gkr::OutputClaim` as the stage's. -/
def toGkrOutputClaim (oc : ProverAsm.Model.Orch.OutputClaim) :
    ProverAsm.Model.KeccakGkr.OutputClaim :=
  ⟨oc.inst, oc.weights, oc.value, oc.blockWeights⟩

/-- The stage's `keccak_gkr::Opening` as the orchestration's. -/
def ofGkrOpening (o : ProverAsm.Model.KeccakGkr.Opening) : ProverAsm.Model.Orch.Opening :=
  ⟨o.point, o.slices⟩

/-! ## The witness's view -/

/-- **What `prove_layer` reads of a `Witness`**: its shape, its written blocks, and
`Witness::layer`, block `g` of the state round `r` applies χ to, sliced. -/
def layerView (w : ProverAsm.Model.KeccakGkr.Witness) : Layer.LayerWitness :=
  ⟨⟨w.shape.nLog, w.shape.depth⟩, w.written, fun r g k ↦ (w.layer r g k).toNat⟩

@[simp] theorem layerView_written (w : ProverAsm.Model.KeccakGkr.Witness) :
    (layerView w).written = w.written := rfl

@[simp] theorem layerView_nBlocks (w : ProverAsm.Model.KeccakGkr.Witness) :
    (layerView w).shape.nBlocks = w.shape.nBlocks := rfl

/-! ## The scratch's padding rows -/

/-- `Scratch::new`'s padding rows: one zero row per segment slot. -/
def initialPads (sh : Layer.Shape) : Array Layer.Row :=
  Array.replicate (2 ^ sh.segLog) (Array.replicate keccakBits 0)

/-- **`Witness::prove`'s layers with the scratch**: layer `step` finds the padding rows
`pads step`, those the layer before left. -/
def layersThreaded (W : Layer.LayerWitness) (pads : Nat → Array Layer.Row) :
    List Nat → KeccakClaim → Script KeccakClaim
  | [], claim => .ret claim
  | step :: steps, claim =>
    (Layer.proveLayer W (pads step) step claim).bind fun c ↦ layersThreaded W pads steps c

/-- **The layer's prover `Witness::prove` runs**: `prove_layer` on the witness's view, from the
scratch's first padding rows. -/
def stageLayer (w : ProverAsm.Model.KeccakGkr.Witness) : Nat → KeccakClaim → Script KeccakClaim :=
  fun step claim ↦ Layer.proveLayer (layerView w) (initialPads (layerView w).shape) step claim

/-- A layer whose witness has a padding block rebuilds the padding rows, so it reads none it
finds. -/
theorem tablePass_pads_of_lt (W : Layer.LayerWitness) (h : W.written < W.shape.nBlocks)
    (rounds : List Nat) (rd : Layer.RoundData) (s : E) (challenges point : List E)
    (layout : Layer.Rows) (p p' : Array Layer.Row) :
    Layer.tablePass W rounds rd s challenges point layout p =
      Layer.tablePass W rounds rd s challenges point layout p' := by
  simp only [Layer.tablePass, h, ↓reduceIte]

/-- **A layer with a padding block runs the same from any padding rows.** -/
theorem proveLayer_pads_of_lt (W : Layer.LayerWitness) (h : W.written < W.shape.nBlocks)
    (step : Nat) (claim : KeccakClaim) (p p' : Array Layer.Row) :
    Layer.proveLayer W p step claim = Layer.proveLayer W p' step claim := by
  simp only [Layer.proveLayer, Layer.packPhase, tablePass_pads_of_lt W h _ _ _ _ _ _ p p']

/-- **The threaded layers are layers that each start from the padding rows `p`**, when no layer
depends on the rows it finds. -/
theorem layersThreaded_eq (W : Layer.LayerWitness) (pads : Nat → Array Layer.Row)
    (p : Array Layer.Row)
    (h : ∀ step claim (q : Array Layer.Row),
      Layer.proveLayer W q step claim = Layer.proveLayer W p step claim) :
    ∀ steps claim, layersThreaded W pads steps claim =
      ProverAsm.Model.KeccakGkr.layersM (fun step c ↦ Layer.proveLayer W p step c) steps claim
  | [], _ => rfl
  | step :: steps, claim => by
    simp only [layersThreaded, ProverAsm.Model.KeccakGkr.layersM, h step claim (pads step)]
    exact congrArg _ (funext fun c ↦ layersThreaded_eq W pads p h steps c)

end

end ProverAsm.Model.KeccakGkr.Stage
