module

public import ProverAsm.Model.KeccakGkr.Stage.ProveRet
public import ProverAsm.Model.Orch.PublicInput
public import ProverAsm.Model.Orch.Shapes
public import ProverAsm.Model.Orch.Prefix

/-!
# The prover model computes the specification's prover

`modelProve_eq_specProve`: on an execution `t` of `prog` on `input` with a witness `W`, at a rate
in `1..=4`, the model of `cpu::prove` (`ProverAsm.Model.Orch.prove`) on the program, the hints and
the public input's halves makes a transcript `S` and its statistics, and the specification's
prover `LeanVM.Prover.prove`, over any permutation, is the run of `S` from the sponge's seed.

Every hypothesis is open work, a named statement whose docstring names its owner:

* `ExecutorEnds`: the executor runs the program with no unconstrained read (ExecModel, the
  executor's link to the orchestration);
* `LayoutFits`: `layout_of`'s stack is at most `2^maxLogStack` words (lane A, `layout_of`);
* `LaneAStages`: the stages of lane A's components, `Stages`' fields but the shapes and the
  Keccak reduction's (lane A, OrchGlueA);
* `KeccakWitnessEnds`: the witness build's `q_keccak` and the Keccak reduction's data are the
  specification's, the column written by `write_committed` (the witness build's owners);
* `KeccakCallees`: the orchestration's Keccak callees are the Keccak GKR's models, and
  `input_weights` the verifier crate's (B2.4 to B2.7, instantiating the callees).

The Keccak reduction's stage fields are not hypotheses: `keccakStageUpTo_of_models` gives them
from the layer model's `proveLayer_eq` (`layerEnds_of`), the opening model's `prove_eq` and
`open_eq_ret`, and the reduction's following of the verifier (`followsUpTo_keccakProveRet`).
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.Script (FollowsUpTo VReturns)
open ProverAsm.Model.Orch
open ProverAsm.Model.KeccakGkr.Stage (LayerEnds CalleesAreModels layerEnds_of
  keccakStageUpTo_of_models packLog keccakOutputWeights_length)

@[expose] public section

variable {T : Types}

/-! ## The open work -/

/-- **The executor runs the program** (owner: ExecModel, `execute::execute_with` and its link to
the orchestration): on the program, the hints and the public input's halves it returns the run
`exec`, which read no cell before writing it. -/
structure ExecutorEnds (C : Callees T) (program : T.Program) (hints : T.Hints)
    (publicInput : E × E) (exec : Execution T) : Prop where
  runs : (C.executeWith program hints publicInput).1 = .ok exec
  constrained : exec.unconstrainedReads = []

/-- The layout `prove_execution` derives from the run's sizes. -/
def layoutOfRun (C : Callees T) (program : T.Program) (exec : Execution T) : Layout T :=
  C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)

/-- The witness `prove_execution` builds. -/
def witnessOfRun (C : Callees T) (program : T.Program) (hints : T.Hints) (publicInput : E × E)
    (exec : Execution T) : Witness T :=
  C.build program exec (layoutOfRun C program exec) (C.executeWith program hints publicInput).2

/-- **The stack fits** (owner: lane A, `layout_of` against `buildLayout`): the layout of the run's
sizes has at most `2^maxLogStack` words. -/
def LayoutFits (C : Callees T) (program : T.Program) (exec : Execution T) : Prop :=
  (layoutOfRun C program exec).shape.mu ≤ Whir.maxLogStack

/-- **The stages of lane A's components** (owner: lane A, OrchGlueA): the layout, the commitment
and its out-of-domain sample, the bus, the table sumcheck and the stacked opening, as `Stages`
asks them of the witness `w` against the specification's `W`. -/
structure LaneAStages (C : Callees T) (logBytecode : Nat) (program : T.Program) (w : Witness T)
    (W : LeanVM.Prover.Witness) (ρ : Nat) (busRel : BusResult → BusProof → Prop) : Prop where
  logMem : w.logMem = W.layout.logMemory
  rows : w.layout.rows = W.rows
  placements : PlacementsAgree w.layout W.layout
  mu : w.layout.shape.mu = W.layout.stackLog
  whirCommit : C.whirCommit w.q W.layout.stackLog ρ = stackWordFast W.layout.stackLog ρ W.stack
  oodSample : C.oodSample w.q W.layout.stackLog =
    (oodFast W.layout.stackLog W.stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩
  busMoves : (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring logBytecode w.layout).1 tableSpans).map (fun _ ↦ ()) = busFast W.layout W.cols
  busFollows : FollowsUpTo busRel (verifyBusBalance W.layout)
    (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring logBytecode w.layout).1 tableSpans)
  busClaims : ∀ a b, busRel a b → b.claims = a.claims.map ColumnClaim.ofSpec ∧ b.point = a.point
  tableMoves : ∀ a b, VReturns (verifyBusBalance W.layout) a → busRel a b → ∀ xi,
    (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point).map
      (fun _ ↦ ()) = tableFastAfter W.cols W.layout.tableLogHeights a xi
  tableFollows : ∀ a b, VReturns (verifyBusBalance W.layout) a → busRel a b → ∀ xi,
    FollowsUpTo (fun ev tc ↦ tc = claimsOf ev) (tableVerifier W.layout a xi)
      (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point)
  openBatch : ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
    ∀ point slices, point.length = (W.layout.placement qkeccak).variableCount →
      slices.length = 64 → C.openBatch W.layout.stackLog ρ w.q points
        ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
      (ringFast point slices).bind fun r ↦
        openingFast W.layout.stackLog ρ W.stack (r.claim W.layout :: descs)

/-- **The verifier's phases return claims of the right shapes**: the bus's claims are on framework
columns at points of their variables, and the table sumcheck's evaluations are one per table, at
its log-height and width (`verifierShapes_of`). -/
structure VerifierShapes (W : LeanVM.Prover.Witness) : Prop where
  busShape : ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ c ∈ a.claims,
    c.column < globalColumnCount ∧ c.point.length = (W.layout.placement c.column).variableCount
  tableShape : ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ xi ev,
    VReturns (tableVerifier W.layout a xi) ev → TableShape W.layout ev

/-- **The witness build's Keccak data** (owners: the witness build, lane A's `cpu::build`, and B's
`keccak::Blocks::place` and `Witness::write_committed`): `q_keccak`'s window of the stack is the
specification's `qkeccak` column, written by `write_committed` for the `steps` input states
`inputs` of the `KECCAK` table, and the reduction's data are `keccak::shape` of the steps. -/
structure KeccakWitnessEnds (w : Witness T) (W : LeanVM.Prover.Witness) (steps : Nat)
    (inputs : Array KeccakState) : Prop where
  steps_eq : steps = W.rows.getD opKeccak 0
  qKeccak : qKeccakOf w = W.cols.getD qkeccak #[]
  reduction : w.keccakReduction = ⟨shape steps, steps⟩
  size : inputs.size = steps
  written : ProverAsm.Model.KeccakGkr.Witness.WrittenBy (packLog steps) inputs
    (W.cols.getD qkeccak #[])

/-- **The orchestration's Keccak callees are the Keccak GKR's models** (owners: B2.4 to B2.7, which
instantiate the callees by the machine code's contracts): `Witness::from_committed` then
`Witness::prove` with `prove_layer` per layer, in the fresh memory `fresh`, and `input_weights`
the verifier crate's. -/
structure KeccakCallees (C : Callees T) (steps : Nat) (col : Array K)
    (fresh : ProverAsm.Model.KeccakGkr.Witness.Buf) : Prop where
  models : CalleesAreModels C steps col fresh
  inputWeights : C.inputWeights = ProverAsm.Model.KeccakGkr.Stage.inputWeights

/-! ## The stages -/

/-- **The verifier's shapes on a witness's layout**, from `buildLayout`'s
(`busShape_of_buildLayout`, `tableShape_of_buildLayout`). -/
theorem verifierShapes_of {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : VerifierShapes W where
  busShape _ ha := (busShape_of_buildLayout (witness_buildLayout hW) ha).1
  tableShape _ ha _ _ hev :=
    tableShape_of_buildLayout (witness_buildLayout hW) (busShape_of_buildLayout
      (witness_buildLayout hW) ha).2 hev

/-- **The orchestration's stages**, from lane A's, the verifier's shapes and the Keccak GKR
stage's models. -/
theorem stages_of (C : Callees T) {logBytecode : Nat} {program : T.Program} {w : Witness T}
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {ρ : Nat}
    {busRel : BusResult → BusProof → Prop} (hA : LaneAStages C logBytecode program w W ρ busRel)
    (hV : VerifierShapes W) {steps : Nat} {inputs : Array KeccakState}
    (hK : KeccakWitnessEnds w W steps inputs) {fresh : ProverAsm.Model.KeccakGkr.Witness.Buf}
    (hKC : KeccakCallees C steps (W.cols.getD qkeccak #[]) fresh) :
    Stages C logBytecode program w W ρ busRel := by
  have hτ : W.layout.tableLogHeights.getD opKeccak 0 = (shape steps).nLog := by
    rw [witness_keccak_nLog hW, hK.steps_eq]
  have hL : LayerEnds steps (W.cols.getD qkeccak #[]) fresh := layerEnds_of fresh hK.size hK.written
  have hk := keccak_upTo_of_stage C hK.qKeccak hK.reduction hτ hV.tableShape
    fun a ha xi ev hev zs ↦ keccakStageUpTo_of_models C hKC.models hL hKC.inputWeights
      (by rw [(hV.tableShape a ha xi ev hev).2 opKeccak (by decide) |>.1, hτ])
      (by simp only [keccakClaimsAt]; exact keccakOutputWeights_length _)
  exact ⟨hA.logMem, hA.rows, hA.placements, hA.mu, hA.whirCommit, hA.oodSample, hA.busMoves,
    hA.busFollows, hA.busClaims, hV.busShape, hA.tableMoves, hA.tableFollows, hV.tableShape,
    hk.1, hk.2, hA.openBatch⟩

/-! ## The end theorem -/

/-- **The prover model computes the specification's prover.** On an execution `t` of `prog` on
`input` whose witness is `W`, at a rate in `1..=4`: the model of `cpu::prove` on the program, the
hints and the public input's halves `(word0, word1)` returns a transcript and the run's statistics,
and `LeanVM.Prover.prove` over any permutation `F` is that transcript run from the sponge's seed,
given the open work: the executor (`ExecutorEnds`), the stack's bound (`LayoutFits`), lane A's
stages (`LaneAStages`), the witness build's Keccak data
(`KeccakWitnessEnds`) and the Keccak callees (`KeccakCallees`). -/
theorem modelProve_eq_specProve (C : Callees T) {m : Type → Type} [Monad m]
    (F : KeccakState → m KeccakState) {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness} {ρ : Nat}
    (hW : witness? prog input t = some W) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    {program : T.Program} {hints : T.Hints} {exec : Execution T}
    (hE : ExecutorEnds C program hints (input.word0, input.word1) exec)
    (hfit : LayoutFits C program exec) {busRel : BusResult → BusProof → Prop}
    (hA : LaneAStages C (C.logBytecode program) program
      (witnessOfRun C program hints (input.word0, input.word1) exec) W ρ busRel)
    {steps : Nat} {inputs : Array KeccakState}
    (hK : KeccakWitnessEnds (witnessOfRun C program hints (input.word0, input.word1) exec) W steps
      inputs)
    {fresh : ProverAsm.Model.KeccakGkr.Witness.Buf}
    (hKC : KeccakCallees C steps (W.cols.getD qkeccak #[]) fresh) :
    let w := witnessOfRun C program hints (input.word0, input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (input.word0, input.word1) ρ
    (∃ stats, prove C program hints (input.word0, input.word1) ρ = .ok (S, stats)) ∧
      LeanVM.Prover.prove F prog input t ρ =
        spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s := by
  intro w S
  refine ⟨⟨⟨exec.cycles, w.layout.rows, C.committedSize w, exec.memUsed⟩, ?_⟩, ?_⟩
  · rw [prove_of_executed C hρ hE.runs]
    exact proveExecution_of_fits C hE.constrained hfit
  · have h := specProve_eq_runScript_upTo C F hW hρ (stages_of C hW hA (verifierShapes_of hW) hK hKC)
    rw [digestHalves_publicInputDigest] at h
    exact h

end

end ProverAsm.Model.End
