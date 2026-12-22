module

public import ProverAsm.Model.End.Exec
public import ProverAsm.Model.End.Layer

/-!
# The orchestration's Keccak callees as the Keccak GKR's models

`withKeccakModels`: the orchestration's callees with `keccak_gkr`'s functions their models:
`Witness::from_committed` (`Witness.fromCommitted`), `Witness::prove` (`WitnessM.prove`) over
`prove_layer` on words (`keccakLayerW`), `Witness::write_committed` (`Witness.writeCommitted`) and the verifier crate's
`input_weights` (`Stage.inputWeights`).

* `keccakCallees_of`: with these callees, `KeccakCallees` holds on a column `write_committed`
  wrote (`WrittenBy`): the layer prover is `prove_layer` on words (`keccakLayerW`), which makes
  `layerProve`'s moves on the claims the reduction gives it (`keccakLayerW_eq`);
* `keccakWitnessEnds_of`: `KeccakWitnessEnds` holds once `cpu::build` places `Blocks::place`'s
  column and the reduction's data, its column the specification's (`KeccakBuildEnds`, lane A's
  `cpu::build` and the executor's lanes): the column is `write_committed`'s (`WrittenBy`);
* `modelProve_eq_specProve_models`: the end theorem with these callees.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch
open ProverAsm.Model.KeccakGkr.Stage (stageWitness stageWitness_shape stageLayer stageLayer_eq
  layerEnds_of toGkrShape toGkrOutputClaim ofGkrOpening packLog packLog_spec)

@[expose] public section

/-- The orchestration's types with the executor's and the Keccak GKR witness's models. -/
abbrev ModelTypes (Program Trace Block : Type) : Types :=
  ExecTypes Program Trace Block ProverAsm.Model.KeccakGkr.Witness.WitnessM

variable {Program Trace Block : Type}

/-- **`Witness::write_committed`'s column** for the lanes `lanes` at the shape `sh`, as field
elements, `2^(nLog + 6)` of them (`q_keccak`'s window): the buffer `committed` of length `len` it
writes into, the fresh memory `fresh` of its padding block. -/
def writeCommittedCol (sh : Orch.Shape) (lanes : List KeccakState)
    (committed : ProverAsm.Model.KeccakGkr.Witness.Buf) (len : Nat)
    (fresh : ProverAsm.Model.KeccakGkr.Witness.Buf) : Array K :=
  Array.ofFn (n := 2 ^ (sh.nLog + 6)) fun i ↦
    K.ofLane (ProverAsm.Model.KeccakGkr.Witness.writeCommitted (toGkrShape sh) lanes.toArray
      committed len fresh i)

theorem writeCommittedCol_getD {sh : Orch.Shape} {lanes : List KeccakState}
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {fresh : ProverAsm.Model.KeccakGkr.Witness.Buf} {i : Nat} (hi : i < 2 ^ (sh.nLog + 6)) :
    (writeCommittedCol sh lanes committed len fresh).getD i 0 =
      K.ofLane (ProverAsm.Model.KeccakGkr.Witness.writeCommitted (toGkrShape sh) lanes.toArray
        committed len fresh i) := by
  rw [Array.getD_eq_getD_getElem?, writeCommittedCol, Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hi)]
  rfl

/-- **The orchestration's callees with the Keccak GKR's models**: `from_committed` in the fresh
memory `freshR`, `Witness::prove` over `prove_layer` on words (`keccakLayerW`), `write_committed` into
`committed` (of length `len`, its padding in `freshW`), and the verifier crate's `input_weights`. -/
def withKeccakModels (C : Callees (ModelTypes Program Trace Block))
    (committed : ProverAsm.Model.KeccakGkr.Witness.Buf) (len : Nat)
    (freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf) :
    Callees (ModelTypes Program Trace Block) :=
  { C with
    inputWeights := ProverAsm.Model.KeccakGkr.Stage.inputWeights
    fromCommitted := fun sh n col ↦
      ProverAsm.Model.KeccakGkr.Witness.fromCommitted (toGkrShape sh) n
        (ProverAsm.Model.KeccakGkr.Witness.colBuf col) freshR
    witnessProve := fun w col oc ↦ (w.prove keccakLayerW col (toGkrOutputClaim oc)).map ofGkrOpening
    writeCommitted := fun sh lanes ↦ writeCommittedCol sh lanes committed len freshW }

/-! ## The open work -/

/-- **`cpu::build`'s Keccak data** (owners: lane A, `cpu::build`, for all but `size`; the
executor's model for `size`): the `KECCAK` table has `steps` rows; the run read one lane state
per step; the reduction's data are `keccak::shape` of the steps; the witness's `q_keccak` window
is the column `Blocks::place` wrote, and the specification's `qkeccak` column. -/
structure KeccakBuildEnds {T : Types} (C : Callees T) (w : Orch.Witness T) (blocks : Blocks)
    (W : LeanVM.Prover.Witness) (steps : Nat) : Prop where
  steps_eq : steps = W.rows.getD opKeccak 0
  size : blocks.lanes.length = steps
  reduction : w.keccakReduction = ⟨shape steps, steps⟩
  column : qKeccakOf w = (Blocks.place C blocks steps).1
  qKeccak : qKeccakOf w = W.cols.getD qkeccak #[]

/-! ## The callees' ends -/

/-- **The Keccak callees are the models**, on a column `Witness::write_committed` wrote for
`inputs`: `Witness::prove` over `prove_layer` on words makes `Witness::prove`'s moves over the layer
model's (`prove_eq_of_valid`), the claims the reduction gives the layers having their `P + 1`
coordinates and `1600` weights. -/
theorem keccakCallees_of (C : Callees (ModelTypes Program Trace Block))
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf} {steps : Nat} {col : Array K}
    {inputs : Array KeccakState} (hsize : inputs.size = steps)
    (h : ProverAsm.Model.KeccakGkr.Witness.WrittenBy (packLog steps) inputs col) :
    KeccakCallees (withKeccakModels C committed len freshW freshR) steps col freshR where
  models oc hv := by
    show ((stageWitness steps col freshR).prove keccakLayerW col (toGkrOutputClaim oc)).map
      ofGkrOpening = ((stageWitness steps col freshR).prove stageLayer col
        (toGkrOutputClaim oc)).map ofGkrOpening
    rw [prove_eq_of_valid (packLog steps) _ (stageWitness_shape steps col freshR) col keccakLayerW
      stageLayer (fun d hd c hc hw ↦ keccakLayerW_eq freshR hsize h d hd c hc hw.ge)
      (fun d hd c hc _ ↦ stageLayer_eq (layerEnds_of freshR hsize h) d hd c hc) (toGkrOutputClaim oc)
      hv.1 hv.2]
  inputWeights := rfl

/-- **The witness's Keccak data**, from `cpu::build`'s: the specification's `qkeccak` column is
the one `write_committed` wrote for the run's lanes. -/
theorem keccakWitnessEnds_of (C : Callees (ModelTypes Program Trace Block))
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf}
    {w : Orch.Witness (ModelTypes Program Trace Block)} {blocks : Blocks}
    {W : LeanVM.Prover.Witness} {steps : Nat}
    (h : KeccakBuildEnds (withKeccakModels C committed len freshW freshR) w blocks W steps) :
    KeccakWitnessEnds w W steps blocks.lanes.toArray where
  steps_eq := h.steps_eq
  qKeccak := h.qKeccak
  reduction := h.reduction
  size := by simp [h.size]
  written := by
    obtain ⟨-, hn⟩ := packLog_spec steps
    have hcol : W.cols.getD qkeccak #[] = writeCommittedCol (shape steps) blocks.lanes committed
        len freshW := by
      rw [← h.qKeccak]
      exact h.column
    rw [hcol]
    refine ⟨committed, len, freshW, fun i hi ↦ ?_⟩
    have h64 : 2 ^ (packLog steps + 4 + 6) = 2 ^ (packLog steps + 4) * 64 := by
      rw [Nat.pow_add]
    have hlt : i < 2 ^ ((shape steps).nLog + 6) := by
      rw [hn, h64]
      omega
    have hsh : toGkrShape (shape steps) = ⟨packLog steps + 4, 12⟩ := by
      show (⟨(shape steps).nLog, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape) = _
      rw [hn]
    rw [writeCommittedCol_getD hlt, hsh]

/-! ## The end theorem -/

/-- **The prover model computes the specification's prover, with the Keccak GKR's models.** As
`modelProve_eq_specProve_exec`, with the orchestration's Keccak callees the Keccak GKR's models
(`withKeccakModels`): `KeccakCallees` and `KeccakWitnessEnds` give way to `cpu::build`'s Keccak
data (`KeccakBuildEnds`). -/
theorem modelProve_eq_specProve_models (C₀ : Callees (ModelTypes Program Trace Block))
    {committed : ProverAsm.Model.KeccakGkr.Witness.Buf} {len : Nat}
    {freshW freshR : ProverAsm.Model.KeccakGkr.Witness.Buf}
    {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    {segThreads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := G) plan) segThreads)
    (hex : SegExecutesAs C₀ G plan segThreads program hints (input.word0, input.word1))
    {t : LeanVM.Semantics.Execution prog} (he : Exec.execute prog input adv = .ok t)
    {W : LeanVM.Prover.Witness} {ρ : Nat} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {exec : Orch.Execution (ModelTypes Program Trace Block)}
    (hrun : (C₀.executeWith program hints (input.word0, input.word1)).1 = .ok exec)
    (hfit : LayoutFits (withKeccakModels C₀ committed len freshW freshR) program exec)
    {busRel : BusResult → BusProof → Prop}
    (hA : LaneAStages (withKeccakModels C₀ committed len freshW freshR)
      (C₀.logBytecode program) program
      (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints
        (input.word0, input.word1) exec) W ρ busRel)
    {steps : Nat}
    (hB : KeccakBuildEnds (withKeccakModels C₀ committed len freshW freshR)
      (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints
        (input.word0, input.word1) exec)
      (C₀.executeWith program hints (input.word0, input.word1)).2 W steps) :
    let C := withKeccakModels C₀ committed len freshW freshR
    let w := witnessOfRun C program hints (input.word0, input.word1) exec
    let S := proveScript C (C.logBytecode program) program w (input.word0, input.word1) ρ
    (∃ stats, Orch.prove C program hints (input.word0, input.word1) ρ = .ok (S, stats)) ∧
      LeanVM.Prover.prove F prog input t ρ =
        spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
          runScript F
            (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
            S s :=
  modelProve_eq_specProve_exec (withKeccakModels C₀ committed len freshW freshR) F hlog hC
    hP hstr hmf hw hD hex he hW hρ hrun hfit hA (keccakWitnessEnds_of C₀ hB)
    (keccakCallees_of C₀ (keccakWitnessEnds_of C₀ hB).size (keccakWitnessEnds_of C₀ hB).written)

end

end ProverAsm.Model.End
