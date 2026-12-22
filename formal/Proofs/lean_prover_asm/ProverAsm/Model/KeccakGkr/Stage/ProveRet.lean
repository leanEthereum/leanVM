module

public import ProverAsm.Model.KeccakGkr.Stage.Follows
public import ProverAsm.Model.KeccakGkr.Stage.Spec
public import ProverAsm.Model.KeccakGkr.Stage.InputWeights
public import ProverAsm.Model.KeccakGkr.Open.Prove
public import ProverAsm.Model.KeccakGkr.Open.Blocks
public import ProverAsm.Model.KeccakGkr.Layer.Equiv
import Common.Log2Ceil

/-!
# The stage's run follows the verifier's reduction until it fails

`prove_ret_eq`: `Witness::prove`, with the layers given as the statement's, is `keccakProveRet`
(`prove_eq` with the opening's return, from `open_eq_ret`); with `followsUpTo_keccakProveRet` it
follows `verifyKeccak` until it fails, ending in the verifier's opening (`openFollowsUpTo_of`).
`openEnds_of` gives the opening's `OpenEnds` from `prove_eq`; `keccakStageUpTo_of_models`
composes the stage's end statement up to the verifier's failure from the layer's end statement
alone, with the orchestration's callees the models and `input_weights` the verifier crate's.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier LeanVM Finset
open ProverAsm.Model.KeccakGkr.Stage (keccakProveRet)

@[expose] public section

/-- **`Witness::prove` is `keccakProveRet`**, `prove_eq`'s statement with the opening's value: the
same proof, closed by `open_eq_ret`. -/
theorem prove_ret_eq (P : ℕ) (hP : 5 ≤ P) (w : Witness.WitnessM) (hw : w.shape = ⟨P + 4, 12⟩)
    (committed : Array K)
    (proveLayer : Witness.WitnessM → ℕ → KeccakClaim → Script KeccakClaim)
    (hlayer : ∀ d < 12, ∀ c : KeccakClaim, c.point.length = P + 1 →
      proveLayer w d c = layerProve (fun i ↦ committed.getD i 0) P d c)
    (output : OutputClaim) (inputs : List E × E) (hinst : output.instance.length = P + 4)
    (hbs : output.blockWeights.size = 4096)
    (hbw : ∀ o < 64, ∀ z < 64, output.blockWeights.getD (64 * o + z) 0 =
      ((inputSlotWeights inputs.1).getD o #[]).getD z 0) :
    w.prove proveLayer committed output =
      keccakProveRet (fun i ↦ committed.getD i 0) P output.instance (output.weights, output.value)
        inputs := by
  unfold Witness.WitnessM.prove keccakProveRet
  rw [hw]
  dsimp only
  rw [segLog_shapeOf, keccakSegmentBits_eq, show Ps.sampleVec 1 = Script.sampleN 1 from rfl]
  refine Script.bind_congr fun segment hseg ↦ ?_
  have hdrop : (output.instance.drop 4 ++ segment).drop P = segment := by
    rw [List.drop_left' (by rw [List.length_drop, hinst]; omega)]
  -- the committed outputs' weights
  have hcw : ∀ o < 64, ∀ z < 64,
      (slotWeights (shapeOf P) (firstClaim (output.instance.take 4) (output.instance.drop 4 ++ segment)
        output.weights) 1 ((shapeOf P).segments - 1)).getD (64 * o + z) 0 =
      slotWeightOf (eqKernel segment) output.weights.toArray 1 (keccakSegments - 1) o z := by
    intro o ho z hz
    rw [slotWeights_getD _ _ _ _ (by rw [slotLog_shapeOf]; exact ho) hz, packVars_shapeOf,
      segments_shapeOf, keccakSegments_eq]
    simp only [firstClaim, hdrop]
  -- the claims at the instance point
  generalize hfirst : firstClaim (output.instance.take 4) (output.instance.drop 4 ++ segment)
    output.weights = first at hcw ⊢
  generalize hCW : slotWeightOf (eqKernel segment) output.weights.toArray 1 (keccakSegments - 1) =
    committedW at hcw ⊢
  have hcwSize : (slotWeights (shapeOf P) first 1 ((shapeOf P).segments - 1)).size = 4096 := by
    rw [size_slotWeights, slotLog_shapeOf]; rfl
  have hsums : ∀ x < 2 ^ (P + 4),
      (AtInstance.new (shapeOf P) committed first output.blockWeights).sums.getD (2 * x) 0 =
        (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4) committedW).getD x 0 ∧
      (AtInstance.new (shapeOf P) committed first output.blockWeights).sums.getD (2 * x + 1) 0 =
        (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4)
          fun o z ↦ ((inputSlotWeights inputs.1).getD o #[]).getD z 0).getD x 0 := by
    intro x hx
    obtain ⟨h0, h1⟩ := atInstance_sums P hP committed _ _ hcwSize hbs hx
    exact ⟨h0.trans (stepSumsSpec_congr _ _ hcw hx), h1.trans (stepSumsSpec_congr _ _ hbw hx)⟩
  have hval : (AtInstance.new (shapeOf P) committed first output.blockWeights).value
      (eqTable output.instance) = sumRange (2 ^ (P + 4)) fun x ↦ (eqTable output.instance).getD x 0 *
        (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4) committedW).getD x 0 := by
    rw [value_eq P hP _ (by rw [AtInstance.new, size_stepSums, n_shapeOf]; rfl), sumRange_eq,
      sumRange_eq]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(hsums x (Finset.mem_range.mp hx)).1]
  rw [hval]
  generalize sumRange (2 ^ (P + 4)) (fun x ↦ (eqTable output.instance).getD x 0 *
    (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4) committedW).getD x 0) = v
  rw [show Ps.addScalar v = Script.sendE v from rfl]
  refine congrArg (Script.bind _) (funext fun _ ↦ ?_)
  have hclaim : KeccakClaim.mk (v + (eqTable segment).getD ((shapeOf P).segments - 1) 0 * output.value)
      first.mu first.point first.weights =
      keccakFirstClaim output.instance segment (output.weights, output.value) v := by
    subst hfirst
    simp only [firstClaim, keccakFirstClaim, eqTable_eq, segments_shapeOf, keccakSegments_eq,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  have hpt : (keccakFirstClaim output.instance segment (output.weights, output.value) v).point.length =
      P + 1 := by
    simp only [keccakFirstClaim, List.length_append, List.length_drop, hinst, returns_sampleN 1 hseg]
    omega
  rw [hclaim, List.range_eq_range', layersM_eq _ _ _ hlayer _ (fun d hd ↦ by simpa using hd) _ hpt]
  refine congrArg (Script.bind _) (funext fun claim ↦ ?_)
  exact open_eq_ret P hP committed claim _ (by rw [size_eqTable, hinst]) _ _ committedW _
    (fun x hx ↦ (hsums x hx).1) (fun x hx ↦ (hsums x hx).2) hcw hbw

end

end ProverAsm.Model.KeccakGkr

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier
open ProverAsm.Model.Orch (Callees Types KeccakStageUpTo shape)

@[expose] public section

/-- The reduction's steps are at least a block: `P = nLog - 4` is at least `5`, and
`nLog = P + 4`. -/
theorem packLog_spec (steps : Nat) : 5 ≤ packLog steps ∧ (shape steps).nLog = packLog steps + 4 := by
  have : 9 ≤ (shape steps).nLog := le_max_right _ _
  unfold packLog
  omega

theorem stageWitness_shape (steps : Nat) (col : Array K) (fresh : Witness.Buf) :
    (stageWitness steps col fresh).shape = ⟨packLog steps + 4, 12⟩ := by
  show toGkrShape (shape steps) = _
  rw [toGkrShape, ← (packLog_spec steps).2]
  rfl

/-- **The opening's end statement, from its model's `prove_eq`**, the block's weights the
statement's. -/
theorem openEnds_of {steps : Nat} {col : Array K} {fresh : Witness.Buf} {point : List E}
    {claims : (List E × E) × (List E × E)} {bw : Array E}
    (hpt : point.length = (shape steps).nLog) (hbs : bw.size = 4096)
    (hbw : ∀ o < 64, ∀ z < 64, bw.getD (64 * o + z) 0 =
      ((inputSlotWeights claims.2.1).getD o #[]).getD z 0) :
    OpenEnds steps col fresh point claims bw where
  prove_eq pl hpl :=
    prove_eq (packLog steps) (packLog_spec steps).1 _ (stageWitness_shape steps col fresh) col pl
      hpl ⟨point, claims.1.1, claims.1.2, bw⟩ claims.2 (by rw [hpt, (packLog_spec steps).2]) hbs hbw

/-- **The stage's run follows `verifyKeccak` until it fails**, from the layer's end statement:
`Witness::prove` is `keccakProveRet` (`prove_ret_eq`), which follows the verifier
(`followsUpTo_keccakProveRet`). -/
theorem openFollowsUpTo_of {steps : Nat} {col : Array K} {fresh : Witness.Buf} {point : List E}
    {claims : (List E × E) × (List E × E)} {bw : Array E} (hL : LayerEnds steps col fresh)
    (hpt : point.length = (shape steps).nLog) (hbs : bw.size = 4096)
    (hbw : ∀ o < 64, ∀ z < 64, bw.getD (64 * o + z) 0 =
      ((inputSlotWeights claims.2.1).getD o #[]).getD z 0) :
    OpenFollowsUpTo steps col fresh point claims bw := by
  unfold OpenFollowsUpTo
  rw [prove_ret_eq (packLog steps) (packLog_spec steps).1 _ (stageWitness_shape steps col fresh)
    col stageLayer (stageLayer_eq hL) ⟨point, claims.1.1, claims.1.2, bw⟩ claims.2
    (by rw [hpt, (packLog_spec steps).2]) hbs hbw, (packLog_spec steps).2]
  exact followsUpTo_keccakProveRet _ _ _ _ _

/-- `keccakOutputWeights` as its fold, stated of the function: the kernel then compares the two
bodies as terms, where an equation at an argument would evaluate the fold. -/
theorem keccakOutputWeights_eq : keccakOutputWeights = fun words ↦
    ((List.range keccakOutputWords).foldl (fun (acc : Array E) w ↦
      (outputWordWindows w).foldl (fun acc win ↦
        (List.range win.len).foldl (fun acc z ↦
          acc.modify (64 * win.slot + win.fromBit + z)
            (· + words.getD w 0 * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
      (Array.replicate keccakBits 0)).toList := rfl

/-- The first claim's weights are `1600` long. -/
theorem keccakOutputWeights_length (words : List E) : (keccakOutputWeights words).length = 1600 := by
  rw [keccakOutputWeights_eq, Array.length_toList,
    size_adds_foldl (fun w ↦ adds_foldl fun win ↦ adds_foldl fun z ↦ adds_modify _ _),
    Array.size_replicate]
  rfl

/-- A layer's next claim has `1600` weights. -/
theorem keccakLinearTranspose_length (w : List E) : (keccakLinearTranspose w).length = 1600 := by
  unfold keccakLinearTranspose
  dsimp only
  simp [List.length_flatMap]

theorem size_inputWeights (rho : List E) : (inputWeights rho).size = 4096 := by
  unfold inputWeights weightsOf
  rw [size_adds_foldl (fun w ↦ adds_foldl fun win ↦ adds_foldl fun z ↦ adds_modify _ _),
    Array.size_replicate, qkeccak_slots]

/-- **The Keccak GKR stage's end statement up to the verifier's failure, from the layer's**: with
the orchestration's callees the models and `input_weights` the verifier crate's, at a point of the
steps' variables. -/
theorem keccakStageUpTo_of_models {T : Types} (C : Callees T) {steps : Nat} {col : Array K}
    {fresh : Witness.Buf} {point : List E} {claims : (List E × E) × (List E × E)}
    (hC : CalleesAreModels C steps col fresh) (hL : LayerEnds steps col fresh)
    (hw : C.inputWeights = inputWeights) (hpt : point.length = (shape steps).nLog)
    (hwl : claims.1.1.length = 1600) :
    KeccakStageUpTo C steps col point claims := by
  have hbs : (C.inputWeights claims.2.1).size = 4096 := by rw [hw, size_inputWeights]
  have hbw := fun o ho z hz ↦ (show InputWeightsSpec C.inputWeights from hw ▸ inputWeights_spec)
    claims.2.1 o z ho hz
  have hv : ValidOC steps ⟨point, claims.1.1, claims.1.2, C.inputWeights claims.2.1⟩ :=
    ⟨hpt.trans (packLog_spec steps).2, hwl⟩
  exact keccakStageUpTo_of C hC hL hv (openEnds_of hpt hbs hbw) (openFollowsUpTo_of hL hpt hbs hbw)

end

end ProverAsm.Model.KeccakGkr.Stage

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier LeanVM
open ProverAsm.Model.Orch (shape)

@[expose] public section

/-- The steps fit the reduction's `2^nLog` instances. -/
theorem steps_le (steps : Nat) : steps ≤ 2 ^ (shape steps).nLog := by
  have h1 : steps ≤ 2 ^ log2Ceil steps := by
    rw [LeanVM.log2Ceil_eq_clog]; exact Nat.le_pow_clog (by decide) steps
  exact h1.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))

/-- **The layer's end statement, from the layer model's `proveLayer_eq`**: on a column
`Witness::write_committed` wrote for `steps` inputs (`WrittenBy`), the witness `from_committed`
rebuilds holds the statement's masks (`blocksHold_fromCommitted`), so `prove_layer` is
`layerProve` at every layer, from any padding rows. -/
theorem layerEnds_of {steps : Nat} {col : Array K} (fresh : Witness.Buf)
    {inputs : Array LeanVM.Semantics.KeccakState} (hsize : inputs.size = steps)
    (h : Witness.WrittenBy (packLog steps) inputs col) : LayerEnds steps col fresh where
  layer_eq d hd claim hc pads := by
    obtain ⟨hP, hn⟩ := packLog_spec steps
    have hsh : toGkrShape (shape steps) = ⟨packLog steps + 4, 12⟩ := by
      show (⟨(shape steps).nLog, 12⟩ : Witness.Shape) = _
      rw [hn]
    have hle : inputs.size ≤ 2 ^ (packLog steps + 4) := by rw [hsize, ← hn]; exact steps_le steps
    have hb := Witness.blocksHold_fromCommitted hP hle (Witness.colOf_of_writtenBy hP h) fresh
      (step := d) hd
    rw [Witness.ofLane_colBuf, hsize] at hb
    unfold stageWitness
    rw [hsh]
    exact Layer.proveLayer_eq hP hb claim hc

end

end ProverAsm.Model.KeccakGkr.Stage
