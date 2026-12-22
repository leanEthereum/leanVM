module

public import ProverAsm.Model.KeccakGkr.Layer.Local
public import ProverAsm.Model.KeccakGkr.Layer.Final
public import ProverAsm.Model.KeccakGkr.Layer.Product

/-!
# `prove_layer` is the statement's `layerProve`

`proveLayer_eq`: the model of `prove_layer` makes the moves of `layerProve` and returns its claim,
when the witness's blocks hold the statement's masks (`BlocksHold`) and the rounds over the packs
and segments (`packPhase`) make the statement's pack rounds (`PackPhaseCorrect`). The product
polynomial is `productCoeffs_eq`, the position rounds `localRounds_eq`, the next claim's weights
`chiWeights_eq` and `linearTranspose_eq`, the instance weights `muAt_eq`.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The statement's pack rounds, returning their challenges and the first `1600` entries of the
last pack row. -/
def packRoundsSpec (masks : Array (Array ℕ)) (claim : KeccakClaim) (s : E) :
    Script (List E × Row) :=
  let mu := keccakInstanceWeights s
  (sumcheckBy (packRound (sumE mu) claim.weights.toArray) packFold (claim.point.map some)
      (packStart masks mu claim.point)).bind fun pk ↦
    Script.ret (pk.1, Array.ofFn (n := keccakBits) fun j ↦ pk.2.get 0 j.val)

/-- **The rounds over the packs and segments are the statement's**, at every point `s` of a
layer: the claim's value there is `G(s)`. -/
def PackPhaseCorrect (W : LayerWitness) (padsIn : Array Row) (step : ℕ) (masks : Array (Array ℕ))
    (claim : KeccakClaim) : Prop :=
  ∀ t : E, packPhase W padsIn step claim (packProducts W step claim) (keccakLayerPoint t)
      (polyEval (productCoeffs claim (packProducts W step claim)) (keccakLayerPoint t)) =
    packRoundsSpec masks claim (keccakLayerPoint t)

/-- `halfUp` eleven times takes the `1600` positions to one entry. -/
theorem halfUp_iterate_1600 : halfUp^[keccakLocalBits] keccakBits = 1 := by decide

/-- The position tables from the pack rounds' last row are the statement's `posStart`'s prefix. -/
theorem localInv_start (w : List E) (row : ℕ → E) :
    LocalInv keccakLocalBits
      (Array.ofFn (n := keccakBits) fun j ↦
        (⟨w.getD j.val 0, (Array.ofFn (n := keccakBits) fun j ↦ row j.val).getD j.val 0,
          (Array.ofFn (n := keccakBits) fun j ↦ row j.val).getD (keccakAlong j.val 1) 0,
          (Array.ofFn (n := keccakBits) fun j ↦ row j.val).getD (keccakAlong j.val 2) 0⟩ :
            LocalEntry))
      (posStart row w.toArray) where
  size_wt := by simp [posStart, keccakLocalBits]
  size_t0 := by simp [posStart, keccakLocalBits]
  size_t1 := by simp [posStart, keccakLocalBits]
  size_t2 := by simp [posStart, keccakLocalBits]
  size_le := by simp [keccakLocalBits, keccakBits]
  get i := by
    have hrow (k : ℕ) (hk : k < 1600) :
        (Array.ofFn (n := keccakBits) fun j ↦ row j.val).getD k 0 = row k :=
      getD_ofFn_lt _ (show k < keccakBits from hk) 0
    by_cases hi : i < 1600
    · rw [getD_ofFn_lt _ (show i < keccakBits from hi), entryOf, posStart]
      simp only
      rw [getD_ofFn_lt _ (show i < 2048 by omega), getD_ofFn_lt _ (show i < 2048 by omega),
        getD_ofFn_lt _ (show i < 2048 by omega), getD_ofFn_lt _ (show i < 2048 by omega)]
      simp only [hi, ite_true, hrow i hi, hrow _ (along_lt' hi 1), hrow _ (along_lt' hi 2)]
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
    · rw [getD_of_le _ (by simp [keccakBits]; omega), entryOf, posStart]
      simp only
      simp only [getD_ofFn, hi, ite_false]
      split_ifs <;> rfl

/-- **The position rounds and the next claim** of `prove_layer` are the statement's, from the
pack rounds' challenges and last row. -/
theorem finishLayer_eq (claim : KeccakClaim) (s : E) (point : List E) (row : ℕ → E) :
    finishLayer claim s point (Array.ofFn (n := keccakBits) fun j ↦ row j.val) =
      (sumcheckBy (posRound (sumE (keccakInstanceWeights s))) posFold
          (List.replicate keccakLocalBits none) (posStart row claim.weights.toArray)).bind fun ps ↦
      (Script.sendList [ps.2.t0.getD 0 0, ps.2.t1.getD 0 0, ps.2.t2.getD 0 0]).bind fun _ ↦
      Script.sampleE.bind fun b ↦
      Script.ret ⟨ps.2.t0.getD 0 0 + b * (ps.2.t1.getD 0 0 + b * ps.2.t2.getD 0 0),
        keccakInstanceWeights s, point, keccakLinearTranspose (batchWeights ps.1 b)⟩ := by
  unfold finishLayer
  dsimp only
  rw [muAt_eq, localRounds_eq _ _ _ _ _ (localInv_start claim.weights row), Script.bind_assoc]
  refine Script.bind_congr fun ps _ ↦ ?_
  rw [Script.ret_bind]
  simp only [Array.size_ofFn, halfUp_iterate_1600, List.nil_append]
  have he : (truncTables 1 ps.2).getD 0 ⟨0, 0, 0, 0⟩ = entryOf ps.2 0 := by
    rw [truncTables, getD_ofFn_lt _ (show 0 < 1 by omega)]
  rw [he]
  simp only [entryOf]
  refine Script.bind_congr fun _ _ ↦ ?_
  refine congrArg Script.sample (funext fun b ↦ ?_)
  simp only [Script.ret_bind]
  rw [chiWeights_eq, linearTranspose_eq, List.toList_toArray]

/-- **`prove_layer` is `layerProve`**: the model makes the statement's moves for layer `d` and
returns its claim, when the witness's blocks hold the masks of the states `11 - d` rounds into each
segment and its pack rounds are the statement's. -/
theorem proveLayer_eq {W : LayerWitness} {padsIn : Array Row} {step P d : ℕ} {col : ℕ → K}
    (hP : 5 ≤ P) (h : BlocksHold W step P (layerMasks col P (11 - d))) (claim : KeccakClaim)
    (hlen : claim.point.length = P + 1)
    (hpack : PackPhaseCorrect W padsIn step (layerMasks col P (11 - d)) claim) :
    proveLayer W padsIn step claim = layerProve col P d claim := by
  unfold proveLayer layerProve
  dsimp only
  rw [productCoeffs_eq hP h claim hlen]
  refine Script.bind_congr fun _ _ ↦ ?_
  refine congrArg Script.sample (funext fun t ↦ ?_)
  simp only [Script.ret_bind]
  have hp := hpack t
  rw [productCoeffs_eq hP h claim hlen] at hp
  rw [hp, packRoundsSpec, Script.bind_assoc]
  refine Script.bind_congr fun pk _ ↦ ?_
  rw [Script.ret_bind]
  dsimp only
  rw [finishLayer_eq claim _ pk.1 (pk.2.get 0)]

end

end ProverAsm.Model.KeccakGkr.Layer
