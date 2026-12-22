module

public import ProverAsm.Model.KeccakGkr.Layer.Local
public import ProverAsm.Model.KeccakGkr.Layer.Final
public import ProverAsm.Model.KeccakGkr.Layer.Product
public import ProverAsm.Model.KeccakGkr.Layer.TableRepr
public import ProverAsm.Model.KeccakGkr.Layer.Tail

/-!
# `prove_layer` is the statement's `layerProve`

`proveLayer_eq`: the model of `prove_layer` makes the moves of `layerProve` and returns its claim,
when the witness's blocks hold the statement's masks (`BlocksHold`). The product polynomial is
`productCoeffs_eq`; the rounds over the packs and segments (`packPhase`) are the statement's pack
rounds (`packPhaseCorrect`): the bit-level rounds `skipRounds_eq`, from the first sums
`skipInv_start` and the claim `polyEval_gCoeffs`, then the rounds on the table `tailRounds_eq`, from
the table `tablePass_repr`; the position rounds are `localRounds_eq`, the next claim's weights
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

/-! ## The pack rounds -/

/-- `packPhase`'s rounds on the table, from the bit-level rounds' claim and challenges. -/
def tablePhase (W : LayerWitness) (padsIn : Array Row) (step : ℕ) (claim : KeccakClaim) (s value : E)
    (point : List E) : Script (List E × Row) :=
  let rd : RoundData := ⟨claim.weights.toArray, sumE (muAt s)⟩
  let layout : Rows := ⟨2 * W.shape.nBlocks, 2 * W.written, 2 ^ W.shape.segLog⟩
  let tb := tablePass W (W.rounds step) rd s point (claim.point.drop (skipVars + 1)) layout padsIn
  (tailRounds rd tb.2.1 (claim.point.drop skipVars)
      ⟨tb.2.2.1, tb.2.2.2, value, point, [], layout, tb.1⟩).bind fun st ↦
  Script.ret (st.point, Array.ofFn (n := keccakBits) fun j ↦ (st.src.getD 0 #[]).getD j.val 0)

/-- `packPhase` is the bit-level rounds, then `tablePhase`. -/
theorem packPhase_skip (W : LayerWitness) (padsIn : Array Row) (step : ℕ) (claim : KeccakClaim)
    (perPack : Array (Array E)) (s value : E) :
    packPhase W padsIn step claim perPack s value =
      (skipRounds claim.point (List.range' (4 - 4) 4)
          (skipSums W step claim s (binarySums claim perPack s), value, [])).bind
        fun x ↦ tablePhase W padsIn step claim s x.2.1 x.2.2 := by
  unfold packPhase
  exact Script.bind_congr fun x _ ↦ by obtain ⟨_, _, _⟩ := x; rfl

/-- The table's layout holds `2^(P - 3)` rows, two segments of `2^(P - 4)`. -/
theorem layoutOK_table {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) : LayoutOK (tableLayout W) (P - 3) where
  total := by
    simp only [tableLayout]
    rw [h.nBlocks, segLog_two h.segments, show P - 3 = (P - 5) + 2 by omega, pow_add]
    ring
  segs := Or.inr (segLog_two h.segments)
  pow := ⟨P - 4, by
    simp only [tableLayout]
    rw [h.nBlocks, show P - 4 = (P - 5) + 1 by omega, pow_succ]
    ring⟩
  one hm := by simp only [tableLayout] at hm; omega

/-- **The rounds on the table are the statement's last pack rounds**, from the state the bit-level
rounds leave at their challenges `cs`. -/
theorem tablePhase_eq {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (claim : KeccakClaim) (hlen : claim.point.length = P + 1)
    (padsIn : Array Row) (s : E) (cs : List E) (hcs : cs.length = 4) :
    let κ := sumE (keccakInstanceWeights s)
    let w := claim.weights.toArray
    let st := cs.foldl packFold (packStart masks (keccakInstanceWeights s) claim.point)
    tablePhase W padsIn step claim s (fullSum κ w st) cs =
      (sumcheckBy (packRound κ w) packFold ((claim.point.drop 4).map some) st).bind
        fun r ↦ Script.ret (cs ++ r.1, Array.ofFn (n := keccakBits) fun j ↦ r.2.get 0 j.val) := by
  intro κ w st
  set st0 := packStart masks (keccakInstanceWeights s) claim.point
  have hrest : st.rest = claim.point.drop 4 := by
    rw [foldl_packFold_rest, hcs]; rfl
  have hlay := layoutOK_table hP h
  have hrows (z : ℕ) (hz : z < 2 ^ (P - 3)) (j : ℕ) (hj : j < 1600) :
      tableRows masks s cs z j = st.get z j := by
    rw [foldl_packFold_get st0 cs (by rw [hcs]; exact show 4 ≤ claim.point.length by omega)
      (by rw [hcs, show st0.rest.length = P + 1 from hlen, show P + 1 - 4 = P - 3 by omega]; exact hz)
      hj, tableRows, hcs]
    rfl
  obtain ⟨hst⟩ : ∃ _ : st.rest = claim.point.getD 4 0 :: claim.point.drop 5, True :=
    ⟨by rw [hrest, drop_four _ (by omega)], trivial⟩
  have hseg {seg : ℕ} (hs : seg < (tableLayout W).segments) : seg < 2 := by
    simpa [tableLayout, segLog_two h.segments] using hs
  simp only [tablePhase, muAt_eq]
  refine tailRounds_eq (rd := ⟨w, κ⟩) _ _ (fun pt st ↦ Script.ret (pt,
      Array.ofFn (n := keccakBits) fun j ↦ st.get 0 j.val)) ?_ _ _ st st ?_ hrest
  · intro ts st' base hinv hst'
    exact congrArg (fun f ↦ Script.ret (ts.point, Array.ofFn (n := keccakBits) f))
      (funext fun j ↦ tailInv_last hinv hst' (show j.val < 1600 from j.isLt))
  refine ⟨by simp, rfl, by simp, ?_, ?_, fun _ ↦ ?_, fun h0 ↦ absurd rfl h0, rfl⟩
  · rw [hrest, List.length_drop, hlen, show P + 1 - 4 = P - 3 by omega]
    exact hlay
  · exact (tablePass_repr hP h _ s cs _ padsIn).congr fun z hz j hj ↦
      hrows z (hlay.total ▸ hz) j hj
  · change ValuesOK κ w st
      (tablePass W (W.rounds step) ⟨w, κ⟩ s cs (claim.point.drop 5) (tableLayout W) padsIn).2.2
    rw [tablePass_values h.segments]
    have hL : LayoutOK (tableLayout W) ((claim.point.drop 5).length + 1) := by
      rw [List.length_drop, hlen, show P + 1 - 5 + 1 = P - 3 by omega]; exact hlay
    exact pass_valuesOK _ hst _ _ hL
      (show 2 * W.written ≤ 2 * W.shape.nBlocks by have := h.written_le; omega)
      (fun z hz j hj ↦ hrows z (by
        rwa [List.length_drop, hlen, show P + 1 - 5 + 1 = P - 3 by omega] at hz) j hj)
      (fun seg hs r hr j hj ↦ tableWrite_eq hP h s cs (hseg hs) hr hj)
      (fun seg hs r h1 h2 j hj ↦ tablePads_eq hP h s cs padsIn (hseg hs) h1 h2 hj)

/-- **`prove_layer`'s rounds over the packs and segments are the statement's pack rounds**, at every
point `s`, from the claim there. -/
theorem packPhase_eq {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (claim : KeccakClaim) (hlen : claim.point.length = P + 1)
    (padsIn : Array Row) (s : E) :
    packPhase W padsIn step claim (packProducts W step claim) s
        (fullSum (sumE (keccakInstanceWeights s)) claim.weights.toArray
          (packStart masks (keccakInstanceWeights s) claim.point)) =
      packRoundsSpec masks claim s := by
  rw [packPhase_skip, skipRounds_eq _ _ claim.point _ 4 _ _ [] _ (skipInv_start hP h claim hlen s)
    rfl, packRoundsSpec]
  rw [show claim.point.map some =
      ((claim.point.drop (4 - 4)).take 4).map some ++ (claim.point.drop 4).map some by
    rw [Nat.sub_self, List.drop_zero, ← List.map_append, List.take_append_drop],
    sumcheckBy_append, Script.bind_assoc]
  refine sumcheckBy_bind_congr _ _ _ _ _ _ fun r1 hl hs ↦ ?_
  rw [Script.bind_assoc, hs, List.nil_append]
  simp only [Script.ret_bind]
  exact tablePhase_eq hP h claim hlen padsIn s r1.1 (by simp [hl]; omega)

/-- **The rounds over the packs and segments are the statement's** when the witness's blocks hold
the statement's masks. -/
theorem packPhaseCorrect {W : LayerWitness} {padsIn : Array Row} {step P : ℕ}
    {masks : Array (Array ℕ)} (hP : 5 ≤ P) (h : BlocksHold W step P masks) (claim : KeccakClaim)
    (hlen : claim.point.length = P + 1) : PackPhaseCorrect W padsIn step masks claim := fun t ↦ by
  rw [productCoeffs_eq hP h claim hlen,
    polyEval_gCoeffs _ P masks claim.point claim.weights hlen h.size]
  exact packPhase_eq hP h claim hlen padsIn _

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
segment. -/
theorem proveLayer_eq {W : LayerWitness} {padsIn : Array Row} {step P d : ℕ} {col : ℕ → K}
    (hP : 5 ≤ P) (h : BlocksHold W step P (layerMasks col P (11 - d))) (claim : KeccakClaim)
    (hlen : claim.point.length = P + 1) :
    proveLayer W padsIn step claim = layerProve col P d claim := by
  unfold proveLayer layerProve
  dsimp only
  rw [productCoeffs_eq hP h claim hlen]
  refine Script.bind_congr fun _ _ ↦ ?_
  refine congrArg Script.sample (funext fun t ↦ ?_)
  simp only [Script.ret_bind]
  have hp := packPhaseCorrect (padsIn := padsIn) hP h claim hlen t
  rw [productCoeffs_eq hP h claim hlen] at hp
  rw [hp, packRoundsSpec, Script.bind_assoc]
  refine Script.bind_congr fun pk _ ↦ ?_
  rw [Script.ret_bind]
  dsimp only
  rw [finishLayer_eq claim _ pk.1 (pk.2.get 0)]

end

end ProverAsm.Model.KeccakGkr.Layer
