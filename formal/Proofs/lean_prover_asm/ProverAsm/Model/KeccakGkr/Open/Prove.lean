module

public import ProverAsm.Model.KeccakGkr.Open.Open
public import ProverAsm.Model.KeccakGkr.Open.Reduction

/-!
# `Witness::prove` is the statement's `keccakProve`

`prove_eq`: at the protocol's shape, with the layers (`prover::prove_layer`) given as the
statement's `layerProve` and the caller's weights on the block as `inputSlotWeights`,
`Witness::prove` makes the moves of `keccakProve`. The committed outputs' part of the first claim
is the statement's (`value_eq`), the claims at the instance point are their step sums
(`atInstance_sums`), and the opening is `open_eq`.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier LeanVM Finset

@[expose] public section

/-! ## The claims at the instance point -/

theorem size_stepSums (sh : Shape) (committed : Array K) (weights : List (Array E)) :
    (stepSums sh committed weights).size = sh.n * weights.length := by
  unfold stepSums
  dsimp only
  rw [size_adds_foldl (fun c ↦ adds_foldl fun gf ↦ adds_foldl fun b ↦ adds_foldl fun q ↦
    adds_modify _ _), Array.size_replicate]

/-- `AtInstance::value`: `Σ_t eq[t]·sums[t][0]`. -/
theorem value_eq (P : ℕ) (hP : 5 ≤ P) (a : AtInstance) (ha : a.sums.size = 2 ^ (P + 4) * 2)
    (eq : Array E) :
    a.value eq = sumRange (2 ^ (P + 4)) fun x ↦ eq.getD x 0 * a.sums.getD (2 * x) 0 := by
  have h512 : 2 ^ (P + 4) = 2 ^ (P + 4) / 512 * 512 := by
    have : 512 ∣ 2 ^ (P + 4) := (Nat.pow_dvd_pow 2 (by omega : 9 ≤ P + 4) : 2 ^ 9 ∣ _)
    exact (Nat.div_mul_cancel this).symm
  have h9 : 512 ≤ 2 ^ (P + 4) := (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 9 ≤ _)
  have hmin : min 512 (2 ^ (P + 4)) = 512 := min_eq_left (by omega)
  rw [AtInstance.value, sumRange_eq, ha, Nat.mul_div_cancel _ (by decide), hmin,
    foldl_range_add _ (fun c ↦ ∑ i ∈ range 512, eq.getD (c * 512 + i) 0 * a.sums.getD (2 * (c * 512 + i)) 0)
      (fun acc c ↦ foldl_range_add _ _ (fun _ _ ↦ rfl) _ _), zero_add]
  conv_rhs => rw [h512, sum_range_blocks _ 512]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm c 512]

/-- The step sums of a table of the claims at the instance point, as the statement's. -/
theorem atInstance_sums (P : ℕ) (hP : 5 ≤ P) (committed : Array K) (cw bw : Array E)
    (hcw : cw.size = 4096) (hbw : bw.size = 4096) {x : ℕ} (hx : x < 2 ^ (P + 4)) :
    (stepSums (shapeOf P) committed [cw, bw]).getD (2 * x) 0 =
        (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4)
          fun o z ↦ cw.getD (64 * o + z) 0).getD x 0 ∧
      (stepSums (shapeOf P) committed [cw, bw]).getD (2 * x + 1) 0 =
        (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4)
          fun o z ↦ bw.getD (64 * o + z) 0).getD x 0 :=
  ⟨(stepSums_eq_spec P committed [cw, bw] hP hx (k := 0) (by simp) hcw :),
    (stepSums_eq_spec P committed [cw, bw] hP hx (k := 1) (by simp) hbw :)⟩

/-! ## The layers -/

/-- A sumcheck returns one challenge per round. -/
theorem returns_sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ) {y : List E × σ},
      Script.Returns (sumcheckBy round fold modes st) y → y.1.length = modes.length
  | [], _, _, h => by cases h; rfl
  | mode :: modes, st, y, h => by
    simp only [sumcheckBy] at h
    obtain ⟨_, -, h⟩ := Script.returns_bind h
    obtain ⟨c, -, h⟩ := Script.returns_bind h
    obtain ⟨r, hr, h⟩ := Script.returns_bind h
    cases h
    simp [returns_sumcheckBy round fold modes _ hr]

/-- `n` challenges drawn are `n`. -/
theorem returns_sampleN : ∀ (n : ℕ) {l : List E}, Script.Returns (Script.sampleN n) l → l.length = n
  | 0, l, h => by cases h; rfl
  | n + 1, l, h => by
    obtain ⟨_, -, h⟩ := Script.returns_bind h
    obtain ⟨xs, hxs, h⟩ := Script.returns_bind h
    cases h
    simp [returns_sampleN n hxs]

/-- A layer's next claim has a point as long as its claim's. -/
theorem returns_layerProve (col : ℕ → K) (P d : ℕ) (c : KeccakClaim) {c' : KeccakClaim}
    (h : Script.Returns (layerProve col P d c) c') : c'.point.length = c.point.length := by
  simp only [layerProve] at h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨pk, hpk, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  cases h
  rw [returns_sumcheckBy _ _ _ _ hpk, List.length_map]

/-- `prove`'s loop over the layers is the statement's, a layer at a time, for layers below `12`
on claims at points of `P + 1` coordinates. -/
theorem layersM_eq (proveLayer : ℕ → KeccakClaim → Script KeccakClaim) (col : ℕ → K) (P : ℕ)
    (h : ∀ d < 12, ∀ c : KeccakClaim, c.point.length = P + 1 → proveLayer d c = layerProve col P d c) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < 12) → ∀ (c : KeccakClaim), c.point.length = P + 1 →
      layersM proveLayer ds c = layersProve col P ds c
  | [], _, _, _ => rfl
  | d :: ds, hds, c, hc => by
    rw [layersM, layersProve, h d (hds d (by simp)) c hc]
    exact Script.bind_congr fun c' hc' ↦ layersM_eq proveLayer col P h ds
      (fun d' hd' ↦ hds d' (by simp [hd'])) c' (by rw [returns_layerProve col P d c hc', hc])

/-! ## The reduction -/

/-- **`Witness::prove` is `keccakProve`**: at the protocol's shape, with the layers given as the
statement's (`proveLayer`, `prover::prove_layer`, on the layers below `12` and claims at points of
`P + 1` coordinates), an instance point of `P + 4` coordinates, and
the caller's weights on the block (`64·slot + z`) those of the input words, combined by
`inputs.1` (`inputSlotWeights`), `Witness::prove` makes the moves of `keccakProve`. -/
theorem prove_eq (P : ℕ) (hP : 5 ≤ P) (w : Witness.WitnessM) (hw : w.shape = ⟨P + 4, 12⟩)
    (committed : Array K)
    (proveLayer : Witness.WitnessM → ℕ → KeccakClaim → Script KeccakClaim)
    (hlayer : ∀ d < 12, ∀ c : KeccakClaim, c.point.length = P + 1 →
      proveLayer w d c = layerProve (fun i ↦ committed.getD i 0) P d c)
    (output : OutputClaim) (inputs : List E × E) (hinst : output.instance.length = P + 4)
    (hbs : output.blockWeights.size = 4096)
    (hbw : ∀ o < 64, ∀ z < 64, output.blockWeights.getD (64 * o + z) 0 =
      ((inputSlotWeights inputs.1).getD o #[]).getD z 0) :
    (w.prove proveLayer committed output).bind (fun _ ↦ .ret ()) =
      keccakProve (fun i ↦ committed.getD i 0) P output.instance (output.weights, output.value)
        inputs := by
  unfold Witness.WitnessM.prove keccakProve
  rw [hw]
  dsimp only
  rw [segLog_shapeOf, keccakSegmentBits_eq, Script.bind_assoc,
    show Ps.sampleVec 1 = Script.sampleN 1 from rfl]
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
  rw [Script.bind_assoc, show Ps.addScalar v = Script.sendE v from rfl]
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
  rw [hclaim, List.range_eq_range', layersM_eq _ _ _ hlayer _ (fun d hd ↦ by simpa using hd) _ hpt,
    Script.bind_assoc]
  refine congrArg (Script.bind _) (funext fun claim ↦ ?_)
  exact open_eq P hP committed claim _ (by rw [size_eqTable, hinst]) _ _ committedW _
    (fun x hx ↦ (hsums x hx).1) (fun x hx ↦ (hsums x hx).2) hcw hbw

/-! ## What the opening returns -/

/-- **A value `open::open` can return**: its point is the step sumcheck's `P + 4` challenges then
the slot sumcheck's `6`, and its slices are the values it sends, one per pair of the slot
sumcheck's last state. With `open_eq_ret`, this is what `open::open` returns. -/
theorem returns_openProveRet (col : ℕ → K) (P : ℕ) (claim : KeccakClaim)
    (eq committedSums : Array E) (committedW blockW : ℕ → ℕ → E) (gamma : E) {o : Opening}
    (h : Script.Returns (openProveRet col P claim eq committedSums committedW blockW gamma) o) :
    ∃ (stepPoint slotPoint : List E) (st : OpenState), stepPoint.length = P + 4 ∧
      slotPoint.length = 6 ∧ o = ⟨stepPoint ++ slotPoint, st.pairs.map fun p ↦ p.2.getD 0 0⟩ := by
  simp only [openProveRet] at h
  obtain ⟨y, hy, h⟩ := Script.returns_bind h
  obtain ⟨x, hx, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  cases h
  refine ⟨y.1, x.1, x.2, ?_, ?_, rfl⟩
  · rw [returns_sumcheckBy _ _ _ _ hy, List.length_replicate]
  · rw [returns_sumcheckBy _ _ _ _ hx, List.length_replicate, qkeccakSlotBits_eq]

end

end ProverAsm.Model.KeccakGkr
