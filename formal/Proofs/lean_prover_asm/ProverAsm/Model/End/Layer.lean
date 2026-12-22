module

public import ProverAsm.Model.KeccakGkr.Stage.ProveRet
public import ProverAsm.Model.KeccakGkr.Callees.Equiv

/-!
# The layer prover `Witness::prove` runs, on words

`keccakLayerW`: `prove_layer` on words (`ProverAsm.Model.KeccakGkr.Callees.proveLayerW`) on the
witness's view, from the zero padding rows. On a witness `from_committed` rebuilds from a column
`write_committed` wrote, it makes the moves of `layerProve` at every layer below `12`, from a claim
at a point of `P + 1` coordinates with `1600` weights (`keccakLayerW_eq`): the blocks hold the
statement's masks (`blocksHold_fromCommitted`), the witness's words are `u64`s (`BitVec`), and the
padding rows are zero words. The reduction's claims keep that shape (`returns_layerProve_weights`,
`returns_layerProve`), so `Witness::prove` with `keccakLayerW` is `Witness::prove` with `stageLayer`
(`prove_eq_of_valid`).
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Model.KeccakGkr.Callees (WRow zeroRow proveLayerW)
open ProverAsm.Model.KeccakGkr.Power (Words)

@[expose] public section

/-- The scratch's zero padding rows on words. -/
def zeroPadsW (sh : ProverAsm.Model.KeccakGkr.Layer.Shape) : Array WRow :=
  Array.replicate (2 ^ sh.segLog) zeroRow

theorem zeroPadsW_words (sh : ProverAsm.Model.KeccakGkr.Layer.Shape) (i : Nat) :
    Words (3 * keccakBits) ((zeroPadsW sh).getD i zeroRow) := by
  have : (zeroPadsW sh).getD i zeroRow = zeroRow := by
    unfold zeroPadsW
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl
  rw [this]
  exact fun _ _ ↦ Nat.two_pow_pos _

/-- **The layer prover `Witness::prove` runs**: `prove_layer` on words on the witness's view, from
the zero padding rows. -/
def keccakLayerW (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) :
    Nat → KeccakClaim → Script KeccakClaim :=
  fun step claim ↦ proveLayerW (layerView w) (zeroPadsW (layerView w).shape) step claim

theorem layerView_lt (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM) :
    ∀ r g k, (layerView w).layer r g k < 2 ^ 64 := fun r g k ↦ (w.layer r g k).toBitVec.isLt

/-- **`prove_layer` on words, on the rebuilt witness, is `layerProve`**, from a claim at a point
of `P + 1` coordinates with its `1600` weights. -/
theorem keccakLayerW_eq {steps : Nat} {col : Array K} (fresh : ProverAsm.Model.KeccakGkr.Witness.Buf)
    {inputs : Array LeanVM.Semantics.KeccakState} (hsize : inputs.size = steps)
    (h : ProverAsm.Model.KeccakGkr.Witness.WrittenBy (packLog steps) inputs col) :
    ∀ d < keccakDepth, ∀ claim : KeccakClaim, claim.point.length = packLog steps + 1 →
      1600 ≤ claim.weights.length →
      keccakLayerW (stageWitness steps col fresh) d claim =
        layerProve (fun n ↦ col.getD n 0) (packLog steps) d claim := by
  intro d hd claim hc hw
  obtain ⟨hP, hn⟩ := packLog_spec steps
  have hsh : toGkrShape (Orch.shape steps) = ⟨packLog steps + 4, 12⟩ := by
    show (⟨(Orch.shape steps).nLog, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape) = _
    rw [hn]
  have hle : inputs.size ≤ 2 ^ (packLog steps + 4) := by rw [hsize, ← hn]; exact steps_le steps
  have hb := ProverAsm.Model.KeccakGkr.Witness.blocksHold_fromCommitted hP hle
    (ProverAsm.Model.KeccakGkr.Witness.colOf_of_writtenBy hP h) fresh (step := d) hd
  rw [ProverAsm.Model.KeccakGkr.Witness.ofLane_colBuf, hsize] at hb
  unfold keccakLayerW stageWitness
  rw [hsh]
  exact ProverAsm.Model.KeccakGkr.Callees.proveLayerW_eq hP hb claim hc hw (layerView_lt _)
    (zeroPadsW_words _)

/-! ## The reduction's claims keep their shape -/

/-- A layer's next claim has `1600` weights. -/
theorem returns_layerProve_weights (col : ℕ → K) (P d : ℕ) (c : KeccakClaim) {c' : KeccakClaim}
    (h : Script.Returns (layerProve col P d c) c') : c'.weights.length = 1600 := by
  simp only [layerProve] at h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  cases h
  exact keccakLinearTranspose_length _

/-- **`prove`'s loop over the layers is the statement's**, a layer at a time, for layers below `12`
on claims at points of `P + 1` coordinates with `1600` weights. -/
theorem layersM_eq_valid (pl : ℕ → KeccakClaim → Script KeccakClaim) (col : ℕ → K) (P : ℕ)
    (h : ∀ d < 12, ∀ c : KeccakClaim, c.point.length = P + 1 → c.weights.length = 1600 →
      pl d c = layerProve col P d c) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < 12) → ∀ (c : KeccakClaim), c.point.length = P + 1 →
      c.weights.length = 1600 →
      ProverAsm.Model.KeccakGkr.layersM pl ds c = layersProve col P ds c
  | [], _, _, _, _ => rfl
  | d :: ds, hds, c, hc, hw => by
    rw [ProverAsm.Model.KeccakGkr.layersM, layersProve, h d (hds d (by simp)) c hc hw]
    exact Script.bind_congr fun c' hc' ↦ layersM_eq_valid pl col P h ds
      (fun d' hd' ↦ hds d' (by simp [hd'])) c'
      (by rw [ProverAsm.Model.KeccakGkr.returns_layerProve col P d c hc', hc])
      (returns_layerProve_weights col P d c hc')

/-- **`Witness::prove` over two layer provers that make `layerProve`'s moves on the claims the
reduction gives them is the same**, from an instance point of `P + 4` coordinates and `1600`
weights. -/
theorem prove_eq_of_valid (P : ℕ) (w : ProverAsm.Model.KeccakGkr.Witness.WitnessM)
    (hw : w.shape = ⟨P + 4, 12⟩) (col : Array K)
    (pl pl' : ProverAsm.Model.KeccakGkr.Witness.WitnessM → ℕ → KeccakClaim → Script KeccakClaim)
    (hl : ∀ d < 12, ∀ c : KeccakClaim, c.point.length = P + 1 → c.weights.length = 1600 →
      pl w d c = layerProve (fun i ↦ col.getD i 0) P d c)
    (hl' : ∀ d < 12, ∀ c : KeccakClaim, c.point.length = P + 1 → c.weights.length = 1600 →
      pl' w d c = layerProve (fun i ↦ col.getD i 0) P d c)
    (output : ProverAsm.Model.KeccakGkr.OutputClaim) (hinst : output.instance.length = P + 4)
    (hwl : output.weights.length = 1600) :
    w.prove pl col output = w.prove pl' col output := by
  unfold ProverAsm.Model.KeccakGkr.Witness.WitnessM.prove
  rw [hw]
  dsimp only
  rw [ProverAsm.Model.KeccakGkr.segLog_shapeOf]
  refine Script.bind_congr fun segment hseg ↦ ?_
  have hs : segment.length = 1 := ProverAsm.Model.KeccakGkr.returns_sampleN 1 hseg
  refine Script.bind_congr fun _ _ ↦ ?_
  have hds : ∀ d ∈ List.range 12, d < 12 := fun d hd ↦ List.mem_range.1 hd
  rw [layersM_eq_valid _ _ _ hl _ hds, layersM_eq_valid _ _ _ hl' _ hds]
  all_goals simp [ProverAsm.Model.KeccakGkr.firstClaim, hinst, hs, hwl]

end

end ProverAsm.Model.End
