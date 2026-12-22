module

public import ProverAsm.Model.KeccakGkr.Clmul.SkipRun
public import ProverAsm.Model.KeccakGkr.Clmul.Embed
public import ProverAsm.Model.KeccakGkr.Layer.Product
public import ProverAsm.Model.KeccakGkr.Clmul.Basis
public import ProverAsm.Model.KeccakGkr.Eval.Basic

/-!
# The layer model's skip path on the kernels' models

The layer model (`Layer.Model`) states a block's mixed-point sums (`Layer.skipBlock`), their sum
over the tasks (`Layer.mixedSums`) and a pack's χ product (`Layer.productOf`) on numbers at the
layer point `s`. This module proves them equal to the kernels' Rust-shaped models:

- `skipBlock_eq_run`: `Layer.skipBlock` is `SkipBlock::run` with `avx2::embed`, then `get` at the
  slot, evaluated at `s` (`get_run`, `skipRef_poly_mul`, `embedR_eq`);
- `mixedSums_eq`: `Layer.mixedSums` is `skip_sums`' loop (`mixedTotals`, `prover.rs:374-394`): per
  task the block's `SkipBlock::run`, then `add_mul` of each slot's sum by its group's weight into
  seven words, evaluated by `PolyEval::new(s, 56)` (`wordsPoly_addMul`, `eval_eq`);
- `productOf_eq_products`: `Layer.productOf` on `Layer.embedAt` is `products_clmul` on
  `avx2::embed`'s packs (`products_embedR`).

A block of words is `ℕ → BitVec 64` here and `ℕ → ℕ` in the layer model, word for word
(`toNat`). A weight is a binary polynomial of three words (`PowerBasis::to_poly`), and its value
at `s` the layer model's `E` element (`toPoly_eval` gives it from `PowerBasis::new`).
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
  LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Numbers and words -/

/-- A word of `w > 0` bits at `s`: the powers its bits pick. -/
theorem evalE_toPoly_w {w : ℕ} (hw : 0 < w) (s : E) (v : BitVec w) :
    evalE s (toPoly v) = ∑ b ∈ Finset.range w, if v.getLsbD b then s ^ b else 0 := by
  rw [evalE, eval₂_eq_sum_range' _ (natDegree_toPoly_lt hw v)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coeff_toPoly]
  split_ifs <;> simp

theorem evalE_sum (s : E) (t : Finset ℕ) (f : ℕ → (ZMod 2)[X]) :
    evalE s (∑ i ∈ t, f i) = ∑ i ∈ t, evalE s (f i) := eval₂_finsetSum _ _ _ _

/-- **A 32-bit word under `2^24` at `s` is the layer model's `polyAt 24`.** -/
theorem evalE_toPoly_polyAt (s : E) {v : BitVec 32} (hv : v.toNat < 2 ^ 24) :
    evalE s (toPoly v) = Layer.polyAt 24 v.toNat s := by
  rw [evalE_toPoly_w (by norm_num), ← Eval.polyAt_of_lt hv 8, Eval.polyAt_eq_sum]
  simp only [BitVec.testBit_toNat]

/-- The layer model's block, word for word. -/
def blockNat (block : ℕ → BitVec 64) : ℕ → ℕ := fun k ↦ (block k).toNat

/-- **`Layer.embedAt` is `avx2::embed`'s pack.** -/
theorem embedAt_eq (block : ℕ → BitVec 64) (j q : ℕ) :
    Layer.embedAt (blockNat block) j q = (embedR (words block j) q).toNat := by
  rw [embedR_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((embedMask_lt _).trans (by norm_num)),
    Layer.embedAt, Layer.packOf, blockNat, toNat_lane, words, Nat.shiftRight_eq_div_pow]
  rfl

/-- `extendAt` on numbers is the layer model's `extendGroup`. -/
theorem extendAt_eq_layer (v : ℕ → ℕ) {i : ℕ} (hi : i < 65) :
    extendAt (· ^^^ ·) v i = (Layer.extendGroup v).getD i 0 := by
  simp only [Layer.extendGroup, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    show i < Layer.mixedCount from hi, dite_true, Option.getD_some]
  interval_cases i <;> simp [extendAt, wlow, wv, Nat.xor_assoc]

/-- **A slot's extended pack is the layer model's**, as a number. -/
theorem extendSlot_toNat (packs : ℕ → BitVec 32) {half i : ℕ} (hh : half < 2) (hi : i < 65) :
    (extendSlot packs (slot half i)).toNat =
      (Layer.extendGroup fun q ↦ (packs (Layer.groupPacks * half + q)).toNat).getD i 0 := by
  rw [extendSlot_slot packs hh hi,
    extendAt_hom (fun y : BitVec 32 ↦ y.toNat) (fun x y ↦ BitVec.toNat_xor x y), extendAt_eq_layer _ hi]
  rfl

/-- An extended embedding is under `2^24`. -/
theorem extendAt_lt (v : ℕ → ℕ) (hv : ∀ q, v q < 2 ^ 24) (i : ℕ) :
    extendAt (· ^^^ ·) v i < 2 ^ 24 := by
  have hx : ∀ a b : ℕ, a < 2 ^ 24 → b < 2 ^ 24 → a ^^^ b < 2 ^ 24 := fun _ _ ↦ Nat.xor_lt_two_pow
  unfold extendAt wlow wv
  split_ifs <;> simp only [] <;> repeat first | exact hv _ | apply hx

theorem extendSlot_lt (block : ℕ → BitVec 64) (j : ℕ) {half i : ℕ} (hh : half < 2) (hi : i < 65) :
    (extendSlot (embedR (words block j)) (slot half i)).toNat < 2 ^ 24 := by
  rw [extendSlot_slot _ hh hi,
    extendAt_hom (fun y : BitVec 32 ↦ y.toNat) (fun x y ↦ BitVec.toNat_xor x y)]
  exact extendAt_lt _ (fun q ↦ by
    rw [embedR_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((embedMask_lt _).trans (by norm_num))]
    exact embedMask_lt _) i

/-! ## The positions -/

/-- A sum over the positions, by row, slice and column. -/
theorem sum_positions (g : ℕ → E) :
    ∑ j ∈ Finset.range 1600, g j =
      ∑ r ∈ Finset.range 5, ∑ z ∈ Finset.range 64, ∑ x ∈ Finset.range 5, g (rowPositions r z x) := by
  rw [show Finset.range 1600 = Finset.range (64 * 25) from rfl, sum_range_mul_split,
    show Finset.range 25 = Finset.range (5 * 5) from rfl, sum_range_mul_split]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  unfold rowPositions; ring

theorem rowPositions_along {r z x : ℕ} (hz : z < 64) (hx : x < 5) (k : ℕ) :
    rowPositions r z ((x + k) % 5) = keccakAlong (rowPositions r z x) k := by
  simp only [rowPositions, keccakAlong]; omega

/-! ## A block -/

/-- `SkipBlock::get` as a run of words. -/
def getW (sb : SkipBlock) (p : ℕ) : ℕ → BitVec 64 :=
  fun t ↦ if h : t < 4 then sb.get p ⟨t, h⟩ else 0#64

/-- **`Layer.skipBlock` is `SkipBlock::run` with `avx2::embed`**, then `get` at the slot,
evaluated at `s`: for weights `ws` (three words each) whose values at `s` are `w`. -/
theorem skipBlock_eq_run (s : E) (w : Array E) (ws : Array (ℕ → BitVec 64)) (hws : 1600 ≤ ws.size)
    (hw : ∀ j < 1600, evalE s (wordsPoly 3 (ws.getD j fun _ ↦ 0#64)) = w.getD j 0)
    (block : ℕ → BitVec 64) (sb : SkipBlock) (hsb : sb.weights = (SkipBlock.new ws).weights)
    {half i : ℕ} (hh : half < 2) (hi : i < 65) :
    Layer.skipBlock w s (blockNat block) half i =
      evalE s (wordsPoly 4 (getW (sb.run embedR block) (slot half i))) := by
  have hp := slot_lt hh hi
  unfold getW
  rw [get_run embedR block ws hws sb hsb hp, skipRef_poly_mul]
  simp only [evalE_sum, evalE_mul]
  rw [Layer.skipBlock, Layer.sumRange_eq, show keccakBits = 1600 from rfl, sum_positions]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun z hz ↦
    Finset.sum_congr rfl fun x hx ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hx' := Finset.mem_range.1 hx
  have hj := rowPositions_lt (r := r) (z := z) (x := x) (Finset.mem_range.1 hr) hz' hx'
  rw [show Wpos (fun j k ↦ (ws.getD j fun _ ↦ 0#64) k) (rowPositions r z x) =
      wordsPoly 3 (ws.getD (rowPositions r z x) fun _ ↦ 0#64) from rfl, hw _ hj,
    evalE_toPoly_polyAt s (extendSlot_lt _ _ hh hi), evalE_toPoly_polyAt s (extendSlot_lt _ _ hh hi),
    extendSlot_toNat _ hh hi, extendSlot_toNat _ hh hi, rowPositions_along hz' hx' 1,
    rowPositions_along hz' hx' 2]
  simp only [← embedAt_eq, embedBits]
  ring

/-! ## The tasks -/

/-- A fold keeps what each step keeps. -/
theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (hf : ∀ x b, P x → P (f x b)) :
    ∀ (l : List β) (x : α), P x → P (l.foldl f x)
  | [], _, h => h
  | b :: l, x, h => foldl_inv P f hf l (f x b) (hf x b h)

theorem runSlices_weights (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (r : ℕ) (sb : SkipBlock) (zs : ℕ) : (SkipBlock.runSlices embed block r sb zs).weights = sb.weights := by
  unfold SkipBlock.runSlices
  dsimp only
  apply foldl_inv (fun t : SkipBlock ↦ t.weights = sb.weights)
  · intro _ _ ht; exact ht
  · rfl

theorem runRow_weights (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (sb : SkipBlock) (r : ℕ) : (SkipBlock.runRow embed block sb r).weights = sb.weights := by
  unfold SkipBlock.runRow
  exact foldl_inv (fun t : SkipBlock ↦ t.weights = sb.weights) _
    (fun t zs ht ↦ (runSlices_weights embed block r t zs).trans ht) _ _ rfl

/-- `SkipBlock::run` keeps the weights. -/
theorem run_weights (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (sb : SkipBlock) : (sb.run embed block).weights = sb.weights := by
  unfold SkipBlock.run
  exact foldl_inv (fun t : SkipBlock ↦ t.weights = sb.weights) _
    (fun t r ht ↦ (runRow_weights embed block t r).trans ht) _ _ rfl

/-- One task of `skip_sums`' `map_reduce_with_state` (`prover.rs:379`): the block of segment
`task / written`, row `g + nb·segment`, run through the task's `SkipBlock`, and each slot's sum
times its group's weight added into the slot's seven words (`add_mul`). -/
def skipTask (W : Layer.LayerWitness) (step : ℕ) (blocks : ℕ → ℕ → ℕ → BitVec 64)
    (gs : ℕ → ℕ → BitVec 64) (st : SkipBlock × (ℕ → ℕ → BitVec 64)) (task : ℕ) :
    SkipBlock × (ℕ → ℕ → BitVec 64) :=
  let rounds := W.rounds step
  let segment := task / W.written
  let g := task % W.written
  let row := g + W.shape.nBlocks * segment
  let skip := st.1.run embedR (blocks (rounds.getD segment 0) g)
  (skip, (List.range 2).foldl (fun total half ↦ fun i ↦
    if i < 65 then addMul 4 3 (total i) (getW skip (slot half i)) (gs (2 * row + half))
    else total i) st.2)

/-- **`skip_sums`' mixed totals** (`prover.rs:374-394`): the tasks in order (the pool's
`xor` reduction of unreduced sums), from `SkipBlock::new(weights)` and zero totals; total `i`,
seven words. -/
def mixedTotals (W : Layer.LayerWitness) (step : ℕ) (blocks : ℕ → ℕ → ℕ → BitVec 64)
    (ws : Array (ℕ → BitVec 64)) (gs : ℕ → ℕ → BitVec 64) : ℕ → ℕ → BitVec 64 :=
  ((List.range ((W.rounds step).length * W.written)).foldl (skipTask W step blocks gs)
    (SkipBlock.new ws, fun _ _ ↦ 0#64)).2

/-- **`Layer.mixedSums` is `skip_sums`' loop on the kernels' models**: mixed point `i`'s sum is
`PolyEval::new(s, 56)` on total `i`, for weights `ws` whose values at `s` are the claim's, group
weights `gs` whose values are `eq(point[SKIP..], ·)`, and the layer's blocks the words
`blocks`. -/
theorem mixedSums_eq (W : Layer.LayerWitness) (step : ℕ) (claim : KeccakClaim) (s : E)
    (blocks : ℕ → ℕ → ℕ → BitVec 64) (hW : ∀ r g, W.layer r g = blockNat (blocks r g))
    (ws : Array (ℕ → BitVec 64)) (hws : 1600 ≤ ws.size)
    (hw : ∀ j < 1600, evalE s (wordsPoly 3 (ws.getD j fun _ ↦ 0#64)) = claim.weights.toArray.getD j 0)
    (gs : ℕ → ℕ → BitVec 64)
    (hg : ∀ n, evalE s (wordsPoly 3 (gs n)) = (eqTable (claim.point.drop Layer.skipVars)).getD n 0)
    {i : ℕ} (hi : i < 65) :
    (Layer.mixedSums W step claim s).getD i 0 =
      PolyEval.eval (PolyEval.new s (8 * 7)) (8 * 7) (mixedTotals W step blocks ws gs i) := by
  rw [eval_eq]
  set groups := eqTable (claim.point.drop Layer.skipVars)
  -- A task adds the block's two groups' sums at mixed point `i`.
  have htask : ∀ (st : SkipBlock × (ℕ → ℕ → BitVec 64)) (task : ℕ),
      st.1.weights = (SkipBlock.new ws).weights →
      (skipTask W step blocks gs st task).1.weights = (SkipBlock.new ws).weights ∧
      evalE s (wordsPoly 7 ((skipTask W step blocks gs st task).2 i)) =
        evalE s (wordsPoly 7 (st.2 i)) +
          ∑ half ∈ Finset.range 2,
            Layer.skipBlock claim.weights.toArray s
              (W.layer ((W.rounds step).getD (task / W.written) 0) (task % W.written)) half i *
            groups.getD (2 * (task % W.written + W.shape.nBlocks * (task / W.written)) + half) 0 := by
    intro st task hst
    have hrun := run_weights embedR (blocks ((W.rounds step).getD (task / W.written) 0)
      (task % W.written)) st.1
    refine ⟨hrun.trans hst, ?_⟩
    refine (foldl_range_sum (fun total : ℕ → ℕ → BitVec 64 ↦ evalE s (wordsPoly 7 (total i)))
      _ (fun _ ↦ True) _ 2 (fun total half hh _ ↦ ⟨trivial, ?_⟩) 2 le_rfl st.2 trivial).2
    simp only [hi, ite_true]
    rw [wordsPoly_addMul (by norm_num), evalE_add, evalE_mul, hg, hW,
      ← skipBlock_eq_run s _ ws hws hw _ st.1 hst (Finset.mem_range.1 (Finset.mem_range.2 hh)) hi]
  have h := (foldl_range_sum (fun st : SkipBlock × (ℕ → ℕ → BitVec 64) ↦
      evalE s (wordsPoly 7 (st.2 i))) (skipTask W step blocks gs)
    (fun st ↦ st.1.weights = (SkipBlock.new ws).weights) _ ((W.rounds step).length * W.written)
    (fun st task _ hst ↦ htask st task hst) _ le_rfl (SkipBlock.new ws, fun _ _ ↦ 0#64) rfl).2
  have hz : evalE s (wordsPoly 7 (((SkipBlock.new ws, fun _ _ ↦ 0#64) :
      SkipBlock × (ℕ → ℕ → BitVec 64)).2 i)) = 0 := by
    simp [wordsPoly, toPoly_zero', evalE]
  rw [mixedTotals, h, hz, zero_add, Layer.mixedSums,
    Layer.getD_ofFn_lt _ (show i < Layer.mixedCount from hi), Layer.sumTasks, Layer.sumRange_eq]
  refine Finset.sum_congr rfl fun task _ ↦ ?_
  rw [Layer.sumRange_eq]

/-! ## The packs' products -/

/-- **`Layer.productOf` on the layer's embeddings is `products_clmul` on `avx2::embed`'s
packs.** -/
theorem productOf_eq_products (B : ℕ → BitVec 64) (j : ℕ) {q : ℕ} (hq : q < 32) :
    Layer.productOf (Layer.embedAt (blockNat B) j q) (Layer.embedAt (blockNat B) (keccakAlong j 1) q)
        (Layer.embedAt (blockNat B) (keccakAlong j 2) q) =
      (products (embedR (words B j)) (embedR (words B (keccakAlong j 1)))
        (embedR (words B (keccakAlong j 2))) q).toNat := by
  rw [Layer.productOf_eq (show Layer.embedAt (blockNat B) (keccakAlong j 1) q < 2 ^ 24 from
      Layer.embedMask_lt _), products_embedR _ _ _ hq, embedAt_eq, embedAt_eq, embedAt_eq, embedR_eq,
    embedR_eq, embedR_eq]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((embedMask_lt _).trans (by norm_num : 2 ^ 24 < 2 ^ 32))]

end

end ProverAsm.Model.KeccakGkr.Clmul
