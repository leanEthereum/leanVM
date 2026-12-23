module

public import ProverAsm.Model.KeccakGkr.Clmul.SkipGroup

/-!
# `SkipBlock` computes the scalar reference

`SkipBlock.get_run`: after `SkipBlock::run` on a block, the sum at every slot `p < 130` is
`skip_block_portable`'s (`skipRef`), word for word. Both are read as polynomials: the model's slot
is the sum over rows `r` and slice groups `zs` of `contrib` (`run_accPoly`), the reference's the
sum over rows, slices and positions of `w[x]·(e[x + 1]·e[x + 2])` (`skipRef_poly`). Slice `s` of
slice group `zs` is slice `4 zs + s`, and on it the two agree (`contrib_eq`): the cofactor form
`w[4]·e[0]·e[1] + e[2]·(w[0]·e[1] + w[1]·e[3]) + e[4]·(w[2]·e[3] + w[3]·e[0])` is the five
terms regrouped, the products of `u32` values being under a word.

The model carries four words of 128 bits into five; the fifth is zero because the reference's
polynomial, four words, has degree below `256` (`last_eq_zero`).
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field

@[expose] public section

/-- The packs `run` stages for row `r`, slice group `zs`. -/
def staged (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64) (r zs : ℕ) :
    ℕ → ℕ → ℕ → BitVec 64 :=
  fun x p s ↦ (embed (words block (rowPositions r (4 * zs) x + s)) p).setWidth 64

/-- The weights `run` loads for row `r`, slice group `zs`. -/
def wload (weights : ℕ → Array (BitVec 64)) (r zs : ℕ) : ℕ → ℕ → Ymm :=
  fun x k ↦ Ymm.load (fun t ↦ (weights k).getD t 0#64) (rowPositions r (4 * zs) x)

/-- **A slot of `run`'s sums**: `contrib` of every row, slice group and group whose output is
there. -/
theorem run_accPoly (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (sb : SkipBlock) (p : ℕ) :
    accPoly ((sb.run embed block).acc p) =
      ∑ r ∈ Finset.range 5, ∑ zs ∈ Finset.range 16, ∑ half ∈ Finset.range 2,
        ∑ i ∈ Finset.range 65, if slot half i = p then
          contrib (staged embed block r zs) half (wload sb.weights r zs) i else 0 := by
  have hslices : ∀ (st : SkipBlock) (r zs : ℕ), st.weights = sb.weights →
      (SkipBlock.runSlices embed block r st zs).weights = sb.weights ∧
      accPoly ((SkipBlock.runSlices embed block r st zs).acc p) = accPoly (st.acc p) +
        ∑ half ∈ Finset.range 2, ∑ i ∈ Finset.range 65, if slot half i = p then
          contrib (staged embed block r zs) half (wload sb.weights r zs) i else 0 := by
    intro st r zs hst
    have h := foldl_range_sum (fun x : SkipBlock ↦ accPoly (x.acc p))
      (fun x half ↦ x.runGroup half (wload st.weights r zs))
      (fun x ↦ x.packs = staged embed block r zs ∧ x.weights = sb.weights)
      (fun half ↦ ∑ i ∈ Finset.range 65, if slot half i = p then
        contrib (staged embed block r zs) half (wload sb.weights r zs) i else 0) 2
      (fun x half _ hx ↦ ⟨⟨hx.1, hx.2⟩, by rw [runGroup_accPoly, hx.1, ← hst]⟩) 2 le_rfl
      { st with packs := staged embed block r zs } ⟨rfl, hst⟩
    exact ⟨h.1.2, h.2⟩
  have hrow : ∀ (st : SkipBlock) (r : ℕ), st.weights = sb.weights →
      (SkipBlock.runRow embed block st r).weights = sb.weights ∧
      accPoly ((SkipBlock.runRow embed block st r).acc p) = accPoly (st.acc p) +
        ∑ zs ∈ Finset.range 16, ∑ half ∈ Finset.range 2, ∑ i ∈ Finset.range 65,
          if slot half i = p then
            contrib (staged embed block r zs) half (wload sb.weights r zs) i else 0 :=
    fun st r hst ↦ foldl_range_sum (fun x : SkipBlock ↦ accPoly (x.acc p))
      (SkipBlock.runSlices embed block r) (fun x ↦ x.weights = sb.weights) _ 16
      (fun x zs _ hx ↦ hslices x r zs hx) 16 le_rfl st hst
  have h := foldl_range_sum (fun x : SkipBlock ↦ accPoly (x.acc p)) (SkipBlock.runRow embed block)
    (fun x ↦ x.weights = sb.weights) _ 5 (fun x r _ hx ↦ hrow x r hx) 5 le_rfl
    { sb with acc := fun _ _ ↦ Ymm.zero } rfl
  rw [SkipBlock.run, h.2, accPoly_zero, zero_add]

/-! ## The reference as a polynomial -/

/-- A position's weight, three words, as a polynomial. -/
noncomputable def Wpos (ws : ℕ → ℕ → BitVec 64) (j : ℕ) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range 3, X ^ (64 * k) * toPoly (ws j k)

/-- XOR folds read as sums of polynomials. -/
theorem toPoly_foldl_xor {w : ℕ} (n : ℕ) (f : ℕ → BitVec w → BitVec w) (d : ℕ → (ZMod 2)[X])
    (hf : ∀ i < n, ∀ a, toPoly (f i a) = toPoly a + d i) (a : BitVec w) :
    toPoly ((List.range n).foldl (fun a i ↦ f i a) a) = toPoly a + ∑ i ∈ Finset.range n, d i :=
  (foldl_range_sum toPoly _ (fun _ ↦ True) d n (fun a i hi _ ↦ ⟨trivial, hf i hi a⟩) n le_rfl a
    trivial).2

/-- **The reference's polynomial**: `Σ_{r, z, x} (e[x + 1]·e[x + 2] as u64)·w[x]`. -/
theorem skipRef_poly (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (ws : ℕ → ℕ → BitVec 64) (p : ℕ) :
    wordsPoly 4 (fun t ↦ if h : t < 4 then skipRef embed block ws p ⟨t, h⟩ else 0#64) =
      ∑ r ∈ Finset.range 5, ∑ z ∈ Finset.range 64, ∑ x ∈ Finset.range 5,
        toPoly (lo (BitVec.clmul
          ((extendSlot (embed (words block (rowPositions r z ((x + 1) % 5)))) p).setWidth 64)
          ((extendSlot (embed (words block (rowPositions r z ((x + 2) % 5)))) p).setWidth 64))) *
        Wpos ws (rowPositions r z x) := by
  rw [wordsPoly_congr (g := carry 3 (skipPartial embed block ws p)) fun t ht ↦ by
    simp [ht, skipRef], wordsPoly_carry]
  have hpart : ∀ k, toPoly (skipPartial embed block ws p k) =
      ∑ r ∈ Finset.range 5, ∑ z ∈ Finset.range 64, ∑ x ∈ Finset.range 5,
        toPoly (lo (BitVec.clmul
          ((extendSlot (embed (words block (rowPositions r z ((x + 1) % 5)))) p).setWidth 64)
          ((extendSlot (embed (words block (rowPositions r z ((x + 2) % 5)))) p).setWidth 64))) *
        toPoly (ws (rowPositions r z x) k) := by
    intro k
    rw [skipPartial, toPoly_foldl_xor 5 _ _ (fun r _ a ↦ toPoly_foldl_xor 64 _ _ (fun z _ a ↦
      toPoly_foldl_xor 5 _ _ (fun x _ a ↦ by rw [toPoly_xor', toPoly_clmul]) a) a), toPoly_zero',
      zero_add]
  simp only [hpart, Wpos, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ ↦ ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem toNat_setWidth_lt (y : BitVec 32) : (y.setWidth 64).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (y.isLt.trans (by norm_num))]; exact y.isLt

/-- **The reference's polynomial, as products of polynomials**: the products of the extended
`u32` values are under a word, so the cut is exact. -/
theorem skipRef_poly_mul (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (ws : ℕ → ℕ → BitVec 64) (p : ℕ) :
    wordsPoly 4 (fun t ↦ if h : t < 4 then skipRef embed block ws p ⟨t, h⟩ else 0#64) =
      ∑ r ∈ Finset.range 5, ∑ z ∈ Finset.range 64, ∑ x ∈ Finset.range 5,
        toPoly (extendSlot (embed (words block (rowPositions r z ((x + 1) % 5)))) p) *
        toPoly (extendSlot (embed (words block (rowPositions r z ((x + 2) % 5)))) p) *
        Wpos ws (rowPositions r z x) := by
  rw [skipRef_poly]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toPoly_lo_clmul (toNat_setWidth_lt _) (toNat_setWidth_lt _), toPoly_setWidth _ _ (by norm_num),
    toPoly_setWidth _ _ (by norm_num)]

/-! ## The two agree -/

theorem slot_lt {half i : ℕ} (hh : half < 2) (hi : i < 65) : slot half i < 130 := by
  unfold slot; split_ifs <;> omega

theorem slot_inj {h i h' i' : ℕ} (hh : h < 2) (hi : i < 65) (hh' : h' < 2) (hi' : i' < 65)
    (he : slot h i = slot h' i') : h = h' ∧ i = i' := by
  unfold slot at he; split_ifs at he <;> omega

theorem exists_slot {p : ℕ} (hp : p < 130) : ∃ h < 2, ∃ i < 65, slot h i = p := by
  by_cases h1 : p < 64
  · exact ⟨0, by omega, p, by omega, by simp [slot, h1]⟩
  by_cases h2 : p < 128
  · exact ⟨1, by omega, p - 64, by omega, by simp [slot, show p - 64 < 64 by omega]; omega⟩
  by_cases h3 : p = 128
  · exact ⟨0, by omega, 64, by omega, by simp [slot, h3]⟩
  · exact ⟨1, by omega, 64, by omega, by simp [slot]; omega⟩

theorem extendSlot_slot (packs : ℕ → BitVec 32) {h i : ℕ} (hh : h < 2) (hi : i < 65) :
    extendSlot packs (slot h i) = extendAt (· ^^^ ·) (fun q ↦ packs (16 * h + q)) i := by
  unfold slot extendSlot
  interval_cases h
  · by_cases h64 : i < 64
    · simp [h64]
    · simp [show i = 64 by omega]
  · by_cases h64 : i < 64
    · simp [h64, show 64 + i < 128 by omega]
    · simp [show i = 64 by omega]

theorem weights_new (ws : Array (ℕ → BitVec 64)) (hws : 1600 ≤ ws.size) (k : ℕ) {t : ℕ}
    (ht : t < 1600) :
    ((SkipBlock.new ws).weights k).getD t 0#64 = (ws.getD t fun _ ↦ 0#64) k := by
  simp [SkipBlock.new, Array.getD_eq_getD_getElem?, ht, show t < ws.size by omega]

theorem rowPositions_lt {r z x : ℕ} (hr : r < 5) (hz : z < 64) (hx : x < 5) :
    rowPositions r z x < 1600 := by
  unfold rowPositions; omega

/-- **On slice `s` of a slice group, the model's terms are the reference's.** -/
theorem contrib_eq (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (ws : Array (ℕ → BitVec 64)) (hws : 1600 ≤ ws.size) {r zs h i : ℕ} (hr : r < 5)
    (hzs : zs < 16) (hh : h < 2) (hi : i < 65) :
    contrib (staged embed block r zs) h (wload (SkipBlock.new ws).weights r zs) i =
      ∑ s ∈ Finset.range 4, ∑ x ∈ Finset.range 5,
        toPoly (lo (BitVec.clmul
          ((extendSlot (embed (words block (rowPositions r (4 * zs + s) ((x + 1) % 5))))
            (slot h i)).setWidth 64)
          ((extendSlot (embed (words block (rowPositions r (4 * zs + s) ((x + 2) % 5))))
            (slot h i)).setWidth 64))) *
        Wpos (fun j k ↦ (ws.getD j fun _ ↦ 0#64) k) (rowPositions r (4 * zs + s) x) := by
  rw [contrib]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun s ↦ ∑ x ∈ Finset.range 5,
    toPoly (lo (BitVec.clmul
      ((extendSlot (embed (words block (rowPositions r (4 * zs + s) ((x + 1) % 5))))
        (slot h i)).setWidth 64)
      ((extendSlot (embed (words block (rowPositions r (4 * zs + s) ((x + 2) % 5))))
        (slot h i)).setWidth 64))) *
    Wpos (fun j k ↦ (ws.getD j fun _ ↦ 0#64) k) (rowPositions r (4 * zs + s) x)) 4)
  refine Finset.sum_congr rfl fun sf _ ↦ ?_
  dsimp only
  obtain ⟨s, hs4⟩ := sf
  dsimp only
  -- The extended values, by position.
  set G : ℕ → BitVec 64 := fun y ↦ (extendAt (· ^^^ ·)
    (fun q ↦ embed (words block (rowPositions r (4 * zs + s) y)) (16 * h + q)) i).setWidth 64
    with hG
  have hpos : ∀ y, rowPositions r (4 * zs) y + s = rowPositions r (4 * zs + s) y := by
    intro y; unfold rowPositions; omega
  have hE : ∀ y, extendAt (· ^^^ ·) (fun q ↦ staged embed block r zs y (16 * h + q) s) i = G y := by
    intro y
    simp only [hG, extendAt_setWidth, staged, hpos]
  have hW : ∀ y < 5, Wp (wload (SkipBlock.new ws).weights r zs y) ⟨s, hs4⟩ =
      Wpos (fun j k ↦ (ws.getD j fun _ ↦ 0#64) k) (rowPositions r (4 * zs + s) y) := by
    intro y hy
    simp only [Wp, Wpos, wload, Ymm.load]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpos, weights_new ws hws k (rowPositions_lt hr (by omega) hy)]
  have hslot : ∀ y, (extendSlot (embed (words block (rowPositions r (4 * zs + s) y)))
      (slot h i)).setWidth 64 = G y := fun y ↦ by rw [extendSlot_slot _ hh hi]
  have hlt : ∀ y, (G y).toNat < 2 ^ 32 := fun y ↦ toNat_setWidth_lt _
  simp only [hE, hslot, hW 0 (by omega), hW 1 (by omega), hW 2 (by omega), hW 3 (by omega),
    hW 4 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceMod,
    toPoly_lo_clmul (hlt _) (hlt _)]
  ring

/-- The slots' indicator picks the one group and output at a slot. -/
theorem sum_slot_eq {M : Type} [AddCommMonoid M] (g : ℕ → ℕ → M) {h0 i0 : ℕ} (hh0 : h0 < 2)
    (hi0 : i0 < 65) :
    ∑ half ∈ Finset.range 2, ∑ i ∈ Finset.range 65,
      (if slot half i = slot h0 i0 then g half i else 0) = g h0 i0 := by
  rw [Finset.sum_eq_single h0, Finset.sum_eq_single i0]
  · simp
  · intro i hi hne
    exact ite_eq_right_iff.2 fun he ↦ absurd (slot_inj hh0 (Finset.mem_range.1 hi) hh0 hi0 he).2 hne
  · intro h; exact absurd (Finset.mem_range.2 hi0) h
  · intro half hh hne
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact ite_eq_right_iff.2 fun he ↦
      absurd (slot_inj (Finset.mem_range.1 hh) (Finset.mem_range.1 hi) hh0 hi0 he).1 hne
  · intro h; exact absurd (Finset.mem_range.2 hh0) h

/-- **`SkipBlock::run`, then `get`, is `skip_block_portable`**: at every slot of the two groups,
the four words of the sum, for a `SkipBlock` whose weights are `new`'s on the position weights
`ws`. -/
theorem get_run (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64)
    (ws : Array (ℕ → BitVec 64)) (hws : 1600 ≤ ws.size) (sb : SkipBlock)
    (hsb : sb.weights = (SkipBlock.new ws).weights) {p : ℕ} (hp : p < 130) :
    (sb.run embed block).get p = skipRef embed block (fun j k ↦ (ws.getD j fun _ ↦ 0#64) k) p := by
  obtain ⟨h0, hh0, i0, hi0, rfl⟩ := exists_slot hp
  set ref := fun t ↦ if h : t < 4 then
    skipRef embed block (fun j k ↦ (ws.getD j fun _ ↦ 0#64) k) (slot h0 i0) ⟨t, h⟩ else 0#64
    with href
  set S := fun k ↦ Ymm.sum ((sb.run embed block).acc (slot h0 i0) k) with hS
  -- Both sides' polynomials.
  have hmodel : wordsPoly 5 (carry 4 S) = wordsPoly 4 ref := by
    rw [wordsPoly_carry, href, skipRef_poly]
    change accPoly _ = _
    rw [run_accPoly, hsb]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [show Finset.range 64 = Finset.range (4 * 16) from rfl, sum_range_mul_split]
    refine Finset.sum_congr rfl fun zs hzs ↦ ?_
    rw [sum_slot_eq _ hh0 hi0,
      contrib_eq embed block ws hws (Finset.mem_range.1 hr) (Finset.mem_range.1 hzs) hh0 hi0]
  have hlast : carry 4 S 4 = 0#64 :=
    last_eq_zero (by rw [hmodel]; exact natDegree_wordsPoly_lt (by norm_num) ref)
  rw [wordsPoly_succ, hlast, toPoly_zero', mul_zero, add_zero] at hmodel
  funext t
  have := wordsPoly_inj hmodel t t.isLt
  simp only [href, t.isLt, dite_true] at this
  exact this

end

end ProverAsm.Model.KeccakGkr.Clmul
