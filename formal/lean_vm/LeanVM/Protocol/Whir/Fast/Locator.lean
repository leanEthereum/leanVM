/-
  LeanVM.Protocol.Whir.Fast.Locator

  The vanishing polynomial (locator) `∏_i (X − a_i)` of a list of points, in the novel basis,
  by a product tree of products through the transform.
-/

module

public import LeanVM.Protocol.Whir.Fast.NovelPoly
import LeanVM.ToMathlib.Array

/-!
# The locator by a product tree

For `s ≤ 2^L` points `a_i`, the tree has `2^L` leaves, `X + a_i = X − a_i` (coefficients
`#[a_i, 1]`: `X_0 = 1`, `X_1 = Ŵ_0 = X`) for `i < s` and `1` past (`locLeaves`). Level `t + 1`
multiplies adjacent pairs of level `t` (`locLevel`), each by `mulOn (t + 2)`: a node of level `t`
has at most `2^(t+1)` coefficients and degree `≤ 2^t`, so a product's `2^(t+1) + 1` coefficients
fit in `2^(t+2)`. A pair whose right node has only padding leaves (`1`) is its left node, not
multiplied. Level `t < L` costs at most `⌈s/2^(t+1)⌉` products of three transforms of `2^(t+2)`
points, `O(L²·s)` in all. The root is the locator (`novelPoly_locator`). The twiddles come from
the table `ht` (`Fast.NovelPoly`).
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters Polynomial Finset
open LeanVM.Prover (hatTable)

@[expose] public section

/-- The leaves: `X + a_i` for `i < pts.size`, `1` past, `2^L` of them. -/
def locLeaves (L : ℕ) (pts : Array K) : Array (Array K) :=
  Array.ofFn (n := 2 ^ L) fun i ↦ if i.val < pts.size then #[pts.getD i.val 0, 1] else #[1]

/-- One level up from level `t`, of a tree on `s` points: the products of adjacent pairs, on
`U_{t+2}`; a pair whose right node is past the points is its left node. -/
def locLevel (ht : Array (Array K)) (s t : ℕ) (ps : Array (Array K)) : Array (Array K) :=
  Array.ofFn (n := ps.size / 2) fun i ↦
    let a := ps.getD (2 * i.val) #[]
    if (2 * i.val + 1) * 2 ^ t < s then mulOn ht (t + 2) a (ps.getD (2 * i.val + 1) #[]) else a

/-- Level `t` of the product tree. -/
def locTree (ht : Array (Array K)) (L : ℕ) (pts : Array K) : ℕ → Array (Array K)
  | 0 => locLeaves L pts
  | t + 1 => locLevel ht pts.size t (locTree ht L pts t)

/-- **The locator** of `pts` (`pts.size ≤ 2^L`): the root of the product tree. -/
def locator (ht : Array (Array K)) (L : ℕ) (pts : Array K) : Array K :=
  (locTree ht L pts L).getD 0 #[]

/-! ## Correctness -/

/-- Leaf `l`'s polynomial. -/
noncomputable def leafPoly (pts : Array K) (l : ℕ) : K[X] :=
  if l < pts.size then X - C (pts.getD l 0) else 1

/-- The invariant of level `t`: `2^(L-t)` nodes, node `i` of at most `2^(t+1)` coefficients,
the product of the leaves `i·2^t + l`, `l < 2^t`. -/
def LevelInv (L : ℕ) (pts : Array K) (t : ℕ) (ps : Array (Array K)) : Prop :=
  ps.size = 2 ^ (L - t) ∧ ∀ i < 2 ^ (L - t), (ps.getD i #[]).size ≤ 2 ^ (t + 1) ∧
    novelPoly (ps.getD i #[]) = ∏ l ∈ range (2 ^ t), leafPoly pts (i * 2 ^ t + l)

theorem levelInv_leaves (L : ℕ) (pts : Array K) : LevelInv L pts 0 (locLeaves L pts) := by
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
  rw [locLeaves, Array.getD_ofFn _ hi]
  by_cases h : i < pts.size <;> simp [h, leafPoly, novelPoly_pair, novelPoly_one]

theorem levelInv_succ {L t : ℕ} (htL : t < L) (hL : L < 64) {pts : Array K}
    {ps : Array (Array K)} (h : LevelInv L pts t ps) :
    LevelInv L pts (t + 1) (locLevel hatTable pts.size t ps) := by
  obtain ⟨hsize, hnode⟩ := h
  have hpow : 2 ^ (L - t) = 2 * 2 ^ (L - (t + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨by rw [locLevel, Array.size_ofFn, hsize, hpow, Nat.mul_div_cancel_left _ two_pos],
    fun i hi ↦ ?_⟩
  have hi' : i < ps.size / 2 := by rwa [hsize, hpow, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨ha, hpa⟩ := hnode (2 * i) (by omega)
  obtain ⟨hb, hpb⟩ := hnode (2 * i + 1) (by omega)
  have h2 : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
  have hsplit : ∏ l ∈ range (2 ^ (t + 1)), leafPoly pts (i * 2 ^ (t + 1) + l) =
      (∏ l ∈ range (2 ^ t), leafPoly pts (2 * i * 2 ^ t + l)) *
        ∏ l ∈ range (2 ^ t), leafPoly pts ((2 * i + 1) * 2 ^ t + l) := by
    rw [pow_succ, mul_two, prod_range_add]
    congr 1 <;> refine prod_congr rfl fun l _ ↦ congrArg _ ?_ <;> ring
  rw [locLevel, Array.getD_ofFn _ hi']
  dsimp only
  split_ifs with hs
  · refine ⟨(size_mulOn _ _ _ _).le, ?_⟩
    rw [novelPoly_mulOn (by omega) (by omega) (by omega) (by omega), hpa, hpb, hsplit]
  · have h1 : ∏ l ∈ range (2 ^ t), leafPoly pts ((2 * i + 1) * 2 ^ t + l) = 1 :=
      prod_eq_one fun l _ ↦ ite_eq_right (not_lt.mpr ((not_lt.mp hs).trans (Nat.le_add_right _ _)))
    refine ⟨ha.trans (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
    rw [hpa, hsplit, h1, mul_one]

theorem levelInv_locTree {L : ℕ} (hL : L < 64) (pts : Array K) :
    ∀ t ≤ L, LevelInv L pts t (locTree hatTable L pts t)
  | 0, _ => levelInv_leaves L pts
  | t + 1, ht => levelInv_succ (by omega) hL (levelInv_locTree hL pts t (by omega))

theorem size_locator_le {L : ℕ} (hL : L < 64) (pts : Array K) :
    (locator hatTable L pts).size ≤ 2 ^ (L + 1) :=
  ((levelInv_locTree hL pts L le_rfl).2 0 (by simp)).1

/-- **The product tree computes the locator** `∏_{i<s} (X − a_i)` of `s ≤ 2^L` points. -/
theorem novelPoly_locator {L : ℕ} (hL : L < 64) {pts : Array K} (hs : pts.size ≤ 2 ^ L) :
    novelPoly (locator hatTable L pts) = ∏ i ∈ range pts.size, (X - C (pts.getD i 0)) := by
  rw [locator, ((levelInv_locTree hL pts L le_rfl).2 0 (by simp)).2]
  simp only [zero_mul, zero_add]
  rw [← prod_subset (range_subset_range.mpr hs) fun l _ hl ↦ by
    simp only [mem_range] at hl
    simp [leafPoly, hl]]
  exact prod_congr rfl fun l hl ↦ by
    simp only [mem_range] at hl
    simp [leafPoly, hl]

end
end LeanVM.Protocol.Whir.Fast
