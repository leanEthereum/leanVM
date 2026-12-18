module

public import LeanVM.Pcs.Zk.Alg.Conds
public import LeanVM.Pcs.Zk.Alg.Lines
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The zero-knowledge layout, by cells

A table of `2^(e+7)` words is `64` lanes of `2^(e+1)` cells. Its word at the cell `x` of the half
`h` of the lane `u` is `cell t x h u`, at the index `idx x h u`. In the layout the data lies in
the halves `h = 1` of the lanes with `u_0 = 0`.

* **The table's extension by cells** (`eval_cells'`), and through it the extension of
  `Zk.table data masks` at `Zk.point p`, which is the data's at `p` (`multilinearEval_table`).
* **The rows** (`getD_stackWordFast`): the word of a row for the lane `u` is `A(y) + Ŵ_e(y) B(y)`,
  `A` and `B` the two halves of the lane as polynomials in the novel basis and `y` the row's point.
* **The folded table** (`foldAll_stack₀_eq_zero`): zero when the lanes, weighed by `eq(α, ·)`, sum
  to zero cell by cell.
* **The cells of the layout** (`cell_table`), and masks with any cells (`exists_masks`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanPcs.ZkAlg

variable {e : ℕ}

/-! ## Cells and their indices -/

/-- `eq(p, ·)` at a cube point, coordinate by coordinate. -/
theorem eqEval_ofFn_boolPoint {n : ℕ} (p : Fin n → E) (i : ℕ) :
    eqEval (List.ofFn p) (boolPoint n i) =
      ∏ b : Fin n, (1 + p b + if i.testBit b then 1 else 0) := by
  rw [eqEval, ← List.prod_eq_foldl]
  have h : List.zipWith (fun x z ↦ 1 + x + z) (List.ofFn p) (boolPoint n i) =
      List.ofFn (fun b : Fin n ↦ 1 + p b + if i.testBit b then 1 else 0) := by
    apply List.ext_getElem
    · simp [boolPoint]
    · intro j h1 h2
      simp [boolPoint]
  rw [h, List.prod_ofFn]


/-- The word of cell `(x, h, u)`: `⟨x⟩ + 2^e (h + 2 ⟨u⟩)`. -/
def idx (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) : ℕ := bitsToNat x + 2 ^ e * (h.toNat + 2
    * bitsToNat u)

theorem idx_lt (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) : idx x h u < 2 ^ (e + 7) := by
  have h1 := bitsToNat_lt x
  have h2 : h.toNat + 2 * bitsToNat u ≤ 127 := by
    have := bitsToNat_lt u
    have : h.toNat ≤ 1 := Bool.toNat_le h
    norm_num at *; omega
  calc idx x h u < 2 ^ e + 2 ^ e * (h.toNat + 2 * bitsToNat u) := by unfold idx; omega
    _ ≤ 2 ^ e + 2 ^ e * 127 := by gcongr
    _ = 2 ^ (e + 7) := by rw [pow_add]; ring

/-- **Cell `(x, h, u)`** of a table of `e + 7` variables. -/
def cell (t : Vector K (2 ^ (e + 7))) (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) : K :=
  t[idx x h u]'(idx_lt x h u)

theorem testBit_idx (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) (k : ℕ) :
    (idx x h u).testBit k =
      if hk : k < e then x ⟨k, hk⟩ else if k = e then h
      else if hk' : k - e - 1 < 6 then u ⟨k - e - 1, hk'⟩ else false := by
  have : idx x h u = 2 ^ e * (2 ^ 1 * bitsToNat u + h.toNat) + bitsToNat x := by unfold idx; ring
  rw [this, Nat.testBit_two_pow_mul_add _ (bitsToNat_lt x)]
  have hb : h.toNat < 2 ^ 1 := by have := Bool.toNat_le h; omega
  by_cases hk : k < e
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    exact testBit_bitsToNat x ⟨k, hk⟩
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    rw [Nat.testBit_two_pow_mul_add _ hb]
    by_cases hke : k = e
    · simp only [hke, Nat.sub_self, show (0 : ℕ) < 1 by norm_num, ↓reduceIte]
      cases h <;> decide
    · have h1 : ¬ k - e < 1 := by omega
      simp only [h1, hke, ↓reduceIte]
      by_cases h6 : k - e - 1 < 6
      · simp only [h6, ↓reduceDIte]
        exact testBit_bitsToNat u ⟨k - e - 1, h6⟩
      · simp only [h6, ↓reduceDIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt u) (Nat.pow_le_pow_right (by
            norm_num) (by omega)))

theorem idx_injective : Function.Injective (fun p : (Fin e → Bool) × Bool × (Fin 6 → Bool) ↦
    (⟨idx p.1 p.2.1 p.2.2, idx_lt _ _ _⟩ : Fin (2 ^ (e + 7)))) := by
  rintro ⟨x, h, u⟩ ⟨x', h', u'⟩ hxy
  have hb : ∀ k, (idx x h u).testBit k = (idx x' h' u').testBit k := fun k ↦ by
    rw [show idx x h u = idx x' h' u' from congrArg Fin.val hxy]
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun b ↦ ?_))
  · have := hb b; simpa [testBit_idx, b.isLt] using this
  · have := hb e; simpa [testBit_idx] using this
  · have := hb (e + 1 + b)
    simp only [testBit_idx, show ¬ (e + 1 + b < e) by omega, show e + 1 + b ≠ e by omega,
        ↓reduceDIte,
      ↓reduceIte, show e + 1 + b - e - 1 = b.val by omega, b.isLt] at this
    exact this

theorem idx_bijective : Function.Bijective (fun p : (Fin e → Bool) × Bool × (Fin 6 → Bool) ↦
    (⟨idx p.1 p.2.1 p.2.2, idx_lt _ _ _⟩ : Fin (2 ^ (e + 7)))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨idx_injective, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [pow_add]; ring

/-- **A sum over the words is a sum over the cells.** -/
theorem sum_words {M : Type*} [AddCommMonoid M] (F : Fin (2 ^ (e + 7)) → M) :
    ∑ i, F i = ∑ x, ∑ h, ∑ u, F ⟨idx x h u, idx_lt x h u⟩ := by
  rw [← Function.Bijective.sum_comp idx_bijective]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _

/-- `eq(w, h)` on one coordinate. -/
def eqb (w : E) (h : Bool) : E := if h then w else 1 - w

theorem prod_split {M : Type*} [CommMonoid M] (g : Fin (e + 7) → M) :
    ∏ k, g k = (∏ b : Fin e, g (lo b)) * g hC * ∏ b : Fin 6, g (laneC b) := by
  rw [Fin.prod_univ_add (a := e) (b := 7), Fin.prod_univ_succ, ← mul_assoc]
  congr 1

theorem one_add_add_bit (w : E) (h : Bool) : (1 + w + if h then 1 else 0) = eqb w h := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  cases h
  · simp only [eqb, Bool.false_eq_true, ↓reduceIte, add_zero]
    linear_combination w * h2
  · simp only [eqb, ↓reduceIte]
    linear_combination h2

/-- `eq(w, ·)` at cell `(x, h, u)`. -/
theorem eqEval_idx (w : Fin (e + 7) → E) (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    eqEval (List.ofFn w) (boolPoint (e + 7) (idx x h u)) =
      cubeEq (fun b ↦ w (lo b)) x * eqb (w hC) h * cubeEq (fun b ↦ w (laneC b)) u := by
  rw [eqEval_ofFn_boolPoint, prod_split (M := E)]
  have h1 : ∏ b : Fin e, (1 + w (lo b) + if (idx x h u).testBit (lo b : Fin (e + 7)) then 1 else 0)
      =
      cubeEq (fun b ↦ w (lo b)) x := by
    unfold cubeEq
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [one_add_add_bit, testBit_idx]
    simp [lo, b.isLt, eqb]
  have h2 : (1 + w hC + if (idx x h u).testBit (hC : Fin (e + 7)) then 1 else 0) = eqb (w hC) h :=
      by
    rw [one_add_add_bit, testBit_idx]
    simp [hC]
  have h3 : ∏ b : Fin 6, (1 + w (laneC b) + if (idx x h u).testBit (laneC b : Fin (e + 7)) then 1
      else 0) =
      cubeEq (fun b ↦ w (laneC b)) u := by
    unfold cubeEq
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [one_add_add_bit, testBit_idx]
    have hb1 : ¬ ((laneC (e := e) b : ℕ) < e) := by simp [laneC]; omega
    have hb2 : (laneC (e := e) b : ℕ) ≠ e := by simp [laneC]; omega
    have hb3 : (laneC (e := e) b : ℕ) - e - 1 = b.val := by simp [laneC]; omega
    simp only [hb1, hb2, ↓reduceDIte, ↓reduceIte, hb3, b.isLt, eqb]
  rw [h1, h2, h3]

/-- **The table's polynomial by cells.** -/
theorem eval_cells (t : Vector K (2 ^ (e + 7))) (w : Fin (e + 7) → E) :
    tableEval t w = ∑ x, ∑ h, ∑ u,
      cubeEq (fun b ↦ w (lo b)) x * eqb (w hC) h * cubeEq (fun b ↦ w (laneC b)) u * algebraMap K E
          (cell t x h u) := by
  unfold tableEval
  rw [sum_words]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun u _
      ↦ ?_
  rw [eqEval_idx]; rfl

/-- The `E`-lane `(h, u)` at a point of the low coordinates: `L_{h,u}(w_lo) = mleK (cell · h u) w_lo`. -/
theorem eval_cells' (t : Vector K (2 ^ (e + 7))) (w : Fin (e + 7) → E) :
    tableEval t w = ∑ h, eqb (w hC) h * ∑ u, cubeEq (fun b ↦ w (laneC b)) u *
      mleK (fun x ↦ cell t x h u) (fun b ↦ w (lo b)) := by
  rw [eval_cells, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mleK, mle, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- The lane of `u` read at `(x, h)`: lane `u`'s bits as a natural number. -/
theorem nat_bits_lt64 (s : ℕ) (hs : s < 64) : bitsToNat (fun b : Fin 6 ↦ s.testBit b) = s :=
  bitsToNat_testBit (κ := 6) (by simpa using hs)

theorem nat_append_one {r : ℕ} (x : Fin r → Bool) (h : Bool) :
    bitsToNat (Fin.append x (fun _ : Fin 1 ↦ h)) = bitsToNat x + 2 ^ r * h.toNat := by
  simp only [bitsToNat, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero,
        add_zero,
    Finset.sum_singleton]
  ring

theorem novel_eq_encKAt (κ : ℕ) (hκ : κ ≤ 64) (g : (Fin κ → Bool) → K) (p : ℕ) :
    encKAt κ g p = ZkAlg.novel (fun b : Fin κ ↦ normVanishingAt b (K.ofBits p)) g := by
  unfold encKAt ZkAlg.novel
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [novelAt_bitsToNat hκ]
  rfl

end LeanPcs.Zk

end
