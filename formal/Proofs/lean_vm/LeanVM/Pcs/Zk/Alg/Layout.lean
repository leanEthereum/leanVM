module

public import LeanVM.Pcs.Zk.Alg.Conds
public import LeanVM.Pcs.Zk.Alg.Lines
import LeanVM.Prover.Ntt
import LeanVM.Prover.Mle
import LeanVM.ToMathlib.Finset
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

/-- The index of a cell is below the number of words. -/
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

/-- The bits of the index of a cell: those of `x`, then `h`, then those of `u`. -/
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

/-- Distinct cells have distinct indices. -/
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

/-- The cells are the words. -/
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

/-- A product over the `e + 7` coordinates by cell coordinates, top cell coordinate and lanes. -/
theorem prod_split {M : Type*} [CommMonoid M] (g : Fin (e + 7) → M) :
    ∏ k, g k = (∏ b : Fin e, g (lo b)) * g hC * ∏ b : Fin 6, g (laneC b) := by
  rw [Fin.prod_univ_add (a := e) (b := 7), Fin.prod_univ_succ, ← mul_assoc]
  congr 1

/-- In characteristic two, `1 + w + h` is `eq(w, h)`. -/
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

/-- **The table's extension by lanes**: the two halves of each lane at the cell coordinates of the
point, weighed by `eq` of its top cell coordinate and of its lane coordinates. -/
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

/-- The integer of bits with one more bit on top. -/
theorem nat_append_one {r : ℕ} (x : Fin r → Bool) (h : Bool) :
    bitsToNat (Fin.append x (fun _ : Fin 1 ↦ h)) = bitsToNat x + 2 ^ r * h.toNat := by
  simp only [bitsToNat, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero,
        add_zero,
    Finset.sum_singleton]
  ring

/-- The encoder at a position is the lane at the position's point. -/
theorem novel_eq_encKAt (κ : ℕ) (hκ : κ ≤ 64) (g : (Fin κ → Bool) → K) (p : ℕ) :
    encKAt κ g p = ZkAlg.novel (fun b : Fin κ ↦ normVanishingAt b (K.ofBits p)) g := by
  unfold encKAt ZkAlg.novel
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [novelAt_bitsToNat hκ]
  rfl

/-! ## The rows -/

/-- **A lane at a point of `K`**: `A(y) + Ŵ_e(y) B(y)`, `A` the half `h = 0` of the lane `u` and
`B` its half `h = 1`, each a polynomial in the novel basis. -/
def laneAt (t : Vector K (2 ^ (e + 7))) (u : Fin 6 → Bool) (y : K) : K :=
  laneEval (hatW e) (fun x ↦ cell t x false u) y +
    normVanishingAt e y * laneEval (hatW e) (fun x ↦ cell t x true u) y

/-- **The rows by cells**: the row of level `0` at the position `π` holds, in reverse lane order,
the `64` lanes at the point `K.ofBits π`, and zeros off the domain. -/
theorem stackWordFast_eq_laneAt (he : e + 7 ≤ 64) (R : ℕ) (t : Vector K (2 ^ (e + 7))) (π : ℕ) :
    LeanVM.Prover.stackWordFast (e + 7) R t.toArray π =
      ((List.range 64).map fun s ↦
        if π < 2 ^ (e + 1 + R) then laneAt t (fun b : Fin 6 ↦ s.testBit b) (K.ofBits π)
        else 0).reverse := by
  have h := congrFun (LeanVM.Prover.Enc.stackWordFast_eq he R (col t)) π
  rw [show (col t).values.toArray = t.toArray from rfl] at h
  rw [h, stackWord]
  refine congrArg List.reverse (List.map_congr_left fun s hs ↦ ?_)
  have hs' : s < 64 := List.mem_range.mp hs
  show (if π < 2 ^ (e + 1 + R) then encKAt (e + 1) (blockK (e + 7) (col t) s) π else 0) = _
  split
  · rw [novel_eq_encKAt (e + 1) (by omega)]
    have hW : (fun b : Fin (e + 1) ↦ normVanishingAt b (K.ofBits π)) =
        Fin.append (fun b : Fin e ↦ hatW e b (K.ofBits π))
          (fun _ : Fin 1 ↦ normVanishingAt e (K.ofBits π)) := by
      funext b
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right, Subsingleton.elim i 0]; rfl
    rw [hW, novel_top]
    have hcell : ∀ (x : Fin e → Bool) (h : Bool),
        blockK (e + 7) (col t) s (Fin.append x (fun _ ↦ h)) =
          cell t x h (fun b ↦ s.testBit b) := fun x h ↦ by
      have hidx : bitsToNat (Fin.append x (fun _ : Fin 1 ↦ h)) + 2 ^ (e + 7 - laneBits) * s =
          idx x h (fun b ↦ s.testBit b) := by
        rw [nat_append_one, idx, nat_bits_lt64 _ hs']
        show _ + 2 ^ (e + 1) * _ = _
        rw [pow_succ]; ring
      unfold blockK
      rw [hidx, col_getD_lt _ _ (idx_lt _ _ _)]
      rfl
    simp only [hcell]
    rfl
  · rfl

/-! ## The folded table -/

/-- The point of the table whose value is entry `i` of the folded table: the cell coordinates the
bits of `i`, the lane coordinates the fold challenges. -/
def f₁Point (α : Fin 6 → E) (i : ℕ) : Fin (e + 7) → E := fun k ↦
  if h : k.val < e + 1 then (if i.testBit k then 1 else 0) else α ⟨k.val - (e + 1), by omega⟩

/-- The point of an entry of the folded table, in the order of the opening. -/
theorem whirPt_f₁Point (α : Fin 6 → E) (i : ℕ) :
    whirPt (f₁Point (e := e) α i) = List.ofFn α ++ boolPoint (e + 1) i := by
  unfold whirPt
  show (List.ofFn (f₁Point α i)).drop (e + 1) ++ (List.ofFn (f₁Point α i)).take (e + 1) = _
  congr 1
  · apply List.ext_getElem (by simp; omega)
    intro k h₁ h₂
    simp only [List.getElem_drop, List.getElem_ofFn, f₁Point]
    have : ¬ (e + 1 + k < e + 1) := by omega
    simp only [this, ↓reduceDIte]
    congr 1
    apply Fin.ext; simp
  · apply List.ext_getElem (by simp [boolPoint]; omega)
    intro k h₁ h₂
    have hk : k < e + 1 := by simp at h₁; omega
    simp only [List.getElem_take, List.getElem_ofFn, f₁Point, boolPoint, List.getElem_map,
      List.getElem_range, hk, ↓reduceDIte]

/-- **The folded table is zero** when the lanes, weighed by `eq(α, ·)`, sum to zero cell by
cell. -/
theorem foldAll_stack₀_getD_eq_zero (α : Fin 6 → E) (t : Vector K (2 ^ (e + 7)))
    (h : ∀ x hb, ∑ u, cubeEq α u * algebraMap K E (cell t x hb u) = 0) (i : ℕ)
    (hi : i < 2 ^ (e + 7 - 6)) : (foldAll (stack₀ t) (List.ofFn α)).getD i 0 = 0 := by
  have hl : (stack₀ t).length = 2 ^ ((List.ofFn α).length + (e + 1)) := by
    rw [stack₀, length_stackTable, List.length_ofFn]; congr 1; omega
  rw [getD_foldAll_eq _ _ (e + 1) i hl hi, ← whirPt_f₁Point,
    ← eval_eq_multilinearEval_stack (by omega), eval_cells]
  have hα : (fun b : Fin 6 ↦ f₁Point (e := e) α i (laneC b)) = α := funext fun b ↦ by
    have : ¬ ((laneC (e := e) b).val < e + 1) := by simp [laneC]; omega
    simp only [f₁Point, this, ↓reduceDIte]
    congr 1; apply Fin.ext; simp [laneC]
  simp only [hα]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun hb _ ↦ ?_
  calc _ = cubeEq (fun b ↦ f₁Point α i (lo b)) x * eqb (f₁Point α i hC) hb *
        ∑ u, cubeEq α u * algebraMap K E (cell t x hb u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [h x hb, mul_zero]

/-! ## The layout -/

/-- The integer of bits with one more bit below. -/
theorem bitsToNat_cons {κ : ℕ} (b : Bool) (v : Fin κ → Bool) :
    bitsToNat (Fin.cons b v : Fin (κ + 1) → Bool) = b.toNat + 2 * bitsToNat v := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The integer of a lane from its first bit and the five others. -/
theorem bitsToNat_eq_cons (u : Fin 6 → Bool) :
    bitsToNat u = (u 0).toNat + 2 * bitsToNat (Fin.tail u) := by
  rw [← bitsToNat_cons, Fin.cons_self_tail]

/-- The index of a cell: its position in the lane, then the lane. -/
theorem idx_split (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    idx x h u = (bitsToNat x + 2 ^ e * h.toNat) + 2 ^ (e + 1) * bitsToNat u := by
  unfold idx; rw [pow_succ]; ring

/-- The position of a cell in its lane is below `2^(e+1)`. -/
theorem low_lt (x : Fin e → Bool) (h : Bool) : bitsToNat x + 2 ^ e * h.toNat < 2 ^ (e + 1) := by
  have := bitsToNat_lt x
  have : h.toNat ≤ 1 := Bool.toNat_le h
  calc bitsToNat x + 2 ^ e * h.toNat < 2 ^ e + 2 ^ e * h.toNat := by omega
    _ ≤ 2 ^ e + 2 ^ e * 1 := by gcongr
    _ = 2 ^ (e + 1) := by rw [pow_succ]; ring

/-- The position of a cell in its lane, from its index. -/
theorem idx_mod (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    idx x h u % 2 ^ (e + 1) = bitsToNat x + 2 ^ e * h.toNat := by
  rw [idx_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_lt x h)]

/-- The lane of a cell, from its index. -/
theorem idx_div (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    idx x h u / 2 ^ (e + 1) = bitsToNat u := by
  rw [idx_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low_lt x h), zero_add]

/-- The parity of a lane is its first bit. -/
theorem bitsToNat_mod_two (u : Fin 6 → Bool) : bitsToNat u % 2 = (u 0).toNat := by
  rw [bitsToNat_eq_cons]; have := Bool.toNat_le (u 0); omega

/-- Half the integer of a lane is the integer of its five last bits. -/
theorem bitsToNat_div_two (u : Fin 6 → Bool) : bitsToNat u / 2 = bitsToNat (Fin.tail u) := by
  rw [bitsToNat_eq_cons]; have := Bool.toNat_le (u 0); omega

/-- **Where the layout holds the data, by cells**: in the half `h = 1` of the lanes with
`u_0 = 0`, the word `⟨x⟩ + 2^e ⟨u_1 … u_5⟩` of the data. -/
theorem dataWord_idx (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    dataWord (e + 5) (idx x h u) =
      if h = true ∧ u 0 = false then some (bitsToNat x + 2 ^ e * bitsToNat (Fin.tail u))
      else none := by
  have hx := bitsToNat_lt x
  simp only [dataWord, show e + 5 - 5 = e from rfl, ← pow_succ', idx_mod, idx_div,
    bitsToNat_mod_two, bitsToNat_div_two]
  cases h <;> cases hu : u 0 <;> first | (simp; done) | (simp; omega)

/-- The data's word at the cell `x` of the lane group `v`. -/
def dcell (δ : Vector K (2 ^ (e + 5))) (x : Fin e → Bool) (v : Fin 5 → Bool) : K :=
  δ.toArray.getD (bitsToNat x + 2 ^ e * bitsToNat v) 0

/-- **The cells of the table of data and masks**: the data in the half `h = 1` of the lanes with
`u_0 = 0`, the masks elsewhere. -/
theorem cell_table (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2)))
    (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (table δ ρ) x h u =
      if h = true ∧ u 0 = false then dcell δ x (Fin.tail u) else cell ρ x h u := by
  unfold cell table
  rw [Vector.getElem_ofFn]
  simp only [dataWord_idx]
  split_ifs with hc
  · rfl
  · rfl

/-- **Masks with any cells**: for words `M` by cells there are masks, zero where the layout holds
the data, whose cells outside the data are `M`. -/
theorem exists_masks (M : (Fin e → Bool) → Bool → (Fin 6 → Bool) → K) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ∀ x h u, ¬ (h = true ∧ u 0 = false) → cell ρ x h u = M x h u := by
  let eqv := Equiv.ofBijective _ (idx_bijective (e := e))
  refine ⟨Vector.ofFn fun i ↦
    if (eqv.symm i).2.1 = true ∧ (eqv.symm i).2.2 0 = false then 0
    else M (eqv.symm i).1 (eqv.symm i).2.1 (eqv.symm i).2.2, fun i hi ↦ ?_, fun x h u hc ↦ ?_⟩
  · rw [Fin.getElem_fin, Vector.getElem_ofFn]
    have hval : idx (eqv.symm i).1 (eqv.symm i).2.1 (eqv.symm i).2.2 = i.val :=
      congrArg Fin.val (eqv.apply_symm_apply i)
    rw [← hval, dataWord_idx] at hi
    split_ifs with hc
    · rfl
    · simp only [hc, ↓reduceIte] at hi; exact absurd hi (by simp)
  · unfold cell
    rw [Vector.getElem_ofFn]
    have hs : eqv.symm ⟨idx x h u, idx_lt x h u⟩ = (x, h, u) := eqv.symm_apply_apply (x, h, u)
    simp only [hs, hc, ↓reduceIte]

/-! ## The point of the layout -/

/-- `Zk.point` as a function: the data's point with the coordinate `1` at `hC` and `0` at the first
lane coordinate. -/
def pointFn (p : Vector E (e + 5)) : Fin (e + 7) → E := fun i ↦
  if i.val < e then p.toArray.getD i.val 0
  else if i.val = e then 1
  else if i.val = e + 1 then 0
  else p.toArray.getD (i.val - 2) 0

/-- `Zk.point` is the list of `pointFn`. -/
theorem toList_point (p : Vector E (e + 5)) : (point p).toList = List.ofFn (pointFn p) := by
  rw [point, Vector.toList_ofFn]
  rfl

/-- The data's point as a function of its coordinates. -/
def dataFn (p : Vector E (e + 5)) : Fin (e + 5) → E := fun k ↦ p.toList.getD k 0

/-- The layout's point has the data point's cell coordinates. -/
theorem pointFn_lo (p : Vector E (e + 5)) (b : Fin e) : pointFn p (lo b) = pLo (dataFn p) b := by
  simp [pointFn, lo, pLo, dataFn]

/-- The layout's point has the top cell coordinate `1`. -/
theorem pointFn_hC (p : Vector E (e + 5)) : pointFn p hC = 1 := by
  simp [pointFn, hC]

/-- The layout's point has the first lane coordinate `0`. -/
theorem pointFn_laneC_zero (p : Vector E (e + 5)) : pointFn p (laneC 0) = 0 := by
  simp [pointFn, laneC]

/-- The layout's point has the data point's lane coordinates after the first. -/
theorem pointFn_laneC_succ (p : Vector E (e + 5)) (b : Fin 5) :
    pointFn p (laneC b.succ) = pB (dataFn p) b := by
  have h1 : ¬ (e + 1 + (b.val + 1) < e) := by omega
  have h2 : ¬ (e + 1 + (b.val + 1) = e) := by omega
  have h3 : ¬ (e + 1 + (b.val + 1) = e + 1) := by omega
  simp only [pointFn, laneC, Fin.val_succ, h1, h2, h3, ↓reduceIte, pB, dataFn,
    LeanVM.Prover.getD_toList]
  congr 1
  omega

/-! ## The data's value -/

/-- A lane is its first bit and the five others. -/
theorem cons_bijective :
    Function.Bijective (fun q : Bool × (Fin 5 → Bool) ↦ (Fin.cons q.1 q.2 : Fin 6 → Bool)) := by
  refine ⟨fun ⟨a, v⟩ ⟨a', v'⟩ h ↦ ?_, fun u ↦ ⟨(u 0, Fin.tail u), Fin.cons_self_tail u⟩⟩
  simp only at h
  have h0 := congrFun h 0
  simp only [Fin.cons_zero] at h0
  have h1 : v = v' := funext fun b ↦ by simpa using congrFun h b.succ
  rw [h0, h1]

/-- A sum over the lanes by their first coordinate and the five others. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] (F : (Fin 6 → Bool) → M) :
    ∑ u, F u = ∑ a, ∑ v : Fin 5 → Bool, F (Fin.cons a v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ cons_bijective _ _ fun _ ↦ rfl).symm

/-- `eq` at a lane, by its first coordinate and the five others. -/
theorem cubeEq_cons (ρ : Fin 6 → E) (a : Bool) (v : Fin 5 → Bool) :
    cubeEq ρ (Fin.cons a v) = eqb (ρ 0) a * cubeEq (αB ρ) v := by
  unfold cubeEq
  rw [Fin.prod_univ_succ]
  simp [eqb, αB]

/-- A sum over the two Booleans. -/
theorem sum_bool {M : Type*} [AddCommMonoid M] (F : Bool → M) : ∑ a, F a = F false + F true := by
  rw [Fintype.sum_bool, add_comm]

/-- `eq(w, 1) = w`. -/
@[simp] theorem eqb_true (w : E) : eqb w true = w := rfl
/-- `eq(w, 0) = 1 - w`. -/
@[simp] theorem eqb_false (w : E) : eqb w false = 1 - w := rfl

/-- `eq(q, ·)` at the cube point `y`. -/
theorem eqEval_boolPoint_bitsToNat {m : ℕ} (q : Fin m → E) (y : Fin m → Bool) :
    eqEval (List.ofFn q) (boolPoint m (bitsToNat y)) = cubeEq q y := by
  rw [eqEval_ofFn_boolPoint]
  unfold cubeEq
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [one_add_add_bit, testBit_bitsToNat]
  rfl

/-- **The extension of `2^(r+s)` words at a point of `r` then `s` coordinates**, by the blocks of
`2^r` words. -/
theorem multilinearEval_split {r s : ℕ} (t : List K) (ht : t.length = 2 ^ (r + s))
    (p : Fin r → E) (q : Fin s → E) :
    multilinearEval (t.map ofK) (List.ofFn p ++ List.ofFn q) =
      ∑ y : Fin s → Bool,
        cubeEq q y * mleK (fun x ↦ t.getD (bitsToNat x + 2 ^ r * bitsToNat y) 0) p := by
  have hmap : ∀ k, (t.map ofK).getD k 0 = ofK (t.getD k 0) := fun k ↦ by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases t[k]? with
    | none => exact (map_zero (algebraMap K E)).symm
    | some a => rfl
  rw [multilinearEval_eq_sum (r + s) _ _ (by rw [List.length_map, ht]) (by simp), pow_add,
    Finset.sum_range_mul']
  have key : ∀ j ∈ Finset.range (2 ^ s), ∀ i ∈ Finset.range (2 ^ r),
      (t.map ofK).getD (i + 2 ^ r * j) 0 *
          eqEval (boolPoint (r + s) (i + 2 ^ r * j)) (List.ofFn p ++ List.ofFn q) =
        ofK (t.getD (i + 2 ^ r * j) 0) *
          (eqEval (List.ofFn p) (boolPoint r i) * eqEval (List.ofFn q) (boolPoint s j)) := by
    intro j _ i hi
    rw [hmap, boolPoint_add r s i j (Finset.mem_range.mp hi), eqEval_comm,
      eqEval_append _ _ _ _ (by simp [length_boolPoint])]
  rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ key j hj i hi,
    ← sum_cube_eq_range (κ := s) fun j ↦ ∑ i ∈ Finset.range (2 ^ r),
      ofK (t.getD (i + 2 ^ r * j) 0) *
        (eqEval (List.ofFn p) (boolPoint r i) * eqEval (List.ofFn q) (boolPoint s j))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← sum_cube_eq_range (κ := r) fun i ↦ ofK (t.getD (i + 2 ^ r * bitsToNat y) 0) *
      (eqEval (List.ofFn p) (boolPoint r i) * eqEval (List.ofFn q) (boolPoint s (bitsToNat y))),
    mleK, mle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqEval_boolPoint_bitsToNat, eqEval_boolPoint_bitsToNat]
  show algebraMap K E _ * _ = _
  ring

/-- The data's point is its cell coordinates, then its lane coordinates. -/
theorem toList_eq_append (p : Vector E (e + 5)) :
    p.toList = List.ofFn (pLo (dataFn p)) ++ List.ofFn (pB (dataFn p)) := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  rw [List.getElem_append]
  split_ifs with hk
  · simp only [List.getElem_ofFn, pLo, dataFn]
    rw [List.getD_eq_getElem _ _ h₁]
  · have hk' : e ≤ k := by simpa using hk
    have hk5 : k < e + 5 := by simpa using h₁
    simp only [List.getElem_ofFn, pB, dataFn, List.length_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    congr 1
    omega

/-- **The table of data and masks takes at `Zk.point p` the value of the data at `p`.** -/
theorem tableEval_table_pointFn (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2)))
    (p : Vector E (e + 5)) :
    tableEval (table δ ρ) (pointFn p) = multilinearEval (δ.toList.map ofK) p.toList := by
  have hlo : (fun b ↦ pointFn p (lo b)) = pLo (dataFn p) := funext (pointFn_lo p)
  have hB : αB (fun b ↦ pointFn p (laneC b)) = pB (dataFn p) := funext (pointFn_laneC_succ p)
  rw [eval_cells', sum_bool, pointFn_hC, hlo]
  simp only [eqb_true, eqb_false, sub_self, zero_mul, zero_add, one_mul]
  rw [sum_cons, sum_bool, toList_eq_append,
    multilinearEval_split δ.toList (by simp) (pLo (dataFn p)) (pB (dataFn p))]
  simp only [cubeEq_cons, pointFn_laneC_zero, hB, eqb_true, eqb_false, zero_mul,
    Finset.sum_const_zero, add_zero, sub_zero, one_mul, cell_table, Fin.tail_cons, Fin.cons_zero,
    and_self, ↓reduceIte, dcell, LeanVM.Prover.getD_toList]
  rfl

/-- **The table of data and masks takes at `Zk.point p` the value of the data at `p`**, in the
verifier's terms. -/
theorem multilinearEval_table_point (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2)))
    (p : Vector E (e + 5)) :
    multilinearEval ((table δ ρ).toList.map ofK) (point p).toList =
      multilinearEval (δ.toList.map ofK) p.toList := by
  rw [toList_point]
  exact (multilinearEval_toList (n := e + 7) (table δ ρ) (pointFn p)).trans
    (tableEval_table_pointFn δ ρ p)

/-- **The weight of the layout's point vanishes off the data**: `eq(Zk.point p, ·)` is zero at
every cell outside the halves `h = 1` of the lanes with `u_0 = 0`. -/
theorem eqEval_point_eq_zero (p : Vector E (e + 5)) (x : Fin e → Bool) (h : Bool)
    (u : Fin 6 → Bool) (hc : ¬ (h = true ∧ u 0 = false)) :
    eqEval (point p).toList (boolPoint (e + 7) (idx x h u)) = 0 := by
  rw [toList_point, eqEval_idx, pointFn_hC]
  cases h with
  | false => simp
  | true =>
    have hu : u 0 = true := by simpa using hc
    rw [← Fin.cons_self_tail u, cubeEq_cons, pointFn_laneC_zero, hu]
    simp

end LeanPcs.Zk

end
