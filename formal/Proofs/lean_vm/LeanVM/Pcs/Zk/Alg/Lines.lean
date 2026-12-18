module

public import LeanVM.Pcs.Zk.Alg.View
public import LeanVM.Protocol.Whir.Complete.Opening
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Prover.Mle
import LeanVM.Prover.Ntt
import LeanVM.Prover.WhirTables
import LeanVM.Prover.Assemble
import LeanVM.ToMathlib.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The view vanishes when the table vanishes on the lines of the claims

The weight of an opening is a combination of the equality kernels of its claims' points. Round `i`
of level `0` reads the table, at the cell coordinates of each point `w`, on a line of lane
coordinates: the first `i` are the fold challenges so far, the next is free, the others are those
of `w`. Consecutive lines meet, the last one ends at the fold challenges, where the folded table
decides, and the extension of a table is affine on a line.

So if the table is zero at the points `linePoint α w j`, `j < 6`, of every claim, the folded table
is zero, and no fold challenge is the matching lane coordinate of a claim's point, then the round
polynomials and the claims' values are zero (`vanish_of_lines`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Prover (prodRound foldPairsA basisTableA stackTableA stackWordFast ClaimDesc)
open Finset

/-! ## Tables -/

/-- The words as a column of the stack. -/
def col {n : ℕ} (t : Vector K (2 ^ n)) : Column n := ⟨CompPoly.CMlPolynomialEval.mk n t⟩

/-- **The multilinear extension of the words at a point**, `Σ_i eq(p, i) t_i`. -/
def tableEval {n : ℕ} (t : Vector K (2 ^ n)) (p : Fin n → E) : E :=
  ∑ x : Fin (2 ^ n), eqEval (List.ofFn p) (boolPoint n x) * ofK t[x.val]

/-- The words in the order of the opening, the lane coordinates first. -/
def stack₀ {n : ℕ} (t : Vector K (2 ^ n)) : List E := stackTable n (col t)

/-- The claims of the points `ws`: the equality kernel of each. -/
def claimsOf {n : ℕ} (ws : List (Fin n → E)) : List StackClaim :=
  ws.map fun w ↦ ((fun x ↦ eqEval (List.ofFn w) x), (0 : E))

/-- The weight table of the claims at the points `ws`, batched with `scales`, in the order of the
opening. -/
def weight₀ {n : ℕ} (scales : List E) (ws : List (Fin n → E)) : List E :=
  basisTable n scales (claimsOf ws)


/-- The extension at `r ++ s` is the fold at `r`'s extension at `s`. -/
theorem me_append (t r s : List E) :
    multilinearEval t (r ++ s) = multilinearEval (foldAll t r) s := by
  rw [multilinearEval_eq_foldAll, multilinearEval_eq_foldAll, foldAll_append]

/-- Entry `x` of the fold at `r` is the extension at `r ++ x`. -/
theorem getD_foldAll_eq (t r : List E) (m x : ℕ) (ht : t.length = 2 ^ (r.length + m)) (hx : x < 2 ^
    m) :
    (foldAll t r).getD x 0 = multilinearEval t (r ++ boolPoint m x) := by
  rw [me_append, multilinearEval_boolPoint (length_foldAll r t m ht) hx]

/-- A sum against the equality kernel is the extension. -/
theorem sum_eq_multilinearEval (u s : List E) (m : ℕ) (hu : u.length = 2 ^ m) (hs : s.length = m) :
    ∑ x ∈ range (2 ^ m), eqEval s (boolPoint m x) * u.getD x 0 = multilinearEval u s := by
  rw [multilinearEval_eq_sum m u s hu hs]
  exact sum_congr rfl fun x _ ↦ by rw [eqEval_comm]; ring

/-- A fold at `X` is affine in `X`. -/
theorem foldPairs_line (X : E) : ∀ t : List E,
    foldPairs X t = axpy X (foldPairs 0 t) (axpy 1 (foldPairs 0 t) (foldPairs 1 t))
  | a :: b :: t => by
    have ih := foldPairs_line X t
    simp only [axpy] at ih ⊢
    simp only [foldPairs, List.zipWith_cons_cons]
    rw [← ih]
    congr 1
    linear_combination (-(a * X)) * two_eq_zero_E
  | [] => by simp [foldPairs, axpy]
  | [_] => by simp [foldPairs, axpy]

/-- **The extension is affine in its first coordinate.** -/
theorem me_cons_line (t s : List E) (X : E) :
    multilinearEval t (X :: s) =
      multilinearEval t (0 :: s) + X * (multilinearEval t (0 :: s) + multilinearEval t (1 :: s)) :=
          by
  have h01 : (foldPairs 0 t).length = (foldPairs 1 t).length := by rw [length_foldPairs,
      length_foldPairs]
  rw [multilinearEval_cons, foldPairs_line X t, multilinearEval_axpy _ _ _ _
      (by rw [length_axpy _ _ _ h01]),
    multilinearEval_axpy _ _ _ _ h01, ← multilinearEval_cons, ← multilinearEval_cons, one_mul]

/-- An affine function zero at two distinct points is zero. -/
theorem me_cons_eq_zero (t s : List E) {x₁ x₂ : E} (hx : x₁ ≠ x₂)
    (h₁ : multilinearEval t (x₁ :: s) = 0) (h₂ : multilinearEval t (x₂ :: s) = 0) (X : E) :
    multilinearEval t (X :: s) = 0 := by
  rw [me_cons_line] at h₁ h₂ ⊢
  set A := multilinearEval t (0 :: s)
  set C := A + multilinearEval t (1 :: s)
  have hC : C = 0 := by
    have : (x₁ - x₂) * C = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hx)
  have hA : A = 0 := by rw [hC, mul_zero, add_zero] at h₁; exact h₁
  rw [hA, hC]; ring

/-! ## The round's scalars from its polynomial -/

/-- An element of `E` off `0` and `1`. -/
theorem exists_ne_zero_one : ∃ t : E, t ≠ 0 ∧ t ≠ 1 := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset E) ⊆ {0, 1} := fun t _ ↦ by
    by_cases h0 : t = 0
    · simp [h0]
    · simp [h t h0]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, card_E] at this
  have h2 : ({0, 1} : Finset E).card ≤ 2 := Finset.card_le_two
  omega

/-- **A round polynomial that vanishes everywhere has zero scalars.** -/
theorem roundC_eq_zero_of_dot (W g : List E) (hl : W.length = g.length) (he : Even W.length)
    (h : ∀ X : E, dot (foldPairs X W) (foldPairs X g) = 0) : roundC0 W g = 0 ∧ roundC2 W g = 0 := by
  have hX : ∀ X : E, roundC0 W g + (dot W g + roundC2 W g) * X + roundC2 W g * X ^ 2 = 0 := fun X ↦
      by
    have := polyEval_roundQuad X W g hl he
    rw [h X, roundQuad, polyEval_three, sumE_eq, List.sum_singleton] at this
    exact this
  have h0 := hX 0
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  have h1 := hX 1
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_one
  have ht := hX t
  have hc2 : roundC2 W g * (t * (1 + t)) = 0 := by
    linear_combination ht - t * h1 + (t - 1) * h0 + (t * roundC2 W g) * two_eq_zero_E
  have h1t : (1 + t) ≠ 0 := fun h' ↦ ht1 (by linear_combination h' - two_eq_zero_E)
  refine ⟨h0, ?_⟩
  rcases mul_eq_zero.mp hc2 with h' | h'
  · exact h'
  · exact absurd h' (mul_ne_zero ht0 h1t)

/-! ## Claim points in WHIR's order -/

/-- A table point in WHIR's variable order: the six lane coordinates, then the in-lane ones. -/
def whirPt {n : ℕ} (w : Fin n → E) : List E := (List.ofFn w).drop (n - 6) ++ (List.ofFn w).take (n
    - 6)

@[simp] theorem length_whirPt {n : ℕ} (w : Fin n → E) : (whirPt w).length = n := by
  simp [whirPt]

/-- Rotating back. -/
theorem rot_whirPt {n : ℕ} (hn : 6 ≤ n) (w : Fin n → E) :
    (whirPt w).drop laneBits ++ (whirPt w).take laneBits = List.ofFn w := by
  have hl : ((List.ofFn w).drop (n - 6)).length = laneBits := by
    simp only [List.length_drop, List.length_ofFn, laneBits]; omega
  rw [whirPt, List.drop_left' hl, List.take_left' hl, List.take_append_drop]

/-- **Lane line point `j`** of a claim point `w`, in WHIR's order: `α_{<j}`, then `w`'s coordinates from `j`. -/
def linePt {n : ℕ} (α : Fin 6 → E) (w : Fin n → E) (j : ℕ) : List E :=
  (List.ofFn α).take j ++ (whirPt w).drop j

/-! ## The stack table's extension -/

/-- The column of the words holds the words. -/
theorem col_getD_lt {n : ℕ} (t : Vector K (2 ^ n)) (i : ℕ) (hi : i < 2 ^ n) :
    (col t).values.getD i 0 = t[i] := by
  simp [col, CompPoly.CMlPolynomialEval.mk, Vector.getD, hi]

/-- **The table's polynomial is the stack table's extension** at the point in WHIR's order. -/
theorem eval_eq_multilinearEval_stack {n : ℕ} (hn : 6 ≤ n) (t : Vector K (2 ^ n)) (q : Fin n → E) :
    tableEval t q = multilinearEval (stack₀ t) (whirPt q) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = laneBits + d := ⟨n - 6, by simp [laneBits]; omega⟩
  have hd : laneBits + d - laneBits = d := by omega
  rw [stack₀, multilinearEval_eq_sum (laneBits + d) _ _ (length_stackTable _ _) (length_whirPt q)]
  have hrot := sum_rotIndex laneBits d
    (fun x ↦ ofK ((col t).values.getD x 0) * eqEval (boolPoint (d + laneBits) x) (List.ofFn q))
  rw [Nat.add_comm d laneBits] at hrot
  have hsum : ∑ i ∈ range (2 ^ (laneBits + d)), (stackTable (laneBits + d) (col t)).getD i 0 *
      eqEval (boolPoint (laneBits + d) i) (whirPt q) =
      ∑ i ∈ range (2 ^ (laneBits + d)), ofK ((col t).values.getD (rotIndex laneBits d i) 0) *
        eqEval (boolPoint (laneBits + d) (rotIndex laneBits d i)) (List.ofFn q) := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 2 ^ (laneBits + d) := mem_range.mp hi
    have hb := boolPoint_rotIndex laneBits d i hi'
    rw [Nat.add_comm d laneBits] at hb
    simp only [stackTable, hd]
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range, hb,
      ← rot_whirPt hn q, eqEval_rotate _ _ _ (by rw [length_boolPoint, length_whirPt])]
  rw [hsum, hrot, Finset.sum_range]
  unfold tableEval
  refine sum_congr rfl fun x _ ↦ ?_
  rw [col_getD_lt t x.val x.isLt, eqEval_comm]
  ring

/-! ## The lane rounds -/

/-- The batched basis summed against a table: the claims' sums, batched. -/
theorem sum_dot_map (S : Finset ℕ) (f : ℕ → List E) (v : ℕ → E) :
    ∀ (scales : List E) (claims : List StackClaim),
      ∑ x ∈ S, dot scales (claims.map fun cl ↦ cl.1 (f x)) * v x =
        dot scales (claims.map fun cl ↦ ∑ x ∈ S, cl.1 (f x) * v x)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: scales, cl :: claims => by
    simp only [List.map_cons, dot_cons]
    rw [← sum_dot_map S f v scales claims, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring

theorem dot_map_eq_zero (g : StackClaim → E) :
    ∀ (scales : List E) (claims : List StackClaim), (∀ cl ∈ claims, g cl = 0) →
      dot scales (claims.map g) = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: scales, cl :: claims, h => by
    simp only [List.map_cons, dot_cons]
    rw [h cl (by simp), dot_map_eq_zero g scales claims fun cl' hcl' ↦ h cl' (by simp [hcl'])]
    ring

/-- The claims of points are the equality kernels of the points. -/
theorem mem_claimsOf {n : ℕ} {ws : List (Fin n → E)} {cl : StackClaim} (h : cl ∈ claimsOf ws) :
    ∃ w ∈ ws, cl.1 = eqEval (List.ofFn w) := by
  simp only [claimsOf, List.mem_map] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw, rfl⟩

/-- **Round `i`'s polynomial vanishes** when every claim point's lines vanish (list form). -/
theorem round_dot_eq_zero {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → E) (scales : List E) (ws : List (Fin n
    → E))
    (Δ : Vector K (2 ^ n))
    (i : ℕ) (hi : i < 6)
    (hR : ∀ w, w ∈ ws → ∀ j ≤ 6, multilinearEval (stack₀ Δ) (linePt α w j) = 0)
    (hα : ∀ w, w ∈ ws → ∀ b : Fin 6, α b ≠ (whirPt w).getD b 0) (X : E) :
    dot (foldPairs X (foldAll (weight₀ scales ws) ((List.ofFn α).take i)))
      (foldPairs X (foldAll (stack₀ Δ) ((List.ofFn α).take i))) = 0 := by
  set a := (List.ofFn α).take i with ha
  have hal : a.length = i := by simp [ha]; omega
  set r := a ++ [X] with hr
  have hrl : r.length = i + 1 := by simp [hr, hal]
  rw [← foldAll_concat, ← foldAll_concat, ← hr]
  set M := n - (i + 1)
  have hW : (weight₀ scales ws).length = 2 ^ (r.length + M) := by
    rw [weight₀, basisTable, length_tableOf, hrl]; congr 1; omega
  have hg : (stack₀ Δ).length = 2 ^ (r.length + M) := by
    rw [stack₀, length_stackTable, hrl]; congr 1; omega
  rw [dot_eq_sum _ _ (by rw [length_foldAll r _ M hW, length_foldAll r _ M hg]),
    length_foldAll r _ M hW]
  have hml : ∀ cl ∈ claimsOf ws, IsMultilinearFn n cl.1 := fun cl hcl ↦ by
    obtain ⟨w, -, hw⟩ := mem_claimsOf hcl
    rw [hw]
    simpa using isMultilinearFn_eqEval (List.ofFn w)
  have hterm : ∀ x ∈ range (2 ^ M),
      (foldAll (weight₀ scales ws) r).getD x 0 * (foldAll (stack₀ Δ) r).getD x 0 =
        dot (scales) ((claimsOf ws).map fun cl ↦
          cl.1 ((r ++ boolPoint M x).drop laneBits ++ (r ++ boolPoint M x).take laneBits)) *
          (foldAll (stack₀ Δ) r).getD x 0 := fun x hx ↦ by
    rw [getD_foldAll_eq _ r M x hW (mem_range.mp hx), weight₀,
      multilinearEval_basisTable (by simpa [laneBits] using hn) _ _ hml _
        (by simp [hrl, length_boolPoint]; omega)]
    rfl
  rw [sum_congr rfl hterm, sum_dot_map]
  refine dot_map_eq_zero _ _ _ fun cl hcl ↦ ?_
  obtain ⟨w, hw, hcl1⟩ := mem_claimsOf hcl
  simp only [hcl1]
  have hwl : (whirPt w).length = n := length_whirPt w
  -- the claim's kernel splits at the folded coordinates
  have hsplit : ∀ x ∈ range (2 ^ M),
      eqEval (List.ofFn w) ((r ++ boolPoint M x).drop laneBits ++ (r ++ boolPoint M x).take
          laneBits) *
        (foldAll (stack₀ Δ) r).getD x 0 =
      eqEval ((whirPt w).take (i + 1)) r *
        (eqEval ((whirPt w).drop (i + 1)) (boolPoint M x) * (foldAll (stack₀ Δ) r).getD x 0) := fun
            x _ ↦ by
    rw [← rot_whirPt hn w, eqEval_rotate _ _ _ (by simp [hrl, length_boolPoint]; omega),
      ← List.take_append_drop (i + 1) (whirPt w),
      eqEval_append _ _ _ _ (by simp [hrl]; omega), List.take_append_drop]
    ring
  rw [sum_congr rfl hsplit, ← mul_sum,
    sum_eq_multilinearEval _ _ M (length_foldAll r _ M hg) (by simp; omega), ← me_append]
  -- the extension on the lane line vanishes
  have hline : multilinearEval (stack₀ Δ) (r ++ (whirPt w).drop (i + 1)) = 0 := by
    rw [hr, List.append_assoc, List.singleton_append, me_append]
    have hi6 : i < (whirPt w).length := by omega
    refine me_cons_eq_zero _ _ (x₁ := (whirPt w)[i]) (x₂ := α ⟨i, hi⟩) ?_ ?_ ?_ X
    · intro h
      refine hα w hw ⟨i, hi⟩ ?_
      show α ⟨i, hi⟩ = (whirPt w).getD i 0
      rw [List.getD_eq_getElem _ _ hi6, h]
    · rw [← me_append, List.cons_getElem_drop_succ]
      exact hR w hw i hi.le
    · rw [← me_append]
      have := hR w hw (i + 1) hi
      rw [linePt, List.take_add_one, List.getElem?_ofFn] at this
      simpa [ha, List.append_assoc, hi] using this
  rw [hline, mul_zero]

/-! ## The prover's arrays -/

/-- The folded array is the folded list. -/
theorem toList_foldedTable (αs : List E) : ∀ table : Array E,
    (foldedTable αs table).toList = foldAll table.toList αs := by
  induction αs with
  | nil => intro table; rfl
  | cons a αs ih =>
    intro table
    rw [foldedTable, List.foldl_cons, ← foldedTable, ih, LeanVM.Prover.toList_foldPairsA, foldAll_cons]

/-- The prover's table of the words is the stack table of their column. -/
theorem toList_stackTableA_toArray {n : ℕ} (t : Vector K (2 ^ n)) :
    (stackTableA n t.toArray).toList = stack₀ t :=
  LeanVM.Prover.Enc.toList_stackTableA (col t)

/-- The prover's weight table of two claims is the weight table of their points. -/
theorem toList_basisTableA_ood {n : ℕ} (scales : List E) (P z : Fin n → E) :
    (basisTableA n scales [.ood (List.ofFn P) 0, .ood (List.ofFn z) 0]).toList =
      weight₀ scales [P, z] := by
  rw [LeanVM.Prover.Enc.toList_basisTableA]
  rfl

/-- **A round polynomial that vanishes everywhere is zero.** -/
theorem prodRound_eq_zero (W g : Array E) (hs : W.size = g.size)
    (h : ∀ X : E, dot (foldPairs X W.toList) (foldPairs X g.toList) = 0) :
    prodRound (W, g) = [0, 0, 0] := by
  have hpoly : ∀ X : E, polyEval (prodRound (W, g)) X = 0 := fun X ↦ by
    rw [← h X, LeanVM.Prover.polyEval_prodRound,
      dot_eq_sum _ _ (by rw [length_foldPairs, length_foldPairs, Array.length_toList,
        Array.length_toList, hs]), length_foldPairs, Array.length_toList]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu' : u < W.size / 2 := mem_range.mp hu
    rw [getD_foldPairs X _ u (by rw [Array.length_toList]; omega),
      getD_foldPairs X _ u (by rw [Array.length_toList, ← hs]; omega)]
    simp only [LeanVM.Prover.getD_toList]
    ring
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (LeanVM.Prover.length_prodRound (W, g))
  rw [habc] at hpoly ⊢
  have h0 := hpoly 0
  have h1 := hpoly 1
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_one
  have ht := hpoly t
  rw [polyEval_three] at h0 h1 ht
  have ha : a = 0 := by simpa using h0
  subst ha
  have hc2 : c * (t * (1 + t)) = 0 := by
    linear_combination ht - t * h1 + (t * c) * two_eq_zero_E
  have h1t : (1 + t) ≠ 0 := fun h' ↦ ht1 (by linear_combination h' - two_eq_zero_E)
  have hc : c = 0 := (mul_eq_zero.mp hc2).resolve_right (mul_ne_zero ht0 h1t)
  subst hc
  have hb : b = 0 := by simpa using h1
  rw [hb]

/-! ## The line points as points of the table -/

/-- **Line point `j`** of the point `w`: its lane coordinates below `j` replaced by the fold
challenges, every other coordinate that of `w`. -/
def linePoint {n : ℕ} (α : Fin 6 → E) (w : Fin n → E) (j : ℕ) : Fin n → E := fun k ↦
  if h : n - 6 ≤ k.val ∧ k.val - (n - 6) < j then α ⟨k.val - (n - 6), by have := k.isLt; omega⟩
  else w k

/-- The lane coordinates of a point come first in the order of the opening. -/
theorem whirPt_getD {n : ℕ} (hn : 6 ≤ n) (w : Fin n → E) (b : Fin 6) :
    (whirPt w).getD b 0 = w ⟨n - 6 + b, by omega⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [whirPt, List.getElem_append, List.length_drop, List.length_ofFn, List.getElem_drop,
    List.getElem_ofFn]
  split_ifs with h
  · rfl
  · omega

/-- A line point in the order of the opening. -/
theorem whirPt_linePoint {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → E) (w : Fin n → E) {j : ℕ}
    (hj : j ≤ 6) : whirPt (linePoint α w j) = linePt α w j := by
  apply List.ext_getElem
  · simp [linePt]; omega
  · intro e h₁ h₂
    simp only [whirPt, linePt, List.getElem_append, List.length_drop, List.length_take,
      List.length_ofFn, List.getElem_drop, List.getElem_take, List.getElem_ofFn, linePoint]
    have hl := h₁
    simp only [length_whirPt] at hl
    split_ifs <;> first
      | omega
      | exact congrArg α (Fin.ext (by first | omega | (dsimp only; omega)))
      | exact congrArg w (Fin.ext (by first | omega | (dsimp only; omega)))

/-- The line point `0` of a point is the point. -/
theorem linePoint_zero {n : ℕ} (α : Fin 6 → E) (w : Fin n → E) : linePoint α w 0 = w := by
  funext k
  unfold linePoint
  split_ifs with h
  · omega
  · rfl

/-- The extension of the words is that of their list. -/
theorem multilinearEval_toList {n : ℕ} (t : Vector K (2 ^ n)) (w : Fin n → E) :
    multilinearEval (t.toList.map ofK) (List.ofFn w) = tableEval t w := by
  rw [multilinearEval_eq_sum n _ _ (by simp) (by simp), Finset.sum_range]
  unfold tableEval
  refine sum_congr rfl fun x _ ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, eqEval_comm, mul_comm]
  simp

/-! ## The view -/

/-- **The view vanishes when the table vanishes on the lines of the claims.** If the words are
zero at the line points `0` to `5` of the claim's point `P` and of the out-of-domain point `z`, the
folded table is zero, no fold challenge is the matching lane coordinate of `P` or `z`, and the
rows at the positions `Q` are zero, then the view of level `0` vanishes. -/
theorem viewVanishes_of_lines {n R : ℕ} (hn : 6 ≤ n) (α : Fin 6 → E) (P z : Fin n → E)
    (Q : List ℕ) (Δ : Vector K (2 ^ n))
    (hR : ∀ w ∈ [P, z], ∀ j < 6, tableEval Δ (linePoint α w j) = 0)
    (hf : ∀ x < 2 ^ (n - 6), (foldAll (stack₀ Δ) (List.ofFn α)).getD x 0 = 0)
    (hα : ∀ w ∈ [P, z], ∀ b : Fin 6, α b ≠ w ⟨n - 6 + b, by omega⟩)
    (hrows : ∀ q ∈ Q, stackWordFast n R Δ.toArray q = List.replicate 64 0) :
    ViewVanishes n R (List.ofFn P) (List.ofFn z) (List.ofFn α) Q Δ := by
  have hαl : (List.ofFn α).length = 6 := by simp
  have hg : (stack₀ Δ).length = 2 ^ ((List.ofFn α).length + (n - 6)) := by
    rw [stack₀, length_stackTable, hαl]; congr 1; omega
  have hfl : (foldAll (stack₀ Δ) (List.ofFn α)).length = 2 ^ (n - 6) := length_foldAll _ _ _ hg
  -- the table is zero at every line point, in the order of the opening
  have hR' : ∀ w ∈ [P, z], ∀ j ≤ 6, multilinearEval (stack₀ Δ) (linePt α w j) = 0 := by
    intro w hw j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · rw [← whirPt_linePoint hn α w hj.le, ← eval_eq_multilinearEval_stack hn]
      exact hR w hw j hj
    · rw [linePt, List.take_of_length_le hαl.le, me_append,
        multilinearEval_eq_sum (n - 6) _ _ hfl (by simp)]
      exact sum_eq_zero fun x hx ↦ by rw [hf x (mem_range.mp hx), zero_mul]
  have hα' : ∀ w ∈ [P, z], ∀ b : Fin 6, α b ≠ (whirPt w).getD b 0 := fun w hw b ↦ by
    rw [whirPt_getD hn]; exact hα w hw b
  have h0 : ∀ w ∈ [P, z], multilinearEval (Δ.toList.map ofK) (List.ofFn w) = 0 := fun w hw ↦ by
    rw [multilinearEval_toList, ← linePoint_zero α w]
    exact hR w hw 0 (by norm_num)
  refine ⟨h0 P (by simp), h0 z (by simp), fun ε i hi ↦ ?_, ?_, hrows⟩
  · rw [hαl] at hi
    have hil : ((List.ofFn α).take i).length = i := by simp; omega
    have hW : (weight₀ [1, ε] [P, z]).length = 2 ^ (((List.ofFn α).take i).length + (n - i)) := by
      rw [weight₀, basisTable, length_tableOf, hil]; congr 1; omega
    have hg' : (stack₀ Δ).length = 2 ^ (((List.ofFn α).take i).length + (n - i)) := by
      rw [stack₀, length_stackTable, hil]; congr 1; omega
    refine prodRound_eq_zero _ _ ?_ fun X ↦ ?_
    · rw [← Array.length_toList, ← Array.length_toList, toList_foldedTable, toList_foldedTable,
        toList_basisTableA_ood, toList_stackTableA_toArray, length_foldAll _ _ _ hW,
        length_foldAll _ _ _ hg']
    · rw [toList_foldedTable, toList_foldedTable, toList_basisTableA_ood,
        toList_stackTableA_toArray]
      exact round_dot_eq_zero hn α [1, ε] [P, z] Δ i hi hR' hα' X
  · apply Array.ext'
    rw [toList_foldedTable, toList_stackTableA_toArray, hαl, Array.toList_replicate]
    refine List.ext_getElem (by rw [hfl, List.length_replicate]) fun x h₁ _ ↦ ?_
    have := hf x (by rwa [hfl] at h₁)
    rw [List.getD_eq_getElem _ _ h₁] at this
    rw [this, List.getElem_replicate]

end LeanPcs.Zk

end
