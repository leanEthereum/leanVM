module

public import LeanVM.Pcs.Zk.AlgFacts
public import LeanVM.Pcs.Zk.Invisible
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Prover.Mle
import LeanVM.Prover.WhirTables
import LeanVM.Prover.Assemble
import LeanVM.ToMathlib.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The masks set the first round message

The constant coefficient of the first round polynomial of level `0` is the sum of the weight times
the table over the lanes whose first bit is `0`. It is additive in the table (`firstMessage_add`).

For a table of zero data and masks, the weight of the layout's point vanishes off the data, so the
coefficient is the batching challenge times the part of the table's value at the out-of-domain
point that the lanes with first bit `0` carry. The lanes with first bit `1` hold masks only, so
masks give the coefficient any value while the table stays zero at the out-of-domain point
(`exists_masks_firstMessage`).

* `headD_prodRound_level0`: the coefficient, as the table's values at the two points with their
  first lane coordinate set to zero.
* `tableEval_two_lanes`: the value of a table that lives on the halves `h = 0` of two lanes.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete LeanPcs.ZkAlg
open LeanVM.Prover (prodRound basisTableA stackTableA)
open Finset

/-! ## The first round message is additive -/

/-- The first round message's constant coefficient is additive in the table. -/
theorem firstMessage_add {m : Nat} (epsilon : E) (point oodPoint : List E)
    (a b : Vector K (2 ^ m)) :
    (prodRound (level0Fold epsilon point oodPoint (addWords a b) [])).headD 0 =
      (prodRound (level0Fold epsilon point oodPoint a [])).headD 0 +
        (prodRound (level0Fold epsilon point oodPoint b [])).headD 0 := by
  rw [List.headD_eq_getD, List.headD_eq_getD, List.headD_eq_getD]
  exact prodRound_getD_plus _ (arrayPlus_stackTableA a b).2.2 0

/-! ## The constant coefficient by claims -/

/-- **The constant coefficient of a round polynomial** is the sum of the products of the two
tables with their first coordinate fixed at `0`. -/
theorem headD_prodRound (W g : Array E) (hs : W.size = g.size) :
    (prodRound (W, g)).headD 0 = dot (foldPairs 0 W.toList) (foldPairs 0 g.toList) := by
  rw [List.headD_eq_getD, LeanVM.Prover.getD_prodRound,
    dot_eq_sum _ _ (by rw [length_foldPairs, length_foldPairs, Array.length_toList,
      Array.length_toList, hs]), length_foldPairs, Array.length_toList]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' : u < W.size / 2 := mem_range.mp hu
  rw [getD_foldPairs 0 _ u (by rw [Array.length_toList]; omega),
    getD_foldPairs 0 _ u (by rw [Array.length_toList, ← hs]; omega)]
  simp only [LeanVM.Prover.getD_toList, List.getD_cons_zero]
  ring

/-- **The first round's sum, by claims.** With the first lane coordinate fixed at `X`, the weight
table against the table of the words is, claim by claim, `eq` of the point's first lane coordinate
and `X` times the extension of the words at the point with that coordinate replaced by `X`. -/
theorem dot_foldPairs_weight₀ {n : ℕ} (hn : 6 ≤ n) (scales : List E) (ws : List (Fin n → E))
    (Δ : Vector K (2 ^ n)) (X : E) :
    dot (foldPairs X (weight₀ scales ws)) (foldPairs X (stack₀ Δ)) =
      dot scales (ws.map fun w ↦ (1 + (whirPt w).getD 0 0 + X) *
        multilinearEval (stack₀ Δ) (X :: (whirPt w).drop 1)) := by
  have hW : (weight₀ scales ws).length = 2 ^ ([X].length + (n - 1)) := by
    rw [weight₀, basisTable, length_tableOf]; congr 1; show n = 1 + (n - 1); omega
  have hg : (stack₀ Δ).length = 2 ^ ([X].length + (n - 1)) := by
    rw [stack₀, length_stackTable]; congr 1; show n = 1 + (n - 1); omega
  have hlen : ∀ x, ([X] ++ boolPoint (n - 1) x).length = n := fun x ↦ by
    rw [List.length_append, length_boolPoint]; show 1 + (n - 1) = n; omega
  rw [show foldPairs X (weight₀ scales ws) = foldAll (weight₀ scales ws) [X] from rfl,
    show foldPairs X (stack₀ Δ) = foldAll (stack₀ Δ) [X] from rfl,
    dot_eq_sum _ _ (by rw [length_foldAll [X] _ (n - 1) hW, length_foldAll [X] _ (n - 1) hg]),
    length_foldAll [X] _ (n - 1) hW]
  have hml : ∀ cl ∈ claimsOf ws, IsMultilinearFn n cl.1 := fun cl hcl ↦ by
    obtain ⟨w, -, hw⟩ := mem_claimsOf hcl
    rw [hw]
    simpa using isMultilinearFn_eqEval (List.ofFn w)
  have hterm : ∀ x ∈ range (2 ^ (n - 1)),
      (foldAll (weight₀ scales ws) [X]).getD x 0 * (foldAll (stack₀ Δ) [X]).getD x 0 =
        dot scales ((claimsOf ws).map fun cl ↦
          cl.1 (([X] ++ boolPoint (n - 1) x).drop laneBits ++
            ([X] ++ boolPoint (n - 1) x).take laneBits)) *
          (foldAll (stack₀ Δ) [X]).getD x 0 := fun x hx ↦ by
    rw [getD_foldAll_eq _ [X] (n - 1) x hW (mem_range.mp hx), weight₀,
      multilinearEval_basisTable (by simpa [laneBits] using hn) _ _ hml _ (hlen x)]
    rfl
  rw [sum_congr rfl hterm, sum_dot_map, claimsOf, List.map_map]
  refine congrArg (dot scales) (List.map_congr_left fun w _ ↦ ?_)
  show ∑ x ∈ range (2 ^ (n - 1)), eqEval (List.ofFn w)
      (([X] ++ boolPoint (n - 1) x).drop laneBits ++ ([X] ++ boolPoint (n - 1) x).take laneBits) *
      (foldAll (stack₀ Δ) [X]).getD x 0 = _
  have hwl : (whirPt w).length = n := length_whirPt w
  have hsplit : ∀ x ∈ range (2 ^ (n - 1)),
      eqEval (List.ofFn w) (([X] ++ boolPoint (n - 1) x).drop laneBits ++
          ([X] ++ boolPoint (n - 1) x).take laneBits) *
        (foldAll (stack₀ Δ) [X]).getD x 0 =
      eqEval ((whirPt w).take 1) [X] *
        (eqEval ((whirPt w).drop 1) (boolPoint (n - 1) x) *
          (foldAll (stack₀ Δ) [X]).getD x 0) := fun x _ ↦ by
    rw [← rot_whirPt hn w, eqEval_rotate _ _ _ (hwl.trans (hlen x).symm),
      ← List.take_append_drop 1 (whirPt w),
      eqEval_append _ _ _ _ (by rw [List.length_take, hwl]; show min 1 n = 1; omega),
      List.take_append_drop]
    ring
  have htake : (whirPt w).take 1 = [(whirPt w).getD 0 0] := by
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_length_pos (l := whirPt w) (by rw [hwl]; omega)
    rw [hal]
    rfl
  rw [sum_congr rfl hsplit, ← mul_sum,
    sum_eq_multilinearEval _ _ (n - 1) (length_foldAll [X] _ (n - 1) hg)
      (by rw [List.length_drop, hwl]), ← me_append]
  show eqEval ((whirPt w).take 1) [X] * multilinearEval (stack₀ Δ) (X :: (whirPt w).drop 1) = _
  rw [htake, eqEval_cons, eqEval_nil_left, mul_one]

variable {e : ℕ}

/-! ## A point with its first lane coordinate set to zero -/

/-- A point with its first lane coordinate set to zero keeps its other coordinates. -/
theorem linePoint_one_of_ne (w : Fin (e + 7) → E) (k : Fin (e + 7)) (hk : k.val ≠ e + 1) :
    linePoint (fun _ ↦ 0) w 1 k = w k := by
  unfold linePoint
  split_ifs with h
  · omega
  · rfl

/-- The first lane coordinate of a point with that coordinate set to zero. -/
theorem linePoint_one_laneC (w : Fin (e + 7) → E) :
    linePoint (fun _ ↦ 0) w 1 (laneC 0) = 0 := by
  unfold linePoint
  split_ifs with h
  · rfl
  · have hv : (laneC (e := e) 0).val = e + 1 := rfl
    omega

/-- A point with its first lane coordinate set to zero keeps its top cell coordinate. -/
theorem linePoint_one_hC (w : Fin (e + 7) → E) : linePoint (fun _ ↦ 0) w 1 hC = w hC :=
  linePoint_one_of_ne w hC (by show e ≠ e + 1; omega)

/-- A point with its first lane coordinate set to zero keeps its cell coordinates. -/
theorem linePoint_one_lo (w : Fin (e + 7) → E) :
    (fun b ↦ linePoint (fun _ ↦ 0) w 1 (lo b)) = fun b ↦ w (lo b) :=
  funext fun b ↦ linePoint_one_of_ne w (lo b) (by have := b.isLt; show b.val ≠ e + 1; omega)

/-- `eq` at a lane of a point with its first lane coordinate set to zero: zero on the lanes with
first bit `1`. -/
theorem cubeEq_linePoint_one (w : Fin (e + 7) → E) (a : Bool) (v : Fin 5 → Bool) :
    cubeEq (fun b ↦ linePoint (fun _ ↦ 0) w 1 (laneC b)) (Fin.cons a v) =
      eqb 0 a * cubeEq (αB fun b ↦ w (laneC b)) v := by
  have hB : αB (fun b ↦ linePoint (fun _ ↦ 0) w 1 (laneC b)) = αB fun b ↦ w (laneC b) :=
    funext fun b ↦ linePoint_one_of_ne w (laneC b.succ)
      (by show e + 1 + (b.val + 1) ≠ e + 1; omega)
  rw [cubeEq_cons, hB, linePoint_one_laneC]

/-! ## The constant coefficient by the table's values -/

/-- **The constant coefficient of the first round polynomial of level `0`**: for each of the two
points, `eq` of its first lane coordinate and `0` times the value of the table at the point with
that coordinate set to zero, the out-of-domain point's batched with `ε`. -/
theorem headD_prodRound_level0 (ε : E) (P z : Fin (e + 7) → E) (t : Vector K (2 ^ (e + 7))) :
    (prodRound (level0Fold ε (List.ofFn P) (List.ofFn z) t [])).headD 0 =
      (1 - P (laneC 0)) * tableEval t (linePoint (fun _ ↦ 0) P 1) +
        ε * ((1 - z (laneC 0)) * tableEval t (linePoint (fun _ ↦ 0) z 1)) := by
  have hn : 6 ≤ e + 7 := by omega
  have hsize : (basisTableA (e + 7) [1, ε] [.ood (List.ofFn P) 0, .ood (List.ofFn z) 0]).size =
      (stackTableA (e + 7) t.toArray).size := by
    rw [← Array.length_toList, ← Array.length_toList, toList_basisTableA_ood,
      toList_stackTableA_toArray, weight₀, basisTable, length_tableOf, stack₀, length_stackTable]
  have hline : ∀ w : Fin (e + 7) → E, multilinearEval (stack₀ t) (0 :: (whirPt w).drop 1) =
      tableEval t (linePoint (fun _ ↦ 0) w 1) := fun w ↦ by
    rw [eval_eq_multilinearEval_stack hn, whirPt_linePoint hn _ w (by norm_num : 1 ≤ 6)]
    rfl
  have hco : ∀ w : Fin (e + 7) → E, 1 + (whirPt w).getD 0 0 + 0 = 1 - w (laneC 0) := fun w ↦ by
    have h : (whirPt w).getD 0 0 = w (laneC 0) := (whirPt_getD hn w 0).trans
      (congrArg w (Fin.ext (show e + 7 - 6 + 0 = e + 1 + 0 by omega)))
    rw [h]
    linear_combination w (laneC 0) * two_eq_zero_E
  show (prodRound (basisTableA (e + 7) [1, ε] [.ood (List.ofFn P) 0, .ood (List.ofFn z) 0],
    stackTableA (e + 7) t.toArray)).headD 0 = _
  rw [headD_prodRound _ _ hsize, toList_basisTableA_ood, toList_stackTableA_toArray,
    dot_foldPairs_weight₀ hn]
  simp only [List.map_cons, List.map_nil, dot_cons, dot_nil_left, hline, hco, one_mul, add_zero]

/-! ## A table on two lanes -/

/-- **The value of a table that lives on the halves `h = 0` of two lanes**, `A` on the lane `u₀`
and `B` on the lane `u₁`. -/
theorem tableEval_two_lanes (t : Vector K (2 ^ (e + 7))) (A B : (Fin e → Bool) → K)
    {u₀ u₁ : Fin 6 → Bool} (hu : u₀ ≠ u₁)
    (hcell : ∀ x h u, cell t x h u =
      if h = false ∧ u = u₀ then A x else if h = false ∧ u = u₁ then B x else 0)
    (w : Fin (e + 7) → E) :
    tableEval t w = eqb (w hC) false *
      (cubeEq (fun b ↦ w (laneC b)) u₀ * mleK A (fun b ↦ w (lo b)) +
        cubeEq (fun b ↦ w (laneC b)) u₁ * mleK B (fun b ↦ w (lo b))) := by
  have htrue : ∀ u, (fun x ↦ cell t x true u) = fun _ ↦ 0 := fun u ↦ funext fun x ↦ by
    rw [hcell]; simp
  have h₀ : (fun x ↦ cell t x false u₀) = A := funext fun x ↦ by rw [hcell]; simp
  have h₁ : (fun x ↦ cell t x false u₁) = B := funext fun x ↦ by rw [hcell]; simp [hu.symm]
  have hrest : ∀ u, u ≠ u₀ ∧ u ≠ u₁ → (fun x ↦ cell t x false u) = fun _ ↦ 0 := fun u hu' ↦
    funext fun x ↦ by rw [hcell]; simp [hu'.1, hu'.2]
  rw [eval_cells', sum_bool]
  simp only [htrue, mleK_zero, mul_zero, Finset.sum_const_zero, add_zero]
  refine congrArg (eqb (w hC) false * ·) ?_
  refine (Finset.sum_eq_add u₀ u₁ hu (fun u _ hu' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · simp only [hrest u hu', mleK_zero, mul_zero]
  · simp only [h₀, h₁]

/-! ## The masks -/

/-- **Masks set the first round message and keep the committed value**, for data of `2^(e+5)`
words: `A` on the lane `0` gives the coefficient, `B` on the lane `1` cancels its value at the
out-of-domain point. -/
theorem exists_masks_firstCoeff (he : 2 ≤ e) (p : Vector E (e + 5)) (z : List E)
    (hz : z.length = e + 7) (hzK : ∀ x ∈ z, inK x = false) (ε : E) (hε : ε ≠ 0) (c : E) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      multilinearEval ((table (Vector.replicate _ 0) ρ).toList.map ofK) z = 0 ∧
        (prodRound (level0Fold ε (point p).toList z (table (Vector.replicate _ 0) ρ)
          [])).headD 0 = c := by
  set zf : Fin (e + 7) → E := fun k ↦ z.getD k 0 with hzf
  have hout : ∀ k, zf k ∉ Set.range (algebraMap K E) := fun k ↦
    notMem_range_of_inK_eq_false (hzK _ (by
      show z.getD k 0 ∈ z
      rw [List.getD_eq_getElem _ _ (by rw [hz]; exact k.isLt)]
      exact List.getElem_mem _))
  have hne1 : ∀ k, 1 - zf k ≠ 0 := fun k h ↦
    hout k ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h)⟩
  have hne0 : ∀ k, zf k ≠ 0 := fun k h ↦ hout k ⟨0, by rw [map_zero]; exact h.symm⟩
  have hD : cubeEq (αB fun b ↦ zf (laneC b)) (fun _ ↦ false) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ by simpa [αB] using hne1 (laneC b.succ)
  generalize hDdef : cubeEq (αB fun b ↦ zf (laneC b)) (fun _ ↦ false) = D at hD
  have hcA : (1 - zf hC) * ((1 - zf (laneC 0)) * D) ≠ 0 :=
    mul_ne_zero (hne1 _) (mul_ne_zero (hne1 _) hD)
  have hcB : (1 - zf hC) * (zf (laneC 0) * D) ≠ 0 :=
    mul_ne_zero (hne1 _) (mul_ne_zero (hne0 _) hD)
  obtain ⟨A, hA⟩ := mleK_surjective_of_two (zLo zf) (b₁ := ⟨0, by omega⟩) (b₂ := ⟨1, by omega⟩)
    (by simp) (hout _) (hout _) (c / ε / ((1 - zf hC) * ((1 - zf (laneC 0)) * D)))
  obtain ⟨B, hB⟩ := mleK_surjective_of_two (zLo zf) (b₁ := ⟨0, by omega⟩) (b₂ := ⟨1, by omega⟩)
    (by simp) (hout _) (hout _) (c / ε / ((1 - zf hC) * (zf (laneC 0) * D)))
  have hA₁ : mleK A (fun b ↦ zf (lo b)) = c / ε / ((1 - zf hC) * ((1 - zf (laneC 0)) * D)) := hA
  have hB₁ : mleK B (fun b ↦ zf (lo b)) = c / ε / ((1 - zf hC) * (zf (laneC 0) * D)) := hB
  have hA' : (1 - zf hC) * ((1 - zf (laneC 0)) * D) * mleK A (fun b ↦ zf (lo b)) = c / ε := by
    rw [hA₁]; exact mul_div_cancel₀ _ hcA
  have hB' : (1 - zf hC) * (zf (laneC 0) * D) * mleK B (fun b ↦ zf (lo b)) = c / ε := by
    rw [hB₁]; exact mul_div_cancel₀ _ hcB
  have hε' : ε * (c / ε) = c := mul_div_cancel₀ _ hε
  obtain ⟨ρ, -, hρ⟩ := exists_masks (e := e) fun x h u ↦
    if h = false ∧ u = (Fin.cons false fun _ ↦ false : Fin 6 → Bool) then A x
    else if h = false ∧ u = (Fin.cons true fun _ ↦ false : Fin 6 → Bool) then B x else 0
  have hcell : ∀ x h u, cell (table (Vector.replicate (2 ^ (e + 5)) 0) ρ) x h u =
      if h = false ∧ u = (Fin.cons false fun _ ↦ false : Fin 6 → Bool) then A x
      else if h = false ∧ u = (Fin.cons true fun _ ↦ false : Fin 6 → Bool) then B x
      else 0 := fun x h u ↦ by
    rw [cell_table]
    by_cases h1 : h = true ∧ u 0 = false
    · simp only [h1, and_self, ↓reduceIte]
      rw [dcell_replicate_zero]
      simp
    · simp only [h1, ↓reduceIte]
      exact hρ x h u h1
  have hu : (Fin.cons false fun _ ↦ false : Fin 6 → Bool) ≠ Fin.cons true fun _ ↦ false :=
    fun h ↦ by
      have := congrFun h 0
      simp at this
  have hev := tableEval_two_lanes _ A B hu hcell
  refine ⟨ρ, ?_, ?_⟩
  · rw [← ofFn_getD z hz]
    refine (multilinearEval_toList (n := e + 7) _ zf).trans ?_
    rw [hev, cubeEq_cons, cubeEq_cons, hDdef]
    simp only [eqb_true, eqb_false]
    linear_combination hA' + hB' + (c / ε) * two_eq_zero_E
  · rw [toList_point, ← ofFn_getD z hz]
    refine (headD_prodRound_level0 ε (pointFn p) zf _).trans ?_
    rw [hev, hev, linePoint_one_hC (pointFn p), pointFn_hC, linePoint_one_hC zf,
      linePoint_one_lo zf, cubeEq_linePoint_one zf, cubeEq_linePoint_one zf, hDdef]
    simp only [eqb_true, eqb_false, sub_self, sub_zero, zero_mul, mul_zero, zero_add, add_zero,
      one_mul]
    linear_combination ε * hA' + hε'

/-- **Masks set the first round message and keep the committed value.** For an out-of-domain point
`z` with no coordinate in `K` and a batching challenge `ε ≠ 0`, every `c` is the constant
coefficient of the first round polynomial of level `0` of the table of zero data and some masks
that is zero at `z`. -/
theorem exists_masks_firstMessage {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (p : Vector E n) (oodPoint : List E) (hlen : oodPoint.length = n + 2)
    (hood : ∀ x ∈ oodPoint, inK x = false) (epsilon : E) (hε : epsilon ≠ 0) (c : E) :
    ∃ masks : Vector K (2 ^ (n + 2)),
      evalWords (Zk.table (Vector.replicate _ 0) masks) oodPoint = 0 ∧
      (prodRound (level0Fold epsilon (Zk.point p).toList oodPoint
        (Zk.table (Vector.replicate _ 0) masks) [])).headD 0 = c := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
    have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
  exact exists_masks_firstCoeff (by have := hvalid.2; simp only [Zk.minVariables] at this; omega)
    p oodPoint hlen hood epsilon hε c

end LeanPcs.Zk

end
