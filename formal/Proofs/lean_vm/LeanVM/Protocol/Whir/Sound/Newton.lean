/-
  LeanVM.Protocol.Whir.Sound.Newton

  Newton interpolation.
-/

module

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Newton interpolation

`nForm pts`: the nodes and Newton coefficients of the points `pts`, each coefficient added as
`a = (y − P(x)) / ∏(x − xᵢ)` (`O(k²)` for `k` points). The polynomial `nP` of the nodes and the
coefficients interpolates the points (`nForm_eval`), of degree below their number
(`natDegree_nP`), and `nEval` evaluates it (`nEval_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound.Newton

open Polynomial Finset

@[expose] public section

variable {F : Type*} [Field F]

/-- The Newton form: `Σ_k a_k ∏_{i<k} (X − x_i)`. -/
noncomputable def nP (xs as : List F) : F[X] :=
  ∑ k ∈ range as.length, C (as.getD k 0) * ((xs.take k).map fun x ↦ X - C x).prod

/-- The Newton form evaluated, nested. -/
def nEval : List F → List F → F → F
  | x :: xs, a :: as, z => a + (z - x) * nEval xs as z
  | [], a :: _, _ => a
  | _, [], _ => 0

/-- `∏ (z − x_i)`. -/
def nodal (xs : List F) (z : F) : F := (xs.map fun x ↦ z - x).prod

/-- One point added. -/
def nStep (st : List F × List F) (p : F × F) : List F × List F :=
  (st.1 ++ [p.1], st.2 ++ [(p.2 - nEval st.1 st.2 p.1) * (nodal st.1 p.1)⁻¹])

/-- **The Newton coefficients** of the points, with their nodes. -/
def nForm (pts : List (F × F)) : List F × List F := pts.foldl nStep ([], [])

theorem nEval_eq : ∀ (xs as : List F) (z : F), xs.length + 1 ≥ as.length →
    (nP xs as).eval z = nEval xs as z
  | x :: xs, a :: as, z, h => by
    rw [nEval, ← nEval_eq xs as z (by simp at h; omega), nP, nP, List.length_cons,
      sum_range_succ', eval_add, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.prod_cons,
      List.getD_cons_zero, List.take_zero, List.map_nil, List.prod_nil, mul_one, eval_mul, eval_C,
      eval_sub, eval_X]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  | [], [a], z, _ => by simp [nP, nEval]
  | [], _ :: _ :: _, z, h => by simp at h
  | [], [], z, _ => by simp [nP, nEval]
  | _ :: _, [], z, _ => by simp [nP, nEval]

theorem nP_append {xs as : List F} (h : xs.length = as.length) (x a : F) :
    nP (xs ++ [x]) (as ++ [a]) = nP xs as + C a * (xs.map fun x ↦ X - C x).prod := by
  rw [nP, List.length_append, List.length_singleton, sum_range_succ, nP]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k < as.length := mem_range.mp hk
    rw [List.take_append_of_le_length (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk']
  · rw [← h, List.take_append_of_le_length le_rfl, List.take_length, h]
    simp [List.getD_eq_getElem?_getD]

theorem natDegree_prod_take (xs : List F) (k : ℕ) :
    (((xs.take k).map fun x ↦ X - C x).prod).natDegree ≤ k := by
  refine (natDegree_list_prod_le _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ 1 fun n hn ↦ ?_).trans ?_
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
    simp
  · simp only [List.length_map, List.length_take, smul_eq_mul, mul_one]
    omega

theorem natDegree_nP (xs as : List F) : (nP xs as).natDegree ≤ as.length - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_take xs k).trans (by omega))

/-- The state after the points: as many nodes as coefficients, the nodes the points'. -/
theorem nForm_fst (pts : List (F × F)) : (nForm pts).1 = pts.map (·.1) ∧
    (nForm pts).2.length = pts.length := by
  unfold nForm
  induction pts using List.reverseRecOn with
  | nil => simp
  | append_singleton pts p ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [nStep, List.map_append, List.map_cons, List.map_nil, List.length_append,
      List.length_singleton, ih.1, ih.2, and_self]

/-- **The Newton form interpolates the points**, when their nodes are distinct. -/
theorem nForm_eval (pts : List (F × F)) (hd : (pts.map (·.1)).Nodup) :
    ∀ p ∈ pts, (nP (nForm pts).1 (nForm pts).2).eval p.1 = p.2 := by
  induction pts using List.reverseRecOn with
  | nil => simp
  | append_singleton pts q ih =>
    have hd' : (pts.map (·.1)).Nodup := by
      rw [List.map_append] at hd; exact hd.sublist (List.sublist_append_left _ _)
    have hq : q.1 ∉ pts.map (·.1) := by
      rw [List.map_append, List.nodup_append] at hd
      intro hm
      exact hd.2.2 _ hm _ (List.mem_singleton_self _) rfl
    have hs := nForm_fst pts
    have hlen : (nForm pts).1.length = (nForm pts).2.length := by
      rw [hs.1, hs.2, List.length_map]
    unfold nForm at ih hs hlen ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [nStep]
    rw [nP_append hlen]
    have hnod : nodal (List.foldl nStep ([], []) pts).1 q.1 ≠ 0 := by
      rw [nodal]
      intro h0
      obtain ⟨z, hz, h0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      rw [sub_eq_zero] at h0
      subst h0
      exact hq (hs.1 ▸ hz)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [eval_add, ih hd' p hp, eval_mul, eval_list_prod]
      have : (((List.foldl nStep ([], []) pts).1.map fun x ↦ X - C x).map (eval p.1)).prod = 0 := by
        rw [List.prod_eq_zero_iff]
        refine List.mem_map.mpr ⟨X - C p.1, List.mem_map.mpr ⟨p.1, ?_, rfl⟩, by simp⟩
        rw [hs.1]
        exact List.mem_map_of_mem hp
      rw [this, mul_zero, add_zero]
    · rw [List.mem_singleton] at hp
      subst hp
      rw [eval_add, nEval_eq _ _ _ (by omega), eval_mul, eval_C, eval_list_prod, List.map_map]
      have hn : ((List.foldl nStep ([], []) pts).1.map (eval p.1 ∘ fun x ↦ X - C x)).prod =
          nodal (List.foldl nStep ([], []) pts).1 p.1 := by
        simp [nodal, Function.comp_def]
      rw [hn, mul_assoc, inv_mul_cancel₀ hnod, mul_one]
      ring

end

end LeanVM.Protocol.Whir.Sound.Newton
