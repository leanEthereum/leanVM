module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.Whir.Complete.Tables

/-!
# The zero-knowledge layout takes the value of the data

The multilinear extension of the table of data and masks, at the point of the layout, is that of
the data at the point it was built from, whatever the masks.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete

/-- The point of the layout is the point with `1, 0` after its first `m` coordinates. -/
theorem point_toList {m : ℕ} (p : Vector E (m + 5)) :
    (Zk.point p).toList = p.toList.take m ++ [1, 0] ++ p.toList.drop m := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
    List.length_nil, Vector.length_toList] at h2
  simp only [Zk.point, Vector.toList_ofFn, List.getElem_ofFn, List.getElem_append,
    List.length_append, List.length_take, List.length_cons, List.length_nil,
    Vector.length_toList, List.getElem_take, List.getElem_drop]
  by_cases h3 : i < m
  · simp [h3, show i < m + 2 by omega, show i < m + 5 by omega]
  · by_cases h4 : i = m
    · subst h4; simp
    · by_cases h5 : i = m + 1
      · subst h5; simp
      · simp [h3, h4, h5]
        rw [Vector.getElem?_eq_getElem (show i - 2 < m + 5 by omega)]
        simp only [Option.getD_some]
        have hc : ¬ i < m + 2 := by omega
        simp only [hc, dite_false]
        congr 1
        omega

/-- The word `i` of a table of `K` lifted to `E`. -/
theorem getD_map_ofK {N : ℕ} (v : Vector K N) (i : ℕ) (hi : i < N) :
    (v.toList.map ofK).getD i 0 = ofK v[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Block `4k + 1` of the table is block `k` of the data. -/
theorem table_block {m : ℕ} (data : Vector K (2 ^ (m + 5))) (masks : Vector K (2 ^ (m + 5 + 2)))
    (k j : ℕ) (hk : k < 32) (hj : j < 2 ^ m) :
    ((Zk.table data masks).toList.map ofK).getD (j + 2 ^ m * (4 * k + 1)) 0 =
      (data.toList.map ofK).getD (j + 2 ^ m * k) 0 := by
  have hlt : j + 2 ^ m * (4 * k + 1) < 2 ^ (m + 5 + 2) := by
    rw [show m + 5 + 2 = m + 7 by ring, pow_add]
    have : 2 ^ m * (4 * k + 1) + 2 ^ m ≤ 2 ^ m * 128 := by nlinarith
    norm_num; nlinarith
  have hlt' : j + 2 ^ m * k < 2 ^ (m + 5) := by
    rw [pow_add]; nlinarith
  rw [getD_map_ofK _ _ hlt, getD_map_ofK _ _ hlt']
  congr 1
  generalize hh : 2 ^ m = h at *
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos m
  have hw : Zk.dataWord (m + 5) (j + h * (4 * k + 1)) = some (j + h * k) := by
    have e : j + h * (4 * k + 1) = (h + j) + (2 * h) * (2 * k) := by ring
    have hx : (j + h * (4 * k + 1)) % (2 * h) = h + j := by
      rw [e, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
    have hs : (j + h * (4 * k + 1)) / (2 * h) = 2 * k := by
      rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
    have h5 : m + 5 - 5 = m := by omega
    simp only [Zk.dataWord, h5, hh, hx, hs]
    have hc : 2 * k % 2 = 0 ∧ h ≤ h + j := ⟨by omega, by omega⟩
    simp only [hc, and_self, ↓reduceIte]
    congr 1
    rw [show 2 * k / 2 = k by omega]
    omega
  simp only [Zk.table, Vector.getElem_ofFn, hw]
  simp [Array.getD_eq_getD_getElem?, Vector.getElem?_eq_getElem hlt']

/-- Folding at `1` then at `0` keeps the entries `4x + 1`. -/
theorem getD_foldAll_one_zero (t : List E) (x : ℕ) (hx : 4 * x + 4 ≤ t.length) :
    (foldAll t [1, 0]).getD x 0 = t.getD (4 * x + 1) 0 := by
  have hl : (foldPairs 1 t).length = t.length / 2 := length_foldPairs 1 t
  have e : foldAll t [1, 0] = foldPairs 0 (foldPairs 1 t) := rfl
  have h2 := two_eq_zero_E
  have h11 : (1 : E) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
  rw [e, getD_foldPairs 0 _ x (by omega), getD_foldPairs 1 t (2 * x) (by omega),
    show 2 * (2 * x) = 4 * x by ring]
  simp [h11]

/-- The first `m` coordinates, then `1, 0`, fold the table to the fold of the data. -/
theorem foldAll_table {m : ℕ} (data : Vector K (2 ^ (m + 5)))
    (masks : Vector K (2 ^ (m + 5 + 2))) (plo : List E) (hlo : plo.length = m) :
    foldAll (foldAll ((Zk.table data masks).toList.map ofK) plo) [1, 0] =
      foldAll (data.toList.map ofK) plo := by
  have hT : ((Zk.table data masks).toList.map ofK).length = 2 ^ (plo.length + 7) := by
    simp [hlo, show m + 5 + 2 = m + 7 by ring]
  have hD : (data.toList.map ofK).length = 2 ^ (plo.length + 5) := by simp [hlo]
  have h1 := length_foldAll plo _ 7 hT
  apply List.ext_getElem
  · rw [length_foldAll [1, 0] _ 5 (by simpa using h1), length_foldAll plo _ 5 hD]
  intro x hx hx'
  have hx32 : x < 2 ^ 5 := length_foldAll [1, 0] _ 5 (by simpa using h1) ▸ hx
  rw [← List.getD_eq_getElem _ 0 hx, ← List.getD_eq_getElem _ 0 hx',
    getD_foldAll_one_zero _ _ (by rw [h1]; omega),
    getD_foldAll plo _ 7 (4 * x + 1) hT (by omega), getD_foldAll plo _ 5 x hD hx32, hlo]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [table_block data masks x j (by omega) (Finset.mem_range.mp hj)]

/-- **The table takes at `Zk.point p` the value of the data at `p`**: the multilinear extension
of the table of data and masks at the point of the layout is that of the data at `p`, whatever
the masks. -/
theorem multilinearEval_table {n : ℕ} (hn : 5 ≤ n) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (p : Vector E n) :
    multilinearEval ((Zk.table data masks).toList.map ofK) (Zk.point p).toList =
      multilinearEval (data.toList.map ofK) p.toList := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [multilinearEval_eq_foldAll, multilinearEval_eq_foldAll, point_toList, foldAll_append,
    foldAll_append, foldAll_table data masks _ (by simp), ← foldAll_append, List.take_append_drop]

end LeanPcs.Complete
