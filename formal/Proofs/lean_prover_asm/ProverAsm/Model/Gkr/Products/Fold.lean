module

public import ProverAsm.Model.Gkr.Products.Rows

/-!
# The scalar fold

A row of the stored prefix folded by `r` (`foldValue`, its second row the identity past the
prefix) is the specification's fold of the logical table (`foldValue_eq`), every row past them the
identity (`foldStride_beyond`); so the rows `fold_scalar` writes, window by window and run by run,
represent the folded table (`foldScalar_rep`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-- Child `c` of row `row` folded by `r`: `left + (left + right)·r`, the second row the identity
past the stored rows. -/
def foldValue (v : Array E) (r : E) (row c : Nat) : E :=
  let left := v.getD (8 * row + c) 0
  let right := if 8 * row + 8 ≤ v.size then v.getD (8 * row + 4 + c) 0 else 1
  left + (left + right) * r

/-- **A stored row's fold is the specification's.** -/
theorem foldValue_eq {v : Array E} {n : Nat} (h4 : v.size % 4 = 0) (hle : v.size ≤ 4 * n)
    (hn : n % 2 = 0) (r : E) {row c : Nat} (hrow : row < (v.size / 4 + 1) / 2) (hc : c < 4) :
    foldValue v r row c = (foldStride 2 r (fullT v n)).getD (4 * row + c) 1 := by
  rw [getD_foldStride r _ (by rw [size_fullT]; omega),
    show (4 * row + c) % 4 + 8 * ((4 * row + c) / 4) = 8 * row + c by omega,
    getD_fullT v n (by omega), getD_fullT v n (by omega), foldValue,
    getD_of_lt (show 8 * row + c < v.size by omega) 0 1]
  split
  · rw [getD_of_lt (show 8 * row + 4 + c < v.size by omega) 0 1, show 8 * row + c + 4 = 8 * row + 4 + c by omega]
    ring
  · rw [getD_ge (show v.size ≤ 8 * row + c + 4 by omega)]
    ring

/-- **The folded rows past the stored ones are the identity.** -/
theorem foldStride_beyond {v : Array E} {n : Nat} (h4 : v.size % 4 = 0) (r : E) {row c : Nat}
    (hrow : (v.size / 4 + 1) / 2 ≤ row) (hrow' : row < n / 2) (hc : c < 4) :
    (foldStride 2 r (fullT v n)).getD (4 * row + c) 1 = 1 := by
  rw [getD_foldStride r _ (by rw [size_fullT]; omega),
    show (4 * row + c) % 4 + 8 * ((4 * row + c) / 4) = 8 * row + c by omega,
    getD_fullT v n (by omega), getD_fullT v n (by omega), getD_ge (by omega), getD_ge (by omega),
    mul_one, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- A row of a run of the folded identity folds to the identity. -/
theorem foldValue_covered {v : Array E} {ones : List (Nat × Nat)} {n : Nat} (h : Rep v ones n)
    (hn : n % 2 = 0) (r : E) {row c : Nat} (hrow : row < (v.size / 4 + 1) / 2) (hc : c < 4)
    (hcov : Covered (coarsen ones 1) row) : foldValue v r row c = 1 := by
  obtain ⟨q, hq, hq1, hq2⟩ := hcov
  rw [foldValue_eq h.1 h.2.1 hn r hrow hc]
  exact onesValid_foldStride h.2.2 (by rw [size_fullT]; omega) r q hq row hq1 hq2 c hc

/-- The rows `values` of a fold: `m` rows of `foldValue`. -/
theorem fullT_folded {v : Array E} {ones : List (Nat × Nat)} {n : Nat} (h : Rep v ones n)
    (hn : n % 2 = 0) (r : E) (out : Array E)
    (hout : out.toList = (List.range (4 * ((v.size / 4 + 1) / 2))).map
      fun i ↦ foldValue v r (i / 4) (i % 4)) :
    Rep out (coarsen ones 1) (n / 2) ∧ fullT out (n / 2) = foldStride 2 r (fullT v n) := by
  have hsz : out.size = 4 * ((v.size / 4 + 1) / 2) := by
    rw [← Array.length_toList, hout, List.length_map, List.length_range]
  have hT : fullT out (n / 2) = foldStride 2 r (fullT v n) := by
    apply Array.ext
    · simp only [size_fullT, foldStride, Array.size_ofFn]; omega
    · intro i h1 h2
      have hi : i < 4 * (n / 2) := by rwa [size_fullT] at h1
      rw [Array.getElem_eq_getD 1, Array.getElem_eq_getD 1, getD_fullT out _ hi]
      have hidx : 4 * (i / 4) + i % 4 = i := by omega
      by_cases hin : i < out.size
      · have hv := foldValue_eq h.1 h.2.1 hn r (row := i / 4) (c := i % 4) (by omega)
          (Nat.mod_lt _ (by omega))
        rw [hidx] at hv
        rw [← hv, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hin, Option.getD_some,
          ← Array.getElem_toList, List.getElem_of_eq hout, List.getElem_map, List.getElem_range]
      · have hb := foldStride_beyond h.1 r (row := i / 4) (c := i % 4) (n := n) (by omega)
          (by omega) (Nat.mod_lt _ (by omega))
        rw [hidx] at hb
        rw [getD_ge (by omega), hb]
  have := h.1; have := h.2.1
  refine ⟨⟨by omega, by omega, ?_⟩, hT⟩
  rw [hT]
  exact onesValid_foldStride h.2.2 (by rw [size_fullT]; omega) r

/-- A row of `foldValue`s. -/
def foldRowList (v : Array E) (r : E) (row : Nat) : List E :=
  [foldValue v r row 0, foldValue v r row 1, foldValue v r row 2, foldValue v r row 3]

theorem foldRow_toList {v : Array E} (r : E) {row : Nat} (h : 8 * row + 8 ≤ v.size) :
    (LayerState.foldRow v r row false).toList = foldRowList v r row := by
  simp [LayerState.foldRow, foldRowList, foldValue, h, List.ofFn_succ]

theorem foldedRows_toList {v : Array E} {ones : List (Nat × Nat)} {n : Nat} (h : Rep v ones n)
    (hs : Sorted ones) (hn : n % 2 = 0) (r : E) {base cnt : Nat}
    (hb : base + cnt ≤ v.size / 4 / 2) :
    (LayerState.foldedRows v r (coarsen ones 1) base cnt).toList =
      (List.range' base cnt).flatMap (foldRowList v r) := by
  rw [LayerState.foldedRows, rowsOfRuns_toList _ (sorted_coarsen hs 1) base (base + cnt)
    (fun row h1 h2 hcov ↦ by
      apply Array.toList_inj.mp
      rw [foldRow_toList r (by omega)]
      simp only [LayerState.foldRow, foldRowList, ite_true]
      rw [foldValue_covered h hn r (by omega) (by omega) hcov,
        foldValue_covered h hn r (by omega) (by omega) hcov,
        foldValue_covered h hn r (by omega) (by omega) hcov,
        foldValue_covered h hn r (by omega) (by omega) hcov]),
    show base + cnt - base = cnt by omega]
  apply List.flatMap_congr
  intro row hrow
  rw [List.mem_range'_1] at hrow
  exact foldRow_toList r (by omega)

/-- **`fold_scalar` writes every row's fold, in order**, window by window. -/
theorem foldScalar_toList {V : VerticalKernels} (threads : Nat) (r : E) (st : LayerState V)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows % 2 = 0) :
    (st.foldScalar threads r).values.toList =
      (List.range (4 * ((st.values.size / 4 + 1) / 2))).map
        fun i ↦ foldValue st.values r (i / 4) (i % 4) := by
  rw [← flatMap_rows4]
  have hm : (st.values.size / 4 + 1) / 2 = st.values.size / 4 / 2 + st.values.size / 4 % 2 := by
    omega
  have hbody : (if parThreshold ≤ st.values.size / 4 / 2 then
      (List.range ((st.values.size / 4 / 2 + windowRows threads (st.values.size / 4 / 2) - 1) /
        windowRows threads (st.values.size / 4 / 2))).foldl (fun acc index ↦
        acc ++ LayerState.foldedRows st.values r (coarsen st.ones 1)
          (index * windowRows threads (st.values.size / 4 / 2))
          (min (windowRows threads (st.values.size / 4 / 2))
            (st.values.size / 4 / 2 - index * windowRows threads (st.values.size / 4 / 2)))) #[]
      else LayerState.foldedRows st.values r (coarsen st.ones 1) 0 (st.values.size / 4 / 2)).toList =
      (List.range' 0 (st.values.size / 4 / 2)).flatMap (foldRowList st.values r) := by
    split
    · generalize hR : windowRows threads (st.values.size / 4 / 2) = R
      have hR0 : 0 < R := hR ▸ windowRows_pos _ _
      rw [foldl_append_toList, Array.toList_empty, List.nil_append,
        ← windows_range' _ R hR0, List.flatMap_assoc]
      apply List.flatMap_congr
      intro index hindex
      rw [List.mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hR0, Nat.succ_mul] at hindex
      rw [foldedRows_toList h hs hn r (by omega)]
      congr 2
      omega
    · exact foldedRows_toList h hs hn r (by omega)
  simp only [LayerState.foldScalar, Array.toList_append]
  rw [hbody, hm, ← List.range'_append_1 (s := 0), Nat.zero_add, List.flatMap_append]
  congr 1
  split
  · rename_i hev
    rw [show st.values.size / 4 % 2 = 0 by omega]; rfl
  · rename_i hodd
    rw [show st.values.size / 4 % 2 = 1 by omega]
    simp only [List.range'_one, List.flatMap_singleton, foldValue,
      Array.toList_ofFn, List.ofFn_succ]
    have : ¬ 8 * (st.values.size / 4 / 2) + 8 ≤ st.values.size := by omega
    simp [this]

/-- **`fold_scalar` represents the folded table**, its identity runs coarsened. -/
theorem foldScalar_rep {V : VerticalKernels} (threads : Nat) (r : E) (st : LayerState V)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows % 2 = 0) :
    Rep (st.foldScalar threads r).values (coarsen st.ones 1) (st.logicalRows / 2) ∧
      fullT (st.foldScalar threads r).values (st.logicalRows / 2) =
        foldStride 2 r (fullT st.values st.logicalRows) :=
  fullT_folded h hn r _ (foldScalar_toList threads r st h hs hn)

end ProverAsm.Model.Gkr

end
