module

public import ProverAsm.Model.Gkr.Products.Message

/-!
# The fused fold and message

`fold_and_message_scalar` on a layer that represents `T` writes rows that represent the folded
table and returns the folded table's message (`foldAndMessageScalar_eq`): each task's stage holds
its rows' folds in order (`stage_getD`), so its summands are the folded table's pairs'
(`task_summand`), and the tasks' rows and messages cover the folded table's rows and pairs.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

theorem foldRowStaged_toList (v : Array E) (r : E) (row : Nat) :
    (LayerState.foldRowStaged v r row false).toList = foldRowList v r row := by
  simp [LayerState.foldRowStaged, foldRowList, foldValue, List.ofFn_succ]

/-- The rows a task writes, run by run, are its rows' folds in order. -/
theorem written_toList {v : Array E} {ones : List (Nat × Nat)} {n : Nat} (h : Rep v ones n)
    (hs : Sorted ones) (hn : n % 2 = 0) (r : E) {lo hi : Nat} (hhi : hi ≤ (v.size / 4 + 1) / 2) :
    (LayerState.rowsOfRuns (LayerState.foldRowStaged v r) (lo, hi) (coarsen ones 1)).toList =
      (List.range' lo (hi - lo)).flatMap (foldRowList v r) := by
  rw [rowsOfRuns_toList _ (sorted_coarsen hs 1) lo hi (fun row h1 h2 hcov ↦ by
      apply Array.toList_inj.mp
      rw [foldRowStaged_toList]
      simp only [LayerState.foldRowStaged, foldRowList, ite_true]
      rw [foldValue_covered h hn r (by omega) (by omega) hcov,
        foldValue_covered h hn r (by omega) (by omega) hcov,
        foldValue_covered h hn r (by omega) (by omega) hcov,
        foldValue_covered h hn r (by omega) (by omega) hcov])]
  exact List.flatMap_congr fun row _ ↦ foldRowStaged_toList v r row

theorem getD_toList (A : Array E) (j : Nat) (d : E) : A.getD j d = A.toList.getD j d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem size_flatMap_rows (v : Array E) (r : E) (s m : Nat) :
    ((List.range' s m).flatMap (foldRowList v r)).length = 4 * m := by
  rw [show foldRowList v r = fun row ↦ [foldValue v r row 0, foldValue v r row 1,
      foldValue v r row 2, foldValue v r row 3] from rfl,
    flatMap_rows4' (fun row c ↦ foldValue v r row c) s m, List.length_map, List.length_range]

/-- Entry `4k + c` of a stage whose written rows are rows `s …` of the fold. -/
theorem stage_getD {v : Array E} (r : E) (written : Array E) (s cnt : Nat)
    (hw : written.toList = (List.range' s cnt).flatMap (foldRowList v r)) (pad : Nat)
    {k c : Nat} (hk : k < cnt) (hc : c < 4) :
    (written ++ Array.replicate pad (0 : E)).getD (4 * k + c) 0 = foldValue v r (s + k) c := by
  have hsz : written.size = 4 * cnt := by rw [← Array.length_toList, hw, size_flatMap_rows]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega),
    ← Array.getD_eq_getD_getElem?, getD_toList, hw]
  exact getElem_flatMap_rows4 (fun row c ↦ foldValue v r row c) s cnt hk hc 0

/-- **A task's summands are the folded table's pairs'.** -/
theorem task_summand {v : Array E} {ones : List (Nat × Nat)} {n : Nat} (h : Rep v ones n)
    (hn : n % 4 = 0) (r : E) (written : Array E) (first stop pair : Nat)
    (hw : written.toList = (List.range' (2 * first) (min (2 * stop) ((v.size / 4 + 1) / 2) - 2 * first)).flatMap
      (foldRowList v r)) (pad : Nat) (hp1 : first ≤ pair) (hp2 : pair < stop)
    (hm : 2 * pair < (v.size / 4 + 1) / 2) (w : E) :
    quarticSummand (LayerState.lines (written ++ Array.replicate pad 0) (pair - first) fun c ↦
      if 2 * pair + 1 < (v.size / 4 + 1) / 2 then
        (written ++ Array.replicate pad 0).getD (8 * (pair - first) + 4 + c) 0 else 1) w =
      scale w (msg4 (lineProd 2 (foldStride 2 r (fullT v n)) pair)) := by
  have hle := h.2.1
  rw [← quarticSummand_lines]
  congr 1
  funext c
  have hc := c.2
  simp only [LayerState.lines]
  have hlo : (written ++ Array.replicate pad 0).getD (8 * (pair - first) + c.1) 0 =
      (foldStride 2 r (fullT v n)).getD (8 * pair + c.1) 0 := by
    rw [show 8 * (pair - first) + c.1 = 4 * (2 * (pair - first)) + c.1 by omega,
      stage_getD r written _ _ hw pad (by omega) hc, show 2 * first + 2 * (pair - first) = 2 * pair by omega,
      foldValue_eq h.1 hle (by omega) r hm hc, show 4 * (2 * pair) + c.1 = 8 * pair + c.1 by omega]
    exact getD_of_lt (by simp [foldStride, size_fullT]; omega) 1 0
  have hhi : (if 2 * pair + 1 < (v.size / 4 + 1) / 2 then
      (written ++ Array.replicate pad 0).getD (8 * (pair - first) + 4 + c.1) 0 else 1) =
      (foldStride 2 r (fullT v n)).getD (8 * pair + 4 + c.1) 0 := by
    rw [← getD_of_lt (show 8 * pair + 4 + c.1 < (foldStride 2 r (fullT v n)).size by
      simp [foldStride, size_fullT]; omega) 1 0]
    split
    · rw [show 8 * (pair - first) + 4 + c.1 = 4 * (2 * (pair - first) + 1) + c.1 by omega,
        stage_getD r written _ _ hw pad (by omega) hc,
        show 2 * first + (2 * (pair - first) + 1) = 2 * pair + 1 by omega,
        foldValue_eq h.1 hle (by omega) r (by omega) hc,
        show 4 * (2 * pair + 1) + c.1 = 8 * pair + 4 + c.1 by omega]
    · rw [show 8 * pair + 4 + c.1 = 4 * (2 * pair + 1) + c.1 by omega,
        foldStride_beyond h.1 r (by omega) (by omega) hc]
  rw [hlo, hhi]

/-- The pairs past the stored rows' add nothing to the folded table's message. -/
theorem pairTerm_fold_beyond {v : Array E} {n : Nat} (h4 : v.size % 4 = 0) (r : E) (vars : List E)
    (hn : n = 4 * 2 ^ vars.length) {p : Nat} (hp : ((v.size / 4 + 1) / 2 + 1) / 2 ≤ p) :
    pairTerm (foldStride 2 r (fullT v n)) vars p = 0 := by
  by_cases hb : 2 ^ vars.length ≤ p
  · exact pairTerm_beyond _ hb
  apply pairTerm_ones
  intro c hc
  rw [← getD_of_lt (show 8 * p + c < (foldStride 2 r (fullT v n)).size by
    simp [foldStride, size_fullT]; omega) 1 0,
    show 8 * p + c = 4 * (2 * p + c / 4) + c % 4 by omega]
  exact foldStride_beyond h4 r (by omega) (by omega) (Nat.mod_lt _ (by omega))

theorem sumTasks_congr {k : Nat} {f g : Nat → Msg} (h : ∀ i < k, f i = g i) :
    sumTasks k f = sumTasks k g := by
  rw [sumTasks_eq, sumTasks_eq]
  exact Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- **A task of `fold_and_message_scalar` publishes its rows' folds**, rows
`32·index .. min (32·index + 32) rows` of the folded layer. -/
theorem famsTask_toList {V : VerticalKernels} (r : E) (eq : SplitEq) (st : LayerState V)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn2 : st.logicalRows % 2 = 0) (pairs : Nat) (hpairs : ((st.values.size / 4 + 1) / 2 + 1) / 2 = pairs)
    (identityPairs : List (Nat × Nat)) (index : Nat) :
    (LayerState.foldAndMessageTask r eq st.values ((st.values.size / 4 + 1) / 2) pairs
      (coarsen st.ones 1) identityPairs index).1.toList =
      (List.range' (32 * index) (min (32 * index + 32) ((st.values.size / 4 + 1) / 2) - 32 * index)).flatMap
        (foldRowList st.values r) := by
  generalize hrows : (st.values.size / 4 + 1) / 2 = rows at hpairs ⊢
  have hendRow : min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows =
      min (32 * index + 32) rows := by simp only [LayerState.pairsPerTask]; omega
  have hw := written_toList h hs hn2 r (lo := 2 * (index * LayerState.pairsPerTask))
    (hi := min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows)
    (by omega)
  simp only [LayerState.foldAndMessageTask]
  have hsz := congrArg List.length hw
  rw [Array.length_toList, size_flatMap_rows] at hsz
  rw [← hsz, Array.extract_append_left, Array.extract_size, hw, hendRow,
    show 2 * (index * LayerState.pairsPerTask) = 32 * index by simp only [LayerState.pairsPerTask]; omega]

/-- **`fold_and_message_scalar` writes every row's fold, in order**, task by task. -/
theorem foldAndMessageScalar_toList {V : VerticalKernels} (r : E) (eq : SplitEq) (st : LayerState V)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn2 : st.logicalRows % 2 = 0) :
    (st.foldAndMessageScalar r eq).1.values.toList =
      (List.range (4 * ((st.values.size / 4 + 1) / 2))).map
        fun i ↦ foldValue st.values r (i / 4) (i % 4) := by
  rw [← flatMap_rows4]
  simp only [LayerState.foldAndMessageScalar]
  rw [foldl_append_toList, Array.toList_empty, List.nil_append, List.flatMap_map,
    show (((st.values.size / 4 + 1) / 2 + 1) / 2 + LayerState.pairsPerTask - 1) / LayerState.pairsPerTask =
      ((st.values.size / 4 + 1) / 2 + 32 - 1) / 32 by simp only [LayerState.pairsPerTask]; omega]
  rw [List.flatMap_congr (fun index _ ↦ famsTask_toList r eq st h hs hn2 _ rfl _ index),
    ← List.flatMap_assoc]
  rw [show (fun index ↦ List.range' (32 * index)
      (min (32 * index + 32) ((st.values.size / 4 + 1) / 2) - 32 * index)) =
      (fun index ↦ List.range' (index * 32)
        (min (index * 32 + 32) ((st.values.size / 4 + 1) / 2) - index * 32)) from
      funext fun index ↦ by rw [Nat.mul_comm], windows_range' _ 32 (by omega)]
  rfl

/-- **`fold_and_message_scalar` folds the layer and returns the folded table's message.** -/
theorem foldAndMessageScalar_eq {V : VerticalKernels} (r : E) (st : LayerState V) (vars : List E)
    (x : E) (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows = 4 * 2 ^ vars.length) :
    let res := st.foldAndMessageScalar r (SplitEq.new vars)
    (Rep res.1.values (coarsen st.ones 1) (st.logicalRows / 2) ∧
      fullT res.1.values (st.logicalRows / 2) = foldStride 2 r (fullT st.values st.logicalRows)) ∧
    res.2 = msg4 (treeRound (foldStride 2 r (fullT st.values st.logicalRows)) (x :: vars)) := by
  intro res
  have h4 := h.1
  have hle := h.2.1
  have hn2 : st.logicalRows % 2 = 0 := by omega
  have hn4 : st.logicalRows % 4 = 0 := by omega
  generalize hrows : (st.values.size / 4 + 1) / 2 = rows
  generalize hpairs : (rows + 1) / 2 = pairs
  have hrowsN : rows ≤ 2 * 2 ^ vars.length := by omega
  generalize hT' : foldStride 2 r (fullT st.values st.logicalRows) = T'
  have hT'sz : T'.size = 8 * 2 ^ vars.length := by
    rw [← hT']; simp [foldStride, size_fullT]; omega
  have hvalid : OnesValid T' (coarsen st.ones 1) :=
    hT' ▸ onesValid_foldStride h.2.2 (by rw [size_fullT]; omega) r
  -- The task `index`: its rows and its message.
  have htask : ∀ index,
      let t := LayerState.foldAndMessageTask r (SplitEq.new vars) st.values rows pairs
        (coarsen st.ones 1) (coarsen (coarsen st.ones 1) 1) index
      index * 16 < pairs → t.2 = ((List.range' (index * 16)
        (min (index * 16 + 16) pairs - index * 16)).map (pairTerm T' vars)).sum := by
    intro index t hidx
    have hw := written_toList h hs hn2 r (lo := 2 * (index * LayerState.pairsPerTask))
      (hi := min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows)
      (by omega)
    · simp only [t, LayerState.foldAndMessageTask, LayerState.pairsPerTask]
      apply sumOpenRuns_eq (sorted_coarsen (sorted_coarsen hs 1) 1) _ _ _
        (fun p hp ↦ pairTerm_covered_of hvalid vars hT'sz hp)
      intro run hrun
      apply SplitEq.sum_new vars run (fun b ↦ msg4 (lineProd 2 T' b))
      intro p h1 h2
      have hp := hrun p h1 h2
      refine ⟨by omega, fun w ↦ ?_⟩
      rw [← hT']
      simp only [LayerState.pairsPerTask] at hw
      subst hrows
      exact task_summand h hn4 r _ (index * 16) (min (index * 16 + 16) pairs) p hw _ hp.1 hp.2
        (by omega) w
  refine ⟨?_, ?_⟩
  · rw [← hT']
    exact fullT_folded h hn2 r _ (foldAndMessageScalar_toList r _ st h hs hn2)
  · rw [msg4_treeRound_list]
    simp only [res, LayerState.foldAndMessageScalar]
    rw [hrows, hpairs, List.length_map, List.length_range]
    rw [sumTasks_congr (g := fun index ↦ ((List.range' (index * 16)
        (min (index * 16 + 16) pairs - index * 16)).map (pairTerm T' vars)).sum) (fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
      exact htask i (by simp only [LayerState.pairsPerTask] at hi; omega))]
    rw [show LayerState.pairsPerTask = 16 from rfl, sumTasks_windows pairs 16 (by omega)]
    have hsplit := range'_split (a := 0) (b := pairs) (c := 2 ^ vars.length) (by omega) (by omega)
    simp only [Nat.sub_zero] at hsplit
    rw [← hsplit, List.map_append, List.sum_append,
      sum_map_zero (G := pairTerm T' vars) (s := pairs) (k := 2 ^ vars.length - pairs)
        (fun p h1 _ ↦ hT' ▸ pairTerm_fold_beyond h4 r vars hn (by omega)), add_zero]

end ProverAsm.Model.Gkr

end
