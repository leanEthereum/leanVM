module

public import ProverAsm.Runtime.Sites.Bus
public import ProverAsm.Model.Gkr.Products.Fused
public import ProverAsm.Model.Gkr.Products.Levels

/-!
# The GKR products model's dispatch sites are the bus sites' tasks

Each sequential task loop of the products model (`ProverAsm.Model.Gkr`) is an instance of the
minimal task model of its site in `Sites/Bus.lean`, so the site's determinism lemma concludes about
the model's function:

- `sum_tasks`: `sumTasks` is the serial fold by `add4` (`sumTasks_eq_fold`), the sum of the
  messages, a commutative operation (`commOp_add4`); every tiling of its tasks combines to it
  (`sumTasks_site`).
- `next_level`: each task's products are its chunk of `nextLevelEntry` (`nextLevel_task`), and
  every tiling writes the model's level (`nextLevel_site`).
- `fold_scalar`: each window's rows are its chunk of `foldEntry` of the rows' folds
  (`foldScalar_task`), the window width being the site's `windowRows` (`windowRows_model`), and
  every tiling, for every thread count, writes the model's folded rows (`foldScalar_site`).
- `round_message_scalar`: each window's sum is `windowSum` of the pairs' terms (`window_eq`), so
  every tiling, for every thread count, combines to the sum over every pair and to the model's
  `sum_tasks` (`roundMessageScalar_site`).
- `fold_and_message_scalar`: each task publishes its chunk of `foldEntry` (`fams_task`), and every
  tiling writes the model's folded rows and combines to the model's message (`fams_site`).

The model's facts about rows (`Rep`, `Sorted`) are the hypotheses under which a task's identity
rows are the folds' values.
-/

namespace ProverAsm.Runtime

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Gkr

@[expose] public section

/-! ## `sum_tasks` -/

/-- The messages' sum is commutative and associative, with `0`: XOR on the limbs. -/
theorem commOp_add4 : CommOp add4 (0 : Msg) :=
  ⟨fun a b c ↦ by simp only [add4_eq, add_assoc], fun a b ↦ by simp only [add4_eq, add_comm],
    fun a ↦ by simp only [add4_eq, zero_add]⟩

/-- `sum_tasks`' serial branch is the site's fold. -/
theorem sumTasks_eq_fold (tasks : Nat) (f : Nat → Msg) :
    sumTasks tasks f = fold add4 0 ((List.range tasks).map f) := by
  rw [sumTasks, fold, List.foldl_map]

/-- **Every tiling of `sum_tasks`' tasks combines to the model's `sumTasks`.** -/
theorem sumTasks_site (f : Nat → Msg) {T tasks : Nat} {cs π : List Claim}
    (ht : Tiles T 0 tasks cs) (hr : Reorder cs π) :
    combine add4 0 T (runClaims (reduceClaim add4 f) π fun _ ↦ 0) = sumTasks tasks f := by
  rw [sumTasks_eq_fold]
  exact sumTasks_deterministic commOp_add4 f ht hr

theorem fold_add4 : ∀ (l : List Msg) (a : Msg), fold add4 a l = a + l.sum
  | [], a => by simp [fold]
  | x :: l, a => by
    rw [fold, List.foldl_cons, ← fold, fold_add4 l, add4_eq, List.sum_cons, add_assoc]

/-! ## The window width -/

/-- The model's `window_rows` is the site's. -/
theorem windowRows_model (threads total : Nat) :
    ProverAsm.Model.Gkr.windowRows threads total = ProverAsm.Runtime.windowRows threads total := by
  unfold ProverAsm.Model.Gkr.windowRows ProverAsm.Runtime.windowRows
  omega

/-! ## `next_level` -/

theorem prod4_nextLevelEntry (c : Array E) (i : Nat) :
    prod4 c i = nextLevelEntry (· * ·) (fun k ↦ c.getD k 0) i := rfl

/-- **A task of `next_level`** (rows `512 · task …`) writes its chunk of `nextLevelEntry`. -/
theorem nextLevel_task {V : VerticalKernels} (hV : V.Sound) (c : Array E) {task : Nat}
    (htask : task * 512 ≤ c.size / 4) :
    (productsInto V (c.extract (4 * nextLevelRows * task)
      (4 * nextLevelRows * task + 4 * min nextLevelRows (c.size / 4 - nextLevelRows * task)))).toList =
      (List.range' (chunkLo 512 task) (chunkHi 512 (c.size / 4) task - chunkLo 512 task)).map
        (nextLevelEntry (· * ·) (fun k ↦ c.getD k 0)) := by
  have e0 : 4 * nextLevelRows * task = 4 * (task * 512) := by
    simp only [nextLevelRows, Nat.reducePow]; rw [Nat.mul_comm task, Nat.mul_assoc]
  have e1 : nextLevelRows * task = task * 512 := by
    simp only [nextLevelRows, Nat.reducePow]; rw [Nat.mul_comm]
  rw [e0, e1, productsInto_extract hV c (by simp only [nextLevelRows]; omega) (by omega),
    Nat.mul_div_cancel_left _ (by omega), Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by omega)]
  simp only [chunkLo, chunkHi, nextLevelRows, Nat.reducePow]
  rw [show (task + 1) * 512 = task * 512 + 512 by ring]
  congr 2
  omega

/-- **Every tiling of `next_level`'s chunks writes the model's level.** -/
theorem nextLevel_site {V : VerticalKernels} (hV : V.Sound) (c : Array E) {T : Nat}
    {cs π : List Claim} (ht : Tiles T 0 ((c.size / 4 + 512 - 1) / 512) cs) (hr : Reorder cs π)
    (v : Nat → E) {i : Nat} (hi : i < c.size / 4) :
    runClaims (loopEff (mapRange (chunkLo 512) (chunkHi 512 (c.size / 4))
        (fun i _ ↦ nextLevelEntry (· * ·) (fun k ↦ c.getD k 0) i))) π v i =
      (nextLevel V c).getD i 0 := by
  rw [nextLevel_deterministic _ _ ht hr v]
  beta_reduce
  rw [ite_eq_left hi, getD_nextLevel hV c (by omega),
    ← prod4_eq_prod4One (by omega), prod4_nextLevelEntry]

/-! ## `fold_scalar` -/

/-- Rows of folds, concatenated, are `foldEntry` of the folds from their first entry. -/
theorem flatMap_foldRowList (v : Array E) (r : E) (s m : Nat) :
    (List.range' s m).flatMap (foldRowList v r) =
      (List.range' (4 * s) (4 * m)).map (foldEntry (foldValue v r)) := by
  rw [show foldRowList v r = fun row ↦ [foldValue v r row 0, foldValue v r row 1,
      foldValue v r row 2, foldValue v r row 3] from rfl,
    flatMap_rows4' (fun row c ↦ foldValue v r row c), List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, foldEntry]
  congr 1 <;> omega

/-- **A window of `fold_scalar`** (rows `index · R …`, `R` the window width) writes its chunk of
`4 · R` entries of `foldEntry` of the rows' folds. -/
theorem foldScalar_task {V : VerticalKernels} (st : LayerState V) (r : E)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows % 2 = 0) {R index : Nat} (hindex : index * R ≤ st.values.size / 4 / 2) :
    (LayerState.foldedRows st.values r (coarsen st.ones 1) (index * R)
      (min R (st.values.size / 4 / 2 - index * R))).toList =
      (List.range' (chunkLo (4 * R) index)
        (chunkHi (4 * R) (4 * (st.values.size / 4 / 2)) index - chunkLo (4 * R) index)).map
        (foldEntry (foldValue st.values r)) := by
  rw [foldedRows_toList h hs hn r (by omega), flatMap_foldRowList]
  simp only [chunkLo, chunkHi]
  rw [show index * (4 * R) = 4 * (index * R) by ring,
    show (index + 1) * (4 * R) = 4 * (index * R) + 4 * R by ring]
  congr 2
  omega

/-- The model's folded rows are `foldEntry` of the rows' folds. -/
theorem getD_foldScalar {V : VerticalKernels} (threads : Nat) (st : LayerState V) (r : E)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows % 2 = 0) {j : Nat} (hj : j < 4 * ((st.values.size / 4 + 1) / 2)) :
    (st.foldScalar threads r).values.getD j 0 = foldEntry (foldValue st.values r) j := by
  rw [getD_toList, foldScalar_toList threads r st h hs hn, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hj]
  rfl

/-- **Every tiling of `fold_scalar`'s windows, for every thread count, writes the model's folded
rows.** -/
theorem foldScalar_site {V : VerticalKernels} (threads : Nat) (st : LayerState V) (r : E)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows % 2 = 0) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((4 * (st.values.size / 4 / 2) + 4 * windowRows threads (st.values.size / 4 / 2) - 1) /
      (4 * windowRows threads (st.values.size / 4 / 2))) cs) (hr : Reorder cs π) (v : Nat → E)
    {j : Nat} (hj : j < 4 * (st.values.size / 4 / 2)) :
    runClaims (loopEff (mapRange (chunkLo (4 * windowRows threads (st.values.size / 4 / 2)))
        (chunkHi (4 * windowRows threads (st.values.size / 4 / 2)) (4 * (st.values.size / 4 / 2)))
        (fun j _ ↦ foldEntry (foldValue st.values r) j))) π v j =
      (st.foldScalar threads r).values.getD j 0 := by
  rw [foldScalar_deterministic _ threads _ ht hr v]
  beta_reduce
  rw [ite_eq_left hj,
    getD_foldScalar threads st r h hs hn (by omega)]

/-! ## `round_message_scalar` -/

/-- **A window of `round_message_scalar` is `windowSum` of the pairs' terms**, its width the
site's `window_rows`. -/
theorem window_eq {V : VerticalKernels} (threads : Nat) (st : LayerState V) (vars : List E)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows = 2 * 2 ^ vars.length) (index : Nat) :
    sumOpenRuns (index * ProverAsm.Model.Gkr.windowRows threads (st.values.size / 4 / 2),
        min (index * ProverAsm.Model.Gkr.windowRows threads (st.values.size / 4 / 2) +
          ProverAsm.Model.Gkr.windowRows threads (st.values.size / 4 / 2)) (st.values.size / 4 / 2))
        (coarsen st.ones 1) (fun run ↦ (SplitEq.new vars).sum run fun pair w ↦ quarticSummand
          (LayerState.lines st.values pair fun c ↦ st.values.getD (8 * pair + 4 + c) 0) w) =
      windowSum add4 0 (windowRows threads (st.values.size / 4 / 2)) (st.values.size / 4 / 2)
        (pairTerm (fullT st.values st.logicalRows) vars) index := by
  rw [openRuns_sum st vars h hs hn _ _ (by omega), windowSum, fold_add4, zero_add, windowRows_model]
  simp only [chunkLo, chunkHi]
  rw [Nat.succ_mul]

/-- **Every tiling of `round_message_scalar`'s windows, for every thread count, combines to the
sum over every pair**, and so to the model's `sum_tasks` of its windows. -/
theorem roundMessageScalar_site {V : VerticalKernels} (threads : Nat) (st : LayerState V)
    (vars : List E) (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows = 2 * 2 ^ vars.length) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((st.values.size / 4 / 2 + windowRows threads (st.values.size / 4 / 2) - 1) /
      windowRows threads (st.values.size / 4 / 2)) cs) (hr : Reorder cs π) :
    let R := ProverAsm.Model.Gkr.windowRows threads (st.values.size / 4 / 2)
    let window := fun index ↦ sumOpenRuns (index * R, min (index * R + R) (st.values.size / 4 / 2))
      (coarsen st.ones 1) (fun run ↦ (SplitEq.new vars).sum run fun pair w ↦ quarticSummand
        (LayerState.lines st.values pair fun c ↦ st.values.getD (8 * pair + 4 + c) 0) w)
    combine add4 0 T (runClaims (reduceClaim add4 window) π fun _ ↦ 0) =
        fold add4 0 ((List.range (st.values.size / 4 / 2)).map
          (pairTerm (fullT st.values st.logicalRows) vars)) ∧
      combine add4 0 T (runClaims (reduceClaim add4 window) π fun _ ↦ 0) =
        sumTasks ((st.values.size / 4 / 2 + R - 1) / R) window := by
  intro R window
  have hw : window = windowSum add4 0 (windowRows threads (st.values.size / 4 / 2))
      (st.values.size / 4 / 2) (pairTerm (fullT st.values st.logicalRows) vars) :=
    funext (window_eq threads st vars h hs hn)
  have hR : R = windowRows threads (st.values.size / 4 / 2) := windowRows_model _ _
  refine ⟨?_, sumTasks_site window (by rw [hR]; exact ht) hr⟩
  rw [hw]
  exact roundMessageScalar_deterministic commOp_add4 _ threads _ ht hr

/-! ## `fold_and_message_scalar` -/

/-- **A task of `fold_and_message_scalar` publishes its chunk of `128` entries of `foldEntry`.** -/
theorem fams_task {V : VerticalKernels} (r : E) (eq : SplitEq) (st : LayerState V)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn2 : st.logicalRows % 2 = 0) (identityPairs : List (Nat × Nat)) (index : Nat) :
    (LayerState.foldAndMessageTask r eq st.values ((st.values.size / 4 + 1) / 2)
      (((st.values.size / 4 + 1) / 2 + 1) / 2) (coarsen st.ones 1) identityPairs index).1.toList =
      (List.range' (chunkLo 128 index)
        (chunkHi 128 (4 * ((st.values.size / 4 + 1) / 2)) index - chunkLo 128 index)).map
        (foldEntry (foldValue st.values r)) := by
  rw [famsTask_toList r eq st h hs hn2 _ rfl, flatMap_foldRowList]
  simp only [chunkLo, chunkHi]
  rw [show (index + 1) * 128 = index * 128 + 128 by ring]
  congr 2 <;> omega

/-- **Every tiling of `fold_and_message_scalar`'s tasks writes the model's folded rows and combines
to the model's message.** -/
theorem fams_site {V : VerticalKernels} (r : E) (eq : SplitEq) (st : LayerState V)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn2 : st.logicalRows % 2 = 0) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((((st.values.size / 4 + 1) / 2 + 1) / 2 + 15) / 16) cs) (hr : Reorder cs π)
    (v : Nat → E) :
    let rows := (st.values.size / 4 + 1) / 2
    let value := fun index ↦ (LayerState.foldAndMessageTask r eq st.values rows ((rows + 1) / 2)
      (coarsen st.ones 1) (coarsen (coarsen st.ones 1) 1) index).2
    let out := runClaims (pairEff (loopEff (mapRange (chunkLo 128) (chunkHi 128 (4 * rows))
      (fun j _ ↦ foldEntry (foldValue st.values r) j))) (reduceClaim add4 value)) π (v, fun _ ↦ 0)
    (∀ j < 4 * rows, out.1 j = (st.foldAndMessageScalar r eq).1.values.getD j 0) ∧
      combine add4 0 T out.2 = (st.foldAndMessageScalar r eq).2 := by
  intro rows value out
  obtain ⟨h1, h2⟩ := famsScalar_deterministic commOp_add4 (foldValue st.values r) value ht hr v
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [h1]
    beta_reduce
    rw [ite_eq_left hj, getD_toList, foldAndMessageScalar_toList r eq st h hs hn2,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  · rw [h2, ← sumTasks_eq_fold]
    simp only [LayerState.foldAndMessageScalar, List.length_map, List.length_range,
      LayerState.pairsPerTask]
    rw [show ((st.values.size / 4 + 1) / 2 + 1) / 2 + 16 - 1 =
      ((st.values.size / 4 + 1) / 2 + 1) / 2 + 15 by omega]
    refine sumTasks_congr fun i hi ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl

end

end ProverAsm.Runtime
