/-
  Rv64mc.Proof.Bus.TableSumcheckW.Run

  `Model.tableSumcheckRust` as the code runs it, split at the total proof's cuts: after `sumcheck` (`afterPoint`, the
  challenges reversed), after the weights (`afterWeights`), the rows' loop at a pair (`rowsFrom`, the rows so far and
  the pairs left), after the rows (`afterRows`, the checked terminal), and the terminal's fold at a table
  (`termsFrom`, the accumulator and the zipped tables left, each pass `termStep`). The functional proof of
  `table_sumcheck` carries, at each cut, the final answer as the rest of the run from the current transcript state.

  ## Main definitions

  * `rowOf`, `afterRows`, `rowsFrom`, `afterWeights`, `afterPoint`, `termStep`, `zip4`, `termsFrom`, `wUpd`, `wVar`

  ## Main results

  * `tableSumcheck_run`, `afterPoint_eq`, `afterWeights_eq`, `rowsFrom_nil`, `rowsFrom_cons`, `rowsFrom_drop`,
    `rowOf_run`, `afterRows_run`, `termsRust_eq`, `termsFrom_drop`, `termsFrom_end`, `zip4_length`, `zip4_getElem`,
    `tableWeightsRust_fold`, `foldl_take_succ`, `zipIdx_getElem`, `tableWeightsRust_length`
-/

import Rv64mc.Model.Bus

namespace Rv64mc.Proof.Bus.TableSumcheckW

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier

/-- A pass of the rows' loop: `next_scalars(width)`, the row `(point[..height], evaluations)`. -/
def rowOf (point : List E) : TableRust × ℕ → TM (List E × List E) := fun (table, height) ↦ do
  let evaluations ← TM.nextScalars table.width
  Pure.pure (point.take height, evaluations)

/-- After the rows: the checked terminal against the claim, then `Ok(rows)`. -/
def afterRows (tables : List TableRust) (busForms : List (List Form)) (constraintPowers formPowers weights : List E)
    (claim : E) (rows : List (List E × List E)) : TM (List (List E × List E)) := do
  TM.whenChecked (do
    let terminal ← TM.ofOption (termsRust tables rows busForms weights constraintPowers formPowers)
    TM.require (terminal = claim))
  Pure.pure rows

/-- The rows' loop with the rows `rs` made and the pairs `pairs` left, then `afterRows`. -/
def rowsFrom (tables : List TableRust) (busForms : List (List Form)) (constraintPowers formPowers weights : List E)
    (claim : E) (point : List E) (pairs : List (TableRust × ℕ)) (rs : List (List E × List E)) :
    TM (List (List E × List E)) := do
  let more ← pairs.mapM (rowOf point)
  afterRows tables busForms constraintPowers formPowers weights claim (rs ++ more)

/-- After the weights: the rows, then `afterRows`. -/
def afterWeights (tables : List TableRust) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers : List E) (claim : E) (point weights : List E) : TM (List (List E × List E)) := do
  let rows ← (tables.zip heights).mapM (rowOf point)
  afterRows tables busForms constraintPowers formPowers weights claim rows

/-- After `sumcheck`, the point (the challenges reversed): the weights, then `afterWeights`. -/
def afterPoint (tables : List TableRust) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (claim : E) (point : List E) :
    TM (List (List E × List E)) :=
  afterWeights tables heights busForms constraintPowers formPowers claim point
    (tableWeightsRust tables.length heights equalityPoint point)

theorem tableSumcheck_run (tables : List TableRust) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) (t : TState) :
    (tableSumcheckRust tables heights busForms constraintPowers formPowers equalityPoint target).run t =
      ((TM.sumcheck target 4 (List.replicate (heights.foldl max 0) none)).run t).bind fun r ↦
        (afterPoint tables heights busForms constraintPowers formPowers equalityPoint r.1.2 r.1.1.reverse).run
          r.2 := by
  simp only [tableSumcheckRust, afterPoint, afterWeights, afterRows, StateT.run, bind, StateT.bind]
  cases TM.sumcheck target 4 (List.replicate (heights.foldl max 0) none) t <;> rfl

theorem afterPoint_eq (tables : List TableRust) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (claim : E) (point : List E) :
    afterPoint tables heights busForms constraintPowers formPowers equalityPoint claim point =
      afterWeights tables heights busForms constraintPowers formPowers claim point
        (tableWeightsRust tables.length heights equalityPoint point) := rfl

theorem afterWeights_eq (tables : List TableRust) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers : List E) (claim : E) (point weights : List E) :
    afterWeights tables heights busForms constraintPowers formPowers claim point weights =
      rowsFrom tables busForms constraintPowers formPowers weights claim point (tables.zip heights) [] := rfl

theorem rowsFrom_nil (tables : List TableRust) (busForms : List (List Form))
    (constraintPowers formPowers weights : List E) (claim : E) (point : List E) (rs : List (List E × List E))
    (t : TState) :
    (rowsFrom tables busForms constraintPowers formPowers weights claim point [] rs).run t =
      (afterRows tables busForms constraintPowers formPowers weights claim rs).run t := by
  simp only [rowsFrom, List.mapM_nil, pure_bind, List.append_nil]

theorem rowsFrom_cons (tables : List TableRust) (busForms : List (List Form))
    (constraintPowers formPowers weights : List E) (claim : E) (point : List E) (q : TableRust × ℕ)
    (pairs : List (TableRust × ℕ)) (rs : List (List E × List E)) (t : TState) :
    (rowsFrom tables busForms constraintPowers formPowers weights claim point (q :: pairs) rs).run t =
      ((rowOf point q).run t).bind fun r ↦
        (rowsFrom tables busForms constraintPowers formPowers weights claim point pairs (rs ++ [r.1])).run r.2 := by
  simp only [rowsFrom, List.mapM_cons, bind_assoc, pure_bind, List.append_assoc, List.singleton_append]
  simp only [StateT.run, bind, StateT.bind]

/-- **The rows' loop at the pair `k`**: the pass `k`, then the loop at `k + 1`. -/
theorem rowsFrom_drop (tables : List TableRust) (busForms : List (List Form))
    (constraintPowers formPowers weights : List E) (claim : E) (point : List E) (pairs : List (TableRust × ℕ))
    (rs : List (List E × List E)) {k : ℕ} (hk : k < pairs.length) (t : TState) :
    (rowsFrom tables busForms constraintPowers formPowers weights claim point (pairs.drop k) rs).run t =
      ((rowOf point pairs[k]).run t).bind fun r ↦
        (rowsFrom tables busForms constraintPowers formPowers weights claim point (pairs.drop (k + 1))
          (rs ++ [r.1])).run r.2 := by
  rw [List.drop_eq_getElem_cons hk, rowsFrom_cons]

theorem rowsFrom_end (tables : List TableRust) (busForms : List (List Form))
    (constraintPowers formPowers weights : List E) (claim : E) (point : List E) (pairs : List (TableRust × ℕ))
    (rs : List (List E × List E)) (t : TState) :
    (rowsFrom tables busForms constraintPowers formPowers weights claim point (pairs.drop pairs.length) rs).run t =
      (afterRows tables busForms constraintPowers formPowers weights claim rs).run t := by
  rw [List.drop_length, rowsFrom_nil]

theorem rowOf_run (point : List E) (table : TableRust) (height : ℕ) (t : TState) :
    (rowOf point (table, height)).run t =
      ((TM.nextScalars table.width).run t).map fun r ↦ ((point.take height, r.1), r.2) := by
  simp only [rowOf, StateT.run, bind, StateT.bind]
  cases TM.nextScalars table.width t <;> rfl

/-- **After the rows**: unless checked, `Ok(rows)`; checked, the terminal must compute and equal the claim. -/
theorem afterRows_run (tables : List TableRust) (busForms : List (List Form))
    (constraintPowers formPowers weights : List E) (claim : E) (rows : List (List E × List E)) (t : TState) :
    (afterRows tables busForms constraintPowers formPowers weights claim rows).run t =
      if t.checked then
        (termsRust tables rows busForms weights constraintPowers formPowers).bind fun term ↦
          if term = claim then some (rows, t) else none
      else some (rows, t) := by
  simp only [afterRows, TM.whenChecked, TM.checked, StateT.run, bind, StateT.bind]
  cases t.checked
  · rfl
  · cases termsRust tables rows busForms weights constraintPowers formPowers with
    | none => rfl
    | some term =>
      simp only [Option.bind_some]
      by_cases h : term = claim <;> simp [h, TM.ofOption, TM.require, StateT.bind, pure, StateT.pure]

/-- A pass of the terminal's fold: `n_constraints`, the constraints' `dot`, the forms' `dot`, the weight. -/
def termStep (constraintPowers formPowers : List E) (acc : E × ℕ)
    (x : ((TableRust × (List E × List E)) × List Form) × E) : Option (E × ℕ) := do
  let table := x.1.1.1
  let evaluations := x.1.1.2.2
  let n := table.nConstraints
  let summand ← dotRust ((constraintPowers.drop acc.2).take n) (table.constraints evaluations)
  let values ← dotRust formPowers (x.1.2.map fun form ↦ formEvaluateRust form evaluations)
  Pure.pure (acc.1 + x.2 * (summand + values), acc.2 + n)

/-- The terminal's zip: the tables, the rows, the forms, the weights. -/
abbrev zip4 (tables : List TableRust) (rows : List (List E × List E)) (busForms : List (List Form))
    (weights : List E) : List (((TableRust × (List E × List E)) × List Form) × E) :=
  ((tables.zip rows).zip busForms).zip weights

/-- The terminal's fold from the accumulator `acc` over the zipped tables `l` left. -/
def termsFrom (constraintPowers formPowers : List E) (l : List (((TableRust × (List E × List E)) × List Form) × E))
    (acc : E × ℕ) : Option (E × ℕ) :=
  l.foldlM (termStep constraintPowers formPowers) acc

theorem termsRust_eq (tables : List TableRust) (rows : List (List E × List E)) (busForms : List (List Form))
    (weights constraintPowers formPowers : List E) :
    termsRust tables rows busForms weights constraintPowers formPowers =
      (termsFrom constraintPowers formPowers (zip4 tables rows busForms weights) (0, 0)).map Prod.fst := rfl

/-- **The terminal's fold at the table `k`**: the pass `k`, then the fold from `k + 1`. -/
theorem termsFrom_drop (constraintPowers formPowers : List E)
    (l : List (((TableRust × (List E × List E)) × List Form) × E)) {k : ℕ} (hk : k < l.length) (acc : E × ℕ) :
    termsFrom constraintPowers formPowers (l.drop k) acc =
      (termStep constraintPowers formPowers acc l[k]).bind fun a ↦
        termsFrom constraintPowers formPowers (l.drop (k + 1)) a := by
  rw [List.drop_eq_getElem_cons hk, termsFrom, List.foldlM_cons]
  rfl

theorem termsFrom_end (constraintPowers formPowers : List E)
    (l : List (((TableRust × (List E × List E)) × List Form) × E)) (acc : E × ℕ) :
    termsFrom constraintPowers formPowers (l.drop l.length) acc = some acc := by
  rw [List.drop_length]
  rfl

theorem zip4_length (tables : List TableRust) (rows : List (List E × List E)) (busForms : List (List Form))
    (weights : List E) :
    (zip4 tables rows busForms weights).length =
      min (min (min tables.length rows.length) busForms.length) weights.length := by
  simp only [zip4, List.length_zip]

theorem zip4_getElem (tables : List TableRust) (rows : List (List E × List E)) (busForms : List (List Form))
    (weights : List E) {k : ℕ} (hk : k < (zip4 tables rows busForms weights).length) :
    (zip4 tables rows busForms weights)[k] =
      (((tables[k]'(by simp [zip4] at hk; omega), rows[k]'(by simp [zip4] at hk; omega)),
        busForms[k]'(by simp [zip4] at hk; omega)), weights[k]'(by simp [zip4] at hk; omega)) := by
  simp only [zip4, List.getElem_zip]

/-- The weights' update at the height `q.1` of the table `q.2`, by the coordinate `coord` and its challenge `c`. -/
def wUpd (equalityPoint : List E) (c : E) (coord : ℕ) (ws : List E) (q : ℕ × ℕ) : List E :=
  ws.modify q.2 (· * if q.1 > coord then 1 + equalityPoint.getD coord 0 + c else c)

/-- The weights' pass over the heights for the coordinate `q.2`, its challenge `q.1`. -/
def wVar (heights : List ℕ) (equalityPoint : List E) (ws : List E) (q : E × ℕ) : List E :=
  heights.zipIdx.foldl (wUpd equalityPoint q.1 q.2) ws

theorem tableWeightsRust_fold (count : ℕ) (heights : List ℕ) (equalityPoint point : List E) :
    tableWeightsRust count heights equalityPoint point =
      point.zipIdx.foldl (wVar heights equalityPoint) (List.replicate count 1) := rfl

/-- A fold over the first `k + 1` elements: the fold over the first `k`, then the element `k`. -/
theorem foldl_take_succ {α β : Type} (f : β → α → β) (b : β) (l : List α) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).foldl f b = f ((l.take k).foldl f b) l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  rfl

theorem zipIdx_getElem {α : Type} (l : List α) {k : ℕ} (hk : k < l.zipIdx.length) :
    l.zipIdx[k] = (l[k]'(by simpa using hk), k) := by
  simp only [List.getElem_zipIdx, Nat.zero_add]

theorem tableWeightsRust_length (count : ℕ) (heights : List ℕ) (equalityPoint point : List E) :
    (tableWeightsRust count heights equalityPoint point).length = count := by
  unfold tableWeightsRust
  generalize point.zipIdx = pts
  suffices ∀ ws : List E, (pts.foldl (fun weights (challenge, coord) ↦
      heights.zipIdx.foldl (fun weights (height, index) ↦
        weights.modify index (· * if height > coord then 1 + equalityPoint.getD coord 0 + challenge
          else challenge)) weights) ws).length = ws.length by
    rw [this, List.length_replicate]
  induction pts with
  | nil => intro ws; rfl
  | cons q pts ih =>
    intro ws
    obtain ⟨c, k⟩ := q
    rw [List.foldl_cons, ih]
    dsimp only
    generalize heights.zipIdx = hs
    induction hs generalizing ws with
    | nil => rfl
    | cons r hs ih' => rw [List.foldl_cons, ih', List.length_modify]

end Rv64mc.Proof.Bus.TableSumcheckW

/--
info: 'Rv64mc.Proof.Bus.TableSumcheckW.tableSumcheck_run' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.tableSumcheck_run
