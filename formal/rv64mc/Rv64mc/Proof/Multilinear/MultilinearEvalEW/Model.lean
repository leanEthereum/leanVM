/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEW.Model

  `Model.multilinearEvalRust` as `multilinear_eval::<E>`'s loops run it: the table after `t` coordinates (`curT`),
  a pass `j` pairs in (`stepJ`, the in-place folds `cur[i] = cur[2 i] + s.mul(cur[2 i] + cur[2 i + 1])` so far), the
  entries a pass has not reached yet (`stepJ_getD_ge`), the lengths (`length_curT`), and the result
  (`eval_eq`).

  ## Main definitions

  * `curT`, `stepJ`

  ## Main results

  * `stepJ_succ`, `length_stepJ`, `stepJ_getD_ge`, `curT_succ`, `length_curT`, `eval_eq`
-/

import Rv64mc.Model.Multilinear

namespace Rv64mc.Proof.Multilinear.MultilinearEvalEW

open LeanVM.Parameters Rv64mc.Model

/-- The table after the first `t` coordinates. -/
def curT (mle pt : List E) (t : Nat) : List E := (pt.take t).foldl mlePass mle

/-- A pass `j` pairs in, with scaler `s`. -/
def stepJ (s : Scaler) (cur : List E) (j : Nat) : List E := (List.range j).foldl (mleStep s) cur

theorem stepJ_zero (s : Scaler) (cur : List E) : stepJ s cur 0 = cur := rfl

theorem stepJ_succ (s : Scaler) (cur : List E) (j : Nat) : stepJ s cur (j + 1) = mleStep s (stepJ s cur j) j := by
  simp only [stepJ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_stepJ (s : Scaler) (cur : List E) (j : Nat) : (stepJ s cur j).length = cur.length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stepJ_succ, mleStep, List.length_set, ih]

/-- A pass does not reach the entries at or after its index. -/
theorem stepJ_getD_ge (s : Scaler) (cur : List E) {j i : Nat} (h : j ≤ i) :
    (stepJ s cur j).getD i 0 = cur.getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stepJ_succ, mleStep, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
      ih (by omega)]

/-- The pass, as the loop computes it. -/
theorem mlePass_eq (cur : List E) (r : E) :
    mlePass cur r = (stepJ (Scaler.new r (cur.length / 2)) cur (cur.length / 2)).take (cur.length / 2) := rfl

theorem curT_succ (mle pt : List E) {t : Nat} (ht : t < pt.length) :
    curT mle pt (t + 1) = mlePass (curT mle pt t) pt[t] := by
  simp only [curT, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem length_mlePass (cur : List E) (r : E) : (mlePass cur r).length = cur.length / 2 := by
  rw [mlePass_eq, List.length_take, length_stepJ]; omega

theorem length_curT {mle pt : List E} (h : mle.length = 2 ^ pt.length) {t : Nat} (ht : t ≤ pt.length) :
    (curT mle pt t).length = 2 ^ (pt.length - t) := by
  induction t with
  | zero => simpa [curT] using h
  | succ t ih =>
    rw [curT_succ _ _ (by omega), length_mlePass, ih (by omega),
      show pt.length - t = pt.length - (t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

theorem pow_pred {k : Nat} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]

/-- **The result** of a table of the right size: entry `0` after every coordinate. -/
theorem eval_eq {mle pt : List E} (h : pt.length < 64 ∧ mle.length = 2 ^ pt.length) :
    multilinearEvalRust mle pt = some ((curT mle pt pt.length).getD 0 0) := by
  rw [multilinearEvalRust, ite_eq_left h, curT, List.take_length]

end Rv64mc.Proof.Multilinear.MultilinearEvalEW
