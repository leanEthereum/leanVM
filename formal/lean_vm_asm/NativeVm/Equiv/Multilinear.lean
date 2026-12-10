module

public import NativeVm.Equiv.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The statement's multilinear evaluations as sums

The statement's points are lists, the first coordinate on the lowest bit of an index. Here:

* `eqAt pt w`, the equality weight of index `w` at `pt`, coordinate by coordinate from the first;
  `eqKernel_getD`: the statement's `eqKernel pt` lists it for `w < 2^|pt|`; `eqAt_append`: a
  point split in two;
* `multilinearEval_eq`: the statement's evaluation of a table of `2^|pt|` entries is the
  equality-weighted sum of its entries;
* `eqEval_selectorPoint`: the equality polynomial at the corner of index `b` is `eqAt · b`.
-/

@[expose] public section

namespace NativeVm.Equiv

open LeanVM.Parameters LeanVM.Protocol Finset

/-! ## Equality weights -/

/-- The equality weight of index `w` at the point `pt`, the first coordinate on the lowest bit. -/
def eqAt : List E → ℕ → E
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2)

@[simp] theorem eqAt_nil (w : ℕ) : eqAt [] w = 1 := rfl

theorem eqAt_cons (r : E) (rs : List E) (w : ℕ) :
    eqAt (r :: rs) w = (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2) := rfl

/-- Only the low `|pt|` bits matter. -/
theorem eqAt_mod : ∀ (pt : List E) (w : ℕ), eqAt pt w = eqAt pt (w % 2 ^ pt.length)
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAt_cons, eqAt_cons, List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2,
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← eqAt_mod rs]

/-- A point split in two. -/
theorem eqAt_append : ∀ (a b : List E) (w : ℕ),
    eqAt (a ++ b) w = eqAt a w * eqAt b (w / 2 ^ a.length)
  | [], b, w => by simp
  | r :: a, b, w => by
    rw [List.cons_append, eqAt_cons, eqAt_cons, eqAt_append a b, List.length_cons, pow_succ,
      Nat.div_div_eq_div_mul, mul_comm (2 ^ a.length) 2, mul_assoc]

theorem sum_range_two_mul (n : ℕ) (F : ℕ → E) :
    ∑ w ∈ range (2 * n), F w = ∑ w ∈ range n, (F (2 * w) + F (2 * w + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- Sums over the cube of `m + 1` coordinates split on the first. -/
theorem sum_cube_succ (m : ℕ) (F : ℕ → E) :
    ∑ w ∈ range (2 ^ (m + 1)), F w = ∑ w ∈ range (2 ^ m), (F (2 * w) + F (2 * w + 1)) := by
  rw [Nat.pow_succ', sum_range_two_mul]

/-! ## `eqKernel` -/

theorem eqKernel_snoc (l : List E) (r : E) :
    Verifier.eqKernel (l ++ [r]) =
      (Verifier.eqKernel l).map (· * (1 + r)) ++ (Verifier.eqKernel l).map (· * r) := by
  simp only [Verifier.eqKernel, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem eqKernel_length (pt : List E) : (Verifier.eqKernel pt).length = 2 ^ pt.length := by
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton pt r ih =>
    rw [eqKernel_snoc, List.length_append, List.length_map, List.length_map, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

theorem getD_append_left {l l' : List E} {w : ℕ} (h : w < l.length) :
    (l ++ l').getD w 0 = l.getD w 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {l l' : List E} {w : ℕ} (h : l.length ≤ w) :
    (l ++ l').getD w 0 = l'.getD (w - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_map_mul (l : List E) (c : E) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp

/-- **`eqKernel` lists the equality weights.** -/
theorem eqKernel_getD : ∀ (pt : List E) (w : ℕ),
    (Verifier.eqKernel pt).getD w 0 = if w < 2 ^ pt.length then eqAt pt w else 0 := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil =>
    intro w
    rcases w with _ | w
    · rfl
    · simp [Verifier.eqKernel, List.getD_eq_getElem?_getD]
  | append_singleton pt r ih =>
    intro w
    have hlen := eqKernel_length pt
    rw [eqKernel_snoc, List.length_append, List.length_singleton, eqAt_append]
    by_cases hw : w < 2 ^ pt.length
    · rw [getD_append_left (by simpa [hlen] using hw), getD_map_mul, ih,
        ite_eq_left_of_eq_true _ _ (eq_true hw),
        ite_eq_left_of_eq_true _ _ (eq_true (by rw [pow_succ]; omega)), Nat.div_eq_of_lt hw]
      simp [eqAt]
    · rw [getD_append_right (by simp [hlen]; omega), List.length_map, hlen,
        getD_map_mul, ih]
      by_cases hw2 : w < 2 ^ (pt.length + 1)
      · have hq : w / 2 ^ pt.length = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ] at hw2; omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw2), hq,
          ite_eq_left_of_eq_true _ _ (eq_true (by rw [pow_succ] at hw2; omega)), eqAt_mod pt w,
          eqAt_mod pt (w - 2 ^ pt.length), ← Nat.mod_eq_sub_mod (by omega)]
        simp [eqAt]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw2),
          ite_eq_right_of_eq_false _ _ (eq_false (by rw [pow_succ] at hw2; omega)), zero_mul]

/-! ## The statement's evaluations -/

theorem foldPairs_getD (r : E) : ∀ (l : List E) (w : ℕ), 2 * w + 1 < l.length →
    (Verifier.foldPairs r l).getD w 0 = l.getD (2 * w) 0 * (1 + r) + l.getD (2 * w + 1) 0 * r
  | a :: b :: rest, 0, _ => by simp [Verifier.foldPairs]
  | a :: b :: rest, w + 1, h => by
    have e1 : 2 * (w + 1) = 2 * w + 1 + 1 := by ring
    rw [e1]
    simp only [Verifier.foldPairs, List.getD_cons_succ]
    exact foldPairs_getD r rest w (by simp at h; omega)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h

theorem foldPairs_length (r : E) : ∀ l : List E, (Verifier.foldPairs r l).length = l.length / 2
  | a :: b :: rest => by
    simp only [Verifier.foldPairs, List.length_cons, foldPairs_length r rest]; omega
  | [] => rfl
  | [_] => by simp [Verifier.foldPairs]

/-- **The statement's `multilinearEval`** of a table of `2^|pt|` entries is its
equality-weighted sum. -/
theorem multilinearEval_eq : ∀ (pt mle : List E), mle.length = 2 ^ pt.length →
    Verifier.multilinearEval mle pt = ∑ w ∈ range (2 ^ pt.length), eqAt pt w * mle.getD w 0
  | [], mle, h => by
    rcases mle with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp [Verifier.multilinearEval]
    · simp at h
  | r :: rs, mle, h => by
    have hl : (Verifier.foldPairs r mle).length = 2 ^ rs.length := by
      rw [foldPairs_length, h, List.length_cons, pow_succ]; omega
    have step : Verifier.multilinearEval mle (r :: rs) =
        Verifier.multilinearEval (Verifier.foldPairs r mle) rs := rfl
    rw [step, multilinearEval_eq rs _ hl, List.length_cons, sum_cube_succ]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [foldPairs_getD r mle w (by rw [h, List.length_cons, pow_succ]; omega), eqAt_cons,
      eqAt_cons]
    have h1 : 2 * w % 2 = 0 := by omega
    have h2 : (2 * w + 1) % 2 = 1 := by omega
    have h3 : 2 * w / 2 = w := by omega
    have h4 : (2 * w + 1) / 2 = w := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false]
    ring

/-! ## Corners -/

theorem foldl_mul_eq (c : E) (l : List E) : l.foldl (· * ·) c = c * l.foldl (· * ·) 1 := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (1 * a)]; ring

theorem selectorPoint_succ (b H : ℕ) :
    Verifier.selectorPoint b (H + 1) =
      Verifier.eOfNat (b % 2) :: Verifier.selectorPoint (b / 2) H := by
  unfold Verifier.selectorPoint
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 2
  funext k
  simp only [Function.comp_apply, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [Nat.pow_succ']

/-- **The equality polynomial at a corner** is the equality weight of its index. -/
theorem eqEval_selectorPoint : ∀ (high : List E) (b : ℕ),
    Verifier.eqEval (Verifier.selectorPoint b high.length) high = eqAt high b
  | [], b => rfl
  | r :: rs, b => by
    rw [List.length_cons, selectorPoint_succ, eqAt_cons, ← eqEval_selectorPoint rs (b / 2)]
    unfold Verifier.eqEval
    rw [List.zipWith_cons_cons, List.foldl_cons, foldl_mul_eq, one_mul]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h]
      simp [Verifier.eOfNat, K.ofBits]
    · rw [h]
      simp only [ite_true]
      have : Verifier.eOfNat 1 = 1 := rfl
      rw [this, CharTwo.add_self_eq_zero, zero_add]

end NativeVm.Equiv
