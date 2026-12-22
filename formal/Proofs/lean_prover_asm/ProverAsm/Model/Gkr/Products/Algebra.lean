module

public import ProverAsm.Model.Gkr.Products.Model
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Pi

/-!
# A pair's message terms and the batched message, algebraically

`quarticSummand` on a pair of rows of a table is the pair's weight times `msg4` of the pair's line
product (`quarticSummand_table`), a pair of identity rows adds nothing (`msg4_lineProd_ones`), a
tree's message is the weighted sum of its pairs' (`msg4_treeRound`), and the coefficients on the
wire, the batched message with `c1` in place of `q(0) + q(1)`, are the specification's round
polynomial in equality mode (`wire_gkrRound`).

Every identity here holds in characteristic two only; `ring2` is `ring_nf` with the numerals read
modulo two.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-- A message scaled by a field element, lane-wise. -/
def scale (c : E) (m : Msg) : Msg := fun i ↦ c * m i

theorem scale_add (c : E) (a b : Msg) : scale c (a + b) = scale c a + scale c b := by
  funext i; simp [scale, mul_add]

theorem scale_zero (c : E) : scale c 0 = 0 := by funext i; simp [scale]

theorem scale_scale (c d : E) (m : Msg) : scale c (scale d m) = scale (c * d) m := by
  funext i; simp [scale, mul_assoc]

theorem scale_list_sum (c : E) : ∀ l : List Msg, scale c l.sum = (l.map (scale c)).sum
  | [] => scale_zero c
  | x :: l => by rw [List.sum_cons, scale_add, scale_list_sum c l, List.map_cons, List.sum_cons]

/-- A numeral of `E` is its parity. -/
theorem ofNat_charTwo (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : E) = ((n % 2 : ℕ) : E) := by
  rw [← Nat.cast_ofNat, CharP.cast_eq_mod E 2]; rfl

/-- `ring_nf` in characteristic two: the normal form's numerals read modulo two. -/
macro "ring2" : tactic => `(tactic| (ring_nf; try simp only [ofNat_charTwo, Nat.reduceMod,
  Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, add_zero, zero_add, mul_one]; try ring_nf))

/-- **A pair's message terms**: `quartic_summand` on the lines of the pair `b` of `t` (rows `2b`
and `2b + 1`) is the weight times `msg4` of the pair's line product. -/
theorem quarticSummand_table (t : Array E) (b : Nat) (w : E) :
    quarticSummand (fun c ↦ (t.getD (c.1 + 2 ^ (2 + 1) * b) 0,
      t.getD (c.1 + 2 ^ (2 + 1) * b) 0 + t.getD (c.1 + 2 ^ (2 + 1) * b + 2 ^ 2) 0)) w =
      scale w (msg4 (lineProd 2 t b)) := by
  simp only [lineProd, Nat.fold_succ, Nat.fold_zero]
  generalize 2 ^ (2 + 1) * b = B
  funext i
  fin_cases i <;>
  simp [quarticSummand, scale, msg4, mulLine, addCoeffs, scaleCoeffs] <;> ring2

/-- `quarticSummand_table` with the model's indices. -/
theorem quarticSummand_lines (t : Array E) (b : Nat) (w : E) :
    quarticSummand (LayerState.lines t b fun c ↦ t.getD (8 * b + 4 + c) 0) w =
      scale w (msg4 (lineProd 2 t b)) := by
  rw [← quarticSummand_table]
  congr 1
  funext c
  simp only [LayerState.lines, Nat.reducePow, Nat.reduceAdd, Nat.add_comm (8 * b) c.1]
  rw [show 8 * b + 4 + c.1 = c.1 + 8 * b + 4 by omega]

/-- **A pair of identity rows adds nothing.** -/
theorem msg4_lineProd_ones (t : Array E) (b : Nat) (h : ∀ c < 8, t.getD (8 * b + c) 0 = 1) :
    msg4 (lineProd 2 t b) = 0 := by
  have h' : ∀ c < 8, t.getD (c + 8 * b) 0 = 1 := fun c hc ↦ by rw [Nat.add_comm]; exact h c hc
  simp only [lineProd, Nat.fold_succ, Nat.fold_zero, Nat.reducePow, Nat.reduceAdd]
  rw [h' 0 (by omega), h' 1 (by omega), h' 2 (by omega), h' 3 (by omega), Nat.zero_add,
    show 8 * b + 4 = 4 + 8 * b by omega, show 1 + 8 * b + 4 = 5 + 8 * b by omega,
    show 2 + 8 * b + 4 = 6 + 8 * b by omega, show 3 + 8 * b + 4 = 7 + 8 * b by omega,
    h' 4 (by omega), h' 5 (by omega), h' 6 (by omega), h' 7 (by omega)]
  funext i
  fin_cases i <;> simp [msg4, mulLine, addCoeffs, scaleCoeffs] <;> ring2

/-- **A tree's message is the weighted sum of its pairs'.** -/
theorem msg4_treeRound (t : Array E) (rest : List E) :
    msg4 (treeRound t rest) = ∑ b ∈ Finset.range (2 ^ rest.tail.length),
      scale ((eqTable rest.tail).getD b 0) (msg4 (lineProd 2 t b)) := by
  funext i
  rw [Finset.sum_apply, msg4, getD_treeRound, getD_treeRound, getD_treeRound, getD_treeRound]
  simp only [scale, msg4]
  fin_cases i <;> simp [Finset.sum_add_distrib, mul_add]

private theorem drop_one_of_length (l : List E) (h : l.length = 5) :
    l.drop 1 = [l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0] := by
  match l, h with
  | [_, _, _, _, _], _ => rfl

/-- **The wire's coefficients**: the batched message with `c1` in place of `q(0) + q(1)` is the
specification's radix-four round polynomial in equality mode, from the trees' messages. -/
theorem wire_gkrRound (c x : E) (st : GkrFold) :
    let m := batch ![msg4 (treeRound st.t₀ st.rest), msg4 (treeRound st.t₁ st.rest),
      msg4 (treeRound st.t₂ st.rest)] c
    [m 0 + m 1 + m 2 + m 3, m 1, m 2, m 3] = wire (some x) (gkrRound 2 c st) := by
  intro m
  rw [wire, gkrRound_two, drop_one_of_length _ (by
    simp only [length_addCoeffs, scaleCoeffs, List.length_map, length_treeRound, max_self])]
  simp only [getD_addCoeffs, getD_scaleCoeffs]
  simp [m, batch, msg4]
  ring2

end ProverAsm.Model.Gkr

end
