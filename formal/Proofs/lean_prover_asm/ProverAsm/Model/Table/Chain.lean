module

public import ProverAsm.Model.Table.Round
import Mathlib.Tactic.Ring

/-!
# The specification's round polynomial: coefficients and chaining

`tableRound_coeffs`: the round polynomial's four coefficients from the active tables' weighted
polynomials (`W j`) and the waiting tables' weighted sums (`U`). `tableRound_chain`: the round
polynomial at the challenge is the next round's sum at `0` and `1`.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

section

variable (zeta : List E) (logs : List Nat) (terms : Array (List (List Nat × E))) (sigma : Array E)

/-- Table `t`'s polynomial in the round of the state `st`. -/
abbrev tp (st : TableState) (t : Nat) : List E :=
  tablePoly zeta (st.free - 1) (eqTable (zeta.take (st.free - 1))) (logs.getD t 0)
    (st.weights.getD t 0) (sigma.getD t 0) (terms.getD t []) (st.cols.getD t #[])

/-- Table `t`'s active polynomial in the round of the state `st`. -/
abbrev ap (st : TableState) (t : Nat) : List E :=
  activePoly (terms.getD t []) (st.cols.getD t #[]) (eqTable (zeta.take (st.free - 1)))
    (2 ^ (st.free - 1))

/-- The active tables' weighted polynomials' coefficient `j`. -/
def W (st : TableState) (j : Nat) : E :=
  ∑ t ∈ Finset.range 6, if st.free - 1 < logs.getD t 0 then
    st.weights.getD t 0 * (ap zeta terms st t).getD j 0 else 0

/-- The waiting tables' weighted sums. -/
def U (st : TableState) : E :=
  ∑ t ∈ Finset.range 6, if st.free - 1 < logs.getD t 0 then 0 else
    st.weights.getD t 0 * sigma.getD t 0

/-- Every table's form has degree at most two. -/
def Deg2 : Prop := ∀ t < 6, ∀ term ∈ terms.getD t [], term.1.length ≤ 2

theorem length_ap (hd : Deg2 terms) (st : TableState) {t : Nat} (ht : t < 6) :
    (ap zeta terms st t).length = 3 :=
  length_sumCoeffs _ _ _ fun x _ ↦ by
    unfold scaleCoeffs; simpa using length_formPoly _ _ (hd t ht)

theorem length_tableRound (hd : Deg2 terms) (st : TableState) :
    (tableRound zeta logs terms sigma st).length = 4 := by
  refine length_sumCoeffs _ _ _ fun t ht ↦ ?_
  unfold tablePoly
  split
  · simp
  · have := length_ap zeta terms hd st ht
    simp only [ap] at this
    unfold mulLine scaleCoeffs
    rw [length_addCoeffs, List.length_map, List.length_cons, List.length_map, this]
    simp

theorem tp_getD (st : TableState) (t j : Nat) :
    (tp zeta logs terms sigma st t).getD j 0 =
      if st.free - 1 < logs.getD t 0 then
        (1 + zeta.getD (st.free - 1) 0) * (st.weights.getD t 0 * (ap zeta terms st t).getD j 0) +
          (if j = 0 then 0 else st.weights.getD t 0 * (ap zeta terms st t).getD (j - 1) 0)
      else if j = 1 then st.weights.getD t 0 * sigma.getD t 0 else 0 := by
  unfold tp tablePoly
  by_cases h : logs.getD t 0 ≤ st.free - 1
  · simp only [h, ↓reduceIte, show ¬(st.free - 1 < logs.getD t 0) by omega]
    rcases j with _ | _ | j <;> simp
  · simp only [h, ↓reduceIte, show st.free - 1 < logs.getD t 0 by omega, getD_mulLine]
    split_ifs <;> simp only [ap] <;> ring

theorem tableRound_coeffs (st : TableState) (j : Nat) :
    (tableRound zeta logs terms sigma st).getD j 0 =
      (if j = 1 then U logs sigma st else 0) +
        (1 + zeta.getD (st.free - 1) 0) * W zeta logs terms st j +
        (if j = 0 then 0 else W zeta logs terms st (j - 1)) := by
  unfold tableRound
  rw [getD_sumCoeffs, Finset.sum_congr rfl fun t _ ↦ tp_getD zeta logs terms sigma st t j]
  rcases j with _ | _ | j
  · simp only [W, ite_true, ite_false, show ¬((0 : Nat) = 1) by decide, zero_add, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  · simp only [U, W, ite_true, ite_false, show ¬((0 + 1 : Nat) = 0) by decide, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  · simp only [W, ite_false, show ¬(j + 1 + 1 = 1) by omega, show ¬(j + 1 + 1 = 0) by omega,
      zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp

/-- A list of four coefficients on the wire of a plain round. -/
theorem wire_none_four {L : List E} (h : L.length = 4) :
    wire none L = [L.getD 0 0, L.getD 2 0, L.getD 3 0] := by
  match L, h with
  | [a, b, c, d], _ => rfl

theorem polyEval_four {L : List E} (h : L.length = 4) (x : E) :
    polyEval L x = L.getD 0 0 + L.getD 1 0 * x + L.getD 2 0 * (x * x) + L.getD 3 0 * (x * x * x) := by
  match L, h with
  | [a, b, c, d], _ => simp [polyEval]; ring

theorem polyEval_line (a x : E) : polyEval [0, a] x = a * x := by simp [polyEval]

/-! ## Chaining -/

theorem getD_ofFn6 {α : Type} (f : Fin 6 → α) {t : Nat} (ht : t < 6) (d : α) :
    (Array.ofFn f).getD t d = f ⟨t, ht⟩ := by
  simp [Array.getD_eq_getD_getElem?, ht]

theorem tableRound_chain (st : TableState) (c : E) (hm : 2 ≤ st.free)
    (hz : st.free - 1 < zeta.length)
    (hsize : ∀ t < 6, st.free - 1 < logs.getD t 0 →
      ∀ i < (st.cols.getD t #[]).size, ((st.cols.getD t #[]).getD i #[]).size = 2 ^ st.free)
    (hσ : ∀ t < 6, logs.getD t 0 = st.free - 1 →
      sigma.getD t 0 = sig zeta (terms.getD t []) (st.cols.getD t #[]) (logs.getD t 0)) :
    polyEval (tableRound zeta logs terms sigma st) c =
      polyEval (tableRound zeta logs terms sigma (tableFold zeta logs st c)) 0 +
        polyEval (tableRound zeta logs terms sigma (tableFold zeta logs st c)) 1 := by
  obtain ⟨cols, weights, f⟩ := st
  simp only at hm hz hsize hσ
  obtain ⟨m, rfl⟩ : ∃ m, f = m + 2 := ⟨f - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega] at hz hsize hσ
  unfold tableRound
  simp only [polyEval_sumCoeffs, ← Finset.sum_add_distrib, tableFold,
    show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht := Finset.mem_range.1 ht
  simp only [getD_ofFn6 _ ht]
  set h := logs.getD t 0
  set w := weights.getD t 0
  set F := cols.getD t #[]
  have hzm : m < zeta.length := by omega
  unfold tablePoly tableFactor
  by_cases h1 : h ≤ m
  · -- waiting in both rounds
    have h2 : h ≤ m + 1 := by omega
    simp only [h1, h2, ite_true, show ¬(m + 1 < h) by omega, ite_false, polyEval_line]
    ring
  · by_cases h3 : h = m + 1
    · -- joins in the next round
      simp only [h1, show h ≤ m + 1 by omega, ite_true, ite_false, show ¬(m + 1 < h) by omega,
        polyEval_line, polyEval_mulLine]
      have hs := hσ t ht h3
      rw [show logs.getD t 0 = m + 1 from h3] at hs
      rw [hs, ← activePoly_split zeta _ F hzm]
      grind
    · -- active in both rounds
      have hF := hsize t ht (by omega)
      simp only [h1, show ¬(h ≤ m + 1) by omega, ite_false, show m + 1 < h by omega, ite_true,
        polyEval_mulLine]
      rw [activePoly_fold zeta _ F hF c, ← activePoly_split zeta _ _ hzm]
      grind

end

end ProverAsm.Model.Table

end
