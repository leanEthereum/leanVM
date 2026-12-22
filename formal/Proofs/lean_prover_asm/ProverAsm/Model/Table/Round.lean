module

public import ProverAsm.Model.Table.FoldSpec
public import ProverAsm.Model.Table.Mle
import Mathlib.Tactic.Ring

/-!
# The specification's round, table by table

For a table's folded columns `G` and its form `terms`, `sig zeta terms G k` is its rows summed
against the equality weights of `ζ_{<k}`. An active table's polynomial `A` in the round binding
`m` satisfies `(1 + ζ_m)·A(0) + ζ_m·A(1) = sig (m + 1)` (`activePoly_split`) and, after the fold
at `c`, `A(c) = sig m` of the folded columns (`activePoly_fold`); its coefficients are the model's
message (`activePoly_coeffs`). Hence the round polynomials chain: `R_m(c) = R_{m-1}(0) +
R_{m-1}(1)` (`tableRound_chain`, in `Chain.lean`).
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- A table's rows: column `i` at row `y`. -/
def rowsOf (G : Array (Array E)) : Nat → Nat → E := fun y i ↦ (G.getD i #[]).getD y 0

/-- A table's rows summed against the equality weights of `ζ_{<k}`. -/
def sig (zeta : List E) (terms : List (List Nat × E)) (G : Array (Array E)) (k : Nat) : E :=
  ∑ y ∈ Finset.range (2 ^ k), (eqTable (zeta.take k)).getD y 0 * (Form.mk terms).evaluate (rowsOf G y)

theorem add_add_self_left (a b : E) : a + (b + a) = b := by grind

/-! ## Polynomials of sums -/

theorem polyEval_replicate_zero (k : Nat) (x : E) : polyEval (List.replicate k 0) x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, polyEval, List.foldr_cons] at ih ⊢; rw [ih]; ring

theorem polyEval_sumCoeffs (k n : Nat) (v : Nat → List E) (x : E) :
    polyEval (sumCoeffs k n v) x = ∑ i ∈ Finset.range n, polyEval (v i) x := by
  unfold sumCoeffs
  induction n with
  | zero => simp [polyEval_replicate_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyEval_addCoeffs, ih,
      Finset.sum_range_succ]

theorem polyEval_activePoly (terms : List (List Nat × E)) (F : Array (Array E)) (eqm : Array E)
    (half : Nat) (x : E) :
    polyEval (activePoly terms F eqm half) x = ∑ y ∈ Finset.range half,
      eqm.getD y 0 * (Form.mk terms).evaluate fun i ↦ rowsOf F y i + x * (rowsOf F (y + half) i + rowsOf F y i) := by
  unfold activePoly
  rw [polyEval_sumCoeffs]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [polyEval_scaleCoeffs, polyEval_formPoly]
  rfl

/-! ## An active table -/

theorem activePoly_split (zeta : List E) (terms : List (List Nat × E)) (F : Array (Array E))
    {m : Nat} (hm : m < zeta.length) :
    (1 + zeta.getD m 0) * polyEval (activePoly terms F (eqTable (zeta.take m)) (2 ^ m)) 0 +
      zeta.getD m 0 * polyEval (activePoly terms F (eqTable (zeta.take m)) (2 ^ m)) 1 =
      sig zeta terms F (m + 1) := by
  have hl : (zeta.take m).length = m := by simp; omega
  rw [polyEval_activePoly, polyEval_activePoly, sig, take_succ_eq hm, pow_succ, mul_two,
    Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [getD_eqTable_low _ _ (by rw [hl]; exact Finset.mem_range.1 hy)]
    simp only [zero_mul, add_zero]
    ring
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have := getD_eqTable_high (zeta.take m) (zeta.getD m 0) (y := y)
      (by rw [hl]; exact Finset.mem_range.1 hy)
    rw [hl] at this
    rw [add_comm (2 ^ m) y, this]
    simp only [one_mul, add_add_self_left]
    ring

theorem getD_map_lt {α β : Type} (F : Array α) (g : α → β) (d : α) (d' : β) {i : Nat}
    (hi : i < F.size) : (F.map g).getD i d' = g (F.getD i d) := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem rowsOf_map_foldHigh (F : Array (Array E)) (c : E) {m : Nat}
    (hF : ∀ i < F.size, (F.getD i #[]).size = 2 ^ (m + 1)) {y : Nat} (hy : y < 2 ^ m) (i : Nat) :
    rowsOf (F.map (foldHigh c)) y i = rowsOf F y i + c * (rowsOf F (y + 2 ^ m) i + rowsOf F y i) := by
  unfold rowsOf
  by_cases hi : i < F.size
  · have hs : (F.getD i #[]).size / 2 = 2 ^ m := by rw [hF i hi, pow_succ]; simp
    rw [getD_map_lt F (foldHigh c) #[] #[] hi]
    have := getD_foldHigh c (F.getD i #[]) (x := y) (by rw [hs]; exact hy)
    rwa [hs] at this
  · have h1 : (F.map (foldHigh c)).getD i #[] = #[] := by
      simp [Array.getD_eq_getD_getElem?, hi]
    have h2 : F.getD i #[] = #[] := by simp [Array.getD_eq_getD_getElem?, hi]
    simp [h1, h2]

theorem activePoly_fold (zeta : List E) (terms : List (List Nat × E)) (F : Array (Array E))
    {m : Nat} (hF : ∀ i < F.size, (F.getD i #[]).size = 2 ^ (m + 1)) (c : E) :
    polyEval (activePoly terms F (eqTable (zeta.take m)) (2 ^ m)) c =
      sig zeta terms (F.map (foldHigh c)) m := by
  rw [polyEval_activePoly, sig]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  congr 2
  funext i
  rw [rowsOf_map_foldHigh F c hF (Finset.mem_range.1 hy)]

/-- An active table's polynomial's coefficients: the model's message at `0` (`a₀`), the sum of
all three (its value at `1`), and the quadratic one. -/
theorem activePoly_coeffs {s : Summand} {terms : List (List Nat × E)} (hr : Represents s terms)
    (F : Array (Array E)) (eqm : Array E) (half : Nat) :
    (activePoly terms F eqm half).length = 3 ∧
    (activePoly terms F eqm half).getD 0 0 = (msgSem s (rowsOf F) eqm half false).1 ∧
    (activePoly terms F eqm half).getD 0 0 + (activePoly terms F eqm half).getD 1 0 +
      (activePoly terms F eqm half).getD 2 0 = (msgSem s (rowsOf F) eqm half true).1 ∧
    (activePoly terms F eqm half).getD 2 0 = (msgSem s (rowsOf F) eqm half false).2 := by
  have hl := fun x ↦ (formPoly_line hr (rowLine F half x)).1
  refine ⟨length_sumCoeffs _ _ _ fun x _ ↦ by unfold scaleCoeffs; simpa using hl x, ?_, ?_, ?_⟩
  · simp only [activePoly, getD_sumCoeffs, getD_scaleCoeffs, msgSem]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(formPoly_line hr (rowLine F half x)).2.1]
    rfl
  · simp only [activePoly, getD_sumCoeffs, getD_scaleCoeffs, msgSem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨_, h0, h1, h2⟩ := formPoly_line hr (rowLine F half x)
    rw [h0, h1, h2]
    have : (fun i ↦ (rowLine F half x i).1 + (rowLine F half x i).2) = rowsOf F (x + half) := by
      funext i; simp only [rowLine, rowsOf]; exact add_add_self_left _ _
    simp only [this, ite_true]
    have hc : ∀ a b : E, a + (b + a) = b := add_add_self_left
    grind
  · simp only [activePoly, getD_sumCoeffs, getD_scaleCoeffs, msgSem]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(formPoly_line hr (rowLine F half x)).2.2.2]
    congr 2
    funext i
    simp only [rowLine, rowsOf]
    ring

end ProverAsm.Model.Table

end
