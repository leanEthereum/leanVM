module

public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverAsm.Model.KeccakGkr.Layer.Basic

/-!
# The rounds' algebra

The identities by which the Rust's rounds give a quadratic round polynomial's coefficients:

* `roundCoefficients_eq`: `round_coefficients` recovers the linear coefficient from the values at
  `0` and infinity and the claim `(1 + r)·h(0) + r·h(1)`, when `r ≠ 0`;
* `skipFold_entry`: `skipFold`'s update is the quadratic at the challenge, from its values at
  `0`, `1` and infinity;
* `fRow_line`, `qRow_line`, `quad_at`: a pass's summand `F` and its quadratic part `Q` on a line
  of rows, which `Quad::at` reads off the sums of a quad of rows.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Round polynomials -/

theorem polyEval_three (c0 c1 c2 x : E) : polyEval [c0, c1, c2] x = c0 + x * c1 + x ^ 2 * c2 := by
  simp only [polyEval, List.foldr_cons, List.foldr_nil]
  ring

/-- **`round_coefficients`**: from `h(0) = c0`, `h(∞) = c2` and the claim
`(1 + r)·h(0) + r·h(1) = c0 + r·(c1 + c2)`, the coefficients, when `r ≠ 0`. -/
theorem roundCoefficients_eq {c0 c1 c2 r value : E} (hr : r ≠ 0)
    (hv : value = (1 + r) * polyEval [c0, c1, c2] 0 + r * polyEval [c0, c1, c2] 1) :
    roundCoefficients c0 c2 value r = [c0, c1, c2] := by
  have hv' : value + c0 = r * (c1 + c2) := by
    rw [hv, polyEval_three, polyEval_three]; ring2
  simp only [roundCoefficients, hv', List.cons.injEq, and_true, true_and]
  rw [mul_comm r, mul_assoc, mul_inv_cancel₀ hr, mul_one, add_assoc, add_self_E, add_zero]

/-- **`skipFold`'s update** is the quadratic at the challenge, from its values at `0`, `1` and
infinity. -/
theorem skipFold_entry (p0 p1 p2 c : E) :
    p0 + c * (p0 + (p0 + p1 + p2)) + (c * c + c) * p2 = polyEval [p0, p1, p2] c := by
  rw [polyEval_three]; ring2

/-! ## A pass's summand on a line of rows -/

/-- A pass's summand on a row: `F(t) = Σ_j (w_j·t[j+1] + c_j)·t[j+2]`. -/
def fRow (rd : RoundData) (t : ℕ → E) : E :=
  ∑ j ∈ Finset.range keccakBits,
    (rd.weights.getD j 0 * t (keccakAlong j 1) + rd.constant j) * t (keccakAlong j 2)

/-- Its quadratic part: `Q(t) = Σ_j w_j·t[j+1]·t[j+2]`. -/
def qRow (rd : RoundData) (t : ℕ → E) : E :=
  ∑ j ∈ Finset.range keccakBits, rd.weights.getD j 0 * t (keccakAlong j 1) * t (keccakAlong j 2)

/-- `F` on the line `X + r·Y`. -/
theorem fRow_line (rd : RoundData) (X Y : ℕ → E) (r : E) :
    fRow rd (fun i ↦ X i + r * Y i) =
      fRow rd X + r * (fRow rd (fun i ↦ X i + Y i) + fRow rd X + qRow rd Y) + r ^ 2 * qRow rd Y := by
  simp only [fRow, qRow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring2

/-- `Q` on the line `X + r·Y`. -/
theorem qRow_line (rd : RoundData) (X Y : ℕ → E) (r : E) :
    qRow rd (fun i ↦ X i + r * Y i) =
      qRow rd X + r * (qRow rd (fun i ↦ X i + Y i) + qRow rd X + qRow rd Y) + r ^ 2 * qRow rd Y := by
  simp only [qRow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring2

/-- A row as a function. -/
def rowFn (t : Row) : ℕ → E := fun i ↦ t.getD i 0

/-- **`quad_sums`** are `F` and `Q` on the quad's rows and their sums. -/
theorem quadSums_eq (rd : RoundData) (t : Fin 4 → Row) :
    quadSums rd t 0 = fRow rd (rowFn (t 0)) ∧
    quadSums rd t 1 = qRow rd (fun i ↦ rowFn (t 0) i + rowFn (t 1) i) ∧
    quadSums rd t 2 = fRow rd (rowFn (t 2)) ∧
    quadSums rd t 3 = qRow rd (fun i ↦ rowFn (t 2) i + rowFn (t 3) i) ∧
    quadSums rd t 4 = fRow rd (rowFn (t 1)) ∧
    quadSums rd t 5 = qRow rd (fun i ↦ rowFn (t 0) i + rowFn (t 2) i) ∧
    quadSums rd t 6 = qRow rd (fun i ↦ rowFn (t 1) i + rowFn (t 3) i) ∧
    quadSums rd t 7 = qRow rd (fun i ↦ rowFn (t 0) i + rowFn (t 2) i + (rowFn (t 1) i + rowFn (t 3) i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [quadSums, fRow, qRow, rowFn, sumRange_eq] <;>
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`Quad::at`**: on a quad of rows `R`, the next round's summand at `A = R0 + r·(R0 + R1)` and
its quadratic part at `A + B`, `B = R2 + r·(R2 + R3)`. -/
theorem quad_at (rd : RoundData) (R : Fin 4 → ℕ → E) (r : E) :
    (⟨fRow rd (R 0), fRow rd (R 1), qRow rd (fun i ↦ R 0 i + R 1 i),
        qRow rd (fun i ↦ R 0 i + R 2 i), qRow rd (fun i ↦ R 1 i + R 3 i),
        qRow rd (fun i ↦ R 0 i + R 2 i + (R 1 i + R 3 i))⟩ : Quad).at r =
      (fRow rd (fun i ↦ R 0 i + r * (R 0 i + R 1 i)),
        qRow rd (fun i ↦ R 0 i + r * (R 0 i + R 1 i) + (R 2 i + r * (R 2 i + R 3 i)))) := by
  have hA := fRow_line rd (R 0) (fun i ↦ R 0 i + R 1 i) r
  have hB := qRow_line rd (fun i ↦ R 0 i + R 2 i) (fun i ↦ R 0 i + R 2 i + (R 1 i + R 3 i)) r
  have e1 : (fun i ↦ R 0 i + (R 0 i + R 1 i)) = R 1 := by funext i; ring2
  have e2 : (fun i ↦ R 0 i + R 2 i + (R 0 i + R 2 i + (R 1 i + R 3 i))) =
      fun i ↦ R 1 i + R 3 i := by funext i; ring2
  have e3 : (fun i ↦ R 0 i + r * (R 0 i + R 1 i) + (R 2 i + r * (R 2 i + R 3 i))) =
      fun i ↦ R 0 i + R 2 i + r * (R 0 i + R 2 i + (R 1 i + R 3 i)) := by funext i; ring
  rw [e1] at hA
  rw [e2] at hB
  simp only [Quad.at, Prod.mk.injEq, e3, hA, hB]
  constructor <;> ring

end

end ProverAsm.Model.KeccakGkr.Layer
