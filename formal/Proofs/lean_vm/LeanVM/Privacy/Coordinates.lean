module

public import Common.FieldLaws
public import Spec.Prover.Script
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Reconstructing the two sumchecks in one layer

The equality rounds send the two nonconstant coefficients of a quadratic. A pair of
endpoints and the next claim recover them. For the first round one endpoint suffices
when the incoming claim is already known.

The plain rounds send a constant, a quadratic and a cubic coefficient. The positive
powers after translation and the next claim recover all four coefficients. A known
nonzero root of the translated polynomial saves one more entry.

All equations use the prover's `wire` and the verifier's field and polynomial convention.
They concern exact reconstruction on one tape. They assign no distribution to the data.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

noncomputable section

/-- The two scalars that the verifier reads after removing the equality factor. -/
theorem read_pack (v r : E) : sumcheckRoundPoly 3 v (some r) =
    .read fun b ↦ .read fun c ↦ .ret [v + r * sumE [b, c], b, c] := rfl

/-- The three scalars that the verifier reads for an ordinary cubic. -/
theorem read_position (v : E) : sumcheckRoundPoly 4 v none =
    .read fun a ↦ .read fun c ↦ .read fun d ↦ .ret [a, v + sumE [c, d], c, d] := rfl

/-- The incoming equality claim at old coordinate `r`. -/
def weighted (r a b : E) : E := (1 + r) * a + r * b

/-- Recover the odd endpoint using the incoming claim at the first split. -/
def odd (r v a : E) : E := (v + (1 + r) * a) / r

/-- An old nonzero coordinate fixes the omitted odd endpoint. -/
theorem odd_weighted {r : E} (hr : r ≠ 0) (a b : E) :
    odd r (weighted r a b) a = b := by
  rw [odd, div_eq_iff hr, weighted, add_right_comm, CharTwo.add_self_eq_zero, zero_add, mul_comm]

/-- Recover the three coefficients in increasing order using the next claim `w`. -/
def pack (x a b w : E) : List E :=
  let q := (w + (1 + x) * a + x * b) / (x * (1 + x))
  [a, a + b + q, q]

/-- At an interior point the two endpoints and evaluation recover the polynomial. -/
theorem pack_eval {x : E} (hx : x * (1 + x) ≠ 0) (a b c : E) :
    pack x a (polyEval [a, b, c] 1) (polyEval [a, b, c] x) = [a, b, c] := by
  have h : (polyEval [a, b, c] x + (1 + x) * a + x * polyEval [a, b, c] 1) /
      (x * (1 + x)) = c := by
    rw [div_eq_iff hx, ← CharTwo.add_eq_zero]
    simp only [polyEval, List.foldr_cons, List.foldr_nil]
    ring_nf
    simp [CharTwo.two_eq_zero]
  simp only [pack, h, List.cons.injEq, and_true, true_and]
  rw [← CharTwo.add_eq_zero]
  simp only [polyEval, List.foldr_cons, List.foldr_nil]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- The verifier's equality reconstruction gives the same constant. -/
theorem weighted_constant (r a b c : E) :
    weighted r a (polyEval [a, b, c] 1) + r * sumE [b, c] = a := by
  rw [← CharTwo.add_eq_zero]
  simp only [weighted, polyEval, List.foldr_cons, List.foldr_nil, sumE, List.foldl_cons,
    List.foldl_nil]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- Restore the first round's actual prover scalars from its even endpoint alone. -/
theorem first_wire {r x : E} (hr : r ≠ 0) (hx : x * (1 + x) ≠ 0) (a b c : E) :
    let v := weighted r a (polyEval [a, b, c] 1)
    wire (some r) (pack x a (odd r v a) (polyEval [a, b, c] x)) = [b, c] := by
  dsimp only
  rw [odd_weighted hr, pack_eval hx]
  rfl

/-- Translate a cubic written with its constant first. Translation by `x` is its own
inverse in characteristic two. -/
def translate (x a b c d : E) : List E :=
  [polyEval [a, b, c, d] x, b + x ^ 2 * d, c + x * d, d]

/-- Evaluation commutes with translating the argument. -/
theorem translate_eval (x a b c d t : E) :
    polyEval (translate x a b c d) t = polyEval [a, b, c, d] (x + t) := by
  have h4 : (4 : E) = 0 := by rw [show (4 : E) = 2 + 2 by ring, CharTwo.add_self_eq_zero]
  rw [← CharTwo.add_eq_zero]
  simp only [translate, polyEval, List.foldr_cons, List.foldr_nil]
  ring_nf
  simp [CharTwo.two_eq_zero, h4]

/-- The translated constant and three positive powers recover the entire cubic. -/
theorem translate_twice (x a b c d : E) :
    translate x (polyEval [a, b, c, d] x) (b + x ^ 2 * d) (c + x * d) d = [a, b, c, d] := by
  have h := translate_eval x a b c d x
  rw [CharTwo.add_self_eq_zero] at h
  change polyEval [_, _, _, d] x = _ at h
  simp only [translate, h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp [polyEval]

/-- The missing first power from a known root of the translated polynomial. -/
def firstPower (ρ w c d : E) : E := (w + ρ ^ 2 * c + ρ ^ 3 * d) / ρ

/-- A nonzero root determines the missing coefficient uniquely. -/
theorem firstPower_root {ρ w b c d : E} (hn : ρ ≠ 0)
    (hz : polyEval [w, b, c, d] ρ = 0) : firstPower ρ w c d = b := by
  rw [firstPower, div_eq_iff hn, ← CharTwo.add_eq_zero]
  rw [← hz]
  simp only [polyEval, List.foldr_cons, List.foldr_nil]
  ring

/-- A known zero at `x + ρ` lets us keep only the top two translated powers.
The next claim is the evaluation at `x`, available while going backwards. -/
theorem rooted_wire {x ρ a b c d : E} (hn : ρ ≠ 0)
    (hz : polyEval [a, b, c, d] (x + ρ) = 0) :
    let w := polyEval [a, b, c, d] x
    let e := c + x * d
    wire none (translate x w (firstPower ρ w e d) e d) = [a, c, d] := by
  have ht := (translate_eval x a b c d ρ).trans hz
  dsimp only
  rw [firstPower_root hn (show polyEval [_, _, _, _] ρ = 0 from ht), translate_twice]
  rfl

/-- The verifier's ordinary reconstruction restores the linear coefficient. -/
theorem position_linear (a b c d : E) :
    polyEval [a, b, c, d] 0 + polyEval [a, b, c, d] 1 + sumE [c, d] = b := by
  rw [← CharTwo.add_eq_zero]
  simp only [polyEval, List.foldr_cons, List.foldr_nil, sumE, List.foldl_cons, List.foldl_nil]
  ring_nf
  simp [CharTwo.two_eq_zero]

end

end LeanVM.Privacy.Coordinates
